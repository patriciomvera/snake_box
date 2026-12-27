import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s20006 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372026963314640552008) (lf 90117) (lf 90117)) (node (lf 3825639449) (lf 9932685332) (lf 3825639449) (lf 3825639449)) (lf 1827037) (lf 3424567)) (node (node (lf 116560313417877) (lf 141299189956630) (lf 116560313417877) (lf 116560313417877)) (node (lf 1056829) (lf 130852890460196) (lf 1056829) (lf 1056829)) (lf 1135037413930401964) (lf 3342715)) (node (node (lf 22542605918217) (lf 1157540564901183538) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 115462277578826) (lf 131405666967755) (lf 131405666967755)) (lf 140204444672183) (lf 9298059819944828796958)) (node (node (lf 7583703085) (lf 9932275720) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 2105473) (lf 7896134300734210031662))) (node (node (node (lf 2885787659) (lf 9298239990318203011150) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751533025091626) (lf 1107966880113295380) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1990887) (lf 3293515)) (node (node (lf 12550660253) (lf 11007172644) (lf 12550660253) (lf 12550660253)) (node (lf 2105505) (lf 573478) (lf 2105505) (lf 2105505)) (lf 9372026984762366017710) (lf 7527091316375616405520)) (node (node (lf 1342104577880973322) (lf 15838576673) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027432137) (lf 16509747304) (lf 14027432137) (lf 14027432137)) (lf 1153058410315055288) (lf 9371729708147047514152)) (node (node (lf 1378133375302656018) (lf 16375513096) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 138003542139091) (lf 3326211) (lf 9371864822732938641460))) (node (node (node (lf 112160656195725) (lf 93469293232136) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107765) (lf 13556596758) (lf 8389107765) (lf 8389107765)) (lf 8121032745) (lf 3539287)) (node (node (lf 14832345229) (lf 17247551526) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 11409080362) (lf 1663051) (lf 1663051)) (lf 16846348531) (lf 7822131141761518780444)) (node (node (lf 130304007577771) (lf 945866983227408458) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 8781596046065551425610) (lf 51132995624981) (lf 51132995624981)) (lf 9372081034555501134010) (lf 9298059825442386935848)) (node (node (lf 134702591025331) (lf 765688905285812236) (lf 134702591025331) (lf 134702591025331)) (lf 6241820749) (lf 3293461) (lf 8855401025763917086774))) (node (node (node (lf 1543675923) (lf 88520081850380) (lf 1543675923) (lf 1543675923)) (node (lf 4228243487) (lf 801730896981180452) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 3482023)) (node (node (lf 3020234789) (lf 909820594022334506) (lf 3020234789) (lf 3020234789)) (node (lf 130306960629963) (lf 115460666966066) (lf 130306960629963) (lf 130306960629963)) (lf 134706483601589) (lf 8043744272225569259548)) (node (node (lf 8707709976289488486540) (lf 141303619682408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232641470535) (lf 9445872513900345000124) (lf 9372062974519473537064)) (node (node (lf 9002857885867424645268) (lf 76972793839628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523604055) (lf 3260711) (lf 8043744288718243676218)))) (node (node (node (node (lf 872488965) (lf 9371873843126332932172) (lf 872488965) (lf 872488965)) (node (lf 12416639145) (lf 129752305074196) (lf 12416639145) (lf 12416639145)) (lf 1826977) (lf 3473729)) (node (node (lf 47832447000599) (lf 111061479538710) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564849) (lf 909817289648947236) (lf 1564849) (lf 1564849)) (lf 69826572574767) (lf 3473789)) (node (node (lf 57727112224777) (lf 1157559256599134258) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 134153975529546) (lf 16040714443) (lf 16040714443)) (lf 140204310323415) (lf 9298113863140357341214)) (node (node (lf 16174686383) (lf 180232) (lf 16174686383) (lf 16174686383)) (lf 16711885015) (lf 1056881) (lf 9298086850338686091310))) (node (node (node (lf 15944059559947) (lf 9298140915524447191126) (lf 15944059559947) (lf 15944059559947)) (node (lf 16845873339) (lf 90166933094422) (lf 16845873339) (lf 16845873339)) (lf 958569) (lf 3359055)) (node (node (lf 12483543196) (lf 1157559255659610148) (lf 12483543196) (lf 12483543196)) (node (lf 179226167279687) (lf 15838576678) (lf 179226167279687) (lf 179226167279687)) (lf 9372022478413690945710) (lf 6346382606463792283672)) (node (node (lf 1053944579064430763) (lf 17248927854) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1728595) (lf 135255768875116) (lf 1728595) (lf 1728595)) (lf 69827377979451) (lf 7896026211044618059816)) (node (node (lf 102266796671155) (lf 115455700910088) (lf 102266796671155) (lf 102266796671155)) (lf 16846135515) (lf 3482023) (lf 8855274924974350483510))) (node (node (node (lf 1433745) (lf 1056776) (lf 1433745) (lf 1433745)) (node (lf 12685107373) (lf 15972810774) (lf 12685107373) (lf 12685107373)) (lf 62129453998121) (lf 3490145)) (node (node (lf 10551960982613844549654) (lf 17247830054) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1486237360156401674) (lf 129753781469226) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 16846315699) (lf 7895963154052764991516)) (node (node (lf 130304812884139) (lf 1157554860163170378) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311307530389) (lf 1098993765584797778) (lf 119311307530389) (lf 119311307530389)) (lf 9372076526007534436538) (lf 9150512894450206359592)) (node (node (lf 99517816152213) (lf 1062926485121449996) (lf 99517816152213) (lf 99517816152213)) (lf 8389369885) (lf 3408153) (lf 9298140897932261146678))) (node (node (node (lf 5570224147) (lf 1107974028415385612) (lf 5570224147) (lf 5570224147)) (node (lf 12819325103) (lf 1098968476816818212) (lf 12819325103) (lf 12819325103)) (lf 68727060930637) (lf 3252619)) (node (node (lf 3020201989) (lf 141298653528106) (lf 3020201989) (lf 3020201989)) (node (lf 130306960629901) (lf 134152364916786) (lf 130306960629901) (lf 130306960629901)) (lf 1135043461982863540) (lf 9372080982320913285148)) (node (node (lf 26941189349415) (lf 1157559260491448428) (lf 26941189349415) (lf 26941189349415)) (lf 65426780905495) (lf 69827243729007) (lf 9297978763947629002798)) (node (node (lf 30239992635415) (lf 9224470992137856385036) (lf 30239992635415) (lf 30239992635415)) (lf 8523603999) (lf 3244331) (lf 9150666026733141884986)))) (node (node (node (node (lf 2483134469) (lf 9372081008709192351820) (lf 2483134469) (lf 2483134469)) (node (lf 16711622837) (lf 137448886583316) (lf 16711622837) (lf 16711622837)) (lf 1810593) (lf 3211591)) (node (node (lf 10256777044239291965458) (lf 17247830038) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548465) (lf 8707773020082839044132) (lf 1548465) (lf 1548465)) (lf 1648379043718479918) (lf 3408255)) (node (node (lf 12349415588) (lf 1318982) (lf 12349415588) (lf 12349415588)) (node (lf 5436465229) (lf 129756465823826) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968363734) (lf 9372080983420424912926)) (node (node (lf 11879653521) (lf 11408850952) (lf 11879653521) (lf 11879653521)) (lf 16711885001) (lf 2105585) (lf 9150548926545760272430))) (node (node (node (lf 42333143932933) (lf 9372081014206750490710) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819325099) (lf 311318) (lf 12819325099) (lf 12819325099)) (lf 958501) (lf 3227987)) (node (node (lf 14631256222) (lf 141298653020198) (lf 14631256222) (lf 14631256222)) (node (lf 48933166964745) (lf 16778215462) (lf 48933166964745) (lf 48933166964745)) (lf 111225898279994892218925104) (lf 7895963151853741735960)) (node (node (lf 1417261) (lf 111061479538758) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 137454926381166) (lf 120410953392339) (lf 120410953392339)) (lf 1702428837122097210) (lf 7379535391378320605224)) (node (node (lf 1482805) (lf 81373255860236) (lf 1482805) (lf 1482805)) (lf 14967070923) (lf 3211529) (lf 9150485880549023481910))) (node (node (node (lf 1695919) (lf 141300800765960) (lf 1695919) (lf 1695919)) (node (lf 12684992669) (lf 115454224416790) (lf 12684992669) (lf 12684992669)) (lf 15906726091) (lf 3244399)) (node (node (lf 270365) (lf 135250735710246) (lf 270365) (lf 270365)) (node (lf 128656686547147) (lf 137450362978346) (lf 128656686547147) (lf 128656686547147)) (lf 68727597867093) (lf 7822239228152575868956)) (node (node (lf 130304007577741) (lf 1126010968322555978) (lf 130304007577741) (lf 130304007577741)) (lf 134704738771093) (lf 114852675792889672658419804) (lf 9150548923247225389096)) (node (node (lf 134702591025317) (lf 111060070252556) (lf 134702591025317) (lf 134702591025317)) (lf 14832853149) (lf 3490077) (lf 9372062982216054931510))) (node (node (node (lf 83417800140907063963435012) (lf 10805739540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819292319) (lf 7453250307880231714852) (lf 12819292319) (lf 12819292319)) (lf 68726792233005) (lf 3408249)) (node (node (lf 12080971941) (lf 1157559256062263338) (lf 12080971941) (lf 12080971941)) (node (lf 1695823) (lf 13556596806) (lf 1695823) (lf 1695823)) (lf 69827109511255) (lf 7527046288075924013086)) (node (node (lf 11879702699) (lf 1157560360137310318) (lf 11879702699) (lf 11879702699)) (lf 135804653068499) (lf 115457138711704186097745982) (lf 9150422825756193669166)) (node (node (lf 93696104730989123407757334) (lf 81370839957524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070879) (lf 3506477) (lf 8855365006862502707272)))) (node (node (node (node (lf 40134926082057) (lf 9371909873022863589454) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 8781596016378737475604) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 3342663)) (node (node (lf 84628054252200188107194376) (lf 141303753916438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515681) (lf 11408850982) (lf 1515681) (lf 1515681)) (lf 140203773452495) (lf 3539327)) (node (node (lf 32438747488267) (lf 14094180434) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965257) (lf 137453047332946) (lf 7583965257) (lf 7583965257)) (lf 9372058511608756486326) (lf 8043564134837543878696)) (node (node (lf 32439284441139) (lf 14093533192) (lf 32439284441139) (lf 32439284441139)) (lf 51133398278219) (lf 3227907) (lf 9150666020136072118318))) (node (node (node (lf 95118293082253) (lf 9372081032898448162936) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845856947) (lf 11408850966) (lf 16845856947) (lf 16845856947)) (lf 8121098345) (lf 3391829)) (node (node (lf 85837127663781805736230924) (lf 1318950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1704137) (lf 134148204068902) (lf 1704137) (lf 1704137)) (lf 16577896691) (lf 9371864807339775852568)) (node (node (lf 59926403964941) (lf 141303216980038) (lf 59926403964941) (lf 59926403964941)) (node (lf 133055538430163) (lf 111057654333510) (lf 133055538430163) (lf 133055538430163)) (lf 139105067032763) (lf 7896107275837910876200)) (node (node (lf 64324987412501) (lf 9395421196) (lf 64324987412501) (lf 64324987412501)) (lf 16846119123) (lf 3375377) (lf 9150512902146787754038))) (node (node (node (lf 10035389090458612408332) (lf 88520081588236) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8523341883) (lf 1071972167417741334) (lf 8523341883) (lf 8523341883)) (lf 16040943787) (lf 3375473)) (node (node (lf 1319069) (lf 11409825834) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 9076707904856236048426) (lf 59928551710733) (lf 59928551710733)) (lf 8389566517) (lf 9371864809538799108124)) (node (node (lf 130304812884109) (lf 1157560358258262098) (lf 130304812884109) (lf 130304812884109)) (lf 1098997070630109332) (lf 139105067245805) (lf 9150666016837537234984)) (node (node (lf 134702322458773) (lf 130851279847436) (lf 134702322458773) (lf 134702322458773)) (lf 16980353229) (lf 3490079) (lf 9371846811632964010042))) (node (node (node (lf 117110136348821) (lf 10804838422) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 111061680865316) (lf 17114325151) (lf 17114325151)) (lf 139104127393965) (lf 3187075)) (node (node (lf 161631833489447) (lf 17248436274) (lf 161631833489447) (lf 161631833489447)) (node (lf 61028197556295) (lf 15972810822) (lf 61028197556295) (lf 61028197556295)) (lf 1684412239320891446) (lf 7600878300367170224158)) (node (node (lf 1071961176731410602) (lf 1157562559697469558) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 135254830153943) (lf 140204578889919) (lf 8855337970971087274030)) (node (node (lf 1107989974287311026) (lf 9932423188) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 17114587343) (lf 3277107) (lf 9150548940839411433544))))) (node (node (node (node (node (lf 155653) (lf 9298276015816687157320) (lf 155653) (lf 155653)) (node (lf 8120639529) (lf 111060607123476) (lf 8120639529) (lf 8120639529)) (lf 1827033) (lf 3391803)) (node (node (lf 17044108140563) (lf 1318934) (lf 17044108140563) (lf 17044108140563)) (node (lf 96718788214909369626001440) (lf 134151425392676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1135039063399170220) (lf 3391869)) (node (node (lf 57727112241189) (lf 141299190399026) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 13556842570) (lf 14027448523) (lf 14027448523)) (lf 136905775440087) (lf 7896134291938117009438)) (node (node (lf 7583703081) (lf 945837291111350280) (lf 7583703081) (lf 7583703081)) (lf 5973286937) (lf 1056895) (lf 8043708253324154880046))) (node (node (node (lf 5033271307) (lf 9372062995410194464846) (lf 5033271307) (lf 5033271307)) (node (lf 103916399648939) (lf 1125981278891212820) (lf 103916399648939) (lf 103916399648939)) (lf 1990891) (lf 3342667)) (node (node (lf 14698143901) (lf 141298250596388) (lf 14698143901) (lf 14698143901)) (node (lf 9445588753034933305504) (lf 13556596774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8855513644349823500462) (lf 7896026197850478526480)) (node (node (lf 102816082665643) (lf 15839010924) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948557) (lf 16778215528) (lf 16174948557) (lf 16174948557)) (lf 1153058410180837560) (lf 9297969753449839362088)) (node (node (lf 1378133375436873746) (lf 16509747208) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 14832853203) (lf 3350935) (lf 9150666023434607001652))) (node (node (node (lf 112161729937549) (lf 141298653020168) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107757) (lf 14093533206) (lf 8389107757) (lf 8389107757)) (lf 7047028777) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 111061479538726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081278475) (lf 111062083518506) (lf 50033081278475) (lf 50033081278475)) (lf 16577880275) (lf 7895918118056491204636)) (node (node (lf 103915460059301) (lf 111061479784522) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135158293) (lf 1062960569982451786) (lf 64327135158293) (lf 64327135158293)) (lf 9372081034555501002938) (lf 9371846801737359360040)) (node (node (lf 103915996995749) (lf 9395552268) (lf 103915996995749) (lf 103915996995749)) (lf 8389369941) (lf 3211543) (lf 9150548930943806783542))) (node (node (node (lf 3422724115) (lf 909815644810723340) (lf 3422724115) (lf 3422724115)) (node (lf 8523341871) (lf 11006165028) (lf 8523341871) (lf 8523341871)) (lf 8389533805) (lf 3506545)) (node (node (lf 3557105701) (lf 1157536166317735978) (lf 3557105701) (lf 3557105701)) (node (lf 121509793849485) (lf 11946229810) (lf 121509793849485) (lf 121509793849485)) (lf 136905641074869) (lf 8855401011470265925660)) (node (node (lf 8707709974640019669132) (lf 141303753916520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426781003847) (lf 9445872513899808129212) (lf 7896134299634698403884)) (node (node (lf 1499191) (lf 1098955282677547020) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3309863) (lf 9298122885732774887482)))) (node (node (node (node (lf 1409359877) (lf 9371900864724097204300) (lf 1409359877) (lf 1409359877)) (node (lf 12416639129) (lf 130851816718356) (lf 12416639129) (lf 12416639129)) (lf 1810649) (lf 3522881)) (node (node (lf 47832447049751) (lf 141300800765974) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564833) (lf 1071946878650204196) (lf 1564833) (lf 1564833)) (lf 62129856700463) (lf 3506557)) (node (node (lf 101166882300068) (lf 1157560356110778418) (lf 101166882300068) (lf 101166882300068)) (node (lf 16040845519) (lf 135253487173706) (lf 16040845519) (lf 16040845519)) (lf 140204310323383) (lf 8855401012569777553438)) (node (node (lf 11879686313) (lf 115454224023560) (lf 11879686313) (lf 11879686313)) (lf 14564384921) (lf 2105599) (lf 9371873826633658515502))) (node (node (node (lf 15944059559941) (lf 9371927891819419615318) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015911276715) (lf 1062939679260966934) (lf 105015911276715) (lf 105015911276715)) (lf 860197) (lf 3457359)) (node (node (lf 14631026844) (lf 1125990077601628196) (lf 14631026844) (lf 14631026844)) (node (lf 179226167328839) (lf 15972810790) (lf 179226167328839) (lf 179226167328839)) (lf 62129856946281) (lf 6198817661073102192664)) (node (node (lf 128654538801323) (lf 17248977012) (lf 128654538801323) (lf 128654538801323)) (node (lf 1522263958689046546) (lf 137454792163436) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 68727731871803) (lf 8855256902879259574312)) (node (node (lf 133053122248883) (lf 1071972167417741320) (lf 133053122248883) (lf 133053122248883)) (lf 122610245066955) (lf 3514795) (lf 9150422830154240180278))) (node (node (node (lf 1695889) (lf 2105352) (lf 1695889) (lf 1695889)) (node (lf 12685058221) (lf 16375513110) (lf 12685058221) (lf 12685058221)) (lf 66527500509225) (lf 3514795)) (node (node (lf 1564831) (lf 141303082745894) (lf 1564831) (lf 1564831)) (node (lf 1486237360290619402) (lf 130853293113386) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16309182643) (lf 7895990175650529263644)) (node (node (lf 130303739125901) (lf 1157555959674814538) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206611) (lf 1108000964973756498) (lf 134705007206611) (lf 134705007206611)) (lf 2072701) (lf 9298086847040151207976)) (node (node (lf 134702322573477) (lf 93467883945996) (lf 134702322573477) (lf 134702322573477)) (lf 14832853205) (lf 3375389) (lf 9150666024534118629430))) (node (node (node (lf 5570453523) (lf 88520618459156) (lf 5570453523) (lf 5570453523)) (node (lf 12819325087) (lf 6567806592340562624548) (lf 12819325087) (lf 12819325087)) (lf 68727060930605) (lf 3277175)) (node (node (lf 3557072901) (lf 1062942981353209898) (lf 3557072901) (lf 3557072901)) (node (lf 1062970472298815690) (lf 135251876560946) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1117027414004367540) (lf 6715371534432717832222)) (node (node (lf 34637770743847) (lf 1157560360003092588) (lf 34637770743847) (lf 34637770743847)) (lf 103367511432038939215151126) (lf 69827243728991) (lf 7600896323561772761134)) (node (node (lf 65424633258023) (lf 738671705165316116) (lf 65424633258023) (lf 65424633258023)) (lf 14967070935) (lf 3260715) (lf 9298239979323086733370)))) (node (node (node (node (lf 2483200005) (lf 8855401038958056620110) (lf 2483200005) (lf 2483200005)) (node (lf 12416524441) (lf 945837291111759892) (lf 12416524441) (lf 12416524441)) (lf 1777873) (lf 3227975)) (node (node (lf 1253401) (lf 141303082745878) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 1062939679261524004) (lf 1548449) (lf 1548449)) (lf 1648386740299874350) (lf 3441023)) (node (node (lf 12349472937) (lf 2105414) (lf 12349472937) (lf 12349472937)) (node (lf 5436465225) (lf 130855977467986) (lf 5436465225) (lf 5436465225)) (lf 9372063017957968363702) (lf 6862972514117985091624)) (node (node (lf 16174686377) (lf 11945787400) (lf 16174686377) (lf 16174686377)) (lf 16711884953) (lf 3162371) (lf 9298122879135705120814))) (node (node (node (lf 42334217674757) (lf 9298276037806919712880) (lf 42334217674757) (lf 42334217674757)) (node (lf 16845889723) (lf 115454224154646) (lf 16845889723) (lf 16845889723)) (lf 1603345246266916900) (lf 3277139)) (node (node (lf 1286173) (lf 97867339808806) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 6979895334) (lf 57729259986953) (lf 57729259986953)) (lf 132507192107185) (lf 7527046284777389129752)) (node (node (lf 24741897609229) (lf 141301337702470) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970954121427) (lf 135256305746036) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1702429936633724986) (lf 8855274917277769089064)) (node (node (lf 33538661834773) (lf 7453151215494289850380) (lf 33538661834773) (lf 33538661834773)) (lf 16846151899) (lf 3293449) (lf 9298059833138968330294))) (node (node (node (lf 13892968607) (lf 17247830024) (lf 13892968607) (lf 13892968607)) (node (lf 16980091053) (lf 6979895318) (lf 16980091053) (lf 16980091053)) (lf 15906726059) (lf 3285391)) (node (node (lf 270361) (lf 141303753916454) (lf 270361) (lf 270361)) (node (lf 128657491853515) (lf 909820588183830570) (lf 128657491853515) (lf 128657491853515)) (lf 68727597867061) (lf 7896026204447548293148)) (node (node (lf 103915460010125) (lf 1157562556744679498) (lf 103915460010125) (lf 103915460010125)) (lf 134705007206549) (lf 114852675792889672658288700) (lf 9298122875837170237480)) (node (node (lf 134702591025301) (lf 115458116829196) (lf 134702591025301) (lf 134702591025301)) (lf 14832804045) (lf 3359007) (lf 9372080996614564446262))) (node (node (node (lf 83418980840614172431630340) (lf 88520618721300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325175) (lf 9224137738959569895460) (lf 17114325175) (lf 17114325175)) (lf 13429788193594314162220) (lf 3424633)) (node (node (lf 12081004709) (lf 1107978977626996778) (lf 12081004709) (lf 12081004709)) (node (lf 44535523139655) (lf 14093533254) (lf 44535523139655) (lf 44535523139655)) (lf 69827109511223) (lf 7379481342685233922078)) (node (node (lf 12819226795) (lf 1157562559160598638) (lf 12819226795) (lf 12819226795)) (lf 1108007568621101266) (lf 115457138711701987074490430) (lf 9297996778346138517550)) (node (node (lf 135802102669491) (lf 1098959680723664916) (lf 135802102669491) (lf 135802102669491)) (lf 14967038159) (lf 3506479) (lf 9298086864632337252424)))) (node (node (node (node (lf 9740061028098951421956) (lf 8855419053356566134862) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33539064487979) (lf 1062930883168501780) (lf 33539064487979) (lf 33539064487979)) (lf 1712289) (lf 3195211)) (node (node (lf 101165808427156) (lf 141304022384662) (lf 101165808427156) (lf 101165808427156)) (node (lf 2105529) (lf 93463186325542) (lf 2105529) (lf 2105529)) (lf 140203773452463) (lf 6346364587667236257808)) (node (node (lf 1342104577880981547) (lf 852001) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965201) (lf 15838576744) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 8855220874082240544808)) (node (node (lf 11289668611578937106450) (lf 851976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 67626206978131) (lf 3260675) (lf 9298239972726016966702))) (node (node (node (lf 112711552868493) (lf 17247551521) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845856939) (lf 11945787414) (lf 16845856939) (lf 16845856939)) (lf 7584161865) (lf 3424597)) (node (node (lf 10537312397) (lf 1056806) (lf 10537312397) (lf 10537312397)) (node (lf 1769673) (lf 1099008059235991590) (lf 1769673) (lf 1769673)) (lf 16846332147) (lf 9372026936926361485336)) (node (node (lf 90673421238059478307602444) (lf 141303619682374) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 133055538446547) (lf 1126010965704917062) (lf 133055538446547) (lf 133055538446547)) (lf 140204578660539) (lf 8043681228427855724584)) (node (node (lf 93091568025198314593222676) (lf 90169349013516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16846119115) (lf 3457297) (lf 9298086854736732602422))) (node (node (node (lf 11879456909) (lf 765700456734605324) (lf 11879456909) (lf 11879456909)) (node (lf 4228309039) (lf 1108000964973576214) (lf 4228309039) (lf 4228309039)) (lf 16846250187) (lf 3408241)) (node (node (lf 1319065) (lf 17248370730) (lf 1319065) (lf 1319065)) (node (lf 12249124504285802504204) (lf 9224471008630530801706) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 68727329169461) (lf 7896134290838605381660)) (node (node (lf 6936768500368374268044) (lf 1157562557281550418) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1098999269653364884) (lf 139105067180253) (lf 9298239969427482083368)) (node (node (lf 6936804533563976614036) (lf 134149814779916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980353181) (lf 3522847) (lf 9371864826031473524794))) (node (node (node (lf 98966516727957) (lf 17247289366) (lf 98966516727957) (lf 98966516727957)) (node (lf 516157) (lf 115459727441956) (lf 516157) (lf 516157)) (lf 1135039063399416012) (lf 3219847)) (node (node (lf 161631833538599) (lf 97867339972658) (lf 161631833538599) (lf 161631833538599)) (node (lf 61029271330887) (lf 16375513158) (lf 61029271330887) (lf 61029271330887)) (lf 1684415537855774774) (lf 7896026205547059920926)) (node (node (lf 1450033) (lf 801717702841434120) (lf 1450033) (lf 1450033)) (lf 135254830145746) (lf 140204578824383) (lf 9150485876150976970798)) (node (node (lf 135252682408119) (lf 93468420816916) (lf 135252682408119) (lf 135252682408119)) (lf 17114587295) (lf 3309875) (lf 9298122893429356281928))))) (node (node (node (node (node (lf 155659) (lf 9372062992111659581512) (lf 155659) (lf 155659)) (node (lf 8120639513) (lf 115458653700116) (lf 8120639513) (lf 8120639513)) (lf 1827025) (lf 3350935)) (node (node (lf 30238650343447) (lf 10805100566) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 135250937036836) (lf 1564861) (lf 1564861)) (lf 1957999) (lf 3416479)) (node (node (lf 31338833174537) (lf 1157554858552557618) (lf 31338833174537) (lf 31338833174537)) (node (lf 131406606491851) (lf 129755928952906) (lf 131406606491851) (lf 131406606491851)) (lf 136905775440055) (lf 9298086841542593069086)) (node (node (lf 11879702701) (lf 81370839941128) (lf 11879702701) (lf 11879702701)) (lf 8120901657) (lf 1056893) (lf 8855364992568851546158))) (node (node (node (lf 5033517067) (lf 9372081009808703979598) (lf 5033517067) (lf 5033517067)) (node (lf 12685107379) (lf 9224470996535902896148) (lf 12685107379) (lf 12685107379)) (lf 16242262246) (lf 3391821)) (node (node (lf 14698373277) (lf 141298250874916) (lf 14698373277) (lf 14698373277)) (node (lf 47834058006599) (lf 14093533222) (lf 47834058006599) (lf 47834058006599)) (lf 9372026984762365821102) (lf 9371864802941729341456)) (node (node (lf 129205167038635) (lf 17248911468) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432081) (lf 130857722298476) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 6863008542915004121128)) (node (node (lf 102816619602099) (lf 16778215432) (lf 102816619602099) (lf 102816619602099)) (lf 138003542139083) (lf 3416479) (lf 7896044233139708969014))) (node (node (node (lf 112161730035853) (lf 270344) (lf 112161730035853) (lf 112161730035853)) (node (lf 8389107741) (lf 851990) (lf 8389107741) (lf 8389107741)) (lf 66528037642313) (lf 3375457)) (node (node (lf 1302559) (lf 141300800765990) (lf 1302559) (lf 1302559)) (node (lf 1486237360290627659) (lf 115460130095146) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16577880243) (lf 9297870667660967264284)) (node (node (lf 95119232770189) (lf 141300801011786) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230484) (lf 1062964968028962898) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9372081034554964132026) (lf 9371864816135868874792)) (node (node (lf 103915996995733) (lf 909804095509151756) (lf 103915996995733) (lf 103915996995733)) (lf 6241820701) (lf 3277079) (lf 9298122883533751631926))) (node (node (node (lf 5570207763) (lf 945844441829752844) (lf 5570207763) (lf 5570207763)) (node (lf 8523341855) (lf 90164651409444) (lf 8523341855) (lf 8523341855)) (lf 7584194637) (lf 3539313)) (node (node (lf 2751766533) (lf 945849391041364010) (lf 2751766533) (lf 2751766533)) (node (lf 130305886871693) (lf 129754318340146) (lf 130305886871693) (lf 130305886871693)) (lf 139104664330421) (lf 9298122869240100470812)) (node (node (lf 8707709976289488437388) (lf 141304022384744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 47834326425623) (lf 9445872510601273245884) (lf 7896026214343152943150)) (node (node (lf 31339772796967) (lf 7748542315054057996300) (lf 31339772796967) (lf 31339772796967)) (lf 8523604047) (lf 3326247) (lf 9371909862027747311674)))) (node (node (node (node (lf 2483101701) (lf 9372026965513663807564) (lf 2483101701) (lf 2483101701)) (node (lf 12416622761) (lf 134150351650836) (lf 12416622761) (lf 12416622761)) (lf 1810641) (lf 3547567)) (node (node (lf 10256777031044749778962) (lf 141301337702422) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 2105535) (lf 1125990074983956516) (lf 2105535) (lf 2105535)) (lf 69826438094895) (lf 3359103)) (node (node (lf 101166882300068) (lf 1157562555134066738) (lf 101166882300068) (lf 101166882300068)) (node (lf 1071978771065200842) (lf 137452510462026) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 140204310192311) (lf 9298122870339612098590)) (node (node (lf 11879686289) (lf 11006148616) (lf 11879686289) (lf 11879686289)) (lf 16711885013) (lf 2105597) (lf 9371900848231422787630))) (node (node (node (lf 42332338626565) (lf 9150666042126304673878) (lf 42332338626565) (lf 42332338626565)) (node (lf 12819325107) (lf 1071946878649925654) (lf 12819325107) (lf 12819325107)) (lf 958573) (lf 3539279)) (node (node (lf 119859250970780) (lf 1157562554194542628) (lf 119859250970780) (lf 119859250970780)) (node (lf 1646665) (lf 16375513126) (lf 1646665) (lf 1646665)) (lf 111225898279995991998988336) (lf 6715371531134182948888)) (node (node (lf 128655344107691) (lf 17248993398) (lf 128655344107691) (lf 128655344107691)) (node (lf 1522266157712302098) (lf 134156391448686) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 69827243499579) (lf 9150404808059149271080)) (node (node (lf 133053390684339) (lf 134148204068872) (lf 133053390684339) (lf 133053390684339)) (lf 14967070931) (lf 3547567) (lf 9297996782744185028662))) (node (node (node (lf 1433759) (lf 17247551496) (lf 1433759) (lf 1433759)) (node (lf 12685058205) (lf 16509747222) (lf 12685058205) (lf 12685058205)) (lf 16040960235) (lf 3539301)) (node (node (lf 1826975) (lf 141303216980006) (lf 1826975) (lf 1826975)) (node (lf 120410416455883) (lf 134151828045866) (lf 120410416455883) (lf 120410416455883)) (lf 2007157) (lf 9297942725255005323292)) (node (node (lf 97318390243469) (lf 1107996569813041226) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 9003074072938827055186) (lf 121510330785941) (lf 121510330785941)) (lf 68727732084845) (lf 9371900844932887904296)) (node (node (lf 134702322573461) (lf 97865930522636) (lf 134702322573461) (lf 134702322573461)) (lf 14832853197) (lf 3391773) (lf 9298239977124063477814))) (node (node (node (lf 1220629) (lf 141297176592404) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 93469494558756) (lf 17114325179) (lf 17114325179)) (lf 8389501005) (lf 3309943)) (node (node (lf 99517413531813) (lf 1157554858015686698) (lf 99517413531813) (lf 99517413531813)) (node (lf 990906280989769868) (lf 137450899849266) (lf 990906280989769868) (lf 990906280989769868)) (lf 1135041812513849524) (lf 7379454321087469649950)) (node (node (lf 61026049810471) (lf 1157562559026380908) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038939215052822) (lf 69826975227999) (lf 8043618181331607306286)) (node (node (lf 65424633258007) (lf 9932292116) (lf 65424633258007) (lf 65424633258007)) (lf 14967070927) (lf 3309867) (lf 9372062984415078187066)))) (node (node (node (node (lf 40134925950981) (lf 9150548944137946316878) (lf 40134925950981) (lf 40134925950981)) (node (lf 16711622825) (lf 7748542319452104507412) (lf 16711622825) (lf 16711622825)) (lf 2105561) (lf 3260743)) (node (node (lf 13745439023113) (lf 141303216979990) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105533) (lf 1071946878650482724) (lf 2105533) (lf 2105533)) (lf 140203907735783) (lf 3473791)) (node (node (lf 101166882300068) (lf 13557309514) (lf 101166882300068) (lf 101166882300068)) (node (lf 7583965263) (lf 134154512400466) (lf 7583965263) (lf 7583965263)) (lf 9372063017957968232630) (lf 7379481348182792060968)) (node (node (lf 8855234388183685070992) (lf 573448) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9150562459341049888920) (lf 3195139) (lf 9371909855430677545006))) (node (node (node (lf 80999653353768227677749252) (lf 9372063014101892137072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824107) (lf 6979633174) (lf 12550824107) (lf 12550824107)) (lf 16577847527) (lf 3293523)) (node (node (lf 10478164998020239958036) (lf 141299189956646) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14497218761) (lf 1108000964973576230) (lf 14497218761) (lf 14497218761)) (lf 1153054011731607728) (lf 7379481339386699038744)) (node (node (lf 59926403964965) (lf 17247830086) (lf 59926403964965) (lf 59926403964965)) (node (lf 119861130461395) (lf 137455329034356) (lf 119861130461395) (lf 119861130461395)) (lf 140204713140443) (lf 9150422822457658785832)) (node (node (lf 29140480991253) (lf 666609717644263436) (lf 29140480991253) (lf 29140480991253)) (lf 138003407855819) (lf 3326217) (lf 7896134305132256542774))) (node (node (node (lf 113261375897744) (lf 141303216979976) (lf 113261375897744) (lf 113261375897744)) (node (lf 16980091037) (lf 945866977925742614) (lf 16980091037) (lf 16980091037)) (lf 16846282987) (lf 3309935)) (node (node (lf 270353) (lf 141304022384678) (lf 270353) (lf 270353)) (node (lf 128657491869899) (lf 93465468256298) (lf 128657491869899) (lf 128657491869899)) (lf 8121131093) (lf 9297978754052024352796)) (node (node (lf 130304812884133) (lf 141301337882706) (lf 130304812884133) (lf 130304812884133)) (lf 1098999269854716114) (lf 114852675792889672121417788) (lf 9371909852132142661672)) (node (node (lf 103915996881045) (lf 9396092940) (lf 103915996881045) (lf 103915996881045)) (lf 16980353237) (lf 3408159) (lf 8855337977568157040698))) (node (node (node (lf 83418980840616371454885892) (lf 1157555956050935828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226783) (lf 97867541135396) (lf 12819226783) (lf 12819226783)) (lf 130307900154029) (lf 3449251)) (node (node (lf 30239724216359) (lf 1157560355573907498) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 852038) (lf 61028331806791) (lf 61028331806791)) (lf 66528440148023) (lf 9297942726354516951070)) (node (node (lf 16040452267) (lf 1157560360539963508) (lf 16040452267) (lf 16040452267)) (lf 122060287959250) (lf 140204578889967) (lf 9371783754641110941742)) (node (node (lf 135802505322675) (lf 90169885884436) (lf 135802505322675) (lf 135802505322675)) (lf 17114587351) (lf 3195187) (lf 9371873840927309676616)))) (node (node (node (node (lf 9740205152083120300036) (lf 9371927887421373104206) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638576115755) (lf 1071938082557460500) (lf 34638576115755) (lf 34638576115755)) (lf 9445732885817342951584) (lf 3244363)) (node (node (lf 118759605141657) (lf 141298250334244) (lf 118759605141657) (lf 118759605141657)) (node (lf 1450145) (lf 909820588183601190) (lf 1450145) (lf 1450145)) (lf 140203773255855) (lf 6715317483540607893520)) (node (node (lf 1342097980676988938) (lf 1319016) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027448525) (lf 15972810856) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 9150368779262130241576)) (node (node (lf 1378133375436881971) (lf 15838576648) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 67626072694859) (lf 3293443) (lf 9372062977818008420398))) (node (node (node (lf 112711552966797) (lf 141303216980001) (lf 112711552966797) (lf 112711552966797)) (node (lf 9224227824150620029098) (lf 945853783786012694) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7584161833) (lf 3539285)) (node (node (lf 12684861589) (lf 2105382) (lf 12684861589) (lf 12684861589)) (node (lf 14497218761) (lf 97867943788586) (lf 14497218761) (lf 14497218761)) (lf 16443662547) (lf 6346391615862070296604)) (node (node (lf 97318390292645) (lf 141303753916486) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1126015363751493702) (lf 1744981) (lf 1744981)) (lf 138005018534075) (lf 8855337967672552390696)) (node (node (lf 101716973740197) (lf 7453223273088327909388) (lf 101716973740197) (lf 101716973740197)) (lf 9224371956933029675210) (lf 3178773) (lf 9298113876334496874550))) (node (node (node (lf 14026940557) (lf 801729253753634828) (lf 14026940557) (lf 14026940557)) (node (lf 4228309023) (lf 130849266532374) (lf 4228309023) (lf 4228309023)) (lf 16846250155) (lf 3441009)) (node (node (lf 1319057) (lf 93469293461546) (lf 1319057) (lf 1319057)) (node (lf 130306155323595) (lf 11945951282) (lf 130306155323595) (lf 130306155323595)) (lf 7852433461) (lf 9298086840443081441308)) (node (node (lf 8707709976289488486564) (lf 141303082745960) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1098999269854716052) (lf 139105067180221) (lf 9372026945722454507560)) (node (node (lf 9002857885867424759972) (lf 135249326424076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376087583) (lf 3211559) (lf 8855364999165921312826))) (node (node (node (lf 116558702772373) (lf 93469293232150) (lf 116558702772373) (lf 116558702772373)) (node (lf 516145) (lf 11006705700) (lf 516145) (lf 516145)) (lf 1135039063399415980) (lf 3244411)) (node (node (lf 1384489) (lf 141299190120498) (lf 1384489) (lf 1384489)) (node (lf 12322920488879407095882) (lf 16509747270) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 140204444672243) (lf 9297978755151535980574)) (node (node (lf 3288719405) (lf 9395339272) (lf 3288719405) (lf 3288719405)) (lf 5973401685) (lf 9445881521099733975230) (lf 9371846805035894243374)) (node (node (lf 3825655861) (lf 765693307493105684) (lf 3825655861) (lf 3825655861)) (lf 729169) (lf 3326259) (lf 9150666034429723279432))))) (node (node (node (node (node (lf 141838208024580) (lf 9372081006510169096264) (lf 141838208024580) (lf 141838208024580)) (node (lf 12416639157) (lf 9932963860) (lf 12416639157) (lf 12416639157)) (lf 2105567) (lf 3408193)) (node (node (lf 47830836387863) (lf 17247551510) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564857) (lf 137449960325156) (lf 1564857) (lf 1564857)) (lf 69826572574799) (lf 3441021)) (node (node (lf 57727112241161) (lf 1157555958064201778) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 130855440597066) (lf 14966972619) (lf 14966972619)) (lf 136905775308983) (lf 7896161313535881281566)) (node (node (lf 11879702697) (lf 1098959680723648520) (lf 11879702697) (lf 11879702697)) (lf 14564384981) (lf 1056889) (lf 9150512897748741242926))) (node (node (node (lf 1155085) (lf 9298122900026426048596) (lf 1155085) (lf 1155085)) (node (lf 138001394393267) (lf 11006148630) (lf 138001394393267) (lf 138001394393267)) (lf 893033) (lf 3490125)) (node (node (lf 14698373279) (lf 1157554857613033508) (lf 14698373279) (lf 14698373279)) (node (lf 179225630408775) (lf 852006) (lf 179225630408775) (lf 179225630408775)) (lf 9372026984762097385646) (lf 8043744265628499492880)) (node (node (lf 102266259734699) (lf 15973228654) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948553) (lf 134156257230956) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 7379517376979811090472)) (node (node (lf 133602945179827) (lf 115454224416776) (lf 133602945179827) (lf 133602945179827)) (lf 14832853195) (lf 3449251) (lf 8043618185729653817398))) (node (node (node (lf 1302673) (lf 1318920) (lf 1302673) (lf 1302673)) (node (lf 12685107381) (lf 15838576662) (lf 12685107381) (lf 12685107381)) (lf 66528037642281) (lf 3408225)) (node (node (lf 1288081174635479071) (lf 141301337702438) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1486230763086635018) (lf 11409358890) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16846315731) (lf 9371657643955939688476)) (node (node (lf 130303739125925) (lf 1062960573539254346) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771155) (lf 1071972167417921618) (lf 134704738771155) (lf 134704738771155)) (lf 9298289549712696230074) (lf 8855364989270316662824)) (node (node (lf 134702859460787) (lf 76972793577484) (lf 134702859460787) (lf 134702859460787)) (lf 8389369933) (lf 3293463) (lf 9150566945342316298294))) (node (node (node (lf 3422740499) (lf 1157540562351046668) (lf 3422740499) (lf 3422740499)) (node (lf 12819325111) (lf 90166933110820) (lf 12819325111) (lf 12819325111)) (lf 7584194605) (lf 3211639)) (node (node (lf 3557138469) (lf 93469293740074) (lf 3557138469) (lf 3557138469)) (node (lf 130306155323533) (lf 130853829984306) (lf 130306155323533) (lf 130306155323533)) (lf 1135043461982863572) (lf 9371909845535072895004)) (node (node (lf 1433647) (lf 1157555961956515948) (lf 1433647) (lf 1433647)) (lf 65426781003799) (lf 2089087) (lf 9150404811357684154414)) (node (node (lf 34638307680295) (lf 9002920912068589207564) (lf 34638307680295) (lf 34638307680295)) (lf 6375989279) (lf 3195179) (lf 8855419042361449857082)))) (node (node (node (node (lf 1409392645) (lf 9372062994310682837068) (lf 1409392645) (lf 1409392645)) (node (lf 12416622745) (lf 135249863294996) (lf 12416622745) (lf 12416622745)) (lf 2105565) (lf 3162439)) (node (node (lf 10256777044238889312274) (lf 10805379094) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1548473) (lf 909817291662245924) (lf 1548473) (lf 1548473)) (lf 1648386740367253550) (lf 3383707)) (node (node (lf 11812544676) (lf 573473) (lf 11812544676) (lf 11812544676)) (node (lf 1712209) (lf 14093713490) (lf 1712209) (lf 1712209)) (lf 135805189939383) (lf 9371909846634584522782)) (node (node (lf 16174686381) (lf 311304) (lf 16174686381) (lf 16174686381)) (lf 14564368537) (lf 2105593) (lf 8855401021365870575662))) (node (node (node (lf 42333143965709) (lf 9372062999808240975958) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610995) (lf 1098968476816801814) (lf 138001528610995) (lf 138001528610995)) (lf 892965) (lf 3195219)) (node (node (lf 14631256220) (lf 93469293232166) (lf 14631256220) (lf 14631256220)) (node (lf 57730333745223) (lf 16509747238) (lf 57730333745223) (lf 57730333745223)) (lf 111225898279995991730552880) (lf 7379454317788934766616)) (node (node (lf 128655344124075) (lf 17249026170) (lf 128655344124075) (lf 128655344124075)) (node (lf 1522266157846519826) (lf 135255903092846) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1702429936701104186) (lf 9297978760649094119464)) (node (node (lf 133053390700723) (lf 6567707499954620760076) (lf 133053390700723) (lf 133053390700723)) (lf 138003676356811) (lf 3178761) (lf 8855337975369133785142))) (node (node (node (lf 1695903) (lf 111061479538696) (lf 1695903) (lf 1695903)) (node (lf 16980091061) (lf 16778215446) (lf 16980091061) (lf 16980091061)) (lf 16846266603) (lf 3342701)) (node (node (lf 270367) (lf 141303619682342) (lf 270367) (lf 270367)) (node (lf 119860593524939) (lf 135251339690026) (lf 119860593524939) (lf 119860593524939)) (lf 8389599349) (lf 7527091322972686172188)) (node (node (lf 130304007577765) (lf 1157560357721391178) (lf 130304007577765) (lf 130304007577765)) (lf 134704470319253) (lf 68727731888189) (lf 8855401018067335692328)) (node (node (lf 101716973625493) (lf 9395814412) (lf 101716973625493) (lf 101716973625493)) (lf 16980353243) (lf 3473693) (lf 9372026953419035902006))) (node (node (node (lf 46732801155093) (lf 765700457271476244) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 765702101304426532) (lf 12819292335) (lf 12819292335)) (lf 7315497005) (lf 3342711)) (node (node (lf 11544101029) (lf 1157555957527330858) (lf 11544101029) (lf 11544101029)) (node (lf 1062970472298815628) (lf 97863514767410) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2023543) (lf 7895963155152276619294)) (node (node (lf 11142328850567662002218) (lf 1157559260625666158) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 135804250415315) (lf 115457138711704186634616894) (lf 8855274920576303972398)) (node (node (lf 65424633159703) (lf 909808493555531796) (lf 65424633159703) (lf 65424633159703)) (lf 17114587355) (lf 3326251) (lf 9371864833728054919240)))) (node (node (node (node (lf 22541666230281) (lf 9298122896727891165262) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 945837292588253204) (lf 16711622809) (lf 16711622809)) (lf 1777825) (lf 3293511)) (node (node (lf 48929945329673) (lf 135250735710230) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515697) (lf 8781713118765142343716) (lf 1515697) (lf 1515697)) (lf 132507192058031) (lf 3506559)) (node (node (lf 1400875) (lf 17248632906) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 135254024044626) (lf 5436448841) (lf 5436448841)) (lf 9372063017957162926262) (lf 7895990182247599030312)) (node (node (lf 1466419) (lf 13556596744) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3219847) (lf 9298140893534214635566))) (node (node (node (lf 81000834017453136196747268) (lf 9372081028500401651824) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001260109995) (lf 134148203528214) (lf 138001260109995) (lf 138001260109995)) (lf 16510730471) (lf 3342675)) (node (node (lf 10478164998020239958028) (lf 311329) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14497218761) (lf 129749620686886) (lf 14497218761) (lf 14497218761)) (lf 1153054011597390000) (lf 7896026202248525037592)) (node (node (lf 33538124898317) (lf 141303082745926) (lf 33538124898317) (lf 33538124898317)) (node (lf 133055269994707) (lf 137455463252086) (lf 133055269994707) (lf 133055269994707)) (lf 140204713140411) (lf 7600959370658021179432)) (node (node (lf 64324987412517) (lf 9002677717688710758412) (lf 64324987412517) (lf 64324987412517)) (lf 14698569931) (lf 3178765) (lf 8855364996966898057270))) (node (node (node (lf 44531361882121) (lf 88520081457164) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341791) (lf 115455700910102) (lf 4228341791) (lf 4228341791)) (lf 16040943819) (lf 3342703)) (node (node (lf 1319071) (lf 801734202965245994) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 7748542331546732412970) (lf 1679437) (lf 1679437)) (lf 8389566549) (lf 7896107269240841109532)) (node (node (lf 130303739076749) (lf 1157555960211685458) (lf 130303739076749) (lf 130303739076749)) (lf 990910679573217428) (lf 114852675792886373586534460) (lf 8855419032465845207080)) (node (node (lf 134702859460773) (lf 129751768203276) (lf 134702859460773) (lf 134702859460773)) (lf 14832803997) (lf 3440927) (lf 9150485882748046737466))) (node (node (node (lf 117110136316053) (lf 141298250317846) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325167) (lf 11006427172) (lf 17114325167) (lf 17114325167)) (lf 139104396091565) (lf 3539321)) (node (node (lf 161631296618535) (lf 11946696754) (lf 161631296618535) (lf 161631296618535)) (node (lf 52232104534087) (lf 15838576710) (lf 52232104534087) (lf 52232104534087)) (lf 69826975031351) (lf 7379517371482252951582)) (node (node (lf 16040583343) (lf 1157562559563251828) (lf 16040583343) (lf 16040583343)) (lf 135254427492562) (lf 140204578889951) (lf 7600959373956556062766)) (node (node (lf 104465954169010) (lf 8781388850795878055956) (lf 104465954169010) (lf 104465954169010)) (lf 14967038111) (lf 3227955) (lf 8855401035659521736776)))) (node (node (node (node (lf 9740205152083657170948) (lf 9150666037728258162766) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 67623924949035) (lf 1098959680724336660) (lf 67623924949035) (lf 67623924949035)) (lf 1925351) (lf 3260747)) (node (node (lf 972878685320454292) (lf 1157522971775352868) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105521) (lf 11945787430) (lf 2105521) (lf 2105521)) (lf 9372026984762366017742) (lf 6346391609265000529936)) (node (node (lf 1342104577746755594) (lf 2105448) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16174948559) (lf 16375513192) (lf 16174948559) (lf 16174948559)) (lf 136905775554777) (lf 9297942731852075089960)) (node (node (lf 1378131176279400466) (lf 15972810760) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 121510733439179) (lf 3318163) (lf 9298059832039456702516))) (node (node (node (lf 94568470151309) (lf 17247289352) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107771) (lf 573462) (lf 8389107771) (lf 8389107771)) (lf 8121032777) (lf 3424599)) (node (node (lf 14832345237) (lf 10805100582) (lf 14832345237) (lf 14832345237)) (node (lf 14497218761) (lf 7453286339975785627690) (lf 14497218761) (lf 14497218761)) (lf 16443662515) (lf 6715326497336932417564)) (node (node (lf 97318390292621) (lf 141304022384710) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 134148204068934) (lf 48933972369429) (lf 48933972369429)) (lf 9372081034555501134042) (lf 9150485872852442087464)) (node (node (lf 101716973740181) (lf 9224110704167666089996) (lf 101716973740181) (lf 101716973740181)) (lf 6241869909) (lf 3277077) (lf 8043744286519220420662))) (node (node (node (lf 936845490254913676) (lf 10805673996) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8523341879) (lf 765702099425345572) (lf 8523341879) (lf 8523341879)) (lf 15772246187) (lf 3457393)) (node (node (lf 1351717) (lf 141298653249578) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 111062620389426) (lf 114912724082829) (lf 114912724082829)) (lf 139104664576213) (lf 7896161312436369653788)) (node (node (lf 8707655931444491223180) (lf 141303216980072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761367) (lf 9445872513900345131196) (lf 9298275998224501112872)) (node (node (lf 9002857885867424759956) (lf 137448349712396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054863) (lf 3227943) (lf 9371873833230728282170))) (node (node (node (lf 116560313385109) (lf 141298653020182) (lf 116560313385109) (lf 116560313385109)) (node (lf 499761) (lf 129753378816036) (lf 499761) (lf 499761)) (lf 1080994218401956012) (lf 3277179)) (node (node (lf 26940786663461) (lf 909824992068845618) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879407095878) (lf 16778215494) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 140204444672231) (lf 7896107270340352737310)) (node (node (lf 7583703087) (lf 801722100888010760) (lf 7583703087) (lf 7583703087)) (lf 5973385289) (lf 9445881518900173848766) (lf 9371864819434403758126)) (node (node (lf 3825655849) (lf 97866467393556) (lf 3825655849) (lf 3825655849)) (lf 106390194915959185433296928) (lf 3391797) (lf 9298239987019668127816))))))
set_option maxRecDepth 524288 in
private def p20006 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec03e465f9182237c0b689388cbb05b4421465b926a251417c895e8ba31df43c582a50f2916ee2c8858f0b1620d44028823105e1e74152848b12710e1642589130566247a1c0c5910b160e042228384870316442c58381100116a62d485ba8b57155c34585ab0ba202d22e6c68f0ba5172615a87f48b4b13ec2fa84d38cf6199a268c1ed0f9d129e2f0848396fe067a1fec39d18110266482896b05360a3404c438588961d721c0c4470e850ade2c6858b0b1e20e42c888370832105415b87d1100d0c6e14f829b052a0a345f542038b22163c2c588350d761d74400844b0032214a0c1c23d015104564858b8511a500e62c7858b101e16444068419082a00e422282bd0fdd03b62c6858b120a153448680b98476150204cc8cb03f201de0f587ce807300e42c58591101a1634408846312b900e62c7858b101e1644406858d053e0a541468483007201dc04c847b04b6113c0ad88ad16e21d1411e8447094e1f6a04cc58d0b16163c4078811099e01dc01c858d0b22120c2c5858f101e203404c80ed0e8a111c4b04077807216342c884830b16163c40788110f4201dc2698099028e30144b788f10b160a7c1468179119e05b43bf40998b1a1644609848280ef16442c7858d09d2108c23d40398b1e162c407858d10221644406803909a61e8460a8077088e1d1201cc58d0b22120c0ab858f0b16203c406829f053604543a2844712c211ec21184e90b1a164424184610b1e162c4078811101a16041018183088e026401c86d907920914338855707fa1a24258809f8b52197a04cc58f0b16203c2c8880d088e060c10184610b021054150829b0d4a010418d84b10cba169c339851d07020e1440586b900f2027a03bc58d0b22120c0ab802708c2162c2c7880f102220342c0829b052a133426881e1101601b403c80770db21ae406883c9048a02e41c282050b9a16942e4865b013230543a28183002e12c435283150096202260ac58d053616445f4848298270a7c14a825b02b5304614f829b02251f46222891e8ce309141e4851d0aae19c4341c6850d051f3e48f858b0b1e1f442c887ce894f240c474821f12c91296253841f0949303e26581ae9803131c6004c0d899208e40d748ed91da259c0b688ca981724fc17c897296e312fc5b84c09843e2e3e0358b8e980f24a44928c058b221634226847a98070cbc319c0070c66194c2cd42bf8832105415f45af8cf216ba600c58d0b160ee429f4bb18bca2ec41544bff83d22e1a5fec39d0659096e2c8858d08a611ea0fec25b03fa0a0a5f4c18b17d10f1e1ff83c706892fee1ff856f0d1a19125fcc4bb08492fde30882a897eb101c20482a297e70f4c17644b78b2212da5f8c6070505145e25584908a2b145421085168c9307dc0fd8639898a06b2313c4c10a2117c610f81a2878f191c3428638848716ac32483fe8277090c1e3847102760b6c2f8864b0c4d1a36347868c8b8719ec2e145ff8d0a17fa5f7c44f09012fb6227847e915b062c12580ed02b522ae45588ad05452fae06d8bdd082a0a8a5f4c0ed02292f9e12581dc8137036c04d486d889e1092435c86b10da0a8a458c8af11620a8a5f0c07b17c202025f2c21317c12f8e32985ea97c30e3c5ee4bdf839201ea5b6c2c716da047a5eec0db01392e965d285dc97b718743184ba7974e0cba5ecc45f08492f5e22c8bd297ab117c16a4bd3886a10922cbc6110b2e186c1634bd18aea10d428c4bcf88ba08dc09745738b060f942b94bcd8b0615ca304c589095e0a0c32f86610c112f2e318867d8cd219f25e4c145007d2f1e26284248c5319643478628978b2db45ba4b79823a2de42f3482583b203ca39ac5e10b8b194c2e247338b2216342c5882509122082398c5910b1e1cd439884450e652e2e2618b8a97872eb41534bc18c86185a5dfc2cb16da04822d1c5e5065e168c31b4bbd885a2582416c5910b1e20b25ddc5a30bdd2ee62f6859f800e16762cf859c976f168c2f24bb58bca2ece1558bb18b4618625d7c61105552e1e5c380fa975b185c32185e28f9716442c7844908961f2a5d5c32f17532e9c155482d8892112c4164ba78c222e9633d862e8c3b19a430e4ba383d6068a5c9c5910b1a2e4a5d0c6790b791ede24684890f6d25d621081970b1e16342c5829b051a2e84197832d06be0cf4273897503ee14524bac97506c624ea3e7c4390f9d2e86210858f0b1a18d42cf85fb034206c4274892a973f07ac1b18b8e973b11144af4b9b89a613445ccc1a1171a0cb25cbc6430c692e5632986329727051c23e4b9182da04725c7c32f03462e3631a86430bf52e2e2c7858b05360a340fb8512971303e45c3c5dd0b2e17d40d14b8583d222625c0c58f0b1a0a6c14a84e91702076a5c1c1b7034116de33c85b69703163c2c6834f09cd2dfe32985f896fb0b245bdc0070c3a19a42cc4b7996b203da5bbc4f70f392dd601282c896e713d44114b718b1e16340e584e896df2dac1654b6d8bda2dae32186208eb316442c7858b0ec21d64244871c96d30be45b3c2cb05562d8430d4b6596b604825b1c5ed02412d8633d86108bd319a42f4481b903a122440d4b5f86ea14425aec0fb16b7179c5acc67b0bb92d5e17c82aa8f4716442c7844b08921e8a5aac16d01f52d4e2c7858d0b1614540d284e896a3255c0b688c6969f0c640c18449095d) (ReplayFast.packedGroup 6 0xafc608841f05aa0e5c39f8725127a1d040f788868e4b107c16a83970e8216442c7876b03de22341b1872501ee20b43fb84470ff11dae44c895900d20d94392832f01ee18bc41687498cf62fda3a0c29b051a07ec393c5910b1e1c9c3e587af088e1ec239fc963126a25541b188370e4b178c2ee86430cf618d42f3832f000a04822d1c41f06120b541cb8435052a0a3411e83b70e7e168c43d88d511a6230445a81ed0e81168e21a83970e7e0a3414d81f90e561c942d1893f043e23f22d1c435072e1cfc2c8858b094a059c2d18741886a10542038373051a0a6c0fc858d0f9e1c9410f8529121624041b187c48b4725e4486895b03d60d8c03585a301f51cfe4b28963126a19cc4818955043e1cde1b18b8e8e5b13a446747258b22163c3d487ab088e3044392472b822a07ac0f78880887710ec39f47278b22163c395872d088a1c9a221c4430e821cda296c2f90ad2080c29688228e6f23bc47185910b1e1064203829f051a05e447488df061a0be460882bf0e6e1dda3a0c4350b7723a460888df11ea0a7c146829b052a22c42c8858f082a101c43f837903f607bc1b485738f821ca422387c2888715cc221894b0b22163c14f828d02f223140b6894518220afc3ed87150e36111438e457388861064203829f051a00944018179061a15cc3a08c11057e1e143a4865b0ed60be446085bb043204842f3867b0bba03dc083884c8b7710842c8858d035e143c2dd84870ede14a43cd476b9272233441c82190242179c33d85dd106a03da3a4c0250b1a162c3c587890a52149c5df4741853e0a3422181790832101c1868295047a0c6c15f87850e761d043bb82f91182221c47e8067043e2ffa3a0c419080e0c3432d8903043e1daa39dc80b12bd15ce14f828d02f216442c786bb0cbe1e1c40e8c11057e15cc3ae8737900e12243a3881f08961fc22b9c6bb119a05ac2b946ed96a61e822b9c839119a0afc60884ef0b22163c41a85730e8e1d2422287368ae71d8441e858d05ee15cc34b864b0bb2031c42a82b30e821bb429380a70e751d862c7858b07021d8241cc8cd057e3044210858d035e143c2dd88350e6214a43a58753054a1d0241ac10710a920763c386bb051a164414a823d0636304415f880b02da1d7445a8807043e12243ee480b8b22163c4668895120e087c0f487a908721eaa3c3c97302da23523c2c96518161dda27ac58f0b1613d23bbc5910b1e1e1c3c284450eed1d4e2c68753105a1fea2ddc3810b7513464af8891120615a426848078b1e162c1c088228ecb109c4b545b99032122440944f58b7213d427984f10ec913d62c5858f0b721f3c27a87949007110c21b47ad85360a340fc86730f9d188617882ca8bdf25c40b688d28b932ed407d452d888a1722221c9170a5a059c21a841f0b22163c2c68025100e17bc40581210bce17b433d86430bba18843d68c11057e20e441a847b05ae2dd440e852708861d0422088029073059c4b188c9106f03ec414c1ef11211eb620f85910b1a0a6c14a828d047a07e43d38673084e1eb423d82d716ea0e744968829118e20ae0f589009053108420a840706f20cea407c8290a5220aa2f7c52d02ce201c0128435090a0e5c40581210bda17bc32186050c421a045ba82d70a6211b4603480b8432087c40888f8900f009421a829f05360a54146896511aa25e4405890d1022086409085e70cf6177440380f69017009420f85910b1a07ac07d85dd0cf6179c08e8427026211f44b64807820622ac2148b7112ed14b629689168fb7251408388508a5b16442c584a505e210d414a828d125e203c29687db101608f40cb8835100d20ce1af82aa8fff20cc3ad844b0ffd20d6213842912d210ac5b888a690171f6c14d828d102207e43d38673084e1eb23edc41f0b22163423d847d05ae04c43ed47ad919625ac0f589048f4f16343e787a70a4e1eb2296c025043214ac165861b0c4219ec32186110bda202a295c52d0a560ada408c42105360a343f7480f804a107c2c8858d072e0b2c30d8621182219ec32186110bda202c10c811f026211f4407480b9822009421a841f0b221634405847b08fa0b5c09887db043e2044214842b103a14a422182a711fa1d7e4518b711275110e2c7858d087e110c3af481d8b1e162c101843d08721d82408c42105360a343f789029017202c08f880f90122036098895d026a03bc452480b843e201c404c4271249201e4ae8903085a25842178b71114920064b2842712d91fd63ae858b0e6614a440e47ef83f606ba3edc02516d91f464b3842712bd1e86214896e8eff078c07d4767978a047a3aec48d0916080a347c7770fea12243f844df89be109232ac491058e2dac32a45d387de15fa2dcc76716ee1e4215dcb5b02350ae615c8413057509fe06385d30d1e16e42e5805904fe02da3a2c321079a1072257c589095d12b60bf84ac81870364061415b854606f40ad4607898a0cea2aac2450aa907f622684a882fb09042c2817d08e207f430385850786136c2ab46d9897a0d3c19c46bb92be05b446446b9976203e2352c4bd17011a2e19e84e68b570f2412285aa8d1312e421246078d06181a2edc45105dd16b62d685da8ce723244b181eb120518ee20782ec8b4f169c31d83448ce32f5402780aa86370a6c14681f6816b034405a420398220c6c15f82028ccf)) (q (ReplayFast.packedGroup 6 0x8642b58581024611f421388ca8b0316442c785808ad722d420f848709560aac4658611172619ec352889d0bea2e0c467444398220afc4648381116a107c2c6829b052a111c2e881990a5212ac4658b930d4a07743cf87a30e450a86464838106be10842c7858d0eba1224155871f0b7a184433d85f5034206c426c872c81db1cac15f8c110842107c2c8858d0542240c1c084430ad61c6c091847d120a12ac2de80ed121203bc352471b8b22163c38d85808ad71c6c2e842a18e560afc608841f0b2216340f488910702110c39882a1024611f42138892854316442c78737076e15ac15047378832101c186888b05f21dda398cc11057e07a4448841f0ba212ac4498b93085621da221c5910832101c3ae844301ea12241db830d0e8d1cae466890703d22252156c35f0e4e23244af890311220ab40338219170e068c3ae8bb30bf91c6646a89650e321c9a390c0fb0b3b001c2ce85e28e3f14a460882bf0b791c6e20f84ab120a2e4c215889e888f163c60882bf0e62174422484470fad1c6648681e911350ab63e7835f083e04bc0b385910b1a03ec2f186430c2e0aac1548487055a1ea43e6852912ca304439345f38be610da345c28d053607e42c68973119a25c4483895703d60d8c3e787c50a5219e62938b8e80ef0a3414d81f9127224fc49e88c100ee23f22f9c039083e16442c58175094a04bc17882190e31168e2d1868b1279168e33c85a282df05bc2ec864b0be51c66146829b03f2304415f81150e4e23244b189031122019c5d185f50cf624d41b48bae8e2f164438b45b98b22162c2dc87808e2f2e1c3db87ce8bdf059c5c340398b16108420f858d0072150411c85ee8e2704cc08f45ef8bde162c210841f0b1a00e429f858f082a101c1dc86fb86360dd428a46af8f6a13cc40a468b92660d9c4434635870218d424484ce8cf30d8c1b4888c899f1644267467386ca16ea2f7c5ef0071183e21488ce8bdf162c210841f0b1a150411c858b0842107c2c6853f072e150410c829b051a07e41dc82bf182217bc39381158e5621ec08a81ed116917be481893512c619cc39b8954807300e446d45d1870216442c785bd0a521cc43f4844b0fa916f62c8858f0b1a1ffa221c5910b1a03d4244875b0a4e1d5a04ec09d0702149c2b484430ea5168e4ac83651131133e3a7882d0fed027604e83810ad2110e4ac889906ca24f21c0c58f0b16080c1c087610892201204ec5910e7615a449e8959113201a4197862f0cf6184415582a9090e20b43a74039853e0a342d181790e26110c01c8c11057e02740f1850f099e183c49785ef0b7a1744214842b0ebd174631a85910b1619e432f82f1054a174424387788cf321ec1b288c68cbf03ec2f185e50c86181430b8657054e124422284490eb118d62c8858f0e2d16f62c8858d0b1624d4448895506ca1e543c78793090e14a42de45ef9272257c2f789568c1f0afc60886bb0cbe1e1c5a885ef02da1d7443d806906ca0aac39d87530c22149c33d862f065d17be15f8c11084222541b2873b0ea614a43768750813b0afc608829f051a05e4210841f0b22163c2c58415080e14540d781ab06be08641ba83b705aa0ce4178892f013a0a842de856b8bba15ac3cc45dd888e11243bd45bd883e16442c689350556184433d85e7023604c423e880c854316342c587210e3e149c38c409d867a0bc40d8829f05360a5414686bb0cbe02740b6887b0556183c33c85bd009e02ac41f80b300f221ac030800b00e9027632f82bf18220a8420a829b119a225441a804f0156027442a8079056621d404a86ae8b031e6438d856b88961de20b5c6430c6a0cba01cc28d053607ec14f828d0b4605e43898443084216442c6858b082a101c0d7874106f205ac01c84f5127a2264267895900d20d943ca878f0f26121c2938baa899f10841db833a8073101c20a83790842163c2c6858b0bde197c3ae816d0ad221ec15b803906d20aac40c882f0c220b3433d833b0c5e2d442678069119e1a2c195416b880e10541bc85910b1a160441e8939119a25c444a84f506d207bc0b587cf0f821f142b585270f7e0edc05389570df601a419780c70c5e176433d864b0c22177433182a9169e03e23a0c415080e1e1c4bc837909e901de2b4807689a313444b1473b8b1e162c101882f088e1d52389c31b0886168c14a828d047a0a7c0bc873b125e1db42c8858f0e821dcc3b8876f088e30443894773883e16442c6852b043e1dcc294879b0f2e121c2558789120a0b3423d47738b1e162c20c841504061e7422287848e83162c2c7878b0a2a110c2d18295051a08f414f81790e7624bc3b685910b1a1054203816d116a087c3a084890fd6149c3f383b706e91db62c7858d0b16240c35d821f0eea1dcc3b885270eda0edc4aa806b173625d23c5c5a3086d1e1615a877c8e7725cc18d873a8ed70d9419747178f221c5c223878e8ea3233460882bf106a1cc23a0c58f0b16106420a82030fda111415a87d88e7f1d742c8858b0fba12243ef4725884206ba2ddc2ab08d3001c308867b0b2900e610182b7083e16442c6847b007211a447645a3886a16ec21a8443083e16442c7858b082a101c18484a505aa059c1cb85a318220edc408837304321c9446988c91182231c1b1887b00d20cbc317867b0c220aa4416843f0ea11c9620a840706e6) (ReplayFast.packedGroup 6 0x202203bc053126a10ac21386a480a7014c33f80390832101c076810d00ee1174229845f061a2e2c46688c911aa232c46284ab05f208d404c420389861092086c0ed0072163c2c58415080e01dc2118b5e80ef01dc076c0ed00a62354086845f00a600e446484250976183a086c0ed00a6106433f8407061a00e420a829b051a233446988c511aa0be422e844703f204341b98115898e1092086c4f10b1e162c27940ed81da045422f80530832105414f829b1192234c2b482030956232c5c9810d056a0e0208ac05301da106433f8407061a0452092c453029604b208ac58f0b16106420a88c911a614b446240ed80a619fc46640b98b36001a03bc03908721092029c053007201dc5c582a0813b052c176407780a600e4262842508ba114c400803900a6131420a8425083219fc229823500ee24d430880ec8133080c2c8858d017101de2c780530072162c2628511082a101c1ba8425046a01dc20c867f08be0c34229858d0132196c4ae86690e7e1ccc04e854d0662139c4b040998b1e014c01c858b098a144420a840706ea109411a807708be106433f830d08a6026417c8949095603b660882b50ba102662c7858b007214442c686690e7e10a4213809d022a25a2029c67f0b22163c20c840705360a34029845d08a6117c15b830d01da07e4092895312e624344bc8c0b013207ac3db85dc824b03b433f805308a61f4404c856912c6114c3b2409984061eb4255809881db014c21180ec822b0cc427340b98fba14a4410405380a619fc01c8c01084a132c60882bf04b5027629587f480ef19fc22987d080a719fc20c8415081e101c1b9807708461174229845f077a0c3415b80ed0d16027402980b90882254c60585b881730a3414d81f90636110c33c80b880a70a3414d81f9083219fc203845f061a114c22e841506e6086409280530882254c605846a81db0a6c14682350fdd02760b380ec80ef105420383730cfe045c2c6829b051a01dc04e81f9025e059c08a85a30f9e03ec3d287c50bc60964294823f0c8608842e386030d0a17540768939127a20ec49988fd110e15b4063806b012103b608a80fb0bc6190c30b828d053607e420a840706e6163c2d187c30b221f043e7866b0552121c5ce409d888e1054203837305360a3460881fb0b4610ec203867f182210541b985a3087a0afc076809d12c510f64af8971112a07bc2684077882a101c1b9867f0b220a6c146823503f208ec03b868b09ea059c08a85a3087a19aa27ac67f04761054203837300ee1a2c146829b03f20864357850f0eba13d44ac890b00d6045438b450f80ee105420383730d161abc2d1850e8d5f0a3414d81f9082a101c1b9859105e204542d1866b0f9e12243e04053881e101c1de868b051a0a6c0fc844300a613d43e7875d0cf2143a352c8a3172624da347cb610be910e625c868f12c210e42188b9311491a3e214842b084e22a45c989688cff11642c580390b2205d4250467986c620aa335c1150b461722334c0390b1e162c289851103c60d7c2e4465f8072109231ac3690555111e2c6858b0992111a21dc97912ca10ec26844f18b1e162c2788b730f9d13c627884f70f7116662cc80068c2324e425589368bbb17742e445f3820e03e22f2c3b705a9177627887b88b03194c33545738ca619fa279c6af103111ae2c7858b103220543da846b09e625aa287c58f0b1a162c40c8815102e16e44b8890712ae25cc2798678888b163c22244d18b22163c2b94441927e11044bc446b8b221634409881708d61d8a222c5810bba1c742228714899f08d40d74447846e1502220c36312b510ee46a81ef1135096e146829b03f2045438c872709a1014e2b488cd120e255c4a581eb00a503b62b487cf070220a446440b98f4e14ac2c687cf0f4e14a43e440538f9e163c2c6839d0f921f1c29484f1171d00e601c8421083e16342c580b90072107c2c68419080e03b421d8435046a04bc60882bf04b624e449f89350702111c2e88529090e17941868053088202c212dc92f007203b421d82350e4a143c308891f046a1c9428782bf1822107c09784350b1a10642038381099e111c2e88529090e1794186805304b602c22f2c74b08921fca220c2bf182224d41c088c1083e16442c684470ba214a424384ab126e11ec5c982cd1146040c3a54439977a257212dc8bd057e30442c5858f0a2a078c2c8825b02ce03ec2f286050cae10e424882a50e7a11043fe44398b1e10e212dc3810b16163c28a81e304b61604243865e84b71d7412d82cd070a16f212dc25b1011133e15f8c11083e16442c683810be61d4c26786350a5212ac22388cb0ca3048c23e4611807203b421d843512be108437682bf1822163c21c85d08be70e042c7858b0a2a133c0f18489090e17222dec5910b161a3a293cbc301f50c6e2c6858b063614ac3f285270fc515ae3348650888716442c58971129e256417c839d0885118e5bd82ca856f24e449f893d126e15a415b8463040510f63e784870f8110ee21b841f02ea0ab221cc439087a10ea221c81b0f050c6e2c6858b101e1f82156c235025d03b601c85f301da0a862c7858b082a101c37d40ed81da230449a88fd0636304415f872703d2221a076c435083e16442c7858d0b16304415f831b0a2a0d7c38c82ad0e5603b446488b510f60e0403382a10886))) (q (q (ReplayFast.packedGroup 6 0x12da3b6c145051a1d8c3b680f28edf04b409580ef01e60834123876e8edb091c3b6477388b204aa3b8c23b015d1dbe134876d830e0a8a3b2c3d701850836079820d01dd1d8e0a2828d041a03ca3b0c64d06720e1c1bc4513873a0cba24ec5130a320e2422143f987f212723afc095003d1d761e682ec84930824124475b88be04b2124c18b04920a8a3acc20905451d5e06b80d9046a02a23aac0d901b62f7a3a9c0d701b202a23a8c36517551d3e26583368e9711f423f824f07b2103a3a4c41f090211f4191846a8e8b0e1c3a1c3f308391d061da82d28e7b13240d6472d83d2019c38bc59d01f11c56129847908711bce2608bd28d7704ac134812c8d6b0f341e983388d1b0d34332c08100fa083c5ee403980721cb22fec0390bf9198e01c874482b700e40ad441d80721072151c039054505060a0812a8cbf0e5c17882d48cbb0e5c5ea465b8c1e046a328c0fd01e1173e09c84448b530fa41328bfa8ae309942b845a3877202aa2c8c45d047604b22c6c5a90b9d162e33e853088e319f42f4811f08e214c2268c36903de1ae201cc039123d106603381e9033d10561cb80b0853f117425640458176011214dc0bb01010a561db82d2851b0514077403980722022029c1eb0b9100e601c828d024a114c029428d852a00e2028c025177d00e614d828d00a200e2146c29b053e0a340bc440780d62e6201cc0390b22162c3a4437381fa1c5a18dc44d08490a56229829b0b221634328405380a616442c6841880a7014c214891e80a7196c495845105360a7c146829509a2014c0bc429580a611442c6859108f60b342928295051a197425f823d097212f420a840706e6168c18d465b88a224ac32d892e8cbb114432f465b80722fe232cc453084918ee229814b0255171e34183fe8b7b2dbc2f6454f8cb618c2256c23b025d090e16683bc82ff05fc25686590cc6199434682830486153c2b8441988f6106431d4563873a171a293c5630c31027e04f86948913148c16d4487889e2fe21c2c45105ca0b4214dc29b0e96105420c82b5070a24a42c8858b0b7a1d743bc84870ef91116010811c8537304420a8419056a1d2c178804f070a122445e8715082a0a6c5ee8053053e0a54146844511d224d43a086bb0de6149c04286b4888b1114083865c8e2b21544af81071199122620a8419056a16442c587150e861cf424489288e9700e42c8858b089a12823a4c44d093d127624e84408e6f132439b425184a205823a3c4c707720ce2234c469054d146e28d84f8858f0be4163446582da0be423247419122223c151472380d61c8a39fc68317e11cee5dc811e8e6f07240d6473387721932398c1ed00ce068a307c1310c1d1cb61258185054518a64338865054512be17f8629095d1cae25d84e50a8d1c9e5dc811c8e4b10b42138b1e8e4707ac0cf471f884e2bd238ec323096d1c6e21689da8c0313240e1860088df0da4237471980c6281238bc1b101e11bee2c085e08ddb072c07846af884e2c3a352c20901e11a2e06280908d0b01a41b381ef012119fe1b182a88c070194301467b885a109c5a445dd8262177233cc20d022518361b3846f83de1832233c1cb03551196012846708ca11bc248811d1776195a33ac2f90c6919ae5bf80b88cd3263400589f48c1b018430646618a8e150413984b48cb717a408f42a1823e0a840d04655869a0ce22ecc0610bb1194e1cb835f0c9b131c19d464b80b600fa2e3c5c7065d191e00580b88b2f0be42cb8b568c8b08e42ca46438c660caa233c02508cd18fe2138a7c8a8b07bc07d4467858e19543118467177604722a1c5450846150a315c4271529174e2e982aa8c4b2d7408e4621843202a230bc00d131d112e27c844b01f1184615982a88c1f03f4077460d812a002c305c08f0b8a02e2302c59f0bf6067a301c00b09e5180611381ac8bfb08a411982a28bf30e4c03f43db83aa03ca12ac3db04aa030a2eec219023d1766005859e8ba3109c2e845d5839a16d22e9c2f109f6159c25445d1885e29f22e3cbdb16e917062148aba8b7f09240b045b9839616d62648239035916ce08f81a10b6304c42d5c1b101e516863a484f08b3710b455c4595817602ba2c9c2d9058d163e25483970c41161e217842b156d15fe27d832f0ace0e5c2a4427f81a209fa0adc24b02b515f606885aa895b162425645558b0a155228ec5870a3902de06880b68adf160c2b745718b0615c202cc0d500b112c62c484b08aa716142a945578b0a155a2a8c5850aa115b632585d889e7181427945658c0a17f22b1c6050b69158632185c68abf190c2e0454d8c8616ca296c6610c5514ae33a863e8a5319d430045238d0a1892290c6530b7d143e33d85b08867193421943ff8c8e0ffa27ac64507fd001e2c9800689e7168400344f18b2a001a268c5910072162c24f40c7819e031a064c0cf019112d62c585d2895708345f4405f81ba017a235c5910969111e2c685648887163c29144418b1615fa21ec58f0a4110ee2c5857c887316342b1440f8b1a15821c0c58d0abd0afe0d182a1023d0ade215842f1685096612c8a8e85070a0c306860a85432f8c2fc425b872e0cb212cc42b084e2a4211fcbdb065d04361b1839d021a00145d542218856109c53f410d86c60e745b340ed80d62e7a04cc4bd084901de035832a80a7014c49a807708a6) (ReplayFast.packedGroup 6 0x13a420c883a90a318bc03b481f8ab2207c351484f8ab213b2426c45b17f1212e04a808e9087051c077478383d21e0a408c1e9102120fe012821f0f05204610f8810907b0094165483b871a0d5a41cc1e903da2ad241bc83701710dce1b98722906f171404848358b021e421edc14307b51a665e680c90b5a1a62307c16d0b3e178c2f6860e9067068c0b382190f4920be0ec882501e204c407e8b78905b05b4307c11d0c1e03da415c14501e520a6275879d8f3a13a2411c2a30b1a08c4093482183de03e240fc53f103b09b4220453b8a76051408d451b8a3613aa40dc45b02291c860f48720903307a430245ef8c7617bc09248178372067a174c2e705d11e3e1dd878e902b0eec1694813825617be10c85ee8fcf178c2fd87e701f520460b68b86901f1eb407d480d83da1e42405c2b3012a041c00f4809820e03da403c3430659201610f81209007188c16348018fea26ea3ffc2190e711ff609c811e8ff30bc441947f78aea15223fac011001e27d23f9c30914591fc64eb800f14111fbe0c784b68fdb129c07c47eb82ce03da3f4c3bb05a91f9e3d681a28d0b1cd434247e586ca2e9c3ed45a583da16923f1c23702591f86006801313011d7e00982b302121d7a3efc36505551c9e0b687268fbb0d945d487748fb70d9415447d9870e0d5a3ebc2a317ea105c1ba42e985d210723eac31d05d51f46125815c8f9f083c1c58bdc86bb0e1c1ae47cb864a0baa3e4cb8d06551f1e13780388f570b7c3d5474385aa1ad43a147c58802100c1ae47c3881a104c1ae47c18aea14fa3dfc0db01b201ea33bc5ad0ced05660ac815105451ee610c81248eeb01a43ba441987960f4c16941b7836e1062180c30105be0b423dbc2ab0cbe0cba3a0c3b50e8212b416a435b846a06b21acc35b08160d623dac025023d1ec60f187af86be1e9a3d6c21902ce04ba32ec2f10cb91eae171841c8f5318cc19645a9819e16a23b6c2690ed9191e030864686f708241bd4767804a1d9a379c4550de515f62c2857c8253114c09440b7879202da088c4cb0675043e0888297021d14660a385188e83116c3a047a789822f4238ac235016115561e48554893f09b424f43d987b21c523d2c45f025d1e8e26581ac8f430e5c1af833a8f3f051c079479d84a60f5421c479b84461632100c3690551034e069820117e11e660ab80ee8f2f12e43c94129828e04a21fcc5470a8613041fc40ad81ae03640564795886a1a223c9c435063512ae18484aa8f2315a427d478f88a20b94169423f847e0b222b8c3e90ae1181e26281af0a1a181a3c5c20703f51e260c281648f0f08940d6403581a2035401080348eb3063402f4745871e0d5239cc45902ea04ba35bc4c1089e152235ac2d3063a0b52351c44f097615642a34629846a07240d481ad08460ab409680f1030a09bc0a187588b9708d43ad458d82e605c41514553835a081c0d7451988a61dba124c26701e6092407844ad863a131c35a84c70c9a1d1419c44ab88ae0b5215ec32d179614c200bc91d082e005c194840906ea0a7414c811308360af448888b9108e220c1b282b3020e1ce20bcc0dd01ae0a74145817900a909961b281e9171d058e5e082a6802f099400b411b81ba036401f40178532037406b80d905260a741458005072e005c0b1811b08b205d4097805504320bc402084ab0046218442b88590c521d5c47b81e9034617d41018b610c6a21a2255c12f0432250425687570a31046e00b81630812037406b80d908360014186805502ce12ac461811b111112ae06b80d9004602a43ab85ca88eb037406c804082c7037406c804102c50b1646c80251229058e2c68552823702a43ab821917fe23fa00bc2d701ae036405482c5002e168c4a0802511c9005e10c840901ba035c06c829308220a7414583bd047a132c255805502ce05e408d80250aa600fc00b820308ea23ac21388e6802f2104145829d05320a4c45888dd10fa105c20480dd01b623cc0fd837906d207bc00b411b81ba036447088c30b1a00fc098811b0f12179c4a68b5902c603ea255c4cb082e102414c80dd01b2106c14580db061a1e1c470884f126222242c6803f0f1225340fd837902c60da400bc1ab0d6e1a8c25580170e511e261018475128e109c4a14787804a2362162c0d901ae02a410c840901ba106c2088005072e1d5c11d83bd0a32008c2e5805505e20c3416284590c3e080c5bf88f70f0e068c3c481e9117d172e10c80dd01b2059c091803f0b951e26204841b000a0bc418682c508b2186c30f8b6116fe068c101878703d218d4468478790f22e8c44b4203886a080a28cc28b053207dc20480dd01ae106c00288c3126222244a888ff03d22e1c0d181670bea17dc02a8b610cfa0bc418682ab0c6a14cc1af894d0ace10d426185188b97001442b885917fe21722c6c0250042218a2a9c85b00462382132c3b7123102d605a80c90b9a172a122c3e904ca031a05bc2450aa5016605b858d00b11e1625f81aa8f0719ac0d1478182ae03ca1e8c0a907a2030a0b1c8c303de22220afc15f0522058a1bdc20701e10dde1bd840306ed05560aa814f05451df60a6815305451dee13983f50a1a11023bcc5590a811dde22b830905a11dd61b2832a8d770b940ab8042879f0f3c21c453b828a04ac09686bb0ed9127e1f7853b0875062624f84a90312)) (q (ReplayFast.packedGroup 6 0x242256c4c108aa1fda244cbb501ed005e00b88b088eb005c39e441d802e1d0a20dc0171149105e00b87c68823005c44f42e9802e0ba2204c01710450cae00b874085df005c3d54159802e0562151c0170f350a7600b86288533005c3be4155802e0552149c0170a31092600b858c847f005c12441f7802e12b20adc0170edd046e00b876c8073005c01c40dd802e17f206dc0170cc5036600b815a81af005c20e40ad802e0a8a04ec39d047d020e0348545174a0caa01dc03b0eb100ae5b582c6805312241ff401791de00a442f8017123200ac06e80d9053a027401f4029802e2464015841b0822009c14e82ec802f020c00b800f015a21c200bc8830822106c0158083004e0bb4488836508120ca420b837505de1144034802905aa005c60140ad81ae0364054821901b500a6441836500d2037406c82f1059a16ec37080290d4d020e015885f0106046c04ec09d0159036e194841701b2104406d87bf00fa06c419e8355080e073447b408390be00ac172829280631dfc0d7402f86ca300a015c02f00561d5c46c402f805e11d442f402f822e23c40158021053207dc056891511da0e5c335888301ba036c03088710eaa2284099802f010600c434d466b81ba035c279802d0c46059c16582f100a9179e1b38c02805f037406b80d90de21af4017869e83ef23c40fb4299801e0044438875511410a2e262879283ef07dc01080dd01ae22e44238009005a059c0b680550612249a0fbc88300d20a7448c403181b2036c354802f0d6500b62cf8b628057220c14c80dd01b20a2c47b806703ee22e40f485e70ea608643c1804110be00b4350802b0d9d00b606e80d9006200b434e45938046164a00ec1790039188619e874e8bcf005c476453d8b3a03da29cc55909d1125e22b8435178d11360078c02881f078c10c8c0e858b07ac40b429d876e23b2149c923084e24720c1c66b034105e628784f0815b0b140bc8131081e113405688791166019c14c828b03ee22bc06b80d905260a740c187d70f4e23440f68496815b060c056444d881e21e448a88af058a23a4098829901ae0364149829d05161d544358061015202ac10c8397023e1d9c2f682d70b3e11d40078858881f103c442891511ba0b14474813101ae036422688fb00ce07a424bc621057d113606b80d90eaa21cc05480ab00c208641cb8767023e0b5c2f684750b3e003c430440f922a0b140bc88e901ae036447680a9081e21f442088d703061d544378061001613c4287876111cd103e06b80d9015208641cb88e902620374149829d0ece047c16b85e70bda11d45ac8b6b02c20b2c22682f100aa059c07b80fd081e11ec24b84250a7a132c0c1440f852610441458539081e1bb411e48d784320e5c47588e504ca235a478c2190ea523be1cb88ed81ae036405541798812106c1868178815b10241498411051608f41de80ac8a7b102406b80d9082202ac1de853d10d9060e06b80d9030523ae204841104720ef22dec5bd023923a6450842b1239027620d8411013a0baa3e0c4c10f81060e2d180d701b20a4c14581829033019c40c453d8812035c06c8411077a14f405448e3898a06aa460c21508cf062c0894447897e119a1eacb970ee90e86265826b11810e061c0844707420f5446443cf87020f3c1a58438896b110425a83f502211cf61c383d50839089e113873c85ff0a9417f48e1883e11ea3b2c145024d01e60d288c900f202ba126c24d0ec90d2e1a588aa91bf098406348db8042003c27844d1820e0acc26848d582da03da3f1c44d09661d2a3e3c2070fc61f1c5e740e781ce0682225c4d316b22d841b181eb089619fa469c1f3037e06aa467c4bf0359233622e854886bb0d7446448cb832603ba464c4cb06711d0e20c8742918f117c09548c5981e1e2c3d144b7954a2ab41a189f8894b12dc25248c38152230613881ae917f1d6402a41438286070c07948bd899606aa0b2c16508a604ba45ac235024d22c625f81cb035609240d648ab897a0ce2454c04b0081229e04a800b00e52296210841f05a60ce419d83d30e870e1c3a147c188aa1f02451c2b308d1227e1e5838707d610722fcc5f909d50c9e193847a913b0e4c10b843c913708f413580aa913307640784651836219443964897809e02c244ac5e30bf620ce41980fa9017186431b87b68ec3002c40545a9898e1d822c1c5830b511d0622d8740902f018c40b47e388ba1f8a180c457060105fe2c2817e891f16242c1848e912702ec0544891841e0772443c08f110e067a447c3bb0b2922360a3883b81e620ec077453f8ab214fa445c2ef059d22260a3882490a707a442948878362024c03f48818ab22fba43fc45d0a7521ee23d84950a7d13b622d84ec90ef156423e44ed897613b2427c4bb109d205622d88148fd3116c3f44875828e1642434c16d01ee1124248486786c61f24195862f0c6e2d642b281990e4521960f4819f0332068a32dc16d0cb506660d8819901e203f407c47c986c61f245d1465b857606c40d085f50bee2d642f4865b01ed0aee07880f301fa04c415d80f68a5f160c2c2852e8ea30e7417c87508cbb1974197479588ae1e52431c4b917ad2176226848090b7156423d48578842156435185410e920a2425a485582621cea409c813025913b62ac84ec90a71e043cc883b836203f43f644ed89da) (q (ReplayFast.packedGroup 6 0x92c25d855909ce08443138157007a01f40ed40c9816a12ec2ac84e7109e0844045843d080609b42208499063502d625d855909ce213c108808b087a113c23d853f0ab2113c25d8541109e0c642738211077603740a8862681171564227847b109e0c6412584bb09ce084428f80b5011602b42bc82330a8102d616e82e101ae0ebc2bb853e811712ec2ac84e7089e022c3728540811712ec2278425016a022c18c818b030a053c0a884bb0ab2139c28f84ef089e11ec427824b04221184266852509fe1414281853f056a0ea405283ed04720bb40ed830f00da032441387fb106212c41bf85828193033c2be86c90dae1b6c36986df0dc61b2c37381ff06fe0f9c12e848b02fd02d6045831902a212ec2ac84e70a3e113c23d84610a4a121c27f85030a7e0ad41d480a7014a0fb4176870b0e061b0c38786ff0e1a1c1c187858907ca0dfc068408b89761564273844f0dca213c18c824b097615642738211029e08e40ed806d031606140bd851f089e13bc23d8461099a149429f83e907520ecc05280d707da036c187808b0a0a1092045c1f106fa02d404580c90626097c04386910d2a1a0c29682810e021bd4382848d05fd022e1be80cf07c6022c19087b30e5e1eec3b487cd0fa60a942468449062902d61be80b50626033c1f183210f761da413087d286270c4c35f40b5816a032412f808707c20df434886930d0614ac1b682810e020a94382428187861542064c7110afa1b1a05ac37d019e0f8c12e832101920e4c2e683c5016a0a0427a41f1864e0f8c2bd808b04ba03242eb856d0a521a5c043874d03e21e322bdc6d10afa1ef2193c6c10afa1c22190c585078615ea15ac2b506420c9a2bdc3ff0d06154224fc15905d911ae22785590976063c06e80ad0a8215ec2bc846b082610f21f4c44f0ab212ec2a080a70a7d0e461e683eb01ad0ad61c882b487271b7437486c50d9a1b5412f83e88633113c25d8425089e156425d84e70726151c2a084ff06310e4e25d855909ce113c23e88810646127c1c9889d09fe1a6429f449f8dee08cc427824709761564273844f08fa084405684b3093e1cac29f46f78472220442784bb0ab2139c227847d048e08440ed881f09660372189c6f90dee1bf41ef83130b0a034240fc323119611aa395c4ff087a100c40f46e589fe109234cc3cd0766035a258c3c507861b9224fc0a500f90c66227855908fa127c24a88568303060418c84b089ef0eb406b40bd846a0ab427b812c815302f411280a88c0f1a6419b44e58382071c05644b587721d1c2da8239181a1394395854304e6115430384b4911707341a7807e8bcf01a42f3488789860cea092c45f0a75046e092811b0c75221611d84ac910700140b68b6511a921f611a81a88137084c04d48798012167a439c0bb007d21c646a8b5b034d21be0f580f890d7130c3c9486186c62eaa42fc23b053e013405848599496290c1a189ec8487100c20582428a6f08a42a045018a0214dc0d7426184c20fa2423c98d14fa041c531484184e202b2411caf5085629da081c98d0206266a335c66b15991d46564842f14d90dd6202841306e914fe25d844f0a7d176e034875088030eac20284010bca176c16747f78756101420085c7022211441f9888a8fdb07644128899118213aa3ebc42109d5020e1b380828f9f0a1c14781bf04791f1e18182d08d0f1a1c1684785839a1e123cdc1c9098a1e6c0e4863884a309445f047bf83921eae0d6879b847e06aa3bfc26704e202a23bec6e104ea02a23b8c0bb00f51dbe00180010edb087c150476b86120e123acc759130200244d84759801e002c4be47578512044a3aac999001628123a9cac70e9f109c5644743837a00e2313c41308160bb20a0c453028114d629a862687db0fb418e80d68e8301a4278473d80ce17145bf8886894310d4250468f8c6a1a3c398444589860ce419b839f06de035a0d3c16d088906960d281a70cc11ca60f585f28de301ac0338a428a4f149c00f46ef85220a5c0ee46eb84761ce2358c3bb0ee11ab602e80408cab0e8c32a46ab869e1d1a34cc7cf00f91a1e05d88a88ce701a43b545c782221074464456f8c6a0da430a858110191556034867289ef06b42a98038882f1324606841706b5021e1f08086895f064c10480ac894315d422a84a0874b116c1d241f183fe03d40f843e987d2123434c4315862a12ba117c22f0a9209cc0d743c984ee10ea13ec10103d61a7a13dc4bd069e0cda068c0d10792171c2aa421795fe087c5604089842e0e4c5ee405984fa09ec02c403b864a00ea043c4f70add021604480850d62022c3564085810a021c39440898dde1aac04486ea85ff0f7c17f40b587c6022c05a45a78b4e1a1a1b8c4c306e20cea376c443021e044c0c588248dc3091c13480ac89b701ac5bf8b950ae6068419684db0a610fe622f87e9053e0eec11d83f880a30be40b680508c4b009431246cf83de0da404745a58b4a1cc20fec5330242159c0b381fc8d7b299c2148a68848b1a5c2b682448207040c4c746b3885627c2354caa70d4f10ac53146a1873a099234fc063036a1fb234ec101001a14f234dc13300222ee422243a5874a0b4a335cac5068627ea331c62d05f908861108a9283bf0a4414b81de8c53083c04d45fd8772303403c85b48b1b009401089c48a33019c0f480fb0e6a) (ReplayFast.packedGroup 6 0x17265db856503ed16462788b5903d61a644374543836a2062249caf5092310a457d4469974a20821d2c13f0159094e22783a483ef07ac4078ba2834f278c21489e0830310c459340fb88562c7a043c32b01f6021c53d41338012228a07dc08707761fa440a81f70da5021e04380fb0f1e18fa07dc0870f1e1b8a01ec8150d6200f42c8409f8272069a043c5210266150c12983f90fd229d4035852513760bc4010846909e613c42cf85bb0cae2d642f683650e160bc423087f302da21a40d38493092203ec043809f0301150e0998a7684a704cc1298a6c82671fa40bf825305e2150c1fc85c90e2204cc03589930d8e2b9a388c9d912fa11ee0b6847b13a917261788abd1322040451c83650af504ce00881330042167c2dd85ed06ca069c5244543939e094c0bf83f915ba2b0457c806b02da0e4a1fcc3bb0fd208e444b427783d20d942e442538776205411d829f0b22094c1fc82770a851c3e2158ad48e1b28a42148a2e8c7f18fc53f45058e121412385ca2b084e28a2384cb9717820d8c3db403182da00c401643af94fa10a454143a589ca12cc43b430788b60c1c16882d5075e0bba183c30706060bbc1d24707885e291a382c427148d1c0e572842715c51c062158ae28dff10bc57246fd8856291237dc00d02111be62178b288def10ac4fe46f588562c82376c2f109cd1ba62158ac68dcf10c456640f7886a03da372c42f13391b8e215842f16351b8621889a08dbf10ac58e46dd8e3e2bda36dc55903c103862f688d501c22e4236bc42f15ed1b562138b108da710ac58746d188562bd2366c43115f51b2e00889ca8d930d3c03e4171828205c43d140d18db2034413d46c782020542362c16d06fd03461af80d08d870d9c28946c1873a118a329c35f072e221a2c5c5bb0ca6118a254c2f916ae194c41e40f796b22d842ba845501f203dc0f181670f4e1fe425444d78342101c2fb84d70b1518ce012863317f900c610c80308d7f13cc40146b580d60d8c225862f0a251a6e17c810c8d33038c30244fb8ad213ea34bc4bf0cb11a561cb835f02211a4e5bf87308d230cf439e4683906a18522b8c5710f21198600484f2878b0d940f483c484bb0d9412e422b8e6a20820b8c171025d0506151822b0281191e0f586050b3e06c42f180f101fa21ba315c28f17c118860e4823e84bb002c04a825c8c230254367460780c2212a11fc8bd047e1e8a2fcc3470889175e03288068b9b0acc35c45bf85f205b423d45bd86621f622c4c42b1605160e0f4821f171108461f582108aff0e5c10f80ec8afb091c11e44ff89fe2a8a2bdc1e909cf2ed407c44d989860ce420e888688f70acc5e18808825b051c09642bd80d6136426e82bc888b130c22283ab06710c0e181847a887310843eb84e7049e10e22bbc18b0b7d106606b8419088915c63368561109513ee0b684fa88370edc20d41098856266a081c1090205099e213899c8213211c1338109154d15b6005899d084e266a2b1c427141115464e1897d020e27522a2ca450856289a1f1c3ab07c50f263578b1085c30b8416e80d683130f240c4443b8e4a2caa1e4c3c90876128c144871c89f707bc27d85448a5b07bc41084fb8df613ea295c42d085e2a0a294cb1b0a4f10a459345218a420044004898c8a4326ec006897c84cf0404423416584de099c144828502ca049a28fc1cd119d14160f588948a07109c4eb4501884e275227fcab1073a2a9227eca4502e710a4525417182e205cc01c86e10259088e1af86208283088c0a080ac870313240d785470a8611543bd42278702093c113424d838a1e1a03cc8c9181e1e8c0578079049913d6005806506c60d0c32144b180d60e461b1880a87170e2c1c84479864a0e421f3c3e7018d094e12984790f11127e255877706121ce40ba80a70ee6126601d805489170154050804085a71ad416982e101ad11ee18380d686670d1c1b7833288d7041c46a44498bea097a220c00d131110f62698b950afd07b60f481ec861f191c290830e8823030417543ed804a20121f4ca9915462a942b18ab087cb181c04043e3873e035a1f0c08f0e6a03ea1e2c077171a097a0d6c1ad047e238a1e1c2890ef90e4e010869a87130d442fc437f80ce1c821b6c3b910bd0c9e27e8500864308240fd431f842a1bb218cc0690fc90c561438756845f13241174313845a230a187c061114d0bfe033881084bf01ac0cf41f980da07e2121c2430599021e12f8086859b0f341f642b580ce219213fc06b10cd016602c827e8503019c429426d80d61f22130c0670f05097615981070a4e18420f6c1ed155d09161ba841080332d8400c82a884230e2406b401996b2170c047801901f107fe16c8023073a2df20fcc013100107c6122857083b70c7c25441a585ce010a0cac0250b79043e0878194830b0d4403e417f86121fa20bdc62b152d0546099887081b7296c0f58a3c81a30e5c5b440cf88622cb203ec84f063201f425d855909ce0844125846a81930fd440e40b5834a198413381f8811709a401c407d8ab2113c23d884f0976139c108808b087a227406480b50fd201f205ac2390ab2113c23d8319109e12ec273808b042202d421e84130816151c1dd8c0d04e6127a064c0b50ab2022c42784bb09ce2274108843d089e11ec0648547059a01f421284990cc2303203ec84f0632))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac25f8065101607e44dd877d09e6008453641c183e607022fcc6570e150f8e22b830109b217e41f1465788ae215c53d45178b8e29e2153c6570a2d096e12d82a68b8f298c2e3870b112e29f2460c0091181225e44b8a77118a117c46180bc918b29b44c682b308d6178c5e087db144d230e25f870c9183008401845c794f229ec38583b70b8e114411048b988a20c0c17082d09167132c0e6888b07122f722d0c2b30b4105f60be8530916318dc289459181ca1642457c651004222a642f828113a1229e10f82be87fb07ac1fe41f78b3e178c2fd81f68c4b07a431242bf83d20afa3f5cb1d084e2c92094c21916b21fac09443738aca2edc1b9886e907310a458a40db9072036c51948a5961e10ac53d48a3804a008c4e0458d8b1a2a72450c4291605227e012802313951af635e8b22838307040d5457183de15c2409c1e910251c6e38d89d6913b26ec0118a788a07140c4ea45c1884e271a2cdc5c1084e166a2e0c5c1156d201e3468aa68c4b019c40386248e93064c3a4484b90962c7244bc42b1501221e3828a4490ef1bd454248698dce29b2433c6e914d915a62b485a490cb2c8c2138b2a885b2c142168b0890bf2c0c2138b0490af0edc2e34853960610a458448518bde27722fec42b16450cd61af8334844f17f4113477b8ef6281a427c4291335212e2148b2c908f282c005899e906b20d4005800f12f520d64bf8009135d20c659084291665209e21489d488831104513481f9326002c4ff481d9312002c4f64815931e002c4fc4811852614a2334c7e10cd1203e00689a4857f0afc403c131107520164c8800913951fd64c78009138507e63fa81f91361200e53a800d1325185e30b8a629003264c00489cc8ff72ca42138b208ff3269400489de8fe712f43f2c34f0fd91f664d1800913b91f5e4ce842d13411dce4c28429130d129e3b989d481cb000c0f580e501d6129c43747d3944610a451247cd936e10a44da47c983d620ea0efc1df0cf11ef62f185ed1059119e078846701e515ee2bd89f08e4b29140308a068a531c9429447bb941210b450647b7949610b452347b3965a10b459247ad95d21e9e2148ae28f472ba42168ae48f1b2b342148ac68ca3194440c47898df22a123c1c0610061174628f8785111608b410581fa8443174437182208e171c2c5714715869e0a6a386c3af086203ea34cc6990e1914ae3638a7486ff09843d6837e830314ac0c08a7e87a308d414e871502860f423bdc42914191a163428a348bfb113c26583b90e6608e4606877b0a91089e11385fc8efb116405e4165846a059446283a11125059614e84cb046a133c0b288c48eaf27fc3a5c06114751c2e2158a748d97019c51841fd85e207f2362c42915d11af62148b348d1b109c554468b8b8a2a9a342c429146d17162148aac8b7b051c3cf88430cf2114c0c9874a8b6717ec2f685b2870310ac55342278e6616e41dc8239044e0e022d9c21f0b6507b655881ed107d1676211853a8ae301842b840bf881602fa0d6c4c5035900be034802e87870a1c1e1458b8d9629b20b8c45302e10b4e22882d2825b114c0964543879616f2199c4c306650cc62278876848b0cc4122452d898a234a0cdc0df033502d610380b487470e8c35e44df885e2caa05ec4cf017a09bc15640bf817e1a321d1c43115590d2e1d1834a84b70acc4c641b7889621420cdc42b0f12066c215852d06da2b1a0cdc42b010e2c0c2158685004a150c0cd852d0e661aac1af81b700ce29120dbc59f09e217ec52281e9036e00644d6419b8d0a150c215825b004a1a2c279859f000e164431185fb174216741dc87330e8e0e1c19e858b033627c45108a1d036e115421a87c109be287a0cdc1b500ea02cc39580af06f208640cd81e90ead1676345802514ae285c5a581e90d8a0dfc0da8b4702ce066c10c84ac8a87150c215868504b61674355870a8b3b009452b859d1351150e342842b0d1600942e285428d17019c03189f08b8b009450380b90b8a001c5d08747067a1ccc1af81b500ea1a2c529454388561a1412d8a570a86285a00dc09500351a162158ae30bfa14b22bdc42913e514b612d86d285870d940f482f916ae15ec30a80e3058507c61b3852d03e21a123abc6f314b91c2e2188b3e84b71bec3be825b0e1610ac522806b085607a437185ef053e27540b3875684b710ac385877d00d62b1c01284f30b22038431b84310dc62c8458e8b1f00fa156419e825b0f811df6215878308562b8c37e842b0efa1e26006899a8efb2bd41b2877d00d230340f18ac7004a1d0400c899a8f07105c571477d810e2c0a3b9c42913b51da619e834300fa2c223abc02306fd0386278859f16b203823a6c16d05f21222345c0b303d21a2c2d1474585e2122239ec101001a1cb239ac72d01c62062397c9ab0e5e00c2398ca190bb22962397c98300c2262a395c3b3019a02aa390c3d306ad1676080872c80631674018471f83c6097a38ec3cd05d5139e1b18365149910562178b2485872dfc12f416b81f2139c2f182c302d5031606284148937126c466458f87a202c2256c455086a15d42c784ac8e230a6c3a287708e17021c2c446c788622ba22fec733077212d42da8c0d047217f41c0820703c2157411346858d0a20822c5c2f90b151ac62188b0883b711542ba843503b6128234cc4311495) (ReplayFast.packedGroup 6 0x1d4c364878c89ab02b406e84c18196224a047c6b9011e1304571825f0d891306047870288ef1abc1498b10889710a45874195900a191c567409394822b0c4cb88af001222a2047c08f032a024a1eac06b15ea28fc0f4888d11dd065657a842915f62224477408f832a024c444808f0791065624e808f81260654444889903b203f40478886855707a41ea80f884ff01ac15541db80d629141558b02832b2044049c1db04be0654249408f83d203e42f18561172e01ac1b2808f0eea024c19e807e832b076c0ca825f08ee06c4418849d03d60d8c13f83730e4619bc2fa84f90896135458f447781e203f4418886f0bc617845e08b7f0b0211dc24ec839161d11de0f5836304fe19fc39184f909ba10fc58f425f897622640ec87ee832b20bc0ed88ed039e076412f80fd01de053c0aa8195020e10a44d041958af204c4260844f01ba15042a48477072e0eec5818195163a10d4250826f093906560b682f90329097e0e781d9036213044798429162a097c38f8b2c84bf10a40ec81b111aa17845bf825f03d2292a479c1cf03b206c42608b0f11e62c7438fc4350aea03dc24e85f50e3d23ce0d888d50bc22dfc12f81e9148923b641784c103b603c4079878101fa04c447684290fde276c43886f3165923b64ea8871111f1bcc58e482f83b620bc0ec878c905f1304078878d0fdf156403e84e906a20c7a0edc6dd0a52076425d875303b61fec47683c883b7226407e88250262076c3ca87eb02da1fbc002882e8fdf196c4388219111e140a0edc7ef104a109c42f8025105e059c0b681db16491fbe4128b03004a20bc0b3816d163a076e25081db0fdd23c657b8af9013e273a477c42715ed0cb6035832c8a3707ac13f8363067a146a476c1eb04fe0d8c1b9833d0cde146a44ac06b06e60e42307c0210c1d20b65db8bbb105919ee33d889491d7009401089e491d300844f342ab83d20aaa473c19302251efe0f58ba30332067a35cc4c90f7d120e35c861501c6120a13bc2f104ed22c61ce8b74912b2d142148b4c855722541b282aa9147087c32d485b804621e215ac5e30bf60ad2118c13d046202b241bc00903fd14e625d853881b7065c06d465d906e2a1a301c44f10b51636451858c82f710540bd401b8016006a0e0c4b90381149e21385268baf0964545416b800a05aa24dc06b06c61724458429f8c0618dc2eb423b872e08ec24d829e85572e5c5e0865d05550f561ea85e2817b131405e463580ce18d42e4861891cb1df453647418aca196436b443d86ce01a43a0843d01711f1e3e38a4e8c8b0e5c32246c380d21b0a42ac39710a9238e07580e90ede1ba246ecae100ca27fa212c41b17b210942288ac890ab1a8c440821910a923661b285a091af034437044b1964212c4587441d876e1072448c66711220a6a1f2c4bd069e0f92073c59f0e7617ec07348ab972e175a20ec4bd083a22aa315c15d0fa218aa377c2970dde2f8209ac21f026a1cea406c367101911c6227847091a70a6c1c787708c17182c4fb48cd80c601ac50948c596ae2b2a45ac42f13ad1c4e0088712906f00444ef453983a614e23b4c5d9134d14de3b48a0288e3157429b43c7873a11c45ba439b87360f1a389c02117721c4a3e3ca4114921a6c52647a1873a00ba303c0cd0779170e11e82470c55112630381b50b861122389c0210e251b6e2158ac70c7f00844ea447f82aa11fa31cc025118903161b38837018a179a305c485061d071e11a84c50c72133c2a981f5038d159620f8421017913ee1b384fa89cb093c36d41c7838e1394124813f11690c3e12c8a7684470254030860b04460c3a12cc25907e61594288c4cb017a114c31f438d871a144212cc25915010a5617282948ca70da4406446385be1f1a12dc14b044109661f9856506da096453a82f9144e298c0f4825b14f90eb62dd865308c50c361d6830c8d071e84231425994f21a0c12c483388be1002341c3f308be1594200c3b709b1096612c8a7907e6114c200856484b315941f9825908be10062f282f1080115be3418b568acb2a042b283f314f629d42b78a79144e176c20b8a868adf15942b7461b86d207bc34186348b8f12fc05e4565944e0fcc53d856514f20be42ed8a87053e059c13b8a628acb0d94033845f10162edc2b28a6303d220ca12dc98d04b62eb42f945bf8816100c1de459785f21b02282c06b08be14122b4c3690ad115be16085c687e72a041f98a6c8803289c53a8a870ade2a121f9c5bf0b2d014e0b6805286770edc19c833b070e0de41f98400883b107419d45978b2e29e451388d114ea0cac30d47df86e20bba309c2d717d9165e2cb8a808bbb07340c0459794da233401282f914f6289c1b285550fbe2da42cb86690a42184c1cb82d70bd201142ee85948b7f263453185bf14f9233653c88cd11a3065c0f948cd919a021c53148cd944e29d430dca8705fe298a2b8c3850441103e10c851e87ef0da42b8405185f220f430d8b5900a2103c5aa4245848a0de41fb80aa919721cc0238892918b00844de48c380421c9c0048bb8912f00242d047fd843e1c9e01087fc8caf0d8c3c845178042003c28b45f980d21c9a2e6c36909f5145e5dc85ce83e729dc28b8a790e16298c2fc8497150a0d8c0f98a7d08522a0c3c2898d0206078c2e641f394fa125c54283630c7e115c2148a8313ea)) (q (ReplayFast.packedGroup 6 0x167c2f18461012e1ca4235806f166221ac59b406f843e015e05f8182803f21ac524401d88c20024010859f0bc613cc34084cd01be007c160806f012e041c09985a108d60acc39683df003a035402b82fd149e18b40ca807a812f014c06f812b140d01be57a872908d62bf43ca8af8803f0024010859f0bc6001c2d784f30d02037c07a81b30256041c09985a10e521d8423582b3003a007c06a8097149e0f7c02b81950cc613cc3408637043e06540c1864100de2ff41b5412b89e61a0459184331236065207ac59f0bc613cc340862315ea03d40958137042e2bfc48788090be622c41ce818302fa1cea0ddc425158506562cf85fb043e17c4016852f032906ce004802109e61a0431b805301be28145018a110a261b04152807a832b060c0f381e502d206cc141413780a623342cf80f5025618cc57f412b8b662cea07ac5b31679034e3138720817f16c439d408f88a2107203dc02109e2143c2cf85fb043e17c42978183005a1cec0f381e502d203d409b81bb003e17fc069405380f61884029807b0fe61eb2029c07b00a60a4c3f9852880a701ec04787f30f1a14a427e8067050204ac0ca8217017e014a095c0670276229c09540538a520edc22884ab05aa100442582f1060620c41a4833500a5082601288a682b7019c15f413b804a00844e8412b811e2c343fc8a4f113e194203fc02511d101ee09d829d02760534104813b052601ec381808f00d614a40ec889908ce03f4109807f067a020c15583d48107291c5208a4f131220dc4dc407b82760f6c22f812b039e03c4109807b00fe0f5c19e815b011e0a4c29482bd06a20c0c16882d50076028c02a8167110e020c3fd412989e204a40c1420988ee04ea0b1c1e91711049e09e80ef030e049a0a6c1450176192c1ed8763081104be0f487e6825709240978231025504ee0a68017092604ec0a6879b02c62b3c4c88a3909a22b1a0d1c0170f19058e00b81c901e2119c109820900f606a410c82bb014a05b4255884a829b04ec0b18ac515c2023c58c821f1486019c0f482ff0be22e1c58985f702ce115c2558309114e20ec33e8397004214cc4e985670096118c0a684a482c704ec188837d113203f4412813103b2023c0b18aed147601a40d18781057a2bac41084fb06ce2edc573845710162b720d1c9cd10020084438859f15ce178c3ca882115d5058e44c80fd03b2023c03581630f020af4128806b03d621bc2f08b7f03460dcc337831f0846146c10b4251949a160c59b4163811e209444c80fd02c60944228831f149a1f6415089dc863f21bc44a85e1147e085c34942bd83b2226441284b9057909460c58161051e09420b1c8251132076425c8163071211443f6831f06a613a418183d905a10df655e8311113203f451c81e901f2178456083650d220aaa188c7ad0f1a0c4427e82810a510c46035808f032a087c4ef8a4f0ff20a860108650832b06542148a450c7e0afa0caca4b13b6008415f413b8276005c150813b104a06540ab83c8857b119c3f682150f390a8609d8825032a055c1508703011e20940ab885f104a055c09884cd00da090443242a1827620940ca81570ea506560ca8ae10276065415e8311004a0a8410f89d3104a04c44cc80090de21cea15ec19515890a860478b19032b0af409d8311032a209409884cd00da0904188839d032a00944008add005e28ea120c39d004a087c035811f05421d9c2f685eb172e15cc19685130a620f041be846d0482169c2ab42bd811e2bb409d889901fa0c440ca8025011e1fe439683ec832b2af4188813b080a0e7444f89cb00d626440ca8661097218dc15e87ec880b023c56843ed811e293a188cb01158604ec4128131011e274456f8b0d132e008410f806b00121cea15ec33d065907c605d889b0b2907560ea815301e504ee429878d03e20af429487810362072424e802701be1eb41ce802500d6087c0d082a10bf617dc5b585e90cfa22c441e83ed0a620c440b4813a857b023c35e41f1893a023c15e81c901e203f43cd885303e2277c4ee89b9061711a436141f190a61e3415e830b080a227c0e480f101e604c407e879b011e07c41ce8afd0bce28fa0f8ca4f0bf207c2202c00913290c2e429889f011e0c2c2028b35073a112e0178a4a880b0af43c6808f10a60c2c0e480f3026203c407e8871113e1e6c0f8839d005e10a4522430b80120c2c4d041f1949e07c459b430b8012213a15ec7ad057a2bec56089cf15e60084035830b043e2bc41ce84db0bd6047c09880f30362135a185c08f15fd0af604782bd166a2ba458a8acd16120e7410f826514950af63d388270f1a112c010806b11420af4047842916450af61ce821f057a136c150861f017200cc4584251915a0942025c38500961aea0b1c18b02c20a3c0894093804a1ef417c8162805700ac3de408f811e0cac0478621011e0db4248809309ba0c2c04784c70fca1eb2185c08f098e1bcc3f287470e66214c418830b085205ce4d084d102e50c2e1a48a4506f209140338625080a0c2c06680bb0f92059c45f4093812612460478af50dba1b24248409389ba023c263873307721aac1af8579089e21b421b884b0a1205b42a4821904660aec0e7815501de03f43a6809315bd15e604784dd0d5615e2254c0250f7a2f045b584a88af31e8c21687b70c4a05b43d944dd811e) (q (ReplayFast.packedGroup 6 0xa7c083409f846a133c2a98840813708d405740978a76108c04b405f802e1e3400b805e8057014c015884680bf027c02f804b0a51017e00b805301aa1f4c082806500a61d6406a89df0042017c2cf87bd1661017e02f809a81ab014c093810501e203cc07e8131025603543e68871026d0356425887101a904ae093809b80a600dc1ac809f025603c40d684ab0eee026c1bb8467057208541ca83b105c104ae07980f1031605842bb8285051e19240d4412780be04140298759024e1f34010805314161ef42cf80690af5049e082806500be049c02987590256183c4be89dd13720fdc4e7412b93b200844cf8b2d15f213d45974127898a049c095413780a6282a095c053141615ec3b98069118226c2093c4c500ca014c3ac884b0062008406ac1a712fa26e412e89d480bf027c0de81c30a5203543bb8309015a0b74065805e820b005c082409f8346005c04f410783fe2c9a04fc10510a6027c012810715f62cd41ce844b00162682083c34300ca041c005884e820f10a43198b22820b00dc24e40f794261da452840f59052085423340938cf600de265809301be03d401b823507a2154c1d08127015903d611c83b900f100de01b8017092500de2658093006e0cec26580df10ae11441e783b7022203dc22381cb0a0e13a201bc0f5006e005c5664037802e03d401b8b1f02e62cca01bc0f5012604ec00b80930996014c01b8b1f020a10d418d8526820b132c5068a4b0f062cb207ac4cd01ea03de42b84510a5103d6266878d01ea024c0298759099a132c09d842910961c9401840f5899a1e3407a828b099a024c029813b085220c4503899b08de13f207ac4cd0a51037e0e1878681ab053c3f1405f815a017c0bb8054812f08d40a18763099e1d94093826f0159024e049804b012d01ee26581f500f5024e00b80530126089c3a383b90de61f142d440bf9482280c2ec89968147281c4c089ed09a2283a049c01700a608fc0e181bd017e0a6405680ef00b6192c0c380c101261f8c0d280d501460c3402a40d586ba0442049c0c10086024c17588c9063a028c02a40bf847e06f400b828902261e6429440b7949601845064097802e14a2049c7c3007e1044021407b845a06ba03bca0100c228fa01bc9db001e283201ac9cf001e2802015c001105900a63de8b6b1782119401582f901262d5c18b82cb055e0d841cc8028803b01ac38c40098012264c00489910012014c3ac897d004219444c44009812e00d4004801c803f009401089b2803b00740298759003e2b044fd8acd03720cac33580bf1589007e029807b003e26c4500802106561fa450282f10aaa27b200fc17f0fd20bc400f80370042273c23d89d8806f06e42cf88190f7a292200fc7e905e2276c57d802102662c7a00ec05300f6014c00f801d0a51007e3ac89fb159a00dc0dc88191471007602987590276167c2fd86510f7a027c03b801f0039027e029877a80ef014c3ac859f0bf613cc31b8859149600745248a4300ee1ec440b409780121eb201ac009006a1eb2041c16f11bd00de44f8ac2806b00d4004878c806b002401a8021094d00d6029875900121af410f826109f900b62cf85ed09e61a0410f839d03fa1b0200eca4d14960b144f6400980a600b400e80090e06014c3ac875301060cac09d859f09e2178c36e809f0a06167c2f18097084e17b400385b709e6193c3118525099a04e446185cf172200d410e821b02d200dc42f409783ca041407c408380a6020c04b80b70a0600843308879027217b45c884270fd6116c3ca84b0816f014c4eb8a09004221e446d85e3013f2c6c083872908d61fec07b87ea812f2bdc4e78a010a2e05b40bf8af8810704ec04180970a06109c2cf85ed0bc6001c2db84f30c9e188c29284cd0272230c2e780351722087410d81690ca2066430281e5148200de16c8593006e0bcc30484730b0a1cfc05b40978276194452340838276167c2f684f30c46014c57b89cf14022bc447888c30a2e08640b384ad0c8e2bf200ec053003a00b63ab805300f500760048703001200743a9802d004204ec4ef83b7095626e417f89d8805b014c3ac806f10c9007600487530012007428180530eb2008443c84f30bda025c016865101aa008443c85ed0106025a016c02d1656027c598402d8042087c3fe802d02da2c9206ac45707221e5459b87fd1651025e58887fd1631007657b89cf042e230a004c00900a61d5c0048abd139a008456e805313fe20d400385af15c61d8451d400980a6002403d807d067a00744e589cf012e04ec19587e913a60bc43ee89b8812f00744e7805313961d642cf85e30aa2275407c88d510de16840f189d90f5e277200ec07d067a12ec2308053003a2b0404b8023158606ec2768ac5036202fe1e28a38812f2b0402989fb0eb2001c2d78ac70ec228e200ec0530eb201f419e8559089e12ec01086610b3e18dc32886470f7a293405f801d012e2c4c57c8b1d065a197c09940bf8406292204bc07d067a156425d80d3017e007404b8b12817f01f419e8b17012f2154196401d886a1f042ba83cb0a860e341ab400980a6002400e8063136100764e589df043e15440b189b88013014c00e846113f62b045638097158a12f400480230375002608380090e5a28e204bc25d14710076029801d00f7019c03189ec803b008400484cd003a) (ReplayFast.packedGroup 6 0x17a408e8131119501fe2618007022e025c06787e1006210c405b405380a6045c003807f012e040c0a8409787e629da03fc007019e175a029c00713b610c44dd4037800e14aa01ac007020500a62618793003f0884003c007003e0494025875300a600d40148007006e01fc22d8bf9086e037c050407f80a601fc0298097006a0286003845700522bd458788951641025e0298007006e037c03fc007003e049404b803480a700a4003803700fe10dc42680a100fe014c01a801d01aa030203fc029006a0284003801f08ae012c36e87fb084e01fa050c007005200dc06f84371036028401a40df88ae107206ac007003e012c213865b043e2caa060c007003e012c3f54029800e007c092805301820354025802914350356003801f024a0304003801f0096014c2b1405f86960edc02f833306060b3a060c0350182037c01b8007003e0c1c06a8af5161e223c563816d0fd209dc52240df8182037c0038037003e012c18380d501de1b7412e870481df001c00f804b0da9037e003801f0096099a06ac3b50665030601a8063000e00dc3ca80c116462b1c4518b1c818300dc0038795006a001c00f804b0e9e0286003801f0096109c3f5870505fe2caa04bcb23148a2b1c17f8b1c80bf0edc19987de806b007c003804b01a9007e07786dd006a001c06a805f003e1fec28283c8806b00dc003805f08be107200fc6dd006a007c003805f01aa0b040ed8b0e806b007c003805f01aa109c588827f148d007e003883300bd001e003801f00a6280a00fc007003e00dc05080350056046c029809713f5028602f82930069007e0298007003e27fa04bc02500a6284410f815b13d900d600380531412014c0038029884e281a004cae70f2e2baa003c009006a055c04b80630f92001c5858009006a001c08d8ac30012001c01a809700c600dc0158797161a228c0144097803e001c56f4035800e217a014cb07000f00dc0048007005200ac36e4029806e0024003887f00521d4c015c44f0ab21e043cc815708fa07444734029804a00d40318009000e00ac04b80290b3e1ef44cf8b1d004a13c428780c08053009401380530016211c3aa884513362124014407588aa0282015c037012e00ac227855900ea1e640ab874908f900ae04b802500c600ac27884a90a1e267c58e80c18ec22922015c0530016211c082802b13360be40b682a6812f00dc22a8097014315643c0879902ae11f40e884b30225025e379802500c615b4323806f93462c840498a4c808700943b64007801200dc0218007006a018c57f806f004a2b02037cac100a6229c40e806e800f002401b800700870a3441581d70ec6044c1248765028a046c0c8864b008603040508096800f00d403180df000e2b1c51c87610a9a0ad2003c00b00c6009400385af00de2c8c3b08a4e81bf26944c48209132100d601a80fc812f1f5402a4035801200d400f811b0e0500d600f80350e96007c55e802515c6001c2d78a3b0ec2264a01ac01f00a6207a004c0df15e2041c03180df00a600d400f89cf15ea008c004809711dd041e06f80fd803e2b7206fc0df003e0024149885e81bf037c077c29300bd037e06f801f01aa002407780fd0a06008c0838b2505f21554523410780c6008c0ff82d90d7e2cc422e837f149103be00f800900c6014c08387f113ae008c2cf85e30bf603ba083c01f0012018c07e8503004607fc16c84f30b3e109c31185e30bf60b243df83971642221459140fd801e140a06fc0d501be2c4402987f113ae007c0048037097a018c011859f0bf6178c07780f7964a03d617c86830b7503be01b88630f7e2ca206fc50101aa008c16c800f00c61afc00f80090fd600dc00780630046116443181f70ff5035600f8702806f204401b4097828e16ac04b40b3873a101a04bc84301fa04a201bc0370a52012c02f407f912a2c4201bc78d10a6017c00f805300fe014c01b87bb004a1f5c00586510f6d024e005806102f21d8203fc78103be1e6203ac44f0229017e00f8008806f1e8c00fc05f01ea16e400f82370259007e02f83f90f1a03d400f879900be303401b87810362055c33c8315032606445f6803f05ae02cc190805f181a078c11c80fd01ea132402980f90bc6157c03f8001000a009429b8075140501fe5b580bf16ea0e5c35b850b10d900de02f8c0d03c600dc02980f5003e1e6407e80f90bc615344cc8b0f140a2bcc3b08a42803f1e34029805f099201fc04980f700be30340f182390992037c029875901ea113c01b81f502aa03bc07e84af01f211f45f685e30ab6095416b862705da2dac2218375015e14d41cb801f16ea0352049c05f00a603dc01b88eb00be132403f8c0d01be014c3ac810701ea07d40aa8b130e5e024c3de80ef012e12bc3094107820e03d402f87990f0219e4259818709420a240de81fb1819041e07a805f0516014c07b407f837a0dec0d5401f981a08e40f1850b01f21c5c35b85e300fe007c1cb88aa820b002c4ce40f78c0230342da82390b1e06f413881fa81eb017c2dc852881ab01a403289ee812f00945b580f7058e1cc2049cad7142a2d0452a88eb0f05017e04981cb00be12fc3cf80f301ea03c2049c0930b7a017a049c05f012e024c0a1845f07a2172c156813d04ea02b43a186a510f9024e04980530eb210b43dd871b08761f5c0118065073a)))) (q (q (ReplayFast.packedGroup 6 0xd5402382e30081028e28f80a70145038605285dc81bf011c43940d59546033e00487508147029425585870145030606080a50d510316175809e81830304160809b0189027e05d8041031a011204dc0bb082e08d404d889307e20ef41e583cd0cce0a6c022820f038a04fc04f80ad08460f0c15640c5832e002405288668183065c00480a5016e004443440b7899602ec18980b6806b0d2405d83b7022200d412240bf8536199c107802f11222f9c12388ca816f09341ad8235037e0e9446540a581760724078877101e6084c14c822d0efe06a2051c25914c9007600e88dc8143101c56e409d83aa07c204ac33d00fa12da049c20f042603c2046c08d0282052412487a4811b231c151875a810f001c0434081898e02043e183388103131c19c864d0f8a11d203bc07900ee01fe0cd80070dd6096203cc52500c901de0cd803080eb065c00440718336203a036c421083e21ea032c00714ee066c57f40338066001c110843510ee01940cd86d308562c8c036858900e22b1c004806b043e0394073876b0db501c603280330da601b42c4842b000e208c21a887708421414038406d833610ac5918007104610d443b83630842107c03686e9093601c63be8ae280db0ff400440658066001c4118221086a21dc0398a7d14f60d8c032806d00fa0cf40388a6d036e0022038c00708421ce411d8417043203b453a406d800e29e4411843510ee29f42108a870d6a00244728a7480cb00cc0038a7b0582021c24f84ab03e62a1c2bf8a6c80672a9c2138aa90d522a945508435155e0d8c038806500e6108420f80330ed6270c0108075072e01b417883050b76003c4fc81d907120b4a03ac021154e109c55486a9155e0d8c1978c030c5e18c40078b6109a617a44fc867f04be209421f8ab1026213e408f81e3043e1e1454f406d872e0b52019caa1154601b417982f7006501b65518aa7084e2aa43548435155e2a840328aa510c204341cb8075156100ce21a8073154a01940388aa1155e0d8c3548aa7084e2aa45518033004a045c0364033804a13344fc825f03b22094558878102620e744e18241180600cc2078a9e80db01b403b88150c8501de55488b711760cf419f834100fa0ffc55883e90a460e7422682da80eb01cc03e85590a7e097c03a849501a62382038caa100e2127c54c407180ca2a9421a841f155e2a9c54c8aa306c601c44e18023112e263a038c53b0d510196552806b153e2a9403289f9154e1a9c0e4807080e701bc386407188421eaa037c0070d1501a62158ab280b311141a384188063001c536402f81760f92013c3e30125006e023805d09ee02aa00ac51f039a0d3c36c80a5010100460e68714801300a400480150da200c400d86d3004e00440cd84e7005e05b402c80690202122417883850e0e13ec26f4069931213ec4d240598df2268c1c281010e8900be5978a49082a267c0f7838502021bb2008c19b005e00445268a4f00f22922008c19b005e004401080690e26038410c8b2f03de0312017c9dd13be276427d89b8804f009c3b586e2804f12ac1cb86d3000e10ac4ea8021002200bc2a2401b8062125c36984c5000e016436f816d0212040446a85e30bbe2f042a6855f0ac22e5c2b5848f0a8a0034080842f0862009c0cd806906ca122417882fb05ea0e143ed801b0eea0cbc26f892105620e6a02cc42b0dbe05b44ea839302a201a403b4053800e1512018c5890da6001c37d8545004a1e840cd85fc802b002400380590062014c0038a7b14ee2a1453c8025002a001c5438a7b14ee2a14513898d03de01a41b180070c1a00644fa862f0c8a0cba00ac00714f20094513839d000e0c2c2f38319002a2632018c059001200c40038a7b022e01bc04b40338042000c2898033013901be0038a79137600845428a2703de01bc54384c908aa08e421e81f90a3e0eba019c0330a9d01be003839d0a42179a02cc0070012045c04b8497000e045c04b8a7714f2001c53d8a27000e0164003898d073a0c641598a7c80b31bcc543401b812a0f840f181ab003602340d8807300e20d0402c4009801200a6003870a80130144004802900fe01ba049c4bd08ae12ac18487770ed60c041d5839f05de06241a38337042210e203fc08f0dc501ee45c839f05a501be01486d10ba200a403d806f000a00944cb8a0314820404115861080f72c2c012806e80f305442e6807782022622037c007014601bc084846f0a8900a60038a770052014e16088d08053001c54285d1000e27d453c8025131a11bc513400980a200a402984ef00be001c53a8993020227340a880090dfd014e02884c300a60d3c0e6888b011213aa029c0510052017c08b87f70382001c047834b076e01ec0af80790666089418180d7018602b41678325064602ac026810e80a3001c38640358a5a130c1db807b049a02ec088859506e202b4055836f00b6013402782ef091500c600382c103e500a60298029000e00c456f8add14ea200c4c98ae7004a0344080816d0eae14f2018c117000e070401a8097116601fc3f088d50bc61534018802515e229044cb8a030ebe2c0a018c8d50bc6130c01880bf00ee014434a874c80ff2c1c57c899f1492009450580931639014e0038117005200dc04b805300fe0094358407f800e045c04b80cf00fe05b437081010d3a235444185df0432) (ReplayFast.packedGroup 6 0x26ec5138067112e263201dc7330e8e0e1c1dc8011007602043e287c106f100fe292803f00ca2a8201fc03f008221d4022802b0fd21e3c1788aa5154e270c54c806b004204cc4c7404580722a7a020c6a9007f001c0cd82590066121c386403d800e00f2015c03f154e1aa401585c4807701f43998347007500fe35488750b1a270c01f800f008227e454c80630d1601f435182190e7604c4198888106462fca020c9c3007e003c35488750b1a0ee404a839700722a9400e87a8801f003c4fc403f8d5221d42c6803f0fea01ac5508aa7131e2364518403f954a1aac345403b889e156404c86a30a7e0fd428480c905d201b201cc03904721cdc2ea8417032e0e8c004819b14d900e6227803b0b6a3034103841707f2132411c8041007e13942a082730072011412580d9031e078430180d300f90116240847d06461d7201ccc0d089e08e426485b5040e0104272854104e607ec2da8c0d040e056402084c9007215d4129847103c100e611c85b5181a081c227804109920114056824f00722f1a022c207089e0a440f0855900721a22020c5b900dd00fe227803b0b6a303410384c904721a8c2a48547045e0d642ad855d03c200fc0618799016212bc1fd847f05d20104193850d0c520ae41ca40418b6a1e2c606403f847202ba01dc4c9047212d41dc80810a8d00e605a850b0a8100d659c842b151100be53187131385006e51d8ae715c22b7c2ed8aec8023013c00d877100220a1c5ee4011803602ec0208011005e00fc2e188928037013c01f8039006a01140178055079a035c1f888930f9e2f7405d803f002200bc02a8039006a013c02283cd01ae0fc4449857d0efe0a2401d87cf048e077410c83ef076221cc23c801b072e06c4333833d09c2138c17585150216013418d8047020602143e38a42809b00cc04b809b009a01740808009010a101c521404f91a6013c02ac03f005e00442ca824703e1013e00d803b007200fc02285bf05ca088201fc03b007200d4022803f079a0ecc06b83bb01120baa020c039006a011414d88d307a6033406b403f817602ac01c80de807b00245354039805e004401c8285007a165411981f0807b00e401f83f1112608641f583ef08060e5c020803b005e02ec3bf828700360044027803d17ba1dc201ec33d026206c45f384e30a2a00f455180550012101c580403d807a016c02ecabd080e2b1202dc0090f6a101c2f580db16fe067202acabf15ae2b4c1368ad8807f00fc20583cb009f02ec33240498b1229e201fc041007600bc01c82850512057401f8233089e224c13c804909761de2024c287050a00ec00d801103ba1c42020c03b005e00e414282890116057201fc02f003600441de81f0807302ec02480ab005e004444985c30752006c01f804f08260174332804106aa0c740e9803900a9013e05d8049015600bc00888930b860ea439583bb007600fc02780d6809300ec05d8049081619941a9870c8093033400d803b007e00bc05d80490126199406b805d06aa01040e982e7063a0c8c01c805b012e02760cd858680b7115402d40938092029c01d803f0826013e0278089830a1c3202dc0330945013e01d802f018a1f42024c0cd003600ec008803f049600bc0f883bd009e15c201fc03b005e004405d829b0ee2234c01f835317c2022414b828f02ba14e411e88930092033445c403f8e1a00ee05d803b0156032c01f8299039e024c3b8403f8076165405d80ab019600bc00885c30452006c022864b104a027c05681cf0e2100ee003803b104a1a2a01dc03b07e2224c1d98007005e004405d8153047a0a1c0518be0807702ec01d840b0796199201dc03b008a00fc02d80a1013a006c1de80d711a6073c06e84c1053100ee01f805b013a006c1e6803b077a075410684d4807f028404e80bb007e01040ab871c8143006c05d840d08260174020831d0cca02841aa877117ca226204ec0bb013a0ec405282df0d590296052809d805e004405d80ab013a029e02787e8814b001c1d380d711a6028e0ec868a814302ec01f81cf0532032c1e180548093006c2ca88930796181a017c14d04b600bc05d8873008a00d404f82eb009218ea04fc40b07a6199204dc4ff007901364cb89a5133202cc4c9404781422bca01ecaa5080e2a7a017c03d08be006c05d86870ce2090c0178893008e0124091803e808f1264463402f809a029c3d2401b802202ec00d832b076e1654055826b0b86013c5ea401b817600bc1a683490036010402380cd05d200fc1a7809b028a060204dc0110176026c003859a81371bbc3154047817600bc1a683490036010401f80111126168c05582cd00aa048c13485c2806b21cc1928044805f004405f802f017605145e4859d0236011432a87ca805f0a6c0d88667002202ec0178873008a037c16b8325112602ac1c58219048e0e5c13d8891000e2a8c54c8b750c3e2dfc54f86cb034100be008802f017e001c0ab859a8023065c05280c1008e02dc01a8aa3002200243588a70806b011c1db80351191011e02382350136224c02687a4808f03040cb8047154600245614047808e022e22882e50d0d011e06080a5032e03540528197019e011c05d80ab074e0fe4045877117c21c4410587848117224c11680bb015602a40df80ad013e192c02d824301160152023c0bb01c20a6c3b8838f0146)) (q (ReplayFast.packedGroup 6 0x3c0038001004e1cd407580e90ede162a013c0070002004e02c83f2801f021c0038001001e004c2188027011e27a2013c0010042023c56d401394e600844df400f800e021c32e8735150d002e0028013001e002c018804d043e00ba007c0011532010c5508005001e1144018821f08021794178868f155d003e00980050062087c01c80270bda0134010859f00b6003a018c32b1561009e55487271385004e0028aa100861a2c19580271562000454c8aab043e15a402f8aae800b00145508013000a010c0f4803100a20194003804d107e00d2028c00d132900c6003800514ed004e0028001153600040038052800b0014005800500021ba40184005800a001c0218051002609640cd842b0dbe013c5914005931e010c026800500e6004c02e802500c2018c40a80d11555018e25e80f515550186003873d04b10176000800b03d200c4080869f01f2178c5e088c506be09ec37b404380862904030800700ba1a62030c68500bb28fc02c8a31000e0964047870680b3115c18485e48087010c0038a308087000451c804d14620094513819b149e087c07380e901d6010a026c06700c627b4033804d0fe613f2026c04d1045014e53780010e1d0136033804d0dfa00041f9870d0db20edc009404d80ce018c35989ea8027004c00b8013006f000c03a86a88027004c0038a9f0026001400187f3000e00dc5188815000e201c3cb802b03d9011e0038aa0802700140018001008e01340098617002a066c471865d00222842026c047006e009400a804d0f2e1aa42c886f4809b027401280b916fe01342178a47165607a42f8404d956204d45544047808e298c5138025007e040c396403f8cd200442904037806e00fc3f9804700ce289a023c00914c100fe01f80670ead00fe4f68063147500de37e8067002b002454f4003802a000c00086e8802b001c005c001153100160268048800700040188a5e8003000c37e80530082001c0008181000a002c000803708a602f2000c00b000600fc00284c3008e008c000842b085e00a45eb80150382281c0b8806101ed011e0058005000610bc01481c102e2071c4eb400b80020104001803f0e6a008c020800303d210ac0338197000a002c02385ef003d011e2618bd70006006c22988b4801700444ea4005808200fc005804700b2008c002800300ba01dc0f7842b15de27842f786d680ef2bf402ec05d00df0104003887680bb002c0028003008e1164020842b007e0164242811703de0da42188029025e172431a8bc10ac219bc17b86cf012213e402e82010706095c1f382050cee147202ec1ef02c62e1c2d280ff04c6020a023c041000e011c26585650cb20882023c03f00060104023805d15d6066c0f7836915da15bc573405d808e00fc005800300ba0da402081e9004600140cd800700de114c2f7863505f22762037c4df0ade05ea02ec04103d200fc0058023000a001c4288788808f002c56e804103d200fc011800500061b5c2f789ce80170004020803f008e2064037800b00ba13cc30c8aeb15ba19d4573405d80ee002e037800b00c2059402e400b8006000421884cb00de011c01f80790016017400a86cd01ea2cb203ccafd01ea2cba005c0410006132c0f7800b0e820004265803f01ea267a037c0590082000402388190051011e0d8804700de01de0338701000501be265835a808f06c40008041000613c40718b590e5a1c5c41081e3117a2baa000c003008200344ca8001007e001c334804711ae267a023c0410006001c290800d02ea18ec37240038082001c02382590e7208640378077000601e4081816280f3001c220407780de0104003804704b205d422c803f0582088431d889d06fe1512037c041000e29d402080070a210166265877c806f00dc020403f80f200fa029c6d1008f01040038a768037006c36f80588037016436880410076001c0248059008e010400d82c300a6010200dc04103360ca401d801a808f00a40208059033610ac591803b00b200fc369805908562bd402c805d00c60104009842b000e0be40378221075a008c4ea814b008e1512037c04100b2017403181b5002610c403b802300de185430c8b7f0b92068437c87b913b901de02081f701ea12f4599406f8082017403182f9004601bc03b80410cea07a42f786f880ef293413e898880df01044ee861b137100fe01f804080b30104003830e80770104003830f0082021c02c807700f601bc22f8aeb15ba2b9c5768ae1003a1c24336803b147501be03b845f00de01ec02c86c680f7007c03b806d086e1a5a03bc059003e01b401481c10119016600f845f00ee01f426c83ab00f610c4209805901f501f6369842b00821b4413f8a4480ef01dc03cc01f0082001c047870c80ef010402e807715f22cbc2828b1280ef06d4020807715fa2c5c13f8a4c80ef0104043806303d6067c2fa84d300ee2bcc58c803b148501de020850500ca203451f402980520102037c437013101b60288040803f007c020405d940e0104003842b0c15016e3f9868a80ab01fc03c404f85fe0022026c0071545011e03388128017002c1114045802e1a2a020c6a9154e0a4c346403f800e012201dc1ef06d21e4201cc5c1139100ae01c803f065600ec0158a9e807700fc399835f06da0cac01c8525000e066c01e807700ca0fcc01d863914fa) (q (ReplayFast.packedGroup 5 0x7a41b2873500520044080844900320ac40b1862f023208743ba86730a320efc1a283dd018e16b431e4011801a2692007c0090006001c005806b043e00440b18101001d004637e8006801f0424003400d8016066c003400980160024001400b8702001e001800b000e003c0068045002900360008007001a012c3c081b1154a01ac00b81a10bee00ac00180011546009455884ff0025003600180070022086400b8015001a1a2a00bc003043e00ac55840118002000c00387f5138600845528011153e01ac02b40138002000c55285e90c3a19f408f812111620b2c299853102620b5c246854b10ba2aaa008c0070089003e0058007100d00360e588ce8017298c0008a7b0016000c004800d14f2021c543821f000a004c1cb8026801b0004001830f00660094004806b007e0034007802d150d003e001800d004a0024035803f09e6188c2cc8003004a2a1c53f821f078d003601582208017045c001c01d004610c400180fb0045000e0028003001e0104003801f00d6008c0cd80170856042436f86e316460034229801b00222754005804904fe1bf2001c00f10c6000a014c4830551009e1328a26804700140008017001e01040038a7514f609643758739093e2a1c10c8a790d42289a001c001002e003c0208007000629ec5428a75004629e402a8a87073a001412c87ff01d9008e0008017001e01040038a7514f6141400240038006007e00b8029001d000e37a80030002003c0208011000a009c00f8101133225f44cb806b0046164200fc011000a009c000800f008221bc2f08b7f0bc6066c37885911746086439c801f133e2c1c42d89d8803f003c020886f0bc216040f5801f06c6195c0b58b0c803f000400f8b18804f000400780410336141424f8b1913322c4c080886f0bc2160400fc6531485000e001801d8002003c02080071149000e00b800f0082001c00f870b001e000c0208007003a1164013830e803b0004007804103d6005c00e801b0b9200cc0ba86190cde00141b185d2804f01040cd845308b20adc20a84df0d36001200fc06f001d005e007801708a6171c036800e802f007c007c6e914da001c54c400b8046165a002c005008e01a45324005800e208a001c49f007500060018001002e00da001c003000201d43454001800a002c000803d153d002e0008381000a002455e400580860014005800f004e1b3404786d6804f021c003800114de2a3402780590bad003e007800b000a010c003800108360edc00980270ea20604027809908ae1052013c08709bd004e25583f2801f002c002804308a20a5400380010026003c047843100021b9c01089da801f) (ReplayFast.packedGroup 1 0xe00042158b0f000a003c001800d149d000e00380030012002c038843100d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20006 : (runProg 6 (evenMask 217) (s20006,get4 s20006 0) p20006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h71 h77 h98 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s20006 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5785,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1425 32),(R (R (R Z7248 u34 34) u98 98) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2472 112),Z3575⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6252 u75 75),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1635 32),(R (R Z7527 u34 34) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R Z2785 u114 114),Z3872⟩,⟨⟨Z992,Z6508,Z992,Z992⟩,⟨Z2006,(R (R Z7741 u34 34) u98 98),Z2006,Z2006⟩,Z3032,Z5275⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6754 u34 34) u68 68) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2254 48),Z3264,Z5560⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5833,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1490 u13 13),(R Z7281 u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u113 Z2512 113),Z3668⟩,⟨⟨(R u77 Z647 77),(R (R Z6362 u34 34) u98 98),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1657 96),(R (R (R (R Z7588 u34 34) u83 83) u98 98) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2835,Z4840⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z6549 u34 34) u98 98),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2067 112),(R (R (R Z7757 u34 34) u98 98) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3103 u116 116),Z5339⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R (R Z6845 u34 34) u68 68) u98 98),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,Z2327,Z3327,Z5624⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5982 u68 68),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u50 Z2643 50),Z3724⟩,⟨⟨(R u77 Z706 77),(R (R Z6416 u83 83) u99 99),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1871,(R (R (R Z7643 u34 34) u98 98) u99 99),Z1871,Z1871⟩,(R u113 Z2930 113),Z5066⟩,⟨⟨Z1125,Z6602,Z1125,Z1125⟩,⟨Z2143,Z7799,Z2143,Z2143⟩,Z3153,Z5380⟩,⟨⟨Z1337,(R Z6959 u83 83),Z1337,Z1337⟩,(R u48 Z2359 48),Z3418,Z5694⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z6066 u99 99),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1580 32),(R Z7490 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2734,Z3830⟩,⟨⟨(R u50 Z896 50),Z6462,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1958,(R (R Z7690 u34 34) u98 98),Z1958,Z1958⟩,Z2982,Z5178⟩,⟨⟨Z1145,(R Z6664 u116 116),Z1145,Z1145⟩,Z2200,Z3207,Z5416⟩,⟨⟨Z1359,(R (R Z7003 u99 99) u116 116),Z1359,Z1359⟩,(R u48 Z2407 48),Z3503,Z5738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1444 96),(R (R Z7252 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2476 112),Z3617⟩,⟨⟨Z522,(R Z6262 u75 75),Z522,Z522⟩,⟨(R u96 Z1645 96),(R Z7531 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2796,Z3877⟩,⟨⟨Z1005,Z6524,Z1005,Z1005⟩,⟨(R u71 Z2019 71),(R (R Z7745 u34 34) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3042,Z5296⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z6769 u34 34) u68 68) u75 75) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2274 112),(R u48 (R u32 Z3284 32) 48),Z5564⟩⟩,⟨⟨⟨Z249,Z5855,Z249,Z249⟩,⟨(R u77 Z1502 77),(R (R Z7314 u75 75) u116 116),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u50 (R u49 Z2524 49) 50),Z3680⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6392,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7592 u34 34) u83 83) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2839,Z4906⟩,⟨⟨(R Z1090 u81 81),(R (R Z6556 u34 34) u98 98),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2083,(R (R Z7761 u34 34) u98 98),Z2083,Z2083⟩,Z3109,Z5357⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6863 u68 68) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u77 Z2331 77),Z3335,Z5659⟩⟩,⟨⟨⟨(R u71 (R u67 Z332 67) 71),(R (R (R Z5991 u34 34) u68 68) u98 98),(R u71 (R u67 Z332 67) 71),(R u71 (R u67 Z332 67) 71)⟩,⟨(R u96 Z1547 96),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2647,Z3762⟩,⟨⟨(R Z749 u7 7),(R (R Z6428 u83 83) u116 116),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7647 u34 34) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u113 Z2937 113),Z5082⟩,⟨⟨Z1130,Z6612,Z1130,Z1130⟩,⟨Z2166,(R Z7820 u116 116),Z2166,Z2166⟩,Z3157,Z5394⟩,⟨⟨Z1341,(R Z6966 u83 83),Z1341,Z1341⟩,(R u48 Z2364 48),Z3433,Z5700⟩⟩,⟨⟨⟨(R u1 Z421 1),Z6094,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1600 96),(R Z7498 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2748,Z3854⟩,⟨⟨(R u50 Z902 50),(R Z6472 u116 116),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1970,(R (R Z7694 u34 34) u98 98),Z1970,Z1970⟩,(R Z2994 u114 114),Z5192⟩,⟨⟨Z1149,Z6680,Z1149,Z1149⟩,Z2209,Z3222,Z5530⟩,⟨⟨Z1374,Z7035,Z1374,Z1374⟩,(R u48 Z2411 48),Z3521,Z5747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1452 96),(R (R Z7256 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2480 112),Z3644⟩,⟨⟨(R Z538 u3 3),(R (R Z6272 u75 75) u116 116),(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u96 Z1649 96),Z7541,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2810 u51 51) u53 53),Z3882⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z6534 u34 34) u98 98) u99 99),(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R u48 Z2032 48),(R (R Z7749 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3046,Z5312⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6819 u34 34) u68 68) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2285 112),(R u112 (R u96 Z3310 96) 112),Z5574⟩⟩,⟨⟨⟨Z265,Z5862,Z265,Z265⟩,⟨(R u77 Z1506 77),(R (R (R (R Z7322 u34 34) u75 75) u83 83) u98 98),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u50 (R u49 Z2531 49) 50),Z3701⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z6404 u83 83),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1827,(R (R (R Z7596 u34 34) u83 83) u98 98),Z1827,Z1827⟩,Z2866,Z4946⟩,⟨⟨Z1095,(R Z6570 u99 99),Z1095,Z1095⟩,⟨Z2110,(R (R Z7765 u34 34) u98 98),Z2110,Z2110⟩,(R (R Z3130 u53 53) u57 57),Z5363⟩,⟨⟨Z1307,(R (R Z6907 u34 34) u98 98),Z1307,Z1307⟩,(R u77 Z2336 77),Z3352,Z5669⟩⟩,⟨⟨⟨(R u71 (R u67 Z345 67) 71),(R Z6000 u68 68),(R u71 (R u67 Z345 67) 71),(R u71 (R u67 Z345 67) 71)⟩,⟨(R u96 Z1559 96),(R (R Z7363 u75 75) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2713 113),Z3821⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6442 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7651 u34 34) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2958,Z5131⟩,⟨⟨Z1137,Z6626,Z1137,Z1137⟩,Z2178,Z3179,Z5405⟩,⟨⟨Z1348,(R (R Z6993 u34 34) u98 98),Z1348,Z1348⟩,(R u112 Z2378 112),Z3456,Z5706⟩⟩,⟨⟨⟨Z480,(R (R Z6194 u34 34) u98 98),Z480,Z480⟩,⟨(R u96 Z1604 96),Z7504,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2754,Z3859⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6484,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R (R (R Z7733 u34 34) u98 98) u99 99),Z1977,Z1977⟩,Z3005,Z5213⟩,⟨⟨(R u71 Z1177 71),Z6696,(R u71 Z1177 71),(R u71 Z1177 71)⟩,Z2227,Z3235,Z5539⟩,⟨⟨Z1385,(R (R Z7182 u75 75) u116 116),Z1385,Z1385⟩,(R u112 Z2431 112),Z3533,Z5764⟩⟩⟩,⟨⟨⟨⟨Z161,Z5827,Z161,Z161⟩,⟨Z1466,Z7274,Z1466,Z1466⟩,(R u112 Z2484 112),Z3651⟩,⟨⟨Z591,(R Z6288 u75 75),Z591,Z591⟩,⟨(R u96 Z1653 96),(R (R (R Z7568 u34 34) u83 83) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2830,Z3886⟩,⟨⟨Z1056,(R (R Z6542 u34 34) u98 98),Z1056,Z1056⟩,⟨(R u48 Z2047 48),(R (R Z7753 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3051,Z5335⟩,⟨⟨Z1255,(R (R (R Z6841 u34 34) u68 68) u98 98),Z1255,Z1255⟩,Z2300,Z3321,Z5581⟩⟩,⟨⟨⟨Z287,Z5872,Z287,Z287⟩,⟨(R u77 Z1511 77),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u50 Z2639 50),Z3708⟩,⟨⟨Z697,(R (R (R Z6410 u34 34) u83 83) u98 98),Z697,Z697⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116),(R (R Z7620 u83 83) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u99 99) u116 116)⟩,(R u113 Z2921 113),Z5028⟩,⟨⟨Z1105,(R Z6588 u99 99),Z1105,Z1105⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7770 u99 99) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3141,Z5376⟩,⟨⟨Z1317,(R (R (R Z6922 u34 34) u75 75) u98 98),Z1317,Z1317⟩,(R u77 Z2340 77),Z3392,Z5684⟩⟩,⟨⟨⟨(R Z377 u7 7),(R Z6050 u83 83),(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u32 Z1576 32),(R Z7379 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2720 113),Z3826⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6454 u34 34) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1934,Z7665,Z1934,Z1934⟩,(R u50 Z2964 50),Z5164⟩,⟨⟨Z1141,Z6648,Z1141,Z1141⟩,(R Z2186 u98 98),Z3189,Z5412⟩,⟨⟨Z1353,(R (R Z6997 u34 34) u98 98),Z1353,Z1353⟩,(R u112 Z2388 112),Z3465,Z5716⟩⟩,⟨⟨⟨Z504,(R (R Z6242 u75 75) u83 83),Z504,Z504⟩,⟨(R u96 Z1608 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2780,Z3866⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6496 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R (R (R Z7737 u34 34) u98 98) u99 99),Z1989,Z1989⟩,(R (R Z3023 u51 51) u57 57),Z5250⟩,⟨⟨(R Z1196 u83 83),Z6712,(R Z1196 u83 83),(R Z1196 u83 83)⟩,(R (R Z2240 u75 75) u99 99),Z3250,Z5547⟩,⟨⟨(R Z1408 u83 83),(R (R (R Z7217 u34 34) u83 83) u98 98),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u112 Z2435 112),Z3559,Z5776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1431 32),(R (R Z7249 u34 34) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2473 112),Z3591⟩,⟨⟨Z513,(R (R (R Z6254 u34 34) u75 75) u98 98),Z513,Z513⟩,⟨(R u32 Z1642 32),(R (R Z7528 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2786 u114 114),Z3874⟩,⟨⟨Z993,(R Z6512 u116 116),Z993,Z993⟩,⟨(R u71 Z2007 71),(R (R (R Z7742 u34 34) u98 98) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3033,Z5286⟩,⟨⟨(R u32 Z1219 32),(R Z6757 u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2260 48),(R u48 (R u32 Z3274 32) 48),Z5561⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5836,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1497,(R Z7282 u116 116),Z1497,Z1497⟩,(R u113 Z2515 113),Z3670⟩,⟨⟨(R u77 Z648 77),(R Z6368 u99 99),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1658 96),(R (R (R Z7589 u34 34) u83 83) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2836,Z4843⟩,⟨⟨Z1070,(R (R Z6550 u34 34) u98 98),Z1070,Z1070⟩,⟨(R u112 Z2070 112),(R (R (R Z7758 u34 34) u98 98) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3104 u116 116),Z5350⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R (R (R Z6846 u34 34) u68 68) u98 98),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u77 Z2328 77),Z3328,Z5647⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5984 u68 68),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u50 Z2644 50),Z3756⟩,⟨⟨Z723,(R Z6418 u83 83),Z723,Z723⟩,⟨Z1886,(R (R Z7644 u34 34) u98 98),Z1886,Z1886⟩,(R u113 Z2933 113),Z5067⟩,⟨⟨Z1126,(R Z6606 u116 116),Z1126,Z1126⟩,⟨Z2146,(R Z7803 u116 116),Z2146,Z2146⟩,Z3154,Z5381⟩,⟨⟨Z1338,(R (R (R Z6961 u34 34) u83 83) u98 98),Z1338,Z1338⟩,(R u48 Z2360 48),Z3424,Z5695⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6070,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1581 32),(R (R (R Z7491 u34 34) u83 83) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 Z2745 50),Z3831⟩,⟨⟨(R u50 Z898 50),Z6464,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1959,(R (R (R Z7691 u34 34) u98 98) u116 116),Z1959,Z1959⟩,Z2988,Z5179⟩,⟨⟨Z1146,(R Z6668 u116 116),Z1146,Z1146⟩,Z2203,Z3208,Z5482⟩,⟨⟨Z1360,(R Z7006 u99 99),Z1360,Z1360⟩,(R u48 Z2408 48),Z3505,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1445 96),(R (R Z7253 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2477 112),Z3619⟩,⟨⟨Z531,(R Z6264 u75 75),Z531,Z531⟩,⟨(R u96 Z1646 96),(R Z7535 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2797,Z3878⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z6528,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u71 Z2023 71),(R (R Z7746 u34 34) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3043,Z5299⟩,⟨⟨(R u96 Z1238 96),(R (R Z6772 u68 68) u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2275 112),(R u112 (R u96 Z3300 96) 112),Z5565⟩⟩,⟨⟨⟨Z258,Z5856,Z258,Z258⟩,⟨Z1503,(R Z7315 u75 75),Z1503,Z1503⟩,(R u50 (R u49 Z2526 49) 50),Z3684⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6398,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7593 u34 34) u83 83) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2841,Z4921⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6560 u34 34) u98 98),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7762 u34 34) u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3115,Z5359⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6865 u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2332,Z3337,Z5660⟩⟩,⟨⟨⟨(R u71 (R u67 Z333 67) 71),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u71 (R u67 Z333 67) 71),(R u71 (R u67 Z333 67) 71)⟩,⟨(R u96 Z1556 96),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2648,Z3763⟩,⟨⟨(R u77 (R u71 Z764 71) 77),(R Z6432 u83 83),(R u77 (R u71 Z764 71) 77),(R u77 (R u71 Z764 71) 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7648 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u113 Z2939 113),Z5109⟩,⟨⟨Z1131,Z6616,Z1131,Z1131⟩,⟨Z2168,(R Z7821 u116 116),Z2168,Z2168⟩,Z3158,Z5395⟩,⟨⟨Z1342,(R (R Z6972 u34 34) u98 98),Z1342,Z1342⟩,(R u112 Z2375 112),Z3451,Z5702⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6182 u83 83),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1601 96),Z7501,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2749,Z3855⟩,⟨⟨(R u50 Z903 50),Z6474,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1971 u98 98),(R (R Z7695 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2996 u114 114),Z5196⟩,⟨⟨Z1159,Z6684,Z1159,Z1159⟩,Z2212,Z3223,Z5534⟩,⟨⟨Z1375,(R Z7174 u75 75),Z1375,Z1375⟩,(R u112 Z2428 112),Z3522,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1456 96),(R Z7258 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2481 112),Z3645⟩,⟨⟨Z565,(R Z6276 u75 75),Z565,Z565⟩,⟨(R u96 Z1650 96),(R Z7552 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2813 u51 51) u53 53),Z3883⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z6536 u34 34) u98 98) u99 99),(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R u48 Z2035 48),(R (R Z7750 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3047,Z5329⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6829 u34 34) u68 68) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2287 112),Z3317,Z5575⟩⟩,⟨⟨⟨Z266,Z5869,Z266,Z266⟩,⟨(R u77 Z1508 77),(R (R Z7325 u75 75) u83 83),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u50 (R Z2548 u34 34) 50),Z3703⟩,⟨⟨Z671,(R Z6406 u83 83),Z671,Z671⟩,⟨Z1828,(R (R (R Z7599 u83 83) u99 99) u116 116),Z1828,Z1828⟩,Z2870,Z4957⟩,⟨⟨Z1101,(R Z6576 u99 99),Z1101,Z1101⟩,⟨(R Z2130 u97 97),(R (R Z7766 u34 34) u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z3131 u53 53) u57 57),Z5369⟩,⟨⟨Z1313,Z6909,Z1313,Z1313⟩,(R u77 Z2337 77),Z3357,Z5670⟩⟩,⟨⟨⟨(R u71 Z346 71),(R (R Z6008 u68 68) u116 116),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u96 Z1560 96),(R (R (R Z7364 u75 75) u99 99) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2714 113),Z3823⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6444 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7652 u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2959,Z5132⟩,⟨⟨Z1138,Z6628,Z1138,Z1138⟩,Z2181,Z3181,Z5406⟩,⟨⟨Z1349,(R (R Z6994 u34 34) u98 98),Z1349,Z1349⟩,(R u112 Z2385 112),Z3460,Z5707⟩⟩,⟨⟨⟨Z483,(R Z6198 u99 99),Z483,Z483⟩,⟨(R u96 Z1605 96),Z7511,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2758 u53 53),Z3860⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6486,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1978,(R (R (R Z7734 u34 34) u98 98) u99 99),Z1978,Z1978⟩,Z3006,Z5225⟩,⟨⟨(R u71 Z1188 71),Z6700,(R u71 Z1188 71),(R u71 Z1188 71)⟩,(R Z2236 u99 99),Z3236,Z5540⟩,⟨⟨Z1390,(R Z7185 u75 75),Z1390,Z1390⟩,(R u112 Z2432 112),Z3542,Z5766⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5828,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1471,(R Z7278 u116 116),Z1471,Z1471⟩,(R u112 Z2485 112),Z3663⟩,⟨⟨(R (R Z612 u68 68) u75 75),(R Z6292 u75 75),(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1654 96),(R (R Z7569 u83 83) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2831,Z4736⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R Z6545 u34 34) u98 98) u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2050 48),(R (R (R Z7754 u34 34) u98 98) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z5336⟩,⟨⟨(R Z1275 u17 17),(R (R (R (R Z6842 u34 34) u68 68) u98 98) u116 116),(R Z1275 u17 17),(R Z1275 u17 17)⟩,Z2301,Z3323,Z5582⟩⟩,⟨⟨⟨Z289,(R Z5918 u99 99),Z289,Z289⟩,⟨(R u77 Z1512 77),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u50 Z2640 50),Z3710⟩,⟨⟨(R u77 Z702 77),(R (R (R Z6411 u34 34) u83 83) u98 98),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116),(R Z7624 u83 83),(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u99 99) u116 116)⟩,(R u113 Z2924 113),Z5053⟩,⟨⟨Z1121,(R Z6592 u99 99),Z1121,Z1121⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7775 u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3147,Z5377⟩,⟨⟨Z1333,(R (R Z6949 u34 34) u98 98),Z1333,Z1333⟩,(R u77 Z2341 77),Z3395,Z5685⟩⟩,⟨⟨⟨(R u71 Z382 71),Z6054,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1577 32),(R Z7381 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2724 113),Z3827⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6456 u34 34) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1950 u34 34),Z7686,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2965,Z5166⟩,⟨⟨Z1142,Z6652,Z1142,Z1142⟩,(R Z2187 u98 98),Z3192,Z5413⟩,⟨⟨Z1354,(R (R Z6998 u34 34) u98 98),Z1354,Z1354⟩,(R u112 Z2390 112),Z3467,Z5724⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6244 u75 75) u83 83),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1627 32),(R (R Z7524 u34 34) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2781 u114 114),Z3868⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6498 u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1994,(R (R (R Z7738 u34 34) u98 98) u99 99),Z1994,Z1994⟩,(R (R Z3025 u51 51) u57 57),Z5252⟩,⟨⟨Z1201,(R Z6720 u68 68),Z1201,Z1201⟩,(R (R Z2241 u75 75) u99 99),Z3252,Z5548⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z7228 u34 34) u98 98),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u112 Z2437 112),Z3560,Z5777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1432 32),(R (R Z7250 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2474 112),Z3613⟩,⟨⟨Z518,(R (R Z6258 u75 75) u99 99),Z518,Z518⟩,⟨(R u96 Z1643 96),(R (R Z7529 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2787,Z3875⟩,⟨⟨Z997,Z6516,Z997,Z997⟩,⟨Z2017,(R (R Z7743 u34 34) u98 98),Z2017,Z2017⟩,Z3034,Z5290⟩,⟨⟨(R u96 Z1229 96),(R (R Z6758 u68 68) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2261 48),(R u48 (R u32 Z3280 32) 48),Z5562⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5837,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u77 Z1498 77),Z7291,(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3672⟩,⟨⟨(R u77 Z654 77),(R Z6380 u116 116),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1770,(R (R (R Z7590 u34 34) u83 83) u98 98),Z1770,Z1770⟩,Z2837,Z4875⟩,⟨⟨Z1077,(R (R Z6552 u34 34) u98 98),Z1077,Z1077⟩,⟨(R u112 Z2071 112),(R (R Z7759 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5352⟩,⟨⟨Z1281,(R (R (R Z6847 u34 34) u68 68) u98 98),Z1281,Z1281⟩,Z2329,Z3331,Z5657⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z5989 u34 34) u68 68) u98 98),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2645,Z3758⟩,⟨⟨Z724,(R Z6420 u83 83),Z724,Z724⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7645 u34 34) u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2934 113),Z5071⟩,⟨⟨Z1127,(R Z6608 u116 116),Z1127,Z1127⟩,⟨(R Z2162 u34 34),(R Z7818 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3155,Z5389⟩,⟨⟨Z1339,(R Z6963 u83 83),Z1339,Z1339⟩,(R u48 Z2361 48),Z3427,Z5696⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6074,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1582 32),(R (R Z7492 u83 83) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u50 Z2746 50),Z3832⟩,⟨⟨(R u50 Z899 50),Z6466,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1960,(R (R Z7692 u34 34) u98 98),Z1960,Z1960⟩,Z2991,Z5181⟩,⟨⟨Z1147,(R Z6672 u116 116),Z1147,Z1147⟩,Z2204,Z3210,Z5526⟩,⟨⟨Z1362,Z7009,Z1362,Z1362⟩,(R u48 Z2409 48),Z3506,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1450 96),(R (R Z7254 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2478 112),Z3620⟩,⟨⟨(R Z534 u3 3),(R Z6268 u75 75),(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u96 Z1647 96),(R Z7538 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2807,Z3880⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6532,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R Z2024 u99 99),(R (R Z7747 u34 34) u98 98),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3044,Z5301⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2280 112),(R u112 (R u96 Z3306 96) 112),Z5571⟩⟩,⟨⟨⟨Z260,Z5857,Z260,Z260⟩,⟨(R u77 Z1504 77),(R Z7316 u75 75),(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u50 (R u49 Z2527 49) 50),Z3688⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6400,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1818,(R (R (R Z7594 u34 34) u83 83) u98 98),Z1818,Z1818⟩,Z2864,Z4940⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z6564 u34 34) u98 98),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z7763 u34 34) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3121,Z5360⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6871 u68 68) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u77 Z2334 77),Z3339,Z5661⟩⟩,⟨⟨⟨(R u71 (R u67 Z343 67) 71),(R (R Z5996 u68 68) u99 99),(R u71 (R u67 Z343 67) 71),(R u71 (R u67 Z343 67) 71)⟩,⟨(R u96 Z1557 96),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2708 113),Z3783⟩,⟨⟨(R u77 (R u71 Z765 71) 77),(R Z6436 u83 83),(R u77 (R u71 Z765 71) 77),(R u77 (R u71 Z765 71) 77)⟩,⟨Z1899,(R (R Z7649 u34 34) u98 98),Z1899,Z1899⟩,Z2946,Z5113⟩,⟨⟨Z1133,Z6622,Z1133,Z1133⟩,⟨Z2169,Z7824,Z2169,Z2169⟩,Z3163,Z5402⟩,⟨⟨Z1343,(R (R Z6982 u34 34) u98 98),Z1343,Z1343⟩,(R u112 Z2376 112),Z3452,Z5703⟩⟩,⟨⟨⟨Z459,(R Z6184 u83 83),Z459,Z459⟩,⟨(R u96 Z1602 96),(R (R Z7502 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u50 Z2751 50),Z3856⟩,⟨⟨Z920,Z6476,Z920,Z920⟩,⟨(R Z1972 u98 98),(R (R Z7696 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2997 u114 114),Z5198⟩,⟨⟨Z1161,Z6688,Z1161,Z1161⟩,Z2214,Z3228,Z5537⟩,⟨⟨Z1376,(R (R (R Z7178 u34 34) u75 75) u98 98),Z1376,Z1376⟩,(R u112 Z2429 112),Z3524,Z5751⟩⟩⟩,⟨⟨⟨⟨Z157,Z5825,Z157,Z157⟩,⟨(R u96 Z1457 96),Z7265,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2482 112),Z3647⟩,⟨⟨Z567,(R Z6280 u75 75),Z567,Z567⟩,⟨(R u96 Z1651 96),(R Z7553 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2818,Z3884⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R (R Z6538 u34 34) u98 98),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u48 Z2038 48),(R (R Z7751 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3048,Z5330⟩,⟨⟨Z1250,(R (R (R (R Z6839 u34 34) u68 68) u98 98) u99 99),Z1250,Z1250⟩,Z2292,Z3319,Z5576⟩⟩,⟨⟨⟨Z268,Z5870,Z268,Z268⟩,⟨(R u77 Z1509 77),(R (R (R Z7326 u75 75) u83 83) u116 116),(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R u113 Z2612 113),Z3704⟩,⟨⟨(R Z694 u13 13),(R Z6408 u83 83),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R Z7616 u83 83),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,(R Z2891 u116 116),Z4969⟩,⟨⟨Z1102,(R (R Z6580 u99 99) u116 116),Z1102,Z1102⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7767 u34 34) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3134,Z5370⟩,⟨⟨Z1315,(R Z6911 u116 116),Z1315,Z1315⟩,Z2338,Z3359,Z5681⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z6016 u68 68),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u96 Z1561 96),(R Z7370 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2718 113),Z3824⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6448 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7654 u99 99) u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u50 Z2960 50),Z5136⟩,⟨⟨Z1139,(R Z6632 u116 116),Z1139,Z1139⟩,(R Z2183 u98 98),Z3182,Z5407⟩,⟨⟨Z1350,(R (R (R Z6995 u34 34) u98 98) u116 116),Z1350,Z1350⟩,(R u112 Z2386 112),Z3462,Z5713⟩⟩,⟨⟨⟨Z484,Z6220,Z484,Z484⟩,⟨(R u96 Z1606 96),(R (R Z7512 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2770,Z3861⟩,⟨⟨Z941,Z6488,Z941,Z941⟩,⟨Z1983,(R (R (R (R Z7735 u34 34) u98 98) u99 99) u116 116),Z1983,Z1983⟩,Z3009,Z5233⟩,⟨⟨(R u71 Z1190 71),Z6704,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R (R Z2237 u75 75) u99 99),Z3248,Z5541⟩,⟨⟨Z1399,(R (R Z7205 u34 34) u98 98),Z1399,Z1399⟩,(R u112 Z2433 112),Z3555,Z5767⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z5831,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1477,(R Z7279 u116 116),Z1477,Z1477⟩,(R u112 Z2487 112),Z3665⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R Z6352 u83 83),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1655 96),(R Z7570 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2833,Z4756⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R (R Z6546 u34 34) u98 98) u116 116),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R (R (R Z7755 u34 34) u98 98) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z5337⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R (R (R Z6843 u34 34) u68 68) u98 98),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,Z2312,Z3325,Z5585⟩⟩,⟨⟨⟨Z293,Z5938,Z293,Z293⟩,⟨Z1514,(R Z7346 u75 75),Z1514,Z1514⟩,(R u50 Z2641 50),Z3715⟩,⟨⟨(R u77 Z703 77),(R (R (R Z6412 u34 34) u83 83) u98 98),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R Z7633 u34 34) u98 98),(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,(R u113 Z2927 113),Z5058⟩,⟨⟨Z1122,(R Z6596 u99 99),Z1122,Z1122⟩,⟨Z2136,(R Z7781 u99 99),Z2136,Z2136⟩,Z3150,Z5378⟩,⟨⟨Z1335,Z6951,Z1335,Z1335⟩,Z2342,Z3412,Z5691⟩⟩,⟨⟨⟨(R u71 Z383 71),Z6058,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1578 32),(R (R Z7384 u75 75) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2725 113),Z3828⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6458 u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1953,(R (R (R Z7688 u34 34) u98 98) u99 99),Z1953,Z1953⟩,(R u50 Z2966 50),Z5170⟩,⟨⟨Z1143,(R Z6656 u116 116),Z1143,Z1143⟩,(R Z2188 u98 98),Z3193,Z5414⟩,⟨⟨Z1355,(R (R Z6999 u34 34) u98 98),Z1355,Z1355⟩,(R u48 Z2405 48),Z3500,Z5728⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R Z6246 u75 75),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1629 32),(R (R (R Z7525 u34 34) u98 98) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2782 u114 114),Z3869⟩,⟨⟨Z989,(R Z6500 u99 99),Z989,Z989⟩,⟨(R Z2001 u7 7),(R (R (R Z7739 u34 34) u98 98) u99 99),(R Z2001 u7 7),(R Z2001 u7 7)⟩,Z3026,Z5256⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2243 48),Z3260,Z5550⟩,⟨⟨(R u32 Z1414 32),(R Z7232 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2465 48),Z3561,Z5783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5788,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u96 Z1440 96),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2475 112),Z3615⟩,⟨⟨Z519,(R (R Z6260 u75 75) u99 99),Z519,Z519⟩,⟨(R u96 Z1644 96),(R (R Z7530 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2795,Z3876⟩,⟨⟨Z999,Z6520,Z999,Z999⟩,⟨(R u71 Z2018 71),(R (R Z7744 u34 34) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3035,Z5292⟩,⟨⟨(R u96 Z1232 96),(R Z6761 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2269 112),(R u48 (R u32 Z3283 32) 48),Z5563⟩⟩,⟨⟨⟨Z247,Z5841,Z247,Z247⟩,⟨Z1499,(R (R (R Z7310 u34 34) u75 75) u98 98),Z1499,Z1499⟩,(R u50 (R u49 Z2523 49) 50),Z3677⟩,⟨⟨(R u77 Z660 77),Z6384,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R (R Z7591 u34 34) u83 83) u98 98) u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2838,Z4889⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6554 u34 34) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z7760 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z5353⟩,⟨⟨Z1284,(R (R Z6849 u68 68) u99 99),Z1284,Z1284⟩,(R u77 Z2330 77),Z3333,Z5658⟩⟩,⟨⟨⟨(R u71 (R u67 Z331 67) 71),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u71 (R u67 Z331 67) 71),(R u71 (R u67 Z331 67) 71)⟩,⟨(R u96 Z1546 96),(R (R (R Z7357 u34 34) u75 75) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2646,Z3759⟩,⟨⟨(R (R Z748 u7 7) u13 13),(R Z6424 u83 83),(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7646 u34 34) u98 98) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2936 113),Z5072⟩,⟨⟨Z1128,Z6610,Z1128,Z1128⟩,⟨Z2165,(R Z7819 u116 116),Z2165,Z2165⟩,Z3156,Z5393⟩,⟨⟨Z1340,(R (R Z6965 u83 83) u116 116),Z1340,Z1340⟩,(R u48 Z2362 48),Z3428,Z5699⟩⟩,⟨⟨⟨(R u1 Z420 1),Z6076,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1599 96),(R (R Z7495 u83 83) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u50 Z2747 50),Z3852⟩,⟨⟨(R u50 Z901 50),(R Z6470 u116 116),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1966,(R (R Z7693 u34 34) u98 98),Z1966,Z1966⟩,(R Z2993 u114 114),Z5182⟩,⟨⟨Z1148,Z6676,Z1148,Z1148⟩,Z2205,Z3211,Z5529⟩,⟨⟨Z1371,Z7013,Z1371,Z1371⟩,(R u48 Z2410 48),Z3519,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5815,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1451 96),(R (R Z7255 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2479 112),Z3642⟩,⟨⟨(R Z536 u3 3),(R (R Z6270 u75 75) u116 116),(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u96 Z1648 96),(R Z7540 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2809 u51 51) u53 53),Z3881⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z6533 u34 34) u98 98) u99 99),(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨Z2030,(R (R (R Z7748 u34 34) u98 98) u116 116),Z2030,Z2030⟩,Z3045,Z5302⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z6808 u34 34) u68 68) u83 83) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2281 112),(R u112 (R u96 Z3309 96) 112),Z5573⟩⟩,⟨⟨⟨Z262,Z5861,Z262,Z262⟩,⟨Z1505,(R Z7317 u75 75),Z1505,Z1505⟩,(R u50 (R u49 Z2529 49) 50),Z3699⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R Z6402 u83 83),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1826,(R (R (R Z7595 u34 34) u83 83) u98 98),Z1826,Z1826⟩,Z2865,Z4942⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z6568 u34 34) u98 98),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7764 u34 34) u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R (R Z3127 u53 53) u57 57),Z5361⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6906,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2335,Z3351,Z5668⟩⟩,⟨⟨⟨(R u71 (R u67 Z344 67) 71),(R Z5998 u68 68),(R u71 (R u67 Z344 67) 71),(R u71 (R u67 Z344 67) 71)⟩,⟨(R u96 Z1558 96),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2712 113),Z3817⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6440 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7650 u34 34) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u50 Z2957 50),Z5129⟩,⟨⟨Z1134,Z6624,Z1134,Z1134⟩,Z2172,Z3168,Z5404⟩,⟨⟨Z1347,(R (R (R Z6992 u34 34) u98 98) u99 99),Z1347,Z1347⟩,(R u112 Z2377 112),Z3455,Z5704⟩⟩,⟨⟨⟨Z475,Z6186,Z475,Z475⟩,⟨(R u96 Z1603 96),(R Z7503 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u50 Z2753 50),Z3857⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6480,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1976 u98 98),(R (R Z7699 u99 99) u116 116),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2999,Z5202⟩,⟨⟨(R Z1172 u7 7),Z6692,(R Z1172 u7 7),(R Z1172 u7 7)⟩,Z2218,Z3234,Z5538⟩,⟨⟨Z1380,(R Z7180 u75 75),Z1380,Z1380⟩,(R u112 Z2430 112),Z3525,Z5760⟩⟩⟩,⟨⟨⟨⟨Z158,Z5826,Z158,Z158⟩,⟨(R u96 Z1458 96),(R Z7272 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2483 112),Z3649⟩,⟨⟨Z580,(R Z6286 u75 75),Z580,Z580⟩,⟨(R u96 Z1652 96),Z7557,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2820,Z3885⟩,⟨⟨Z1042,(R (R Z6540 u34 34) u98 98),Z1042,Z1042⟩,⟨(R u48 Z2041 48),(R (R Z7752 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3050,Z5334⟩,⟨⟨Z1254,(R (R (R Z6840 u34 34) u68 68) u98 98),Z1254,Z1254⟩,Z2295,Z3320,Z5579⟩⟩,⟨⟨⟨Z272,Z5871,Z272,Z272⟩,⟨Z1510,(R (R Z7329 u75 75) u83 83),Z1510,Z1510⟩,(R (R (R Z2626 u83 83) u99 99) u116 116),Z3706⟩,⟨⟨(R Z695 u13 13),(R (R (R Z6409 u34 34) u83 83) u98 98),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R Z7618 u83 83) u116 116),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,(R Z2892 u116 116),Z4996⟩,⟨⟨Z1103,(R Z6584 u99 99),Z1103,Z1103⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7768 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3135,Z5374⟩,⟨⟨Z1316,Z6914,Z1316,Z1316⟩,(R u77 Z2339 77),Z3372,Z5683⟩⟩,⟨⟨⟨Z366,(R Z6038 u75 75),Z366,Z366⟩,⟨(R u32 Z1575 32),(R (R Z7377 u75 75) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2719 113),Z3825⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6450,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1924,Z7660,Z1924,Z1924⟩,(R u50 Z2963 50),Z5151⟩,⟨⟨Z1140,Z6640,Z1140,Z1140⟩,(R Z2184 u98 98),Z3184,Z5408⟩,⟨⟨Z1351,(R (R Z6996 u34 34) u98 98),Z1351,Z1351⟩,(R u112 Z2387 112),Z3463,Z5714⟩⟩,⟨⟨⟨Z501,(R Z6240 u75 75),Z501,Z501⟩,⟨(R u96 Z1607 96),(R (R (R Z7522 u34 34) u98 98) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2775,Z3864⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6494 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1988,(R (R (R Z7736 u34 34) u98 98) u99 99),Z1988,Z1988⟩,Z3018,Z5248⟩,⟨⟨(R u71 Z1194 71),Z6708,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R (R Z2239 u75 75) u99 99),Z3249,Z5543⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z7211,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,(R u112 Z2434 112),Z3557,Z5775⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5832,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1484,(R Z7280 u116 116),Z1484,Z1484⟩,(R u113 Z2511 113),Z3666⟩,⟨⟨(R Z617 u68 68),Z6360,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1656 96),(R (R (R Z7578 u34 34) u83 83) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2834,Z4769⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R (R Z6548 u34 34) u98 98) u116 116),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2064 112),(R (R (R Z7756 u34 34) u98 98) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3081,Z5338⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R (R (R Z6844 u34 34) u68 68) u98 98),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,Z2326,Z3326,Z5615⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5980 u68 68) u83 83),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R (R (R (R Z7353 u34 34) u75 75) u98 98) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 Z2642 50),Z3719⟩,⟨⟨(R u77 Z704 77),(R (R Z6414 u83 83) u99 99),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z7635,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,(R u113 Z2928 113),Z5061⟩,⟨⟨Z1124,(R Z6600 u99 99),Z1124,Z1124⟩,⟨Z2140,(R (R Z7784 u99 99) u116 116),Z2140,Z2140⟩,Z3152,Z5379⟩,⟨⟨Z1336,Z6958,Z1336,Z1336⟩,(R u48 Z2349 48),Z3417,Z5693⟩⟩,⟨⟨⟨(R Z405 u68 68),(R (R Z6062 u34 34) u98 98),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1579 32),(R Z7489 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2726 113),Z3829⟩,⟨⟨Z883,(R Z6460 u99 99),Z883,Z883⟩,⟨Z1954,(R (R Z7689 u34 34) u98 98),Z1954,Z1954⟩,Z2978,Z5172⟩,⟨⟨Z1144,(R Z6660 u116 116),Z1144,Z1144⟩,Z2189,Z3206,Z5415⟩,⟨⟨Z1356,(R (R Z7000 u34 34) u98 98),Z1356,Z1356⟩,(R u48 Z2406 48),Z3501,Z5731⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z6248 u75 75),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1633 32),(R (R Z7526 u34 34) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2783 u114 114),Z3870⟩,⟨⟨Z990,Z6502,Z990,Z990⟩,⟨(R Z2002 u7 7),(R (R (R Z7740 u34 34) u98 98) u99 99),(R Z2002 u7 7),(R Z2002 u7 7)⟩,Z3030,Z5271⟩,⟨⟨(R u32 Z1210 32),(R Z6753 u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2253 48),Z3262,Z5558⟩,⟨⟨(R u32 Z1418 32),(R (R Z7238 u34 34) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2471 48),Z3564,Z5784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20006 ok20006)
