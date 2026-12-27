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
private def s12504 : Store4 := (node (node (node (node (node (lf 90117) (lf 1459212463857270788) (lf 3195187) (lf 111062620389426)) (node (lf 5570453523) (lf 119861130461395) (lf 6272523563778688778248) (lf 5570453523)) (node (lf 828759099802173576) (lf 14832853149) (lf 7748308127873434304524) (lf 828759099802173576)) (node (lf 1499191) (lf 136355683926196) (lf 7748434233061047418900) (lf 1499191))) (node (node (lf 1630351) (lf 1486237360156401674) (lf 3227975) (lf 137452242026566)) (node (lf 10671562903) (lf 65426781003847) (lf 81372987424776) (lf 10671562903)) (node (lf 1351112876781576204) (lf 14966972575) (lf 130851279847436) (lf 1351112876781576204)) (node (lf 12416524441) (lf 9372081034554964132026) (lf 130851816718356) (lf 12416524441))) (node (node (lf 5033517067) (lf 44535523139655) (lf 3408225) (lf 2048122)) (node (lf 14631256220) (lf 5973401685) (lf 97865662087176) (lf 14631256220)) (node (lf 105015105904783) (lf 16040911047) (lf 93468018163726) (lf 105015105904783)) (node (lf 16845856939) (lf 3219847) (lf 115458787917846) (lf 16845856939))) (node (node (lf 10671497359) (lf 5436465229) (lf 3244411) (lf 10671497359)) (node (lf 1368103) (lf 138003542139091) (lf 6272532573176966791180) (lf 1368103)) (node (lf 1378133375302656018) (lf 9372026984762366017710) (lf 135249460641806) (lf 1378133375302656018)) (node (lf 12819292319) (lf 3277079) (lf 7748434245155675324458) (lf 12819292319)))) (node (node (node (lf 872488965) (lf 179226167328839) (lf 3326259) (lf 9076743938051301589042)) (node (lf 46732801155093) (lf 1744981) (lf 76974940848136) (lf 46732801155093)) (node (lf 1342104577746755594) (lf 16980353229) (lf 7453250294686092181516) (lf 1342104577746755594)) (node (lf 65424633258023) (lf 1684412239320891446) (lf 7748524305053594992660) (lf 65424633258023))) (node (node (lf 891803995751956616) (lf 128657491853515) (lf 3195211) (lf 115462277578826)) (node (lf 13745439023113) (lf 119311441748167) (lf 6272568599774962565128) (lf 13745439023113)) (node (lf 11879686285) (lf 1827037) (lf 135249326424076) (lf 11879686285)) (node (lf 34638576115755) (lf 2089087) (lf 7453250300183650320406) (lf 34638576115755))) (node (node (lf 112711552868493) (lf 61028197523471) (lf 3244399) (lf 137454926381166)) (node (lf 14832345229) (lf 14564384921) (lf 9224281838754483224584) (lf 14832345229)) (node (lf 3288719405) (lf 15503777959) (lf 97866064740366) (lf 3288719405)) (node (lf 12685107373) (lf 3293443) (lf 130851950936086) (lf 12685107373))) (node (node (lf 9346855575561) (lf 14027432137) (lf 6420151563962208682000) (lf 9346855575561)) (node (lf 161631833538599) (lf 14967070923) (lf 9224011624975863758860) (lf 161631833538599)) (node (lf 133053390684339) (lf 16175186096) (lf 6567716511551922028564) (lf 133053390684339)) (node (lf 9371806279240076607646) (lf 3490079) (lf 108863060230186) (lf 9371806279240076607646)))) (node (node (node (lf 106501) (lf 4899528713) (lf 3408193) (lf 130853829984306)) (node (lf 117110136348821) (lf 14564368595) (lf 5460875831733246869512) (lf 117110136348821)) (node (lf 129205167038635) (lf 6376087583) (lf 9224173754562449391628) (lf 129205167038635)) (node (lf 9076626847213796245654) (lf 2039929) (lf 9224263830953043476500) (lf 9076626847213796245654))) (node (node (lf 9740205152083657170948) (lf 5436448781) (lf 3195219) (lf 1720402)) (node (lf 101715094462613) (lf 135804116164807) (lf 9076473698983914684424) (lf 101715094462613)) (node (lf 26941189349415) (lf 1810641) (lf 81373390077966) (lf 26941189349415)) (node (lf 12685107371) (lf 140204310388927) (lf 9076563778673043652630) (lf 12685107371))) (node (node (lf 112161730035853) (lf 122609439695047) (lf 3211639) (lf 112161730035853)) (node (lf 10671546511) (lf 14564270233) (lf 130851011411976) (lf 10671546511)) (node (lf 16174686383) (lf 16040943787) (lf 111060204470286) (lf 16174686383)) (node (lf 16980091053) (lf 3547567) (lf 135249997512726) (lf 16980091053))) (node (node (lf 936845489248256140) (lf 1728595) (lf 7600770210677578252312) (lf 936845489248256140)) (node (lf 1384489) (lf 16846119123) (lf 7748299120674179547148) (lf 1384489)) (node (lf 1387141674337476628) (lf 1990867) (lf 8781325800401094754324) (lf 1387141674337476628)) (node (lf 1515697) (lf 3260711) (lf 115460130095146) (lf 1515697)))) (node (node (node (lf 1368201) (lf 118760746303624) (lf 3178821) (lf 115462009143366)) (node (lf 116560313417877) (lf 1761367) (lf 78074452492296) (lf 116560313417877)) (node (lf 128655344124075) (lf 14967070879) (lf 111060070252556) (lf 128655344124075)) (node (lf 12416639157) (lf 136905708208312) (lf 115458653700116) (lf 12416639157))) (node (node (lf 2885787659) (lf 114362968260748) (lf 3424597) (lf 130855977467986)) (node (lf 12550660253) (lf 9076798002144061571222) (lf 93467615510536) (lf 12550660253)) (node (lf 61026049777679) (lf 1990887) (lf 82472901722126) (lf 61026049777679)) (node (lf 12819325099) (lf 1148555360443547838) (lf 108861718052886) (lf 12819325099))) (node (node (lf 25840603750411) (lf 131405532717199) (lf 3449251) (lf 25840603750411)) (node (lf 12148121769) (lf 67626206978131) (lf 135249057988616) (lf 12148121769)) (node (lf 11879653521) (lf 1648386740367253550) (lf 130851414065166) (lf 11879653521)) (node (lf 12819325103) (lf 3293455) (lf 97867675353126) (lf 12819325103))) (node (node (lf 3422724115) (lf 1522266157712302098) (lf 5239505895649074839560) (lf 3422724115)) (node (lf 12416524455) (lf 6241869901) (lf 9076464693983683182604) (lf 12416524455)) (node (lf 1515701) (lf 16846315731) (lf 7748398204264028389396) (lf 1515701)) (node (lf 598021) (lf 3244331) (lf 135251339690026) (lf 598021))))) (node (node (node (node (lf 155653) (lf 47834058006599) (lf 3227955) (lf 111062620389426)) (node (lf 1220629) (lf 133055269994707) (lf 6567671468958578475016) (lf 1220629)) (node (lf 32438747488267) (lf 14832804045) (lf 82472767504396) (lf 32438747488267)) (node (lf 31339772796967) (lf 138554707181748) (lf 97866467393556) (lf 31339772796967))) (node (node (lf 1368215) (lf 1486237360290619402) (lf 3260743) (lf 130855172161606)) (node (lf 14429659287) (lf 47834326425623) (lf 81372987424776) (lf 14429659287)) (node (lf 11879686315) (lf 17114587295) (lf 135249326424076) (lf 11879686315)) (node (lf 16711622825) (lf 9298289549712696230074) (lf 135249863294996) (lf 16711622825))) (node (node (lf 42334217707533) (lf 61028197556295) (lf 3440993) (lf 135255903092846)) (node (lf 14631256222) (lf 8120901657) (lf 97865662087176) (lf 14631256222)) (node (lf 131404458746027) (lf 16040911015) (lf 93468018163726) (lf 131404458746027)) (node (lf 9224227824150620029098) (lf 3227907) (lf 115458787917846) (lf 9224227824150620029098))) (node (node (lf 13892837519) (lf 7583965263) (lf 3416479) (lf 13892837519)) (node (lf 30239724216359) (lf 138003542139083) (lf 7453124193896525578252) (lf 30239724216359)) (node (lf 1378133375436873746) (lf 8855513644349823500462) (lf 137448483930126) (lf 1378133375436873746)) (node (lf 12819226783) (lf 3293463) (lf 97867943788586) (lf 12819226783)))) (node (node (node (lf 1409359877) (lf 14430101703) (lf 3391797) (lf 1458226)) (node (lf 46732801122309) (lf 6241820755) (lf 8781280757807751200776) (lf 46732801122309)) (node (lf 1342104577880973322) (lf 14832738461) (lf 93467883945996) (lf 1342104577880973322)) (node (lf 65424633258007) (lf 1684415537855774774) (lf 108861583835156) (lf 65424633258007))) (node (node (lf 1122313) (lf 128657491869899) (lf 3244363) (lf 1654858)) (node (lf 31337759301653) (lf 135804250415315) (lf 7453160220494521352200) (lf 31337759301653)) (node (lf 12684992653) (lf 1827033) (lf 137448349712396) (lf 12684992653)) (node (lf 67624193450027) (lf 69827243729007) (lf 93468555034646) (lf 67624193450027))) (node (node (lf 94568470151309) (lf 114912858300615) (lf 3285391) (lf 94568470151309)) (node (lf 990895282651824268) (lf 14564368585) (lf 115457848393736) (lf 990895282651824268)) (node (lf 3288719401) (lf 1108016365720617126) (lf 8781451897892126474254) (lf 3288719401)) (node (lf 12685107357) (lf 3318163) (lf 135249997512726) (lf 12685107357))) (node (node (lf 97316511015053) (lf 16174948557) (lf 7600743184681767469072) (lf 97316511015053)) (node (lf 11745435815) (lf 16846151899) (lf 5534689831825006821388) (lf 11745435815)) (node (lf 1482805) (lf 16174940336) (lf 7305586274501646270484) (lf 1482805)) (node (lf 1441185969646010416) (lf 3522847) (lf 111062083518506) (lf 1441185969646010416)))) (node (node (node (lf 172037) (lf 5436416009) (lf 3506497) (lf 135251876560946)) (node (lf 98966516727957) (lf 14832804051) (lf 5534662808028219293704) (lf 98966516727957)) (node (lf 102266259734699) (lf 8523603999) (lf 108861046964236) (lf 102266259734699)) (node (lf 9076653868811560468630) (lf 206716306915384) (lf 111060607123476) (lf 9076653868811560468630))) (node (node (lf 10268844169) (lf 114912724082829) (lf 3277139) (lf 130855977467986)) (node (lf 119307280507029) (lf 118211661586583) (lf 91268592222216) (lf 119307280507029)) (node (lf 25841409253391) (lf 1777873) (lf 8781316789903305113614) (lf 25841409253391)) (node (lf 138001394393259) (lf 140204310257855) (lf 7748434234160559046678) (lf 138001394393259))) (node (node (lf 25840603766799) (lf 131405532717255) (lf 3252619) (lf 25840603766799)) (node (lf 12819095703) (lf 16711884953) (lf 135249057988616) (lf 12819095703)) (node (lf 11879686313) (lf 16846250187) (lf 115458251046926) (lf 11879686313)) (node (lf 4228341791) (lf 3211529) (lf 137449020801046) (lf 4228341791))) (node (node (lf 936845489248256136) (lf 50033618231379) (lf 7600842268271616311320) (lf 936845489248256136)) (node (lf 26940786663433) (lf 16846119115) (lf 81373255860236) (lf 26940786663433)) (node (lf 12148170901) (lf 1990835) (lf 91269397528596) (lf 12148170901)) (node (lf 104466222612656) (lf 3309863) (lf 1392682) (lf 104466222612656)))) (node (node (node (lf 1630345) (lf 1663051) (lf 3342661) (lf 1622086)) (node (lf 1237015) (lf 48934106587207) (lf 5534689829625983565832) (lf 1237015)) (node (lf 1417261) (lf 14967038159) (lf 115458116829196) (lf 1417261)) (node (lf 12416639145) (lf 2056315) (lf 1212436) (lf 12416639145))) (node (node (lf 5033271307) (lf 120960038027404) (lf 3391835) (lf 135254024044626)) (node (lf 14698373277) (lf 9076770979996205891734) (lf 9224137723566407106568) (lf 14698373277)) (node (lf 97318524510351) (lf 1990891) (lf 8781325797102559870990) (lf 97318524510351)) (node (lf 138001528610987) (lf 1148553160883421374) (lf 108861718052886) (lf 138001528610987))) (node (node (lf 43433863667727) (lf 8781587041621250719886) (lf 3506553) (lf 43433863667727)) (node (lf 1409192) (lf 52232909905995) (lf 137448081276936) (lf 1409192)) (node (lf 1466419) (lf 1648386740299874350) (lf 135249460641806) (lf 1466419)) (node (lf 12819325087) (lf 3178773) (lf 108862791794726) (lf 12819325087))) (node (node (lf 5570207763) (lf 1522266157846519826) (lf 5460866824533992112136) (lf 5570207763)) (node (lf 11342766217) (lf 14832853205) (lf 9224038646573628030988) (lf 11342766217)) (node (lf 12685058197) (lf 16846315699) (lf 93468420816916) (lf 12685058197)) (node (lf 696397) (lf 3260715) (lf 7748524321546269409330) (lf 696397))))) (node (node (node (node (lf 155659) (lf 179225630408775) (lf 3277107) (lf 115460666966066)) (node (lf 29138736029701) (lf 133055538430163) (lf 7453115184498247565320) (lf 29138736029701)) (node (lf 1342104577880981547) (lf 16980353237) (lf 82472767504396) (lf 1342104577880981547)) (node (lf 34638307680295) (lf 138555109834932) (lf 97866467393556) (lf 34638307680295))) (node (node (lf 1630359) (lf 119860593524939) (lf 3293511) (lf 135253218738246)) (node (lf 963870386419859607) (lf 65426781003799) (lf 9076464691784659927048) (lf 963870386419859607)) (node (lf 12684992683) (lf 9371950412022486253726) (lf 137448349712396) (lf 12684992683)) (node (lf 1531963) (lf 9372076526007534436538) (lf 137448886583316) (lf 1531963))) (node (node (lf 42334217805837) (lf 43435743043599) (lf 3514795) (lf 137455463252086)) (node (lf 1286173) (lf 14564384981) (lf 9224173752363426136072) (lf 1286173)) (node (lf 131403384971407) (lf 16577781959) (lf 7748434229762512535566) (lf 131403384971407)) (node (lf 4094124085) (lf 3252619) (lf 8781596017478249103382) (lf 4094124085))) (node (node (lf 927837191354318991) (lf 14027448525) (lf 3539327) (lf 927837191354318991)) (node (lf 161631296618535) (lf 14832853195) (lf 78074720927756) (lf 161631296618535)) (node (lf 102266796671155) (lf 9372022478413690945710) (lf 9224480000436622770190) (lf 102266796671155)) (node (lf 17114325167) (lf 3326231) (lf 97867943788586) (lf 17114325167)))) (node (node (node (lf 73733) (lf 1035945575865450695) (lf 3506491) (lf 135251876560946)) (node (lf 83418980840614172431630340) (lf 5704933397) (lf 9076428662987640897544) (lf 83418980840614172431630340)) (node (lf 102816082665643) (lf 6376087639) (lf 7453286323483111211020) (lf 102816082665643)) (node (lf 65424633159703) (lf 9372063017957968363702) (lf 108861583835156) (lf 65424633159703))) (node (node (lf 40134926082057) (lf 1679437) (lf 3293515) (lf 130855440597066)) (node (lf 10330573028832560988180) (lf 122609976631495) (lf 82472499068936) (lf 10330573028832560988180)) (node (lf 846773498580123788) (lf 1827025) (lf 6272559595874242691086) (lf 846773498580123788)) (node (lf 67623924949035) (lf 14093884496544902398014) (lf 93468555034646) (lf 67623924949035))) (node (node (lf 112160656195725) (lf 131405666967755) (lf 3309935) (lf 112160656195725)) (node (lf 1288081174635470870) (lf 16711885013) (lf 115457848393736) (lf 1288081174635470870)) (node (lf 11879702701) (lf 16846282987) (lf 108861181181966) (lf 11879702701)) (node (lf 12685058205) (lf 3326211) (lf 137449020801046) (lf 12685058205))) (node (node (lf 114908697059469) (lf 14027432081) (lf 9150512881256066826256) (lf 114908697059469)) (node (lf 12282306727) (lf 138003407855819) (lf 6567707499954620760076) (lf 12282306727)) (node (lf 31339638579221) (lf 2023667) (lf 82473304375316) (lf 31339638579221)) (node (lf 1564857) (lf 3211559) (lf 111062083518506) (lf 1564857)))) (node (node (node (lf 1171593) (lf 5973286921) (lf 3522881) (lf 137450899849266)) (node (lf 116558702772373) (lf 14295916693) (lf 7453124191697502322696) (lf 116558702772373)) (node (lf 128654538801323) (lf 14967070935) (lf 108861046964236) (lf 128654538801323)) (node (lf 3825639449) (lf 16712130777) (lf 111060607123476) (lf 3825639449))) (node (node (lf 11342651529) (lf 121509793849485) (lf 3293523) (lf 135254024044626)) (node (lf 972878684850667656) (lf 135804116164759) (lf 7453250292487068925960) (lf 972878684850667656)) (node (lf 61026049810471) (lf 122060556402896) (lf 6272568603073497448462) (lf 61026049810471)) (node (lf 16845873339) (lf 1148555360443678942) (lf 97866601611286) (lf 16845873339))) (node (node (lf 43432789811215) (lf 113813078204559) (lf 3277175) (lf 43432789811215)) (node (lf 12819095695) (lf 1794139) (lf 137448081276936) (lf 12819095695)) (node (lf 11879686289) (lf 16846250155) (lf 115458251046926) (lf 11879686289)) (node (lf 8523341855) (lf 3244301) (lf 9076870023447705403414) (lf 8523341855))) (node (node (lf 936845489248239752) (lf 1522266157846528083) (lf 9150512888952648220702) (lf 936845489248239752)) (node (lf 31338833174537) (lf 9224371956933029675210) (lf 81373255860236) (lf 31338833174537)) (node (lf 1482931) (lf 16846348531) (lf 6567806583544469602324) (lf 1482931)) (node (lf 630857) (lf 3326247) (lf 130853293113386) (lf 630857)))) (node (node (node (lf 1237135) (lf 50033081294923) (lf 3162439) (lf 130855172161606)) (node (lf 10256777044238889312274) (lf 48934106587159) (lf 6272559592575707807752) (lf 10256777044238889312274)) (node (lf 26941055131661) (lf 14967038111) (lf 8781596011980690964492) (lf 26941055131661)) (node (lf 12416622761) (lf 1702429936633724986) (lf 135249863294996) (lf 12416622761))) (node (node (lf 2885804043) (lf 120960239378572) (lf 3490139) (lf 1949806)) (node (lf 12483543196) (lf 9076798002144061472918) (lf 7453286321284087955464) (lf 12483543196)) (node (lf 131403519221931) (lf 16242262246) (lf 91268994875406) (lf 131403519221931)) (node (lf 16845889723) (lf 3162371) (lf 111060741341206) (lf 16845889723))) (node (node (lf 9961593105863934074890) (lf 8781650092566125265038) (lf 3187075) (lf 9961593105863934074890)) (node (lf 1474728) (lf 67626072694859) (lf 5460875833932270125068) (lf 1474728)) (node (lf 32439284441139) (lf 140203773255855) (lf 137448483930126) (lf 32439284441139)) (node (lf 17114325179) (lf 3277077) (lf 1359910) (lf 17114325179))) (node (node (lf 3422740499) (lf 120410953392339) (lf 5534653800828964536328) (lf 3422740499)) (node (lf 11879653513) (lf 14832853197) (lf 6272568601973985820684) (lf 11879653513)) (node (lf 1548469) (lf 16309182643) (lf 93468420816916) (lf 1548469)) (node (lf 630789) (lf 3309867) (lf 108863597101106) (lf 630789))))) (node (node (node (node (lf 141838208024580) (lf 179226167279687) (lf 3309875) (lf 8781596032871411892274)) (node (lf 46730922074117) (lf 133055538446547) (lf 76974940848136) (lf 46730922074117)) (node (lf 1342097980676988938) (lf 14832803997) (lf 9224047653772882788364) (lf 1342097980676988938)) (node (lf 30239992635415) (lf 2023543) (lf 9224173758960495902740) (lf 30239992635415))) (node (node (lf 1630375) (lf 128656686547147) (lf 3342663) (lf 137452242026566)) (node (lf 1253401) (lf 65426780905495) (lf 9224038644374604775432) (lf 1253401)) (node (lf 11611234445) (lf 1585318752055656528) (lf 130851279847436) (lf 11611234445)) (node (lf 33539064487979) (lf 139104999932092) (lf 91269531746326) (lf 33539064487979))) (node (node (lf 81000834017446539126980612) (lf 61028197556239) (lf 3539297) (lf 135255903092846)) (node (lf 10537312397) (lf 16711885015) (lf 108860778528776) (lf 10537312397)) (node (lf 8781505959783715618958) (lf 16577781927) (lf 97866064740366) (lf 8781505959783715618958)) (node (lf 12685107381) (lf 3260675) (lf 1228822) (lf 12685107381))) (node (node (lf 1187857) (lf 16174948559) (lf 5829855753602429288464) (lf 1187857)) (node (lf 161631833489447) (lf 138003676356811) (lf 78074720927756) (lf 161631833489447)) (node (lf 133053122248883) (lf 202317723467824) (lf 6272568606372032331796) (lf 133053122248883)) (node (lf 17114325151) (lf 3490073) (lf 108863060230186) (lf 17114325151)))) (node (node (node (lf 1409392645) (lf 1646665) (lf 3350935) (lf 137450899849266)) (node (lf 83418980840616371454885892) (lf 12544200349672429731860) (lf 9224002615577585745928) (lf 83418980840616371454885892)) (node (lf 129204361732267) (lf 6376087631) (lf 97865930522636) (lf 129204361732267)) (node (lf 135802505322663) (lf 9372058511608756486326) (lf 9076689878363098628116) (lf 135802505322663))) (node (node (lf 9740205152083120300036) (lf 5167996941) (lf 3342667) (lf 137452510462026)) (node (lf 84122774184073) (lf 135804653068499) (lf 82472499068936) (lf 84122774184073)) (node (lf 1433647) (lf 1810649) (lf 7305577264003856629774) (lf 1433647)) (node (lf 11585104751533025091626) (lf 140204578889967) (lf 8781415873493153955862) (lf 11585104751533025091626))) (node (node (lf 112161729937549) (lf 114912858300559) (lf 3539313) (lf 112161729937549)) (node (lf 1288081174635470862) (lf 14564368537) (lf 1114120) (lf 1288081174635470862)) (node (lf 11879702697) (lf 16040943819) (lf 108861181181966) (lf 11879702697)) (node (lf 12684992669) (lf 3350935) (lf 130851950936086) (lf 12684992669))) (node (node (lf 792713258540826760) (lf 8855378520966094717072) (lf 6420178589958019465240) (lf 792713258540826760)) (node (lf 1035927981531660455) (lf 14698569931) (lf 7453151215494289850380) (lf 1035927981531660455)) (node (lf 33538661834773) (lf 2056435) (lf 82473304375316) (lf 33538661834773)) (node (lf 1564849) (lf 3227943) (lf 115460130095146) (lf 1564849)))) (node (node (node (lf 1237129) (lf 114362699792520) (lf 3547567) (lf 111063962566726)) (node (lf 116560313385109) (lf 14564368533) (lf 78074452492296) (lf 116560313385109)) (node (lf 128655344107691) (lf 17114587355) (lf 111060070252556) (lf 128655344107691)) (node (lf 8120639513) (lf 16712130745) (lf 9224281845351552991252) (lf 8120639513))) (node (node (lf 1006739467) (lf 120960239378634) (lf 3342675) (lf 137453047332946)) (node (lf 972878684850651272) (lf 8191327264458147414166) (lf 93467615510536) (lf 972878684850651272)) (node (lf 61026049810447) (lf 1925351) (lf 82472901722126) (lf 61026049810447)) (node (lf 12819325107) (lf 1148555360443678910) (lf 97866601611286) (lf 12819325107))) (node (node (lf 43433863553039) (lf 122609439694991) (lf 3342711) (lf 43433863553039)) (node (lf 999903581552427150) (lf 51133398278219) (lf 130851011411976) (lf 999903581552427150)) (node (lf 16174686381) (lf 15772246187) (lf 1163278) (lf 16174686381)) (node (lf 12819325111) (lf 3244303) (lf 93469628776486) (lf 12819325111))) (node (node (lf 1543675923) (lf 1522263958689046546) (lf 7896125297933001785398) (lf 1543675923)) (node (lf 11879653543) (lf 6241869909) (lf 8781316788803793485836) (lf 11879653543)) (node (lf 12416622741) (lf 16577880275) (lf 7453250299084138692628) (lf 12416622741)) (node (lf 696393) (lf 3195179) (lf 135251339690026) (lf 696393)))) (node (node (node (lf 1368207) (lf 1486230763086635018) (lf 3211591) (lf 135253218738246)) (node (lf 10256777044239291965458) (lf 52232641470535) (lf 7453151213295266594824) (lf 10256777044239291965458)) (node (lf 33538124898317) (lf 17114587343) (lf 1146892) (lf 33538124898317)) (node (lf 12416622745) (lf 9372081034555501002938) (lf 137448886583316) (lf 12416622745))) (node (node (lf 5033287691) (lf 1695823) (lf 3318163) (lf 2015350)) (node (lf 14631026844) (lf 9076798001593970114710) (lf 7748434226463977652232) (lf 14631026844)) (node (lf 105015105904807) (lf 16577847527) (lf 7453250295785603809294) (lf 105015105904807)) (node (lf 12550824107) (lf 3195139) (lf 111060741341206) (lf 12550824107))) (node (node (lf 9961593105864873598986) (lf 8781650092016033906830) (lf 3219847) (lf 9961593105864873598986)) (node (lf 1474732) (lf 12765696389844770185290) (lf 5534662810227242549260) (lf 1474732)) (node (lf 1378131176279400466) (lf 9372026984762366017742) (lf 130851414065166) (lf 1378131176279400466)) (node (lf 12819292335) (lf 3211543) (lf 130853024677926) (lf 12819292335))) (node (node (lf 5570224147) (lf 1089990970954121427) (lf 6124949611188743929864) (lf 5570224147)) (node (lf 12416524425) (lf 16980353243) (lf 7453160222693544607756) (lf 12416524425)) (node (lf 1482901) (lf 138555110080692) (lf 7453286327881157722132) (lf 1482901)) (node (lf 696325) (lf 3391789) (lf 108863597101106) (lf 696325))))))
set_option maxRecDepth 524288 in
private def p12504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1aba231c3ab0715077e01e8462837f0d5c113407582aa01d20a2c351028a04620a6c22904ca08aa08bc1bf02e605940b4833b0d52045c06e814d03be049437c432386460ee2379c6ab05de0cec14346e9828204ec0f941c983ae037c0e480dc8cb309941bc86e906f2196437982848e270a3413c46af869e08aa336c2a50cd9075619f86ae819f0c4c0ea80ce8e23114c0b141978422065a15fc0bd0602032a15dc2bf06560aea387c32301ad1c36094812b03e51c2e151827685ff0bfc1d34701822e04640928123027e07ca375c127022a045c37587008e13049c11e4705865208f20eec1e503ba04621afc357033a037c06d8117038e1c120a8c35f06ca05441b54701824e1b541dd870101bd1c0e08b811501b6037c0ce81c70e051c060e387008e0f0d4408a470586ae1bec08a870383b21c060a781f28dff0c1c065419d81be067406d40ff81fe03721ddc1270daa067406f423b85ba09ea11cc23b066208e218fc31f07751bf617686588393066c0e446fb86ae045a0e4c153039207ca37cc19b03e51bde01e83cc8deb0f9421346f3858a0c6e18d83348de30bb411446ef830e01f41e480e685730b1c1cc427d858a09f415c46ed83a20e9a342c3750d091bae08a81d9022d1ba617e830305091b9e04c8095033e02d2372c2d50dc708fc11546e185aa1a1a082c45f02091b7e07880dc832f0a9c0c681968da30d5436846dd818e014236dc03d00b91b6606380988daf0bbc1144429848a10a433b46d5824e036a369c11b0d9d1ae607886b8843f010410f46d183820462023c037008d1b3e01c810687770d741dd41cf839e04b2165c2cb058a0832366c37905e20a12365c41f04091b261c883888d8f090c10f46bd81021af2207c67b02111036207840c8d8b0a64361c2f10cb11b06133836a8d7f062c03e816288bf046c22f46bd8312057a35dc26b06d513c603c84f08d7305ac06e46b781ba0e04078839101ce0e2435ac45507e102be05780968d6701fc152818d013d10fe03d843e8d2b0674080407184da01c2229c665078d064e03b84528323064c0f681908ceb0b5414c865986f20a1a32bc06b00950f661ec83fc8ca310cc13b43a1831a03a21cfc3a106760e7a1f4c137020d07ae1f481ea88e706240744471826603a2236c651020d03460d280d088c704cc083445f81e2036a22cc2450cae087a229c0a9001602741f083c688970f2c203815e888f10bc10f443f80160f320dac1b5087d11160bc86948887057c04486b0888309b4039443f837a07ca169c2d3012d0f560bd80de808f01a400483c307aa011a21ec34d06821a7221dc11b02d6037a21cc46d040d0f7e23983be8117031c06040878116021c0af83df0139105e122820880ab0154238421983420862207c44508790fa622283e8879b103c1e64409881e10221f2c40f07c90f8e21f83e2882b116421c441388c610ea1eec44b07b90f5622983d487a7117c1e9432788860c9a1dec441064d07ae20981ea800f0ef400343cd879a001a1dfc3bf000d097e0b1825f021110160f58327088e10521fdc1eb082e105212fc3fb0809001615082dd04be001433a425f85420b7432c425b84be0cb412d433d86e20cf2358c08104ed1abe1bb833c8d5b0de419e43c7878e001a23ac06900b911b6329840087b310fc1ec405388ea014c23643c38786001a355c2ef04551156225845487cf09141f346a9837e0462330c0e90793001c1e483f288930eac229844906b5196e09783c081a30344061441f800e107c22f83be88e7117c23943f587560d6a1f3c67901d10f5e14c82088727196c084405f80be001c33083d680e3055403842c38c9e041210cc0350169085e10b8333043102de0528017033e02da0f8c1f103da0d241a08146832f0fd407340ad832e0b0c05683e707250fae1b6833c87a30f441f546a786820d7a22dc0c701290f9e22d844507cd114622f84508d4b0fc4332815e8d4705fc049803501b91a8620c841c8cef00fc10f466d810219b2219c0070866112c1e343f587ea19dc103469f830e0f02237c2dd04f1072e0e5805783ae07ca02ac05700aa11ba34ec36f067911ce20f820688e311c40298472882310440f54667835a058a223c3d1088d0f7e33383de87ff118c1ff469b88be0f7a205c46308151a661ba833c8d2f05dc34ac0f901b91a460498691013119c633883de8d27068434843fb88960fea348c2cf01691a3e16880b487db19c41f644218d121082346c35706791a2e1a886848d13114c1eb468786ae08aa342c33f06791a0e1d7833f071d0f161eb83c507de0392230c45308c11a06093804a8cb7196c32e465f820e0fde32f83f68cff05fc06f43e188960f82212c43f084919f601e8133021519ee1fe83cb800e0f261e583c8885310a410243cf879e0fd233cc3f5041219de1e7842687830f04074467584f60824339c41f0ce3117c218442b88a610aa22ec18902c50f6e22e83da886b10fc21a466f889610ca336c27b02c619ae21a843f080d19a609c80e88ccf117c20043c187da0f0420081628ccb112c2024663800e10ac330c4530785197e32680e48cbb0104110465b87fa10b621f842c8cb3088c32bc2090853194c214441988ba106232ac3fd0215194e22f841e87f3114c1fc42b386760acc143465181d2193e1fb864d88be0fb2325c2430411) (ReplayFast.packedGroup 6 0xdc4142427186720cdc134c229050a0a1c181820d858a0c6a0ffc2d3070107e601d822f044106fe0e181db017d064601b876e82c71a2423a405980fe01640b1834f06ae0d4c0c881f904e209a20c8c00d030e008400d82cb0971058e0b181bf00b207e40ff87690419058e0df8059001a004c0c3807f0682094c0108163051608ac00d819105e60b2e24c8133078206b426d419183221272145c1bf02c601640108253001a00440c3807f0036120423c81330d660f040d6848e837f01fc02c80010022003400981bf03f2186a134c1f90bd106fe0c381bf003612e426b813501d20fbc1fc8107023619fc25141bf830e006c32d81270911064606382cb0881058e1a08253037d05160bf80dc82070954359405980b2040c0a282a300fe1a7c1e7840900fe1a9202cc07f00b20d3c1a9816304d20644138c6230e7e189a134c6610e2206b43244191807a00842af873f0ac5058e02c814586ae17ca04fc16b0dbe1bba02cc09f028a058c10680590321083637c862482c701fc14583410042094c0c3807f007a08ac13482d50d6608340d6810502c604bc201836508c20e72106c3eb0ac90646138809b070e0aec070815b03220a940c3807f0b1a1da414481fb07ca11dc22b838908ca05fc33f83910d3a1bb41c241458c36027c03f8021028a1d1c33081330ab1051601e8556813f027c10685e700fe061c32d81270e86027c106851503d600dc31281450a9d11460a683a1861608f2106c34104a606fc1068269854a094c03f822b05aa1d7c13d420d8df217e20dfc18700fe196c0d78687037e049c21a82d505fa09ec11e829904d208320e2c0c700a1027e30d802108a2061c03f821b0bea1504334813907e60fc41e083e3086a199422a815f038a0e8415286c1013d0e861d083eb0bf10a2e37786b90e89027e03f809f051609da228c18700fe196c3a1812700421d9a188c2ff0705074e2af80370a4d06be1f984070eba03a202cc07f00b1027e03f809f04f6074c18881ae87430d142fb4059851a0162081c18700fe11441d083f3080e040a34fc427086e1b9232cc0810e510b461a98658849b0d3c12642cb85960b4404a44418d3e0ba422042d185a21c5a107c299041e083239cc2530d651c8e06380bc8d3f1104172872287cb061c1f2840904b3027439c815e8157037c05580da829704cc34f413d827a07ca0a2c14504b2069434382d50295196e1ab865b0df51d0e1e481870e221d6c074473982d6029c04b46bd886e1af2397c18908e11c761aa86ea8d7b0b54389467384ee19cc10346b586a61d0a359c3530e5d0e860fc82a307421942161c2a1058609dc21884370c9a102433686bc8d4b061c0af866d02c51a6e09a81048d1704c4202466d82d6057406e80f101cd0b0e150871d08b90416161816b02c21004201864d07f2041407242c381ba037c078811b058603922f2c3570bc9118e06e80df01f21c32228c425086a1c9c0fb870a83f307fc0fc8738874307dc20f438b869e1be20f5c36d0d15052e0c5866c819f1ad423140ab82d603c43524059830e0a943588431086e1a6c326845108120f34359809d0742039c1c586bd0d7e074c05580590296033c0b781ea8edf0f24334476d87aa1a5c0f9476b831219a227ec03709f9040e074810302c51da615286b10ebf061c3af40a9815202723b3c557006e147a271c03909c519860c381350cc11c460c387108e7f061c39f4765808206b4388473f835a1cfa3b1c041044519ee0d6803d0cf51d8611785048d5b0fcc073440d869a1ab20d7c2df081a06ba396c03d0e591d7e21884370c9a102407386b78d721af2232c33902fe1ada1eac12507a90f461e884648eab04d41e583f307fa1d5234cc3530d311d760b1875b825e06942a6465f82fe197c33f4759824e19fa32fc0dd023603c432f4757826a1d56083845f01c91d4e09380de8ea30e04182c30506fd1d3e0f986e90372044a0c6c18d01cd1d361aa869c8e970d443754309861208f23a4c12502fa037a3a0c3530e811b2636483808e8f061c330467b8cf619f23a2c18708950316062808e8e870bcc114472d87961cb23a0c44105ce0b8c391465b822a069432d444184561104114473f826a0f02360c18b08c5055e0ab86c0882b0cac06b428f882a0a3a20fc41f0e4d1cf621786c687af08fc1eb473b875e0e9239cc7270ce61c2a243c00d090d1cde0088735802613d2399c011002613ea1b5c15706d51cc601b83ca8d4b1a94073472f85e608aa396c3fd03bd1cae10882048e5310cc38547278546081a392c329065e0ada391c235066a092c113472184ca08da220c25104690146025844100a11c7e0cf82c901691c763358276846b08cc11a471b8422081a18dc22b029a0c6a38cc07902c119c6338809c8e1701fc38546f185f60c0c114424d849a08cc11346e584121b9413d465985da1bc432c822a875310bc110439d87520e72370c23f0dc108d611a83348d1f02d434787178592083238ac43304f1021e03c808688b300fc22c439380820e4a389c07b0e251a161a6868484fb0c5413e46f186a61bc2341c3750d050c8e1ab822883cf079c191470f83ce1c3a376c3090dd915361ab8118874f0df40b443a385aa0a64143430583a20c141d34195832a10421cfc54d0ab2090c2a8431f87460e7c1ba831e8df30cfc1f546a984b2)) (q (ReplayFast.packedGroup 6 0x1f40d6803d08d9025613e801b0c92059c00d8094820b04cc08241c78312071a04ac27d0c9215cc04a41c78006071c2014095803609f4324809505620c9a12fc25f038f046c055414b826606b40824095804a006c04a827d001a125a04ac0950b6a006c04a827d0296071c224844b801a12c2224c00303120fbc055811b0806003425441c7812a09f424385a68297025407c827c812b006c04a827d001a130204ac01b04fa025400684da812b025413e814b038e00340c3800307de12e20e3c09504fa03840e3843186e20a541c04349801a00442464095803610c42248095069212ca224c44904f9025613e8649012a0c9a224c011090e11fa218c00d04f9108e00c848684fb09f42ab43f787e60ff43ab43ef824e02aa1cec0dd073a037a13ec17504f90b7e16f85ae84fb09f4155c0250b8d0a0625186b90ca909f63058281007e027a105c72d08be0aaa0e7c0dd039e037a04fc09f0779025615685e9018e006c105827d01290c26123813906121daa1c6c03b007e01042704281804e177213fc2890501021603f8084825b1bb409641d983da07620e6c37704fd02460e68090810f00341fb4085854a021c1c686b1010a19c21f0c4230ca60f8421843ed80fa01e42b643d7802a13021d7c2fd046d0afe15f80c285cf01ec2c14267869a0ebc19f82670abd0b7e3b585b0831b0fb40c64257804a14da115c08100f601fc2b4405f807a04cc02f41d1807a07420d7c1af086a109415086e4844f0d4c12b822704560b9c11a425784ae093c11a82de871f0cfc1c743b9868a1a621d3c041026a119a11dc2a504750e7e121864b0cea1d8a1c7c64d0ca60ebc1a680e701ca0604097868307ae0d921b1c041086611ba1a0c3cd0e7909de03f8276862f090c002430988920fba12cc28904b10b86150871a8393062422583cb02d60fcc06e80f10ca9059e0b98166815301dc054416782ce07241d340ff82ee03fa15bc2e105150ace114814d06110a461cf82910c5a091430e42918492091c30b4271862e0e3a135c4d5096e12b41f484d0841b0ddc142820d0cc5074609b846082170104085412d83a204b417f8322849f093c148424b85de1b5c11282b30495031606280c084ab0dc4143424b84aa092a129c70f056d0796177827081f30044006847c8133094c1a786af05d2089c1c580f8812b0264229809482a304cc32f40f98e72094c1a0834f01f209ac0a840f98e72094c1a0834f06c61a9c07c81e482a305440f283b906c607bc35d414b835a01f40a54453833e1a3a07cc253062e1aba07bc0f701f2118c0be81f285c700dc03482e2875b054c1d641af831206ba048c0910dfd0f9601f83ca87a306240d683e485930204038c2a10d3d016e164805a8093012403842ab807a04cc22941e783ce02f4061830107a10a4612b833484ff0a44155827e886310c404e43d987b21b6a234c037001e0f1a1bac1a505aa0dd2141c28301310e36358866b071907660f781d883ff0a5c0ff446780fa1d1a0eec12503b90c3e0d1830e883f01fc20f43e980fa1cfa1c6c08102bd0d9e01e83e885870204161431580fa1c42163c2cb0ed90ade1c7838d0e4a0adc18e82c706690bde162856284cf099c1b2426384c60d9a147c2f7051d016e17e83150669015602a846b08ce016c23442838aca0a0a331c377050d19861ab86ea87ef084412186ca837706ec0f941df82660fdc0ef465b818e012a125c2ef0dae089419d825104960a1414381db058a0c1c19a46558312039a1d2c22f0b250ade1968333056d0e060bf867f028a0e941c0416982e605a20ebc1d703c202f20ecc1d903c602f2243c4870c9211140bf8023018e1a42327c0c70125121e00884868c93004c00684a0838f004c008800d08f5015e0e3805683bb048c0ee81f284b301f41f0866504b1157e19f855e8c4f04d4367462587aa037406f815303e5188e0ac806e8bf3067409e87068beb046c20141db817e076c06045e9818e022c01081db017d1766036804c8ae70a5436645658e3e02522b1c2c90129157e1d7834d06c10b7e1a982de83cb07941dc44a38312112a1e8c31705e90f16008803b0e290eb60d181f2843f087c0208662864f0dc414a828283b7076c06b407584da01d2189c377055e0a1a187c10102a619fa0ecc1c703b207ca181c2cb03e606e418142e3849204e41e240cd83520c4c0d680cd07a20eb216fc2e304510b060408160851f0c3413982c1051e0c9a130c30f04c20b7a24ec22f0bd9110e2b980790bb110c603d84010862110a1bac375069a1cea140c2d50501120633c80e480eb012403a4475807e09143654471826a1182236c3cb080e1afa232c2450ced0de61bc827e88c30f2c32a4413845e19720b1c163078500be209802e88a70f2407243e587ca19f21e2c3c500b91106229816088270f4c1df440383be0f9632784708783084436543bd80fa1d12000c00108d90e960d1839d82a60402166c6f5040d0ae61cc82b9059a0a0a17cc0ef066e046216fc21d05f20ef420982de870f049c08940fd824603f406d437d8e621ab20e7c153039d09de152827685170a4c14541998072003c1df40578332015a1b9c13501c9050e1aa83a4827b050c09e430386ae1c02106c6f104190b4e1ab8114859703dc165416786fa059a165c12301b505d61b9817502d3059c0e481688517) (ReplayFast.packedGroup 6 0x3c408d8053098e17fc2a7851501020022029c17f01ba011c1ea8109022204b40298285034206fc04b4053808e1d4c11c80dd0c46037c0a980f1013a020c070825b032e07b40d181a1076e051c10b8369012e024c08c826f052e0c1c05d80b9066a00a4192809b05320c5c1488055090202b40294197808e037407880df0ea60f5431281dd022a06e40f183e501860b8c1f982d50542109421a820703ee09d2096c0df01ba054c3a983d5013a04b40cb828503460e140dfc2890c160b0c31f419781c2037c06e8153013a062c17483b5032e07b40d08147012602ec08c419781ba03c43a983d50c4a04540dc81e307ca0fcc1e7842505c60b2417084c2822305fc06e80f101be011c3a983d502120274070833b06a20d5c087811103ce00a43a88391075a034c0f483e503020fc4171845505420e22084c0af002a02bc02383d5014e05fc3a9801701fe037c08480dd01e203f404e81b9032e04bc0f180c305aa0bfc1b68383051203941f98435071a09e20cbc1b9027a045419b833b02ae06040f081cb05aa039c1f9862b085a0a440e3822283171a1c191814d0e120ca412e415784a607a406180bd07660c020a8c6e9022b046412f8114827b0b4c12f854c815f038404e80ae82130d4409e833f07620d940ab8360808f05d402381510042062c084415182a200540848047031705fc0c5855282a3011c04e80e102a217842fd84bf03e2151400e85b3028a03c40cb80af0c11054602381510c32007404e80e1028a03c405785c3099a065c31d4151808e042404e80e1015e0542084c5ef008f182c2f9817f021201640238017002a062c29b4047821201642f9817f013a0384023818b015e14e401085d10496109c25782e10b7502be0bf81450cfe0db40df40478be605fc084809d01c2007401280470316153c0c5856100e20cec190404782fe051433f836d015e0c3c1824009808e07d4004410982ea042431841bf873a0e040d18304821317cc305809d0cfe046c315864105ba01040d6810907260ff421a81fb0811022e06381bf011505ee0bd812b01bd06360c6823a86df0f5c2a342df82660f9a04ec573013905a602083f7084a10b41cf409d82d20272155c1f3036a092606a872280bb092402e41f182fe062a04ec09d0c15054631d85550cfe06242fa409d8c6202740a88021003603840bf874d073a07c436841c7807e00ec2724151813a071c2f98041003600840a8809f0555054600681510931077e02c85c6838f077c0e380810b8e061c1f7862b06de071e04e862b03be071c3a0832b05e617a20e3c09900b2008404083b900360f8c16f800d0896124c0e384a887c70f8c01e803909bd0f8e27e853485bf0f2c1f982df07ee1754397853a85bf0b7c29a423d8e1a036a0efc025013b186c31881df028a05fc078823d013a171a1b7c1c107f508f61b7817f064205140788759010208f428f8011045e00ec1df83410c7a0e3c31f423d86de05fc190863f047a18aa057c17f015e0e0211ec38b003a08f2151c18707dd029e1ea80fd01fe07ca04ec18701ce0fcc1f1843501020a8c04e870b014e0a2404b41df8c3605fc1b785f303be10ca21cc55b003a172a219c63f064218c20efc1df0c61099e2ac801d0b91077e33f811b028a03c40ef855704ce18ac1b5c059003a171a133c67f0082081432f863d025e157c133836a881b00e400883cc83a307441b34409810209e2171c56109b2191c17185288793062415082c303f611da190c18905860a84125828908ae1b22121c00d0ea90816121804107ee109421683c9040901c6040824b00e109de00880390ea908f61a982f30d6a1acc0a6825d06420ca405f80c704790966152825904ed033601280cc880704a438681b501a61c8a1bdc18908ba19b40af416986f605a21b2c13d06c90f9607380e5030204bc0f4438d810210221b3c38d06ce14fa1ecc2dd0cb90d6e0d6869a859b06b41664285827a0d442fc811904bf048c123c1b903e5062e06f80dd023603c40ef40098012100a042c18b0109074601e840c819b020412f405f848e04cc01f81d1074e0f94142805f089a03341ad41fd84f200dc2194069885207f423a405d806e1cac034805c862f156c18b8550847701fc11d40d78632035a166c2a708721afa115c22b059a16ca18bc55d0aa60c5c2ac4367806e142209bc249026e0f641b3442185de09a2062c2d5018909a61b88268881b01042714403806e100a204c07f0b690b3e36c82cf0c9d100e034802e87f70d4c17986b508a203021bcc28906f10f8603c80810b110d0e1a1840c859b01f403b858081530b3405441cb8186072c05f40cf819e03a2180c30105e90f260fa86c6841b0d5c177820c87430c8c343814d0e0a09720a1c36f02850c6e197832b05e9058e01b8162835f02041ab81ae844b08b411f8224843f010436581f5043d0c2e15a866280bb108402e41638012058a158c079030e1c9c15183e0855b092401e86ca855306c4089428587921cba131c0910a3509560d68254838f1cbc0e383c884bf01f42e04255830e097a128c0250b85092e20483cf0d6e195204ac3fb089e098a048c021004a024404a835705de092c355814d0dd609441d081da8123009404a82ef04aa025412582ef05520ab411a81db06160c6c19d82850122073a13ec17703e5025604a862a82cf))) (q (q (ReplayFast.packedGroup 6 0x122425b84c10c92128403c840d085e00e404d822f08ca13540d6831509320074257409b899206b433d8315022101a602e8031000a026c04e850f00d202a603c84f280d3084432480a7079a0f7c21782990a2e01a41b8828705aa0884324852b09ce06b400e83150ec1029e0208516813b142c04dc0a7042201740188005013a026c2c180770c0208bc21485b5003a151a04dc0390422192420683df085e106c14c809b0c01027610880050c92027403c807d0b2608bc2148531003a15b204ec039042210341ef842f08360a6404d809d005e18ba04ec005013a165a053c05d0062178c00280a7000a084432480c5079a0f7c217841b053217ac04dc22f03f209fc1004089830e02a202ec031000a1924044805d013611ec241848f00f219ec23c82ef003a1aa423e83e90915026e044805d00621304002864905de026c03c807d094e126c00e830b09220f44252409b85de00e4134834f09b6135c0d6847080bb022401880050c92017428780ad05de09a41a7852b0a4e19ec1f480e680bb022401880050c9202bc04d82ef0b0a01dc13480cf0b6e04d400e805d0a91026e00286490062026c04440cf869e1842057c09b015b01e403e800505de07940568189067a0cec1a782870b4a168414c8135019d02b60f282ef067a0cec14385a3056a15ba04dc039001a08fc108809b07bd022628584b70062001404480a70bca1082053c0790af9022601880050c92178c1088089001a0f7c11f809b85321bca044c211006e00142be83710a86007417785ad050e010e0c38299015100c62678631000a029c002864900620224021809b015a03e428740ad842213b42bf8039081a08bc1ef842f083602b4100409b84221924057828d0562026c07f843f001a10dc20d87130402087428c40ff8082074400e84fe81370844146867305360e6c01c840d013502be27982110072103400683df086e10bc20d80ad0812080410e8594815b09cc0fd82210b29029e04082e680870014021859a811317bc0028093006212dc002850b0c9202242be8211051a19cc14d839b0c92031421f809b801a10dc20d8713012f098410040898af6010e14682110d661ad411f822d0e561a8410040318136181404d8097000a19240538031099500be01c8079035a00bc22040318a36084403c840d015a106c31b802f80f200e41e5840703320f4c0d6866708c2103c0718031005e02240218200813b0844086409b8136025c00286490b0601ec14680af013a103421b80f90e26131416e84bc81f30a3403d821100721034006843708361c4c100821d0c0102be0028649098201ec057850e8137025c07c8081000a192404d80ff051a045c2428363091d045e14680810072103432c86510836045c264822f043e080c1004117810219ec1b18111892a007425540ff893e129c23d822f081a10bc1ec409b800a1924088828d01361494040864906c6145a04dc21101020a34339829f053600e4206809b001a10dc20d816f02da1c4c100823101fe0982088c081000a044427784fb00820d8c16e83cd03f60ea2088c2110102001401c840d001a0f7c217841b021a165c117824104420a3c100410d80720efc1e983cb080e06b4333844108c2103c0c281830262038c08f81710062102c0ca4109845e0f6207cc097000a03e426740ff81020f2c20381ad0cce0b6423081850d1503e602c80810c92166c05785250cf6039e27280bb803a140a057c28d0072103435e80ba812f17bc2f1850b000a024c2bd828d015e039c25d80970969039e0028649042203141e6841b093a0802062c03b0bd502be00280930af61924057828d006e11a4337871305aa12dc05dc3cd083608440068225040102be02c8541003a16aa056c079007211040d68636814f00142cc409d8a1a0d8c288409b851a020401c840d078e110421b83dd034a0314389409785ba0f12049c0930aea01ec2f04093810201e42bc4083808e024a002c0050106024e14a817f028a0dc40ff8219012d020e00b80e108620012029c36904b609ba006c00d0781011e14a817f064e028c04b40058c62011c08b8047000a0084029801b024e01fe32d81c502b2036a02ac0810391014e002801b00420094029805502ee0374078860b00fe171a02ac05500a60014023802507aa006c010809d050a0514078808300fe180c309818d0c2901fe03f818701ce0fcc1f8843504b20d24294837d0ac1020e2df85d10b6e174c29c83090b9d015600280470042038404c83570e06048c02a81ed02ee051c06e81190342025c0498307017608a40a6870880ab011c00283570e06048c029802507aa006c010813d03e604bc0f1810d01860b540a280f101ca0fcc21a805500fe016413d82a50c25015607c85b70a0a14e4040873080a7001400d80ae8013048c06d814f022500160ba8047000a002409380c70cae0f541dd874e8013001400a861b000a002411c810901c205140bf839d0336007415d863f0792182a004c04707aa00141ab815102ee037407881a1012e024c1448297060e093c34382d50176153409780e500a60fca002c00901fe011c1ea8109013a0a1402a861b0c7e190431582910009015602383d5001203fc14280a703720d5c09e86fb031604bc16a817f01ba03c401a80e5012e0fcc1448053886a10243054009808e05fc3a980dd01be) (ReplayFast.packedGroup 6 0x9400680910996000401284ac800301e40c382a3013e12dc042800104aa04d403d84d4802300240128009003601a4008803b0a3d0046267800d8016027c2e340098c56186c006808f00121c742f9400d80d201e40048041001a004401680150026082c1e583f70ab100b60208079002a004c0e4820b0ab600b42a94011801a01a403c8009002a004401781690ab1004602080790d0a004400981c8802300bc2ad400d808201a403c80090736013c0088013079a0f2c213843708360fdc26886330422003438d828d0e260a6c04b402d851a00b2027c01102d218f2008c685008201e4009805e8013186c0478069014e026c03c800501c20fbc0c08187013a1d4c0b586d50e96049c34a815900121a0402781a5017203240b08029046e10041998653016e0a64008409d802e171a04dc08f014e1b543a9817d0776038404e81010dd20e1c09381590cae013c06480b90135029e03485f3002601e40208044813b03f41dd81270e9d026e3908064812b0914213842f082e0e8c3b1408f8c36023c315409382f20e5c3a8408f80d2001439b851f02ea000c03c803b045e0d041e583f3080e18f40f5837b0c7d02360ba800281130d5c0e086b305e61b4415983a102820c7a040c6b305e60704368835d028500b601683750e2901ee269868509a101a60ba860a80ab01dc105402f8026082a008c2910411001e00b822a8007001c2f94001800602ac08d8000800f001c00d8055000a0044040807900fa01a42cc8089005e001403d82d10b2902261a681d500f20b442c9807907da1674361801d03120a6416f8530805f01e4002802e80f7001411781690ae21b0c00e829908b214ca034c079000a162a008c011000e001439a820b00d100be27b82d1040a13ba008c02f00aa004401c83c70cca0f2c1f9837b07860fe404f8277041600b4336815f011201ec133408981e2038c36980da80f70efc1c78438805f144c02a82770c3a00e4008802e80ab015400280a900aa001c002807b0e66022401e801509d1022604f80170a0d01ee00381ad020a01a600a84e480ab015403c805d800a166a02ac0390022011601886408087082c2ab4031835a00b60348440800f133c00385e3000e00c400285e70122024c016804300b200942d5402d8a160014324802d008617ac2fb803b00a9010e04885ee805b02441a285ed0be215f424e803b051a0f34328841b0112111a003c60b000e00143248045012201741dc802d0086026404683f3079600f408184e4805b00e41dc8005005a020402fc3cb07e60a0431f402d812200b404c809107960fcc03d405d800a192402e80a7000a024402183cd086e0f2c1fe8263087a017a046c5210136148a02fc51909ea149c389813500be0e9c16a810b09ce0344282405d800a192402e843d0c5600e404083cd085e0014117841305b60b5c012827701020f3420d85a10b9e0a340c38315077a1bbc0c9829d040206a40d3816d01e6084c2024089847e083c100405d800a192421e805c80f718cc04d863480bb02443148639074e0942022c0310c3500be34281c90c3d001e01885f3000e143c00286490a260244021802f0a4a19ec02284e500b202ea022c099012214741f480250a01010e04084f0805f001427980050c9214ac28b81ad00821d94220840f08c206140c1816f029204841ff8410800f17cc01880050c92010c00385fd005e160c048807a805f024401c8005079a10bc01785810b0e04242bf402f8c1e0244302828d06c61802003c0050c9201740038081012200b603c8598800f001c002859f007206b433d83150042095a003c039000e0f6c1e6841b07960ff41f9802f01120a34010809508c20394074810702ba0234047802d008a080204ac1330ab902260488636805f024433d802f0042154a02ec0050b1a1884002864900720222021c0050c92010c2fe809100ba160c03dc07b0c09017600285830c1e00e404c8091012a0274303805d0c11027601c8095079a10dc04c871305aa008404e805d0c190276067854b02661b8c0b14095868a090c06783ea80bb00e41e5844d07fa0fcc09a83730c4e0eac23083f501e603d408f835903560252021c0050c92010c02e80990122027431b8059004a173204ec03900f202440d6802f062a118409a80250b890176048800500ba02042cc409b826a11ca02ec099000a167c01c8005035a0c542308135004a15c2021c039000a1924021805d000a1924310808980f20f2c20381ad0e3201a621d840e80bb00e42c881ad062a15ac177801d061614bc1e8858e808700141f08619000a19242c68621005f00e41e684370e260a34358830d08360f2c20381ad0cce00bc16c82c1081e06140c18213042a05bc08e84048063133c02e8031000a1924021850b05a2143c108808900d201e403e84ef09d61b0c178830b003a0a6427c84dd03120b7a044c04103a213bc361801d0532022427f404380ba00c400286490086026c16882110d861b3414c82890e36107420c8201045e180204dc00505a2026c03c82110d861b3414c82890e36107420c83a50401026e01c806984221b141ef404380ba00c400286490bc6084400282d1008617ac117842900d201e403e852d003a159a034c22f079a0f7c217841b053207e410082d506f1010e01d83670aee007436180430b510176002805d00d2)) (q (ReplayFast.packedGroup 6 0x73c348400182ea000430585dd0046005c21180030be600141bb800f003a003400580150c55003600582d1002e007401e8010800b0014005c00d002d001600b800300160064010801f000a17cc0b38640800b005c00980910d9a0bc436182c5057a0c7406181bd0009007e00b801f0ab6005c00780190042007400184d30bee084401e82ad0051008624380168027005c21180030be60084012851f0c56007400783c30856056c00b822f0d8e004c1a1863c8053190c1a180310c8900860128009002e003c00e800b00420efc32980290c7e0d1c34c801080530a9c38d84ce804b147c01c80088043006400b400b801616f40128539005a00f40158029090e0084016801d006212b410883df05321bf42e64029804a00ac0488028804b007c012402d800616aa015c0010032169a005c025003200ac10d800b0b9100ae0128021003a00ac0208087095900ae00184a9010e00fc00f8534804b00042d34021812216e200ec01d01060fb200ec0470002056c0118442802b1bdc04a400b82ea0024315800b002e0d0c009c0410c16004600c84870089003e048861a8017020c005807d00ee160a005c3ed0b6900262f9800380021774165844500061d2412340038bba008c00c84450006009c00a82cb00121c0419b833b06a200740928127021e07cc005818f05f203643a8839502ae0044009800f0669002e2ee82cb088a007409281f30e02043c093833b0006008c00a800b0012008417c81e1057d008606c875105720e64197832b0636032c0ed401d8bba036c0758112802b007c2ee401386260abc138401186e20a2c15b82930621002e2ee801f0bba05fc0418009004e19fc2228145058e000c09f81b900160cdc19d80230ea207fc1cc80ed02ad003e11c806f042e014a006c01f0aad00262ee84450011002e005811480070b2c1aa800280170494154400986be04941814007818e002c00480bf01aa19fc3868177000e193a004c67f00120c6439182eb001600543ac800d018e04ac0e181ed003a0082004c00b002a031c004832f05f600743734009804a1b74005801300d60044004800f05ea0cd41678177036a092438640258016004c0358009002a003c17e807505ea05ec0ce82aa8027004400480c7075e0132008c00b002a031c199806d009a007413286e70022193c34981448013002c063800905d2004c11985d88027004c004c00b0eb2003406380bf0012018c359401385ca0cd40bf82ce8023031c025800b02ee1c3406a81d900c9002e3ac800f001a031c015801100960134095808b00261a8c005401385fa0cb411982f48017031c008804d0eb20034015804b0256022c17e8129046e0ba411a82f7001602cc009864f0e46015c052400b818e00440258759001a00ac095800b03da00860bf869080230044024867e8023019c01580010eb2003c00686dd0022046c095808b005a01cc198832d05ea00840128023049a14f42ed85d7026e177a015c02b005b031c351402b804200ac201807e805702c40bb864e8043031c0bf81450c9e068434840138142034c13e864e801f0a5436c845b033e031c009865b0dba003c13680bf00b60c9a009c0130037007c00bc0010bb9004e00986d908b6067c063801700460364386828303ae076419c80ee802f004c22d80910052028c193401388b600d40a2400b8386002a007c0a1018e196c007806100a202d40f784148023031c02681550db9003e019865a801b031c0b980dd0c9e037c0d0870d036e075c0b2400b8182035c05e400982f6022a003c19f03420372002c44501ee08f2001c701036606ea000c001000619842f9800900d2000400280070122033400d80250c92077c00640078002001c1a9806900220004168800780d2002c00383d10c81002e0048556800f01a400380050b3a191403c814a8013008403480070002038400583530d3a0d2c004801080170054007801d0015003e000800f00d20d3c008c0070002186c31f80710c61003e000801d00120054005c00100061984034800704d6186c31f86410b8e08441664009869e1082003c0050b36002c0008009001e0b440038079002a004c006820b00b2005c29b4007801200ac0ba8005000e004c105836e801f003c03c8011035a1a6c000838b0c79004600780790012004c10580150ab9003e004802b02ea004c00b836f00aa16d2005c001000619842f940098002000c33080050b3601a400484cf001617cc03c8042801b082c2a9400980d200040018009044e0034000836b0c61003617681cc801301a403c8001071619042f9835b0c79000e002859b0a3e0024008800100d2006c0098003012201e4010800f001a06240c88556801b004c2b0863b001a1362007c0090042004c00080030012026403480790c8e074c0e4400380020024034817506da0d14346800280130004008800901020222004c61b001e00040348011001206bc3184009801218fa007c00100220d5c21040098a3e0004008838b00d201e40168009001e0d5c1d082d50c62155c14681fc805b00041068011811a01a2006c139006e0a340b186e10e2900261b6835700120b4c37d8141027606c40f98179072e0dfc17f82b280130db4092809302a1000602e862b002201a40048001004a00fc03c800d00420a8c29b400d807e010401085408003004403480090036) (q (ReplayFast.packedGroup 1 0x5c00d800300321924002861b0aae00f400084cf0422107c2e34005804e005a001c0030046002c34b817f000e0012005c0fb028900060008630800b) (ReplayFast.packedGroup 0 0xb80230012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12504 : (runProg 5 (evenMask 217) (s12504,get4 s12504 0) p12504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h77 h98 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u16 := (R (R (R (R Z6653 u52 52) u54 54) u116 116) u118 118)
  have u80 := (R (R (R (R Z6654 u52 52) u54 54) u116 116) u118 118)
  have u64 := (R (R (R (R Z6655 u52 52) u54 54) u116 116) u118 118)
  have u128 := (R (R (R (R Z6656 u52 52) u54 54) u116 116) u118 118)
  have u82 := (R (R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116) u118 118)
  have u122 := (R (R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116) u118 118)
  have good : Claims4 f s12504 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u34 (R Z1734 u33 33) 34),Z3555,(R (R Z7706 u52 52) u116 116)⟩,⟨(R u1 Z426 1),(R (R Z2131 u73 73) u97 97),Z6719,(R u1 Z426 1)⟩,⟨(R Z1040 u116 116),(R u112 Z2378 112),Z6925,(R Z1040 u116 116)⟩,⟨Z1360,(R u122 (R Z2996 u114 114) 122),Z7241,Z1360⟩⟩,⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1896 u33 33) u53 53),Z3645,(R (R Z7786 u52 52) u116 116)⟩,⟨(R u67 Z543 67),Z2203,(R (R Z6758 u52 52) u116 116),(R u67 Z543 67)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u112 Z2436 112),(R (R Z7023 u52 52) u116 116),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u96 Z1456 96),Z3155,(R (R Z7283 u54 54) u118 118),(R u96 Z1456 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1978,Z3759,(R (R (R (R Z7836 u52 52) u54 54) u116 116) u118 118)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u48 Z2243 48),(R (R Z6833 u52 52) u116 116),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1188,(R u113 Z2613 113),(R (R Z7112 u52 52) u116 116),Z1188⟩,⟨(R u77 Z1512 77),Z3320,(R (R Z7377 u52 52) u116 116),(R u77 Z1512 77)⟩⟩,⟨⟨(R u67 Z331 67),(R u48 Z2032 48),Z3869,(R u67 Z331 67)⟩,⟨Z936,Z2327,Z6889,Z936⟩,⟨(R (R Z1279 u17 17) u57 57),Z2835,(R (R Z7165 u54 54) u118 118),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u96 Z1604 96),Z3427,Z7636,(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3561,Z7716⟩,⟨Z475,Z2136,(R (R Z6726 u54 54) u118 118),Z475⟩,⟨(R (R Z1067 u17 17) u53 53),(R u112 Z2388 112),Z6974,(R (R Z1067 u17 17) u53 53)⟩,⟨Z1375,(R (R Z3023 u51 51) u57 57),Z7258,Z1375⟩⟩,⟨⟨(R u67 Z139 67),(R (R Z1922 u69 69) u97 97),Z3663,(R (R Z7798 u54 54) u118 118)⟩,⟨Z567,Z2217,Z6767,Z567⟩,⟨(R u82 Z1133 82),(R u112 Z2472 112),(R (R Z7029 u54 54) u118 118),(R u82 Z1133 82)⟩,⟨Z1477,Z3211,Z7335,Z1477⟩⟩,⟨⟨Z289,Z1996,Z3821,(R (R Z7845 u54 54) u118 118)⟩,⟨(R u77 Z706 77),(R u112 Z2275 112),Z6862,(R u77 Z706 77)⟩,⟨(R u32 Z1203 32),(R u113 Z2617 113),(R (R Z7123 u54 54) u118 118),(R u32 Z1203 32)⟩,⟨(R u96 Z1547 96),Z3325,(R (R Z7384 u52 52) u116 116),(R u96 Z1547 96)⟩⟩,⟨⟨Z354,(R u112 Z2067 112),Z4737,Z354⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u77 Z2336 77),Z6900,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z2888 u116 116) u118 118) u128 128),Z7177,(R (R Z1305 u73 73) u81 81)⟩,⟨Z1624,Z3465,(R (R Z7655 u54 54) u118 118),Z1624⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u34 Z1822 34),Z3615,(R (R Z7723 u54 54) u118 118)⟩,⟨Z504,(R u122 Z2165 122),Z6731,Z504⟩,⟨Z1077,(R u48 Z2405 48),Z6991,Z1077⟩,⟨Z1410,Z3052,Z7264,Z1410⟩⟩,⟨⟨(R Z165 u3 3),(R u34 Z1937 34),Z3699,(R (R (R (R Z7818 u52 52) u54 54) u116 116) u118 118)⟩,⟨Z594,Z2229,Z6777,Z594⟩,⟨Z1149,(R u112 Z2478 112),(R (R Z7047 u52 52) u116 116),Z1149⟩,⟨(R u77 Z1500 77),Z3255,Z7341,(R u77 Z1500 77)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2014,Z3852,(R (R Z298 u66 66) u69 69)⟩,⟨(R u77 Z761 77),(R u112 Z2286 112),(R (R Z6870 u52 52) u116 116),(R u77 Z761 77)⟩,⟨(R u96 Z1236 96),(R u113 Z2720 113),(R (R Z7146 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨(R u96 Z1560 96),Z3339,(R (R Z7390 u54 54) u118 118),(R u96 Z1560 96)⟩⟩,⟨⟨(R Z403 u80 80),Z2083,Z4929,(R Z403 u80 80)⟩,⟨Z989,(R u77 Z2340 77),Z6910,Z989⟩,⟨(R (R Z1333 u18 18) u58 58),(R u122 (R u113 Z2927 113) 122),Z7184,(R (R Z1333 u18 18) u58 58)⟩,⟨(R u96 Z1652 96),Z3503,(R (R Z7668 u54 54) u118 118),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1868 u98 98) u116 116),Z3632,(R (R Z7776 u52 52) u116 116)⟩,⟨(R (R Z510 u66 66) u73 73),Z2189,(R (R Z6743 u54 54) u118 118),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u112 Z2431 112),(R (R Z7011 u54 54) u118 118),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u96 Z1440 96),(R (R Z3103 u116 116) u128 128),(R (R Z7272 u52 52) u116 116),(R u96 Z1440 96)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1973 u98 98) u118 118),Z3710,(R (R Z7823 u54 54) u118 118)⟩,⟨(R u77 Z647 77),Z2238,(R (R Z6824 u54 54) u118 118),(R u77 Z647 77)⟩,⟨Z1167,(R u113 Z2512 113),(R (R Z7063 u54 54) u118 118),Z1167⟩,⟨(R u77 Z1506 77),(R Z3260 u128 128),(R (R Z7364 u52 52) u116 116),(R u77 Z1506 77)⟩⟩,⟨⟨Z314,Z2019,Z3861,Z314⟩,⟨(R u82 Z920 82),Z2301,(R (R Z6876 u54 54) u118 118),(R u82 Z920 82)⟩,⟨(R u96 Z1244 96),(R (R Z2809 u51 51) u53 53),(R (R Z7159 u52 52) u116 116),(R u96 Z1244 96)⟩,⟨(R u96 Z1600 96),Z3388,(R (R Z7583 u54 54) u118 118),(R u96 Z1600 96)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2108 u33 33) u57 57),Z6713,(R u1 Z414 1)⟩,⟨(R u82 Z1017 82),(R u48 Z2350 48),Z6915,(R u82 Z1017 82)⟩,⟨(R u122 (R u82 Z1348 82) 122),(R u113 Z2936 113),Z7231,(R u122 (R u82 Z1348 82) 122)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z3521,(R (R Z7680 u54 54) u118 118),(R u50 (R u34 Z1728 34) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1770,Z3557,(R (R Z7707 u54 54) u118 118)⟩,⟨Z459,(R (R Z2133 u73 73) u97 97),Z6720,Z459⟩,⟨Z1056,(R u112 Z2385 112),(R (R Z6926 u52 52) u116 116),Z1056⟩,⟨Z1362,(R u122 (R Z2997 u114 114) 122),(R (R Z7242 u52 52) u116 116),Z1362⟩⟩,⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1897 u33 33) u53 53),Z3647,(R (R Z7787 u54 54) u118 118)⟩,⟨(R u67 Z547 67),Z2204,(R (R Z6759 u54 54) u118 118),(R u67 Z547 67)⟩,⟨(R u82 Z1122 82),(R u112 Z2437 112),(R (R Z7025 u52 52) u116 116),(R u82 Z1122 82)⟩,⟨(R u96 Z1457 96),Z3156,(R (R Z7285 u54 54) u118 118),(R u96 Z1457 96)⟩⟩,⟨⟨Z263,Z1989,Z3760,(R (R Z7838 u52 52) u116 116)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u48 Z2261 48),(R (R Z6834 u54 54) u118 118),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1189,(R u113 Z2614 113),(R (R Z7113 u54 54) u118 118),Z1189⟩,⟨Z1514,Z3321,(R (R Z7378 u54 54) u118 118),Z1514⟩⟩,⟨⟨(R u67 Z344 67),(R u48 Z2038 48),Z3875,(R u67 Z344 67)⟩,⟨Z941,Z2329,Z6893,Z941⟩,⟨(R (R Z1280 u17 17) u57 57),Z2836,(R (R Z7166 u54 54) u118 118),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u96 Z1606 96),Z3428,(R (R Z7637 u52 52) u116 116),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u67 Z1809 67),Z3564,(R (R (R (R Z7718 u52 52) u54 54) u116 116) u118 118)⟩,⟨Z479,(R u34 Z2141 34),Z6727,Z479⟩,⟨(R (R Z1068 u17 17) u53 53),(R u112 Z2389 112),(R (R Z6976 u52 52) u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1376,(R (R Z3025 u51 51) u57 57),(R (R Z7259 u52 52) u116 116),Z1376⟩⟩,⟨⟨Z141,(R (R Z1923 u69 69) u97 97),Z3665,(R (R (R (R Z7803 u52 52) u54 54) u116 116) u118 118)⟩,⟨Z568,Z2218,Z6771,Z568⟩,⟨(R u82 Z1138 82),(R u112 Z2473 112),(R (R Z7030 u54 54) u118 118),(R u82 Z1138 82)⟩,⟨Z1481,Z3222,(R (R Z7337 u52 52) u116 116),Z1481⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2004,Z3823,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z723 u80 80),(R u112 Z2279 112),(R (R Z6863 u52 52) u116 116),(R Z723 u80 80)⟩,⟨(R u32 Z1206 32),(R Z2626 u116 116),Z7124,(R u32 Z1206 32)⟩,⟨(R u96 Z1548 96),Z3326,(R (R Z7386 u52 52) u116 116),(R u96 Z1548 96)⟩⟩,⟨⟨Z382,(R u112 Z2070 112),Z4743,Z382⟩,⟨(R u67 Z968 67),(R u77 Z2337 77),Z6901,(R u67 Z968 67)⟩,⟨Z1307,(R (R (R Z2892 u116 116) u118 118) u128 128),Z7179,Z1307⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3467,(R (R Z7661 u52 52) u116 116),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u34 Z1831 34),Z3618,(R (R Z7725 u54 54) u118 118)⟩,⟨(R (R Z506 u66 66) u73 73),(R u122 Z2168 122),Z6732,(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u48 Z2411 48),(R (R Z7003 u52 52) u116 116),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1412,(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R Z7266 u52 52) u116 116),Z1412⟩⟩,⟨⟨(R u67 Z172 67),Z1954,Z3703,(R (R Z7819 u52 52) u116 116)⟩,⟨Z595,Z2230,(R (R Z6812 u52 52) u116 116),Z595⟩,⟨Z1160,(R u112 Z2481 112),Z7049,Z1160⟩,⟨Z1501,Z3256,Z7346,Z1501⟩⟩,⟨⟨Z308,Z2015,Z3854,Z308⟩,⟨(R u77 Z762 77),(R u112 Z2287 112),(R (R Z6872 u52 52) u116 116),(R u77 Z762 77)⟩,⟨(R u96 Z1238 96),(R u113 Z2724 113),(R (R Z7152 u52 52) u116 116),(R u96 Z1238 96)⟩,⟨(R u32 Z1575 32),Z3352,(R (R Z7391 u54 54) u118 118),(R u32 Z1575 32)⟩⟩,⟨⟨(R Z404 u80 80),Z2084,Z4971,(R Z404 u80 80)⟩,⟨Z995,(R u77 Z2341 77),(R (R Z6911 u52 52) u116 116),Z995⟩,⟨(R u82 Z1341 82),(R u122 (R u113 Z2928 113) 122),(R (R Z7222 u54 54) u118 118),(R u82 Z1341 82)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3505,(R (R (R (R Z7673 u52 52) u54 54) u116 116) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1871,Z3641,(R (R (R (R Z7782 u52 52) u54 54) u116 116) u118 118)⟩,⟨Z512,Z2191,Z6748,Z512⟩,⟨Z1095,(R u112 Z2432 112),(R (R Z7016 u52 52) u116 116),Z1095⟩,⟨(R u96 Z1444 96),Z3105,(R (R (R (R Z7278 u52 52) u54 54) u116 116) u118 118),(R u96 Z1444 96)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1975 u98 98) u118 118),Z3735,(R (R Z7825 u54 54) u118 118)⟩,⟨(R u77 Z654 77),Z2239,Z6828,(R u77 Z654 77)⟩,⟨Z1177,(R u113 Z2515 113),Z7064,Z1177⟩,⟨Z1507,(R Z3262 u128 128),(R (R Z7365 u54 54) u118 118),Z1507⟩⟩,⟨⟨Z320,Z2026,Z3863,Z320⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z2306,(R (R Z6877 u54 54) u118 118),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1254,(R (R Z2813 u51 51) u53 53),(R (R Z7161 u52 52) u116 116),Z1254⟩,⟨(R u96 Z1601 96),Z3412,(R (R Z7600 u54 54) u118 118),(R u96 Z1601 96)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2109 u33 33) u57 57),Z6714,(R u1 Z415 1)⟩,⟨(R u82 Z1018 82),(R u112 Z2375 112),Z6916,(R u82 Z1018 82)⟩,⟨(R u82 Z1350 82),(R u113 Z2937 113),(R (R Z7232 u52 52) u116 116),(R u82 Z1350 82)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z3522,Z7698,(R u50 (R u34 Z1729 34) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3559,(R (R Z7712 u52 52) u116 116)⟩,⟨Z473,(R (R Z2134 u73 73) u97 97),Z6723,Z473⟩,⟨(R (R Z1064 u17 17) u53 53),(R u112 Z2386 112),(R (R Z6927 u54 54) u118 118),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1371,(R u122 (R Z2998 u114 114) 122),(R (R Z7243 u54 54) u118 118),Z1371⟩⟩,⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1919 u69 69) u97 97),Z3649,(R (R Z7789 u54 54) u118 118)⟩,⟨(R Z561 u73 73),Z2205,Z6762,(R Z561 u73 73)⟩,⟨(R u82 Z1126 82),Z2453,(R (R Z7026 u52 52) u116 116),(R u82 Z1126 82)⟩,⟨Z1466,Z3157,(R (R Z7286 u54 54) u118 118),Z1466⟩⟩,⟨⟨Z267,Z1990,Z3763,(R (R Z7842 u52 52) u116 116)⟩,⟨Z671,(R u112 Z2269 112),Z6838,Z671⟩,⟨Z1190,(R u113 Z2615 113),Z7121,Z1190⟩,⟨(R u32 Z1520 32),Z3322,Z7379,(R u32 Z1520 32)⟩⟩,⟨⟨(R Z350 u69 69),(R u112 Z2058 112),Z3886,(R Z350 u69 69)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u77 Z2330 77),(R (R Z6895 u52 52) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1301 u73 73) u81 81),Z2839,Z7172,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1607 96),Z3430,(R (R Z7638 u54 54) u118 118),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z1812 u97 97),Z3595,(R (R Z7721 u52 52) u116 116)⟩,⟨Z483,(R u34 Z2145 34),Z6729,Z483⟩,⟨Z1070,(R u48 Z2402 48),Z6984,Z1070⟩,⟨Z1380,Z3047,(R (R Z7260 u54 54) u118 118),Z1380⟩⟩,⟨⟨Z161,Z1924,Z3668,(R (R Z7804 u52 52) u116 116)⟩,⟨(R Z588 u16 16),Z2226,(R (R Z6773 u52 52) u116 116),(R Z588 u16 16)⟩,⟨(R Z1145 u118 118),(R u112 Z2474 112),Z7041,(R Z1145 u118 118)⟩,⟨Z1484,(R Z3234 u64 64),(R (R Z7338 u54 54) u118 118),Z1484⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z2006,Z3824,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z747 u13 13) u16 16),(R u112 Z2280 112),(R (R Z6864 u54 54) u118 118),(R (R Z747 u13 13) u16 16)⟩,⟨(R u96 Z1229 96),(R u113 Z2718 113),(R (R Z7139 u52 52) u116 116),(R u96 Z1229 96)⟩,⟨(R u96 Z1557 96),Z3327,(R (R Z7387 u52 52) u116 116),(R u96 Z1557 96)⟩⟩,⟨⟨Z383,(R u112 Z2071 112),Z4880,Z383⟩,⟨(R u67 Z970 67),Z2338,Z6906,(R u67 Z970 67)⟩,⟨Z1310,(R u122 (R u113 Z2921 113) 122),(R (R Z7182 u52 52) u116 116),Z1310⟩,⟨(R u96 Z1644 96),Z3500,(R (R Z7662 u54 54) u118 118),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u34 Z1833 34),Z3619,(R (R Z7726 u54 54) u118 118)⟩,⟨(R (R Z507 u66 66) u73 73),(R u122 Z2172 122),Z6740,(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2428 112),(R (R Z7004 u54 54) u118 118),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u32 Z1425 32),(R u122 Z3081 122),(R (R Z7267 u54 54) u118 118),(R u32 Z1425 32)⟩⟩,⟨⟨(R u67 Z175 67),Z1959,Z3704,(R (R Z7821 u52 52) u116 116)⟩,⟨(R Z616 u80 80),Z2231,Z6821,(R Z616 u80 80)⟩,⟨Z1161,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7056,Z1161⟩,⟨(R u77 Z1502 77),(R Z3258 u128 128),(R (R Z7347 u52 52) u116 116),(R u77 Z1502 77)⟩⟩,⟨⟨Z309,Z2016,Z3855,Z309⟩,⟨(R u77 Z764 77),Z2295,(R (R Z6873 u52 52) u116 116),(R u77 Z764 77)⟩,⟨(R u96 Z1241 96),(R u113 Z2725 113),(R (R Z7153 u54 54) u118 118),(R u96 Z1241 96)⟩,⟨(R u32 Z1582 32),Z3375,Z7393,(R u32 Z1582 32)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2104 u33 33) u57 57),Z5289,(R Z405 u80 80)⟩,⟨Z997,Z2342,(R (R Z6912 u54 54) u118 118),Z997⟩,⟨(R u122 (R u82 Z1342 82) 122),(R u113 Z2930 113),Z7227,(R u122 (R u82 Z1342 82) 122)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z3506,(R (R Z7674 u52 52) u116 116),(R u50 (R u34 Z1724 34) 50)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1873,Z3642,(R (R Z7783 u52 52) u116 116)⟩,⟨(R Z536 u3 3),Z2193,Z6752,(R Z536 u3 3)⟩,⟨Z1098,(R u112 Z2434 112),Z7018,Z1098⟩,⟨(R u96 Z1450 96),(R (R Z3131 u53 53) u57 57),(R (R Z7281 u52 52) u116 116),(R u96 Z1450 96)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1976 u98 98) u118 118),Z3739,(R (R (R (R Z7833 u52 52) u54 54) u116 116) u118 118)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z2240,Z6831,(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1178,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7101 u52 52) u116 116),Z1178⟩,⟨(R u77 Z1508 77),Z3317,(R (R Z7371 u52 52) u116 116),(R u77 Z1508 77)⟩⟩,⟨⟨(R Z323 u3 3),Z2028,Z3866,(R Z323 u3 3)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z2312,Z6884,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1255,Z2833,(R (R Z7162 u52 52) u116 116),Z1255⟩,⟨(R u96 Z1602 96),Z3417,(R (R (R (R Z7618 u52 52) u54 54) u116 116) u118 118),(R u96 Z1602 96)⟩⟩,⟨⟨(R u1 Z420 1),Z2110,Z6715,(R u1 Z420 1)⟩,⟨(R u82 Z1027 82),(R u112 Z2376 112),Z6920,(R u82 Z1027 82)⟩,⟨(R u122 (R u82 Z1351 82) 122),(R u113 Z2939 113),(R (R Z7233 u54 54) u118 118),(R u122 (R u82 Z1351 82) 122)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z3524,(R (R Z7699 u52 52) u116 116),(R u50 (R u34 Z1731 34) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3560,Z7714⟩,⟨Z474,(R (R Z2135 u73 73) u97 97),(R (R Z6725 u52 52) u116 116),Z474⟩,⟨(R (R Z1065 u17 17) u53 53),(R u112 Z2387 112),Z6931,(R (R Z1065 u17 17) u53 53)⟩,⟨Z1374,Z2999,Z7247,Z1374⟩⟩,⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1920 u69 69) u97 97),Z3651,(R (R Z7790 u54 54) u118 118)⟩,⟨Z565,Z2209,Z6763,Z565⟩,⟨(R u82 Z1127 82),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7027 u54 54) u118 118),(R u82 Z1127 82)⟩,⟨Z1471,(R (R Z3208 u118 118) u128 128),(R (R Z7326 u52 52) u116 116),Z1471⟩⟩,⟨⟨Z270,Z1993,Z3764,(R (R Z7844 u54 54) u118 118)⟩,⟨(R u77 Z702 77),(R u112 Z2274 112),(R (R Z6851 u54 54) u118 118),(R u77 Z702 77)⟩,⟨Z1199,(R u113 Z2616 113),(R (R Z7122 u52 52) u116 116),Z1199⟩,⟨(R u96 Z1546 96),Z3323,(R (R (R (R Z7383 u52 52) u54 54) u116 116) u118 118),(R u96 Z1546 96)⟩⟩,⟨⟨Z353,(R u112 Z2064 112),Z4734,Z353⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2335,(R (R Z6896 u54 54) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z2866 u52 52) u54 54) u64 64),Z7176,(R (R Z1304 u73 73) u81 81)⟩,⟨(R u96 Z1608 96),Z3437,(R (R Z7654 u52 52) u116 116),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1818,Z3613,(R (R Z7722 u52 52) u116 116)⟩,⟨Z484,(R Z2159 u58 58),Z6730,Z484⟩,⟨Z1072,(R u48 Z2403 48),(R (R Z6986 u52 52) u116 116),Z1072⟩,⟨Z1404,Z3051,Z7263,Z1404⟩⟩,⟨⟨(R Z164 u3 3),(R u34 Z1931 34),Z3670,(R (R Z7807 u52 52) u116 116)⟩,⟨Z593,Z2227,(R (R Z6774 u54 54) u118 118),Z593⟩,⟨Z1148,(R u112 Z2477 112),Z7044,Z1148⟩,⟨(R Z1490 u13 13),Z3248,Z7339,(R Z1490 u13 13)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2007,Z3832,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z748 u13 13) u16 16),(R u112 Z2281 112),(R (R (R (R Z6869 u52 52) u54 54) u116 116) u118 118),(R (R Z748 u13 13) u16 16)⟩,⟨(R u96 Z1232 96),(R u113 Z2719 113),(R (R Z7140 u54 54) u118 118),(R u96 Z1232 96)⟩,⟨(R u96 Z1559 96),Z3328,(R (R Z7388 u54 54) u118 118),(R u96 Z1559 96)⟩⟩,⟨⟨(R Z400 u80 80),Z2079,Z4923,(R Z400 u80 80)⟩,⟨(R Z984 u81 81),(R u77 Z2339 77),Z6909,(R Z984 u81 81)⟩,⟨Z1313,(R u122 (R u113 Z2924 113) 122),(R (R Z7183 u54 54) u118 118),Z1313⟩,⟨(R u96 Z1645 96),Z3501,(R (R Z7667 u52 52) u116 116),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1867 u98 98) u116 116),Z3620,(R (R Z7770 u52 52) u116 116)⟩,⟨(R (R Z509 u66 66) u73 73),(R u122 Z2178 122),(R (R Z6742 u52 52) u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u112 Z2430 112),(R (R Z7010 u52 52) u116 116),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u32 Z1432 32),(R u122 Z3082 122),Z7271,(R u32 Z1432 32)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1971 u98 98) u118 118),Z3706,(R (R Z7822 u52 52) u116 116)⟩,⟨(R Z617 u80 80),Z2237,(R (R Z6823 u52 52) u116 116),(R Z617 u80 80)⟩,⟨Z1164,(R u113 Z2511 113),(R (R Z7062 u52 52) u116 116),Z1164⟩,⟨(R u77 Z1504 77),(R Z3259 u128 128),(R (R Z7348 u54 54) u118 118),(R u77 Z1504 77)⟩⟩,⟨⟨Z310,Z2018,Z3857,Z310⟩,⟨(R Z775 u80 80),Z2300,(R (R Z6874 u54 54) u118 118),(R Z775 u80 80)⟩,⟨(R u96 Z1242 96),(R u113 Z2726 113),(R (R (R (R Z7158 u52 52) u54 54) u116 116) u118 118),(R u96 Z1242 96)⟩,⟨(R u96 Z1599 96),Z3385,(R (R Z7573 u54 54) u118 118),(R u96 Z1599 96)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2107 u33 33) u57 57),Z5674,(R u1 Z408 1)⟩,⟨(R u82 Z1016 82),(R u48 Z2349 48),Z6913,(R u82 Z1016 82)⟩,⟨(R u82 Z1347 82),(R u113 Z2933 113),Z7230,(R u82 Z1347 82)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z3519,(R (R Z7676 u52 52) u116 116),(R u50 (R u34 Z1726 34) 50)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1894 u33 33) u53 53),Z3644,(R (R Z7785 u52 52) u116 116)⟩,⟨(R Z538 u3 3),Z2200,Z6756,(R Z538 u3 3)⟩,⟨Z1103,(R u112 Z2435 112),(R (R (R (R Z7022 u52 52) u54 54) u116 116) u118 118),Z1103⟩,⟨(R u96 Z1451 96),Z3154,(R (R Z7282 u52 52) u116 116),(R u96 Z1451 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1977,Z3756,(R (R (R (R Z7835 u52 52) u54 54) u116 116) u118 118)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z2241,Z6832,(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1185,(R u113 Z2612 113),Z7110,Z1185⟩,⟨(R u77 Z1509 77),Z3319,(R (R Z7372 u54 54) u118 118),(R u77 Z1509 77)⟩⟩,⟨⟨(R Z326 u3 3),Z2029,Z3868,(R Z326 u3 3)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z2319 u13 13),Z6885,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2834,(R (R Z7163 u54 54) u118 118),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u96 Z1603 96),Z3424,(R (R Z7623 u54 54) u118 118),(R u96 Z1603 96)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2130 u97 97),Z6718,(R u1 Z421 1)⟩,⟨(R u82 Z1029 82),(R u112 Z2377 112),Z6924,(R u82 Z1029 82)⟩,⟨(R u122 (R u82 Z1353 82) 122),(R u122 (R Z2994 u114 114) 122),Z7240,(R u122 (R u82 Z1353 82) 122)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z3528,(R (R Z7700 u54 54) u118 118),(R u50 (R u34 Z1732 34) 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12504 ok12504)
