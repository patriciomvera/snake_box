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
private def s33355 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3359035) (lf 9076870017950147264524) (lf 1155209)) (node (lf 103915460059301) (lf 9298077831044803428376) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259986953) (lf 9371900847131911159852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 882782497342234636) (lf 1908841) (lf 1908841))) (node (node (lf 113261375783055) (lf 3539313) (lf 11140382742) (lf 113261375783055)) (node (lf 32439284441139) (lf 7822257242551085383708) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 7822338320538517733428) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507192107217) (lf 909811795781828634) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107144219) (lf 8855148803294062952464) (lf 130853024677926) (lf 6107144219)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 7822338323837052616762) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979483) (lf 11946434610) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160532187676709) (lf 9150296712871999160344) (lf 134156257230956) (lf 160532187676709)) (node (lf 12819325103) (lf 9371900844932887904296) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 9372081008709192351820) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1157562559026380908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655154697) (lf 3260741) (lf 8781541969884674048014) (lf 1188989885655154697)) (node (lf 8707709976289488437388) (lf 9372026936926361485336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033337000) (lf 1157516373229092878) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 7674566190327676371080) (lf 3309947) (lf 16509747222) (lf 7674566190327676371080)) (node (lf 93091568025198314593222676) (lf 9371864809538799108124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125297862) (lf 9298122882434240004148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528305913909) (lf 1157532867380150308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944730714125) (lf 7379508356586416799760) (lf 137450362978346) (lf 15944730714125)) (node (lf 103916399583387) (lf 6641602578033813061672) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 9298140900131284402234) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084829) (lf 1062957271447273505) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241161) (lf 7895981166252251250712) (lf 57727112241161) (lf 57727112241161)) (node (lf 499745) (lf 6715425585324827770924) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 9372026969911710318676) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 81372987424776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143965709) (lf 3490125) (lf 7453178241490100633620) (lf 42333143965709)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 8043735274921919152174) (lf 1679437) (lf 1679437)) (node (lf 138554573168844) (lf 1157522970701611028) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 10537345173) (lf 5756068777307456864272) (lf 129752707727386) (lf 10537345173)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448521) (lf 8043681236124437119030) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 1125990077601628196) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939724) (lf 7896161305839299887120) (lf 108864805060676) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 7896017203845363302440) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 9150539933640156676168) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872510601273245884) (lf 1098987168514752545) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447385737) (lf 7822230218754297856024) (lf 128104447385737) (lf 128104447385737)) (node (lf 1515697) (lf 8043600165833586163756) (lf 1515697) (lf 1515697)) (node (lf 1056861) (lf 9372063014101892137072) (lf 1056861) (lf 1056861)) (node (lf 3408159) (lf 129751499767816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 9076689878363098628116) (lf 112711552966797)) (node (lf 3288702993) (lf 7379508363183486566428) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 7600878312461798129716) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191861423) (lf 141298384551958) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 127554355527716) (lf 47832447049751)) (node (lf 8120639543) (lf 7896017198347805163550) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 9298113876334496874550) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 1157522972178006058) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 7895909108658213191704) (lf 137452242026566) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 7600959370658021179432) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7896161338824648720460) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 17248911468) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11678351531) (lf 7822257240352062128152) (lf 11678351531) (lf 11678351531)) (node (lf 116561924391109) (lf 9371846803936382615596) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 1157554855733985288) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 9076563773175485513740) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1220749) (lf 3522875) (lf 693632409685639182) (lf 1220749)) (node (lf 130304812884139) (lf 9298086838244058185752) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485877828) (lf 8855419034664868462636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032777) (lf 1157533965281181708) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175854093) (lf 3252619) (lf 891820483057057814) (lf 26939175854093)) (node (lf 12550856883) (lf 9297996768450533867548) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929465414) (lf 9298077846437966217268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464106941382832) (lf 1157552657918656538) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 7822176171160722800656) (lf 9076870032243798425638) (lf 50031738740763)) (node (lf 34638576050203) (lf 8043708244528061857822) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830153943) (lf 9371864826031473524794) (lf 135254830153943) (lf 135254830153943)) (node (lf 1702428837122097210) (lf 1157554858552557618) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12148121765) (lf 6641584554839210524696) (lf 135255903092846) (lf 12148121765)) (node (lf 12819292319) (lf 9371909852132142661672) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9298122896727891165262) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1108019656671526945) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11342585993) (lf 3408201) (lf 130851414065166) (lf 11342585993)) (node (lf 61026049810471) (lf 6641539521041959993372) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 9150404811357684154414) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 17248141326) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 188437) (lf 3416479) (lf 8707601877799440515098) (lf 188437)) (node (lf 134702591025317) (lf 9298113862040845713436) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 11006148641) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127537679366701088780) (lf 9371756716550672252944) (lf 9076680887656518287410) (lf 85837127537679366701088780)) (node (lf 105015911276699) (lf 7895981175048344272936) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 9298276008120105762874) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 1107993268392067105) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89462576903014139050622984) (lf 9371720692151699734552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 401441) (lf 7600869300864496861228) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 9371927891819419615318) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 6567779555349635563528) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1207006483456327693) (lf 3391829) (lf 91269397528596) (lf 1207006483456327693)) (node (lf 131403384938639) (lf 6715389547731715719196) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 9298122879135705120814) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 10805739540) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 117110136316053) (lf 6420151563962208682000) (lf 9076843004048964386842) (lf 117110136316053)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948557) (lf 9371846809433940754486) (lf 16174948557) (lf 16174948557)) (node (lf 13798732086666477617206) (lf 1157522971909570598) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 34636696870927) (lf 9372080975723843518480) (lf 127556503011396) (lf 34636696870927)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 9150548940839411433544) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243663455) (lf 1157562556476244038) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8560118005452542083208) (lf 9371756720948718764056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 2105521) (lf 7896044227642150830124) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 88520082333708) (lf 729121) (lf 729121)) (node (lf 3522847) (lf 7231790286609372577804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 130851816718356) (lf 43432789811215)) (node (lf 7583703057) (lf 8043591149838238384156) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 9371765743541136310324) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436039342) (lf 2105366) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 84628054252200188107210760) (lf 7822122127965194256400) (lf 135250937036836) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 8043600158137004769310) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716052) (lf 9371909859828724056118) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 113643749955258445145505848) (lf 17248370730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270365) (lf 9297861658262689251352) (lf 129755928952906) (lf 270365)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 9298113888429124780108) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 17248993398) (lf 1056889) (lf 1056889))) (node (node (lf 24741897609229) (lf 9371783742546483036184) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468220762757857351) (lf 8043699245025388494892) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1107974028146950152) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 107761535320076) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1613973) (lf 3440961) (lf 6567734522651896659982) (lf 1613973)) (node (lf 130304812884133) (lf 9150539907251877609496) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 9372026947921477763116) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1157552656979132428) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 1098987168514752534) (lf 82209907356971112272592904)) (node (lf 29140480991253) (lf 7896107269240841109532) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609439695047) (lf 9298086853637220974644) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007219) (lf 1157560354500165658) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 7527046280379342618640) (lf 107763548586026) (lf 120409073885339)) (node (lf 67623924949035) (lf 8043744273325080887326) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 8043735281518988918842) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 1157560356110778418) (lf 16980599003) (lf 16980599003))) (node (node (lf 100617059377319) (lf 7895963151853741735960) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 9150666016837537234984) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 9372026966613175435342) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 1126035157578367094) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490266249) (lf 3539273) (lf 9076842997451894620174) (lf 13490266249)) (node (lf 91277957943850287122169894) (lf 8043492070646436053020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 181425459003467) (lf 8855337970971087274030) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868428) (lf 1157559254183215118) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 417815) (lf 3539325) (lf 97866870046746) (lf 417815)) (node (lf 9002857885867424759972) (lf 9371909845535072895004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465169) (lf 7379535399074901999670) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 1157552658589745188) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86322065875085) (lf 8043618164838932889616) (lf 127555295051826) (lf 86322065875085)) (node (lf 102816351084699) (lf 7527055300772736909352) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 8855355999663247949896) (lf 16711885013) (lf 16711885013)) (node (lf 139105067049149) (lf 909835981346619425) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101716168335525) (lf 7822203197156533583896) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564857) (lf 8855247897879028072492) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 9372081014206750490710) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 93467615510536) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11611021453) (lf 3424599) (lf 8560090972305744085012) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 7895981168451274506268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 9371927869829187059758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 1157552657516003348) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295670933) (lf 7600743184681767469072) (lf 93469494558756) (lf 14295670933)) (node (lf 855785096552530086) (lf 8043555122140730982430) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16174948497) (lf 9150503894947532996662) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 1157552658723962918) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431767) (lf 6420169582758764707864) (lf 135253084520516) (lf 52231030431767)) (node (lf 8389107757) (lf 8855256902879259574312) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 9150566955237920948296) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634747966) (lf 1157555959674814538) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32438747504683) (lf 7600878297068635340824) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 9371783753541599313964) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 1157502079175065608) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 6272586616372495335436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1216014782356914191) (lf 3309933) (lf 9003056024455457079316) (lf 1216014782356914191)) (node (lf 16174686383) (lf 6863008536317934354460) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 8043618184630142189620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946281) (lf 141303619682326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878685320454292) (lf 6346391609265000529936) (lf 8560090982201348735014) (lf 972878685320454292)) (node (lf 12416639145) (lf 7822257243650597011486) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 1157559256062263338) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 6641539518842936737816) (lf 137452510462026) (lf 1319069)) (node (lf 8523341883) (lf 8043699242826365239336) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 8855419052257054507084) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 1157559260223012968) (lf 2105593) (lf 2105593))) (node (node (lf 26941055082509) (lf 8043681219631762702360) (lf 26941055082509) (lf 26941055082509)) (node (lf 13826064583) (lf 7822347323339725979692) (lf 13826064583) (lf 13826064583)) (node (lf 860231) (lf 141296639590412) (lf 860231) (lf 860231)) (node (lf 3506477) (lf 127552744914956) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 22541666230281) (lf 3547567) (lf 7305712371992677990414) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 9298122867041077215256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 7896017207143898185774) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 1157559254048997388) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 3539321) (lf 15570108438) (lf 79724190736521)) (node (lf 64324987297813) (lf 7896125283639350624284) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717199) (lf 8855392017465150701620) (lf 131405532717199) (lf 131405532717199)) (node (lf 137455464251570) (lf 801730896981164065) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 981886983952629915) (lf 8855211853688846254096) (lf 129753781469226) (lf 981886983952629915)) (node (lf 94905178124558541550600218) (lf 9298140884738121613342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 9298122885732774887482) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 13153894433) (lf 16846119099) (lf 16846119099))) (node (node (lf 12215238823) (lf 7379472332187444281368) (lf 12215238823) (lf 12215238823)) (node (lf 516129) (lf 6641611587432091074604) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 9371909876321398472788) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 76974940848136) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 891794094777614356) (lf 110512261243017)) (node (lf 97318524477583) (lf 6641584557038233780252) (lf 97318524477583) (lf 97318524477583)) (node (lf 119860593524939) (lf 9298077843139431333934) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091597) (lf 693635715132768276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 3441023) (lf 8560181047596826542106) (lf 29139004497941)) (node (lf 34638307680295) (lf 9371927859933582409756) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 8043618185729653817398) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1157559255659610148) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730837) (lf 8855355968876922372112) (lf 135251876560946) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 6715425583125804515368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 8855365006862502707272) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131228) (lf 17248600134) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104984289447) (lf 6715425574329711493144) (lf 128104984289447) (lf 128104984289447)) (node (lf 1548473) (lf 7379517379178834346028) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 9298276025712291807322) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 107761266884616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 9076680871163843870740) (lf 112711552868493)) (node (lf 3288719401) (lf 6715398554930970476572) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 9372080992216517935150) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 1157560354097512468) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838675991) (lf 8855121781696298680336) (lf 9002812838871671652388) (lf 5838675991)) (node (lf 1515577) (lf 6715425577628246376478) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 7896134305132256542774) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 17114783927) (lf 1157560355305472038) (lf 17114783927) (lf 17114783927))) (node (node (lf 122606218076303) (lf 7379400274593406222360) (lf 129755660517446) (lf 122606218076303)) (node (lf 12685107357) (lf 7896044225443127574568) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051418) (lf 9372062992111659581512) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9445881521099734106334) (lf 1157562556744679498) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 163831125229611) (lf 9297978751853001097240) (lf 163831125229611) (lf 163831125229611)) (node (lf 117111747322053) (lf 8043681230626878980140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1157532865501102088) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 90169349013516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 113811198713999) (lf 3441009) (lf 10334978070) (lf 113811198713999)) (node (lf 11879653521) (lf 9297978754052024352796) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 7896107282434980642868) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 1157518573057687578) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2080612379) (lf 7379409277394614468624) (lf 9076689888258703278118) (lf 2080612379)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 7896107285733515526202) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 1157532868319674418) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29140078370853) (lf 7822131139562495524888) (lf 130857453863016) (lf 29140078370853)) (node (lf 4228243487) (lf 8855364989270316662824) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9298239989218691383372) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1099008062255956076) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307602444) (lf 7822338305145354944536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 9371873825534146887724) (lf 44535120453701) (lf 44535120453701)) (node (lf 909351) (lf 1157515273583230988) (lf 909351) (lf 909351)) (node (lf 3506485) (lf 135249326424076) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1220745) (lf 3391803) (lf 666610811652964366) (lf 1220745)) (node (lf 95119232770189) (lf 9371864807339775852568) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 8043744281021662281772) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121098345) (lf 882794047046451212) (lf 8121098345) (lf 8121098345))) (node (node (lf 113261375897743) (lf 3277173) (lf 11408850966) (lf 113261375897743)) (node (lf 102816619602099) (lf 8043618171436002656284) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028197556239) (lf 7896125296833490157620) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107185) (lf 1157536165243994138) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 9297870661063897497616) (lf 134151559610406) (lf 50031738724379)) (node (lf 67624059232283) (lf 8043699237328807100446) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415303) (lf 7896125300132025040954) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 17248436274) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 99517413531813) (lf 9297870665461944008728) (lf 135255768875116) (lf 99517413531813)) (node (lf 12819325087) (lf 8043744278822639026216) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 7896161339924160348238) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1157559260625666158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728896521) (lf 3293509) (lf 9076689875064563744782) (lf 1188989886728896521)) (node (lf 1433647) (lf 9372062965723380514840) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 7600878309163263246382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355079848104) (lf 1157518572252381198) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7674638256168252850316) (lf 3342715) (lf 16778215446) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 8043708243428550230044) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191291231262545068174) (lf 9371909858729212428340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 891802890870751265) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069845) (lf 7527082309176361648144) (lf 9076861027243566923818) (lf 51129237069845)) (node (lf 138001394393259) (lf 6715389554328785485864) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 9371927876426256826426) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 1157554859760517188) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727649128485) (lf 8043555118842196099096) (lf 57727649128485) (lf 57727649128485)) (node (lf 466993) (lf 6862999537914772619308) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 9298276022413756923988) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9002677715489687502856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217707533) (lf 3539277) (lf 84672327663636) (lf 42334217707533)) (node (lf 131403384971407) (lf 8043537106642709839900) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162635) (lf 9298113871936450363438) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168812) (lf 1157532866306408468) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 99516339658901) (lf 5829855753602429288464) (lf 130852219371546) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 6715371534432717832222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948559) (lf 8855337975369133785142) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 1157562554194542628) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615890572) (lf 9298113855443775946768) (lf 9224263857341322543172) (lf 8117414157133615890572)) (node (lf 4094124077) (lf 8043591156435308150824) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 9298113886230101524552) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 1157559257941311558) (lf 2089087) (lf 2089087))) (node (node (lf 6789194545579406164104) (lf 7896017195049270280216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1515681) (lf 9371765739143089799212) (lf 1515681) (lf 1515681)) (node (lf 761889) (lf 9372081028500401651824) (lf 761889) (lf 761889)) (node (lf 3440927) (lf 130851011411976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 918828892453732493) (lf 3440993) (lf 111060607123476) (lf 918828892453732493)) (node (lf 7583703085) (lf 7527082315773431414812) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 7822239241346715402292) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773255855) (lf 141299189956630) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 6198808649475800924176) (lf 129753378816036) (lf 1253401)) (node (lf 3825639465) (lf 8043591150937750011934) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 9371900852629469298742) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393833) (lf 1157532867782803498) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999903581619609742) (lf 8043483061248158040088) (lf 9076870049835984470086) (lf 999903581619609742)) (node (lf 12684992669) (lf 7822320299542938452008) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 8043735291414593568844) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 17248927854) (lf 2105473) (lf 2105473))) (node (node (lf 12483657899) (lf 7896044216647034552344) (lf 12483657899) (lf 12483657899)) (node (lf 1630279) (lf 7600977387255553949740) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 1071945231127920648) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 97865930522636) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1351821) (lf 3350935) (lf 801718802353143822) (lf 1351821)) (node (lf 130303739125901) (lf 9371873814539030609944) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 9298140892434703007788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047028777) (lf 10805673996) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 3277175) (lf 13153894422) (lf 44531361898509)) (node (lf 102266796671155) (lf 9371783744745506291740) (lf 102266796671155) (lf 102266796671155)) (node (lf 100949364644900102929432590) (lf 9371864822732938641460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818463007429755056) (lf 1157554856941944858) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6107389979) (lf 6641602564839673528336) (lf 97867943788586) (lf 6107389979)) (node (lf 67624193450027) (lf 7896161313535881281566) (lf 67624193450027) (lf 67624193450027)) (node (lf 135254427492550) (lf 7822347331036307374138) (lf 135254427492550) (lf 135254427492550)) (node (lf 1702429936633724986) (lf 1157555958064201778) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 98967590600869) (lf 6715371531134182948888) (lf 137454926381166) (lf 98967590600869)) (node (lf 17114325175) (lf 9150566937645734903848) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9371909873022863589454) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1157560360539963508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13490069641) (lf 3424585) (lf 134149948997646) (lf 13490069641)) (node (lf 34637770743823) (lf 6862900449926877265948) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 7822257252446690033710) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1157552657113350158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 221205) (lf 3441021) (lf 91269800181786) (lf 221205)) (node (lf 134702859460773) (lf 9371900838335818137628) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465229) (lf 9298239976024551850036) (lf 5436465229) (lf 5436465229)) (node (lf 16712114357) (lf 11007172644) (lf 16712114357) (lf 16712114357))) (node (node (lf 85837127663781805736280084) (lf 7527091316375616405520) (lf 108863597101106) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 9297933724652820332584) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 9372062984415078187066) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 1157560357318737988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678582280) (lf 6641611576436974796824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1056817) (lf 7822230229749414133804) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 9150666042126304673878) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 90169080578056) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1207006484530069517) (lf 3424597) (lf 93468420816916) (lf 1207006484530069517)) (node (lf 7010555477762724118670) (lf 7379472334386467536924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 9371909855430677545006) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9933168660) (lf 1957999) (lf 1957999))) (node (node (lf 12147990677) (lf 6641512492847125954576) (lf 9076870025646728658970) (lf 12147990677)) (node (lf 105015642841255) (lf 6641602572536254922782) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432081) (lf 7600977392753112088630) (lf 14027432081) (lf 14027432081)) (node (lf 17114800375) (lf 1157532867514368038) (lf 17114800375) (lf 17114800375))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 129755526299716) (lf 52228882915343)) (node (lf 4094074909) (lf 7527091329569755938856) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 9298122893429356281928) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243663423) (lf 17248632906) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8560118009301034123400) (lf 6863008534118911098904) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 2105505) (lf 8043618180232095678508) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 141302814277665) (lf 663585) (lf 663585)) (node (lf 3178789) (lf 81373255860236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 43433863553039) (lf 3539297) (lf 134150351650836) (lf 43433863553039)) (node (lf 11879702701) (lf 8855247889082935050268) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 7379535397975390371892) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144046262788145326) (lf 141302814277654) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107194376) (lf 8043483056850111528976) (lf 137449960325156) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9297978755151535980574) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070629994644) (lf 9298140897932261146678) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 113643749955257345633878072) (lf 1157552658992398378) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270361) (lf 9371648634557661675544) (lf 130855440597066) (lf 270361)) (node (lf 4228341815) (lf 7600977385056530694184) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 9371900864724097204300) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 17249026170) (lf 1056881) (lf 1056881))) (node (node (lf 59926403964965) (lf 7527172385566955733016) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211393167559) (lf 9150503889449974857772) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 1125988426656464904) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 108861046964236) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1613989) (lf 3473729) (lf 90169483231246) (lf 1613989)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 9298276000423524368428) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1062926485121409036) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 1107994367903711254) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 9298059818845317169180) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717255) (lf 9371873829932193398836) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056439) (lf 1157562553523453978) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 7822194185559232315408) (lf 108863060230186) (lf 120409073901723)) (node (lf 67623924949019) (lf 9298122870339612098590) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 9298113878533520130106) (lf 5973401685) (lf 5973401685)) (node (lf 16980598971) (lf 1125997774183022642) (lf 16980598971) (lf 16980598971))) (node (node (lf 100067236446375) (lf 9371702677753190219800) (lf 100067236446375) (lf 100067236446375)) (node (lf 9371806279240076607646) (lf 9372026945722454507560) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 9372081009808703979598) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 1157562559697469558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 9076870019049658892302) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 9297870667660967264284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 181425459019851) (lf 9150485876150976970798) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441600868396) (lf 1157560353694859278) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 417819) (lf 3359103) (lf 9224173762259030786074) (lf 417819)) (node (lf 9002857885867424759956) (lf 8855419025868775440412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 7527109351664846848054) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 1062939679260966945) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186389) (lf 7822320286348798918672) (lf 129754318340146) (lf 103914386186389)) (node (lf 138001260109979) (lf 8855220874082240544808) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368537) (lf 9150503904843137646664) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527037) (lf 1157536168196784198) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 92919941079177) (lf 7895990173451506008088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564849) (lf 9150395803058917769260) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 9150666044325327929434) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 97865662087176) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13758505101) (lf 3473751) (lf 9076599806370551054356) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 8855211860285916020764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 9150666020136072118318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 1157554856539291668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273109) (lf 7822104113566684741648) (lf 7231925407792333471780) (lf 954862087519273109)) (node (lf 9076653869361651925158) (lf 9297933719155262193694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 9298077847537477845046) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 1157554857747251238) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798358) (lf 6641530511643681980440) (lf 137452107808836) (lf 86441664369572614550798358)) (node (lf 8389107741) (lf 9150404808059149271080) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 9371927884122838220872) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 1098989367538040865) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1342104577880981547) (lf 7822239225953552613400) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 178125984563269) (lf 7527172396562072010796) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 666607520298729480) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 84671790792716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1216014783430656015) (lf 3342701) (lf 9076843000750429503508) (lf 1216014783430656015)) (node (lf 11879686313) (lf 7379517370382741323804) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132620) (lf 9297996781644673400884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 141303753916438) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878685320454280) (lf 6420178585559972954128) (lf 107763280150566) (lf 972878685320454280)) (node (lf 12416639129) (lf 8043618172535514284062) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254295) (lf 9372062982216054931510) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641238745) (lf 1157560355573907498) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 8781695125257353756746) (lf 1319065)) (node (lf 4228309039) (lf 9150503887250951602216) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 9150566957436944203852) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 1157560359734657128) (lf 2105585) (lf 2105585))) (node (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 14362935495) (lf 8043708252224643252268) (lf 14362935495) (lf 14362935495)) (node (lf 860199) (lf 1157509776025010188) (lf 860199) (lf 860199)) (node (lf 3359023) (lf 129751768203276) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 40133852274697) (lf 3178821) (lf 97866064740366) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 9371909843336049639448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 8043591159733843034158) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 1125988426924900364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3187075) (lf 15838576662) (lf 97316511015049)) (node (lf 93089501971846011145191444) (lf 8043699236229295472668) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131406606491847) (lf 9298113875234985246772) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007157) (lf 801730902282879012) (lf 2007157) (lf 2007157))) (node (node (lf 119859250954395) (lf 9150359758868735950864) (lf 130853293113386) (lf 119859250954395)) (node (lf 103916399648939) (lf 9371927861033094037534) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 9371909862027747311674) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663316666) (lf 13154394180) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1384489) (lf 7527046284777389129752) (lf 1384489) (lf 1384489)) (node (lf 1056831) (lf 7600842279266732589100) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 9298140914424935563348) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 78074452492296) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294652559497) (lf 3342667) (lf 9932292116) (lf 900812294652559497)) (node (lf 131403519221927) (lf 7379454319987958022172) (lf 131403519221927) (lf 131403519221927)) (node (lf 13826097355) (lf 8855364992568851546158) (lf 13826097355) (lf 13826097355)) (node (lf 139104396091565) (lf 738671705165406228) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 3473791) (lf 9076689881661633511450) (lf 46731190542357)) (node (lf 30239992635415) (lf 9298239962830412316700) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 7527172402059630149686) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 1107975676205760545) (lf 8523817079) (lf 8523817079))) (node (node (lf 6936696433977169445004) (lf 9298077826646756917264) (lf 137450899849266) (lf 6936696433977169445004)) (node (lf 9224218816401005428890) (lf 7379508369780556333096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 9150512912042392404040) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 1157552660871446598) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716168335497) (lf 6862999526919656341528) (lf 101716168335497) (lf 101716168335497)) (node (lf 1548465) (lf 7527091331768779194412) (lf 1548465) (lf 1548465)) (node (lf 1056863) (lf 9372063002007264231514) (lf 1056863) (lf 1056863)) (node (lf 3490077) (lf 108860778528776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11611119757) (lf 3539291) (lf 9224254823753788719124) (lf 11611119757)) (node (lf 3288719377) (lf 6862972507520915324956) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 6863008549512073887796) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 1157562553120800788) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 9150269686876188377104) (lf 107763145932836) (lf 30238650343447)) (node (lf 3825655861) (lf 6862999530218191224862) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429617172) (lf 8855364996966898057270) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577650871) (lf 1125991174495322145) (lf 16577650871) (lf 16577650871))) (node (node (lf 855771900802187406) (lf 7526974227183351070744) (lf 130855172161606) (lf 855771900802187406)) (node (lf 16980091067) (lf 8043618178033072422952) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 9372081006510169096264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106302) (lf 15570108449) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102816082665643) (lf 9371765728147973521432) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758963909) (lf 8855337969871575646252) (lf 13758963909) (lf 13758963909)) (node (lf 1810641) (lf 1157533965012746248) (lf 1810641) (lf 1810641)) (node (lf 3506473) (lf 8560027917512914272268) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113811198828687) (lf 3457393) (lf 891802890870751254) (lf 113811198828687)) (node (lf 16174686377) (lf 9371765730346996776988) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534087) (lf 8043681235024925491252) (lf 52232104534087) (lf 52232104534087)) (node (lf 111225898279995991730552880) (lf 1157522971104264218) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 7526983229984559317008) (lf 111061815083046) (lf 32437673631771)) (node (lf 12416524441) (lf 9371783745845017919518) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 8043681238323460374586) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302006923448) (lf 1157533967831318578) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681447624741) (lf 7895918115857467949080) (lf 134155988795496) (lf 1315079681447624741)) (node (lf 8523341871) (lf 9150512894450206359592) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 9372026965513663807564) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1157559260491448428) (lf 3350935) (lf 3350935))) (node (node (lf 97318390292645) (lf 7896125281440327368728) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 7896161321232462676012) (lf 57729259987013) (lf 57729259987013)) (node (lf 974919) (lf 1157516373094875148) (lf 974919) (lf 974919)) (node (lf 3359031) (lf 137448349712396) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1351817) (lf 3473723) (lf 5682263785514463297550) (lf 1351817)) (node (lf 130303739125925) (lf 7822347312344609701912) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 9298122878036193493036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 882782501436162060) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187857) (lf 3309941) (lf 11945787414) (lf 1187857)) (node (lf 12282405043) (lf 8855274910680699322396) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 8043699249423435006004) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057856689) (lf 10805788698) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 6346436645261274316816) (lf 135251071254566) (lf 3959676955)) (node (lf 34638576115755) (lf 8855355976573503766558) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568621101254) (lf 8043699252721969889338) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727731871803) (lf 1044932977064558625) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11611218085) (lf 9371657641756916432920) (lf 137454792163436) (lf 11611218085)) (node (lf 17114325179) (lf 8855401018067335692328) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 9371900865823608832078) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1157560360137310318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3342661) (lf 111060204470286) (lf 1188989886728962057)) (node (lf 26941189349391) (lf 9372080980121890029592) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 7896026214343152943150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621220008) (lf 1157522970298957838) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 6272631660065350516762) (lf 7674638256168252850312)) (node (lf 103915996995733) (lf 7896161312436369653788) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092566125297806) (lf 9298140896832749518900) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675407238955171892) (lf 1157533966891794468) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51129237069837) (lf 7822230214356251344912) (lf 7305793456577180106802) (lf 51129237069837)) (node (lf 138001394393243) (lf 7527046293573482151976) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 9298239979323086733370) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 1157555959272161348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31338833158153) (lf 9150359763266782461976) (lf 31338833158153) (lf 31338833158153)) (node (lf 466977) (lf 7379508371979579588652) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 9372081013107238862932) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 891787497707847688) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3359055) (lf 8707556838504631844884) (lf 42334217805837)) (node (lf 105015105872015) (lf 9371702679952213475356) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 9371900848231422787630) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 891794094777704468) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 117108525703317) (lf 6198790635077291409424) (lf 135250265948186) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 7895963155152276619294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448465) (lf 9150485880549023481910) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 765703206922960934) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870935) (lf 9298122862643030704144) (lf 111063828348996) (lf 34636696870935)) (node (lf 4094124061) (lf 9371756729744811786280) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185242) (lf 9371900862525073948744) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243729007) (lf 1157560357452955718) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8560118009301034123428) (lf 8043591147639215128600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2105529) (lf 7379535393577343860780) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 9372081032898448162936) (lf 729169) (lf 729169)) (node (lf 3473695) (lf 135249057988616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1171471) (lf 3473761) (lf 127553281785876) (lf 1171471)) (node (lf 3288670225) (lf 7822230220953321111580) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 7896026217641687826484) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084813006) (lf 141300532297750) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 130852890460196) (lf 13745439023113)) (node (lf 3825639449) (lf 7527091324072197799966) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 8043744286519220420662) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950943320) (lf 1157533967294447658) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 8855139800492854706200) (lf 9224480031222948347974) (lf 1318945)) (node (lf 16980091053) (lf 7896107275837910876200) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 8855392030659290234956) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 16375513121) (lf 1056895) (lf 1056895))) (node (node (lf 12483674283) (lf 8043618169236979400728) (lf 12483674283) (lf 12483674283)) (node (lf 47834058006599) (lf 7822338316140471222316) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 1157555955245629448) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 8707664920497642422284) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1613965) (lf 3375425) (lf 891790796242731022) (lf 1613965)) (node (lf 130304007577765) (lf 7896161310237346398232) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877768) (lf 9150666019036560490540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 17248124940) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 3375481) (lf 13288128534) (lf 26939175837705)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 7822347327737772490804) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023669) (lf 1157555956453589018) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 6862963493724590800912) (lf 9076599818465178959914) (lf 102815008792731)) (node (lf 67624193450011) (lf 8043735266125826129950) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101254) (lf 8043708259921224646714) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17114833147) (lf 1157559256599134258) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368103) (lf 7527028270378879615000) (lf 135256305746036) (lf 1368103)) (node (lf 12819226783) (lf 9298140890235679752232) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 9150666037728258162766) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 1126034055449444385) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11342651529) (lf 3457353) (lf 135249460641806) (lf 11342651529)) (node (lf 61026049810447) (lf 7526983236581629083676) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033081294923) (lf 8043618181331607306286) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 1157554856136638478) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 417813) (lf 3473789) (lf 93468823470106) (lf 417813)) (node (lf 134702322458773) (lf 8043744272225569259548) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465225) (lf 9372026952319524274228) (lf 5436465225) (lf 5436465225)) (node (lf 16980549845) (lf 17248321572) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663781805736280076) (lf 7896026197850478526480) (lf 8781541989675883348018) (lf 85837127663781805736280076)) (node (lf 138001528610987) (lf 9371720700947792756776) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384921) (lf 9372080998813587701818) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 1126007667169984545) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 89464347826477860678565896) (lf 7379481339386699038744) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788214909369626001440) (lf 7896017206044386557996) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 9372026971011221946454) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 9002749773083725561864) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1207006484530167821) (lf 3539285) (lf 7231925398996240449556) (lf 1207006484530167821)) (node (lf 8781505959783715651750) (lf 7527046286976412385308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8855419035764380090414) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751535) (lf 17248190484) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295474325) (lf 6862873421732043227152) (lf 91270471270436) (lf 14295474325)) (node (lf 135801968418983) (lf 6862963501421172195358) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948553) (lf 7822338321638029361206) (lf 16174948553) (lf 16174948553)) (node (lf 16712130775) (lf 1157533967026012198) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431771) (lf 6198808653873847435288) (lf 130855037943876) (lf 52231030431771)) (node (lf 8389107765) (lf 7822239234749645635624) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 9371909869724328706120) (lf 138003542139035) (lf 138003542139035)) (node (lf 69826975227999) (lf 1157552661139882058) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8560118009301034107016) (lf 7379517368183718068248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445588753034933305504) (lf 8855274919476792344620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 137449759055994) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 9395421196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 43433863667727) (lf 3178861) (lf 135249863294996) (lf 43433863667727)) (node (lf 11879702697) (lf 9297969746852769595420) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132676) (lf 7527109350565335220276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017433774) (lf 141303082745878) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 828750302635262088) (lf 9150287701274697891856) (lf 93469628776486) (lf 828750302635262088)) (node (lf 8120639513) (lf 9371765731446508404766) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269653250196) (lf 9371927874227233570870) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554793) (lf 1157554858015686698) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270353) (lf 6198817661073102192664) (lf 134153975529546) (lf 270353)) (node (lf 4228341807) (lf 7822338313941447966760) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 8043744298613848326220) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 1157554862176436328) (lf 2105599) (lf 2105599))) (node (node (lf 59927477723179) (lf 7822320290746845429784) (lf 59927477723179) (lf 59927477723179)) (node (lf 117661570236615) (lf 9298077842039919706156) (lf 117661570236615) (lf 117661570236615)) (node (lf 909417) (lf 1157562552315494408) (lf 909417) (lf 909417)) (node (lf 3440941) (lf 9076689873965052117004) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 882795696851353736) (lf 3506497) (lf 91268994875406) (lf 882795696851353736)) (node (lf 130304812884109) (lf 9371900836136794882072) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 9372062976718496792620) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1157554856002420748) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 1126008766681628694) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 9371846795140289593372) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 7896161325630509187124) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 1157516374705487908) (lf 2023603) (lf 2023603))) (node (node (lf 102265185861787) (lf 7895981161854204739600) (lf 111062083518506) (lf 102265185861787)) (node (lf 67623924883483) (lf 8855419026968287068190) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 9371900854828492554298) (lf 5973401673) (lf 5973401673)) (node (lf 17114816731) (lf 1157562555134066738) (lf 17114816731) (lf 17114816731))) (node (node (lf 11678318759) (lf 6641602569237720039448) (lf 11678318759) (lf 11678318759)) (node (lf 516153) (lf 9372062974519473537064) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 8043744303011894837332) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 630578716099051528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 801722100888027156) (lf 110511187435657)) (node (lf 97318524510375) (lf 9371657643955939688476) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410416455883) (lf 9371846805035894243374) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 1125977980355747854) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1220629) (lf 3383707) (lf 107762474844186) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9150566931048665137180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965261) (lf 7822257256844736544822) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 1157554857613033508) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572230797) (lf 8043681215233716191248) (lf 130853829984306) (lf 121506572230797)) (node (lf 138001260044443) (lf 9150368779262130241576) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885001) (lf 9298077857433082495048) (lf 16711885001) (lf 16711885001)) (node (lf 139104664395965) (lf 13288128545) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128104447402149) (lf 8043564126041450856472) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564833) (lf 9297969755648862617644) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 9298239996915272777818) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 9002812823478508863496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 107762072190996) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 9297933718055750565916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 9298239972726016966702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 1157555956050935828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080579607) (lf 7895891089861657165840) (lf 97867541135396) (lf 2080579607)) (node (lf 1107989974287311026) (lf 8043564129339985739806) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327672045589) (lf 9371864823832450269238) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775308983) (lf 1157555957258895398) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 6715317487938654404632) (lf 111063962566726) (lf 86441664369572614550798350)) (node (lf 12685107381) (lf 9371765736944066543656) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051466) (lf 9298239987019668127816) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186097745982) (lf 1157560357721391178) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 163830319906859) (lf 7896026202248525037592) (lf 163830319906859) (lf 163830319906859)) (node (lf 178126521434181) (lf 7822320301741961707564) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 1157506477221642248) (lf 2105567) (lf 2105567)) (node (lf 3408169) (lf 8707556834106585333772) (lf 3408169) (lf 3408169)))) (node (node (node (lf 96217938927759) (lf 3285391) (lf 9224416953340374351892) (lf 96217938927759)) (node (lf 11879686289) (lf 7527091322972686172188) (lf 11879686289) (lf 11879686289)) (node (lf 8707854107422429315212) (lf 9371783757939645825076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 141304022384662) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822190145161560200) (lf 6641539514444890226704) (lf 108862791794726) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 8855274911780210950174) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 9372080996614564446262) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360920) (lf 1125993376136511530) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319057) (lf 7379409281792660979736) (lf 9076843030437243453514) (lf 1319057)) (node (lf 4228309023) (lf 9298077839840896450600) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 9298140910026889052236) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1157562558757945448) (lf 3187075) (lf 3187075))) (node (node (lf 90673421238059478307651620) (lf 9371846792941266337816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14362984647) (lf 8855364991469339918380) (lf 14362984647) (lf 14362984647)) (node (lf 974959) (lf 738667307118895116) (lf 974959) (lf 974959)) (node (lf 3391797) (lf 130851279847436) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40134926016521) (lf 3195205) (lf 107761669537806) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 9298140881439586730008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 9297969756748374245422) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355549880520) (lf 1157562552583929868) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 97316510998665) (lf 3219847) (lf 15972810774) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 8855355975473992138780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609439662223) (lf 9371900851529957670964) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 1157522971775352868) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970779) (lf 9297933711458680799248) (lf 134151828045866) (lf 119859250970779)) (node (lf 103916399648923) (lf 9372026940224896368670) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901717) (lf 8855419042361449857082) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 17248583748) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 7600833261072361553944) (lf 22542605918217) (lf 22542605918217)) (node (lf 499769) (lf 8855220876281263800364) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 9371927890719907987540) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 6051198663690790535176) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155085) (lf 3391821) (lf 1044916484389912596) (lf 1155085)) (node (lf 105015105904807) (lf 7527028272577902870556) (lf 105015105904807) (lf 105015105904807)) (node (lf 14631403723) (lf 9298086850338686091310) (lf 14631403723) (lf 14631403723)) (node (lf 132507057627309) (lf 738678859507204116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 3506559) (lf 111061009776666) (lf 46732801155093)) (node (lf 65424633258023) (lf 9372026939125384740892) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 7822320307239519846454) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 1157560355171254308) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117288054694580748428) (lf 9371864802941729341456) (lf 9003056040948131495986) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 7527082322370501181480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978123) (lf 7896161336625625464904) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 1157554859894734918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160359) (lf 7379508360984463310872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1548449) (lf 7822239236948668891180) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 9372081016405773746266) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 111059801817096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13758603405) (lf 3318163) (lf 108861583835156) (lf 13758603405)) (node (lf 7583703087) (lf 6715425576528734748700) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 7379517383576880857140) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735759) (lf 90162369667094) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47830836387863) (lf 9297843639466133225488) (lf 108862657576996) (lf 47830836387863)) (node (lf 3825655849) (lf 7527082316872943042590) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230484) (lf 9298086854736732602422) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310192311) (lf 1157562554328760358) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999887088878043278) (lf 7600761203478323494936) (lf 134153707094086) (lf 999887088878043278)) (node (lf 12685058221) (lf 9297996775047603634216) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820175514) (lf 8855365009061525962828) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445881521099733975230) (lf 17248878696) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102266259734699) (lf 7379535382582227583000) (lf 102266259734699) (lf 102266259734699)) (node (lf 14295834821) (lf 9150485875051465343020) (lf 14295834821) (lf 14295834821)) (node (lf 2105565) (lf 17248092168) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 91268860657676) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95668115996815) (lf 3482023) (lf 11006148630) (lf 95668115996815)) (node (lf 16174686353) (lf 7379535384781250838556) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 9298059832039456702516) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279994892218925104) (lf 1157532866709061658) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 7822131135164449013776) (lf 127554489745446) (lf 50029859676187)) (node (lf 16711622825) (lf 7822320294045380313118) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656798742) (lf 9298059835337991585850) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9445854496202495295672) (lf 11945787425) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 160531650773029) (lf 8043492068447412797464) (lf 135255500439656) (lf 160531650773029)) (node (lf 8523341855) (lf 7896161319033439420456) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 9298276018015710412876) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1157560360003092588) (lf 3416479) (lf 3416479))) (node (node (lf 97318390292621) (lf 8043699234030272217112) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 8043735273822407524396) (lf 40136939708425) (lf 40136939708425)) (node (lf 974887) (lf 1157518572118163468) (lf 974887) (lf 974887)) (node (lf 3424567) (lf 8781695091172493295628) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1613961) (lf 3506491) (lf 6567707501054132387854) (lf 1613961)) (node (lf 103915460059277) (lf 7896134288639582126104) (lf 103915460059277) (lf 103915460059277)) (node (lf 57729259970569) (lf 9371909854331165917228) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 1157532865769537548) (lf 7584161833) (lf 7584161833))) (node (node (lf 9346855575561) (lf 3228023) (lf 1125997771565187094) (lf 9346855575561)) (node (lf 12550840499) (lf 9150422815860589019164) (lf 12550840499) (lf 12550840499)) (node (lf 61029271330831) (lf 8855355988668131672116) (lf 61029271330831) (lf 61029271330831)) (node (lf 9445818464107209818288) (lf 17248239642) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6107160603) (lf 6641584550441164013584) (lf 137450094542886) (lf 6107160603)) (node (lf 67624193450035) (lf 9298077834343338311710) (lf 67624193450035) (lf 67624193450035)) (node (lf 122060287959238) (lf 9298077849736501100602) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827243499579) (lf 1157552659529269298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12148088997) (lf 6346436649659320827928) (lf 134156391448686) (lf 12148088997)) (node (lf 12819292335) (lf 9150548923247225389096) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8043744299713359953998) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1157562559160598638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10268844169) (lf 3211591) (lf 127552879132686) (lf 10268844169)) (node (lf 25841409253391) (lf 6346391615862070296604) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 8855256906177794457646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1157533965415399438) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 90170288537626) (lf 7674638256168252833928)) (node (lf 134702322573461) (lf 8043735265026314502172) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125265038) (lf 9371927873127721943092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980582645) (lf 1157536165915082788) (lf 16980582645) (lf 16980582645))) (node (node (lf 85835946946058649289785356) (lf 8043591143241168617488) (lf 107764085456946) (lf 85835946946058649289785356)) (node (lf 105015911276715) (lf 7822194198753371848744) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384981) (lf 9372026955618059157562) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 1157559257807093828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112224777) (lf 9297933715856727310360) (lf 57727112224777) (lf 57727112224777)) (node (lf 1056825) (lf 7527082324569524437036) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 9298140915524447191126) (lf 14967070879) (lf 14967070879)) (node (lf 3375385) (lf 9126985736) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1206988891270283277) (lf 3457359) (lf 90169885884436) (lf 1206988891270283277)) (node (lf 131404458746023) (lf 6641602571436743295004) (lf 131404458746023) (lf 131404458746023)) (node (lf 42336231399437) (lf 9150548926545760272430) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 9932382228) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295441557) (lf 6346364587667236257808) (lf 137449289236506) (lf 14295441557)) (node (lf 101717107957927) (lf 8043537107742221467678) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 9298059833138968330294) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 1157518573862993958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915351) (lf 9372026932528314974224) (lf 9002920942854914785348) (lf 52228882915351)) (node (lf 8389107771) (lf 6863008542915004121128) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 8855401035659521736776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 1126008766681628705) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8560081976655523119240) (lf 9297969744653746339864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1450145) (lf 7527109346167288709164) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 141296371245064) (lf 1056857) (lf 1056857)) (node (lf 3490079) (lf 137448081276936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 25840603766799) (lf 3490145) (lf 129752305074196) (lf 25840603766799)) (node (lf 7583703081) (lf 7896017197248293535772) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871693) (lf 9297978767246163886132) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084812974) (lf 1318934) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 84628054252200188107210772) (lf 7379400270195359711248) (lf 134151425392676) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 7822239229252087496734) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573102740) (lf 9298122883533751631926) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 113643749955258445950812216) (lf 11408850977) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270367) (lf 9150287705672744402968) (lf 127556905664586) (lf 270367)) (node (lf 16980091037) (lf 8043681228427855724584) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 9150539935839179931724) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 17248977012) (lf 1056893) (lf 1056893))) (node (node (lf 1417261) (lf 9297996766251510611992) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 7896125292435443646508) (lf 5839069255) (lf 5839069255)) (node (lf 2105553) (lf 1157559253780561928) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 9076599801972504543244) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1351829) (lf 3408193) (lf 9529638926) (lf 1351829)) (node (lf 130304007577741) (lf 8043735262827291246616) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485861384) (lf 9298239971626505338924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 1044912086343491596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3408249) (lf 1044943972181000214) (lf 44531361882121)) (node (lf 64325524299827) (lf 7822320292945868685340) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967751) (lf 7896134304032744914996) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056437) (lf 1157559254988521498) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 7379472327789397770256) (lf 7305793452179133595690) (lf 120407194837147)) (node (lf 32439015923739) (lf 9298113863140357341214) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830145734) (lf 7896161328929044070458) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204713140443) (lf 1107983372787269665) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3154452519) (lf 7822176175558769311768) (lf 137455463252086) (lf 3154452519)) (node (lf 17114325167) (lf 9371927866530652176424) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 9298239990318203011150) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 1157562559563251828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490135177) (lf 3490121) (lf 8781695092272004923406) (lf 13490135177)) (node (lf 61026049777679) (lf 7822131141761518780444) (lf 61026049777679) (lf 61026049777679)) (node (lf 181424653697099) (lf 9371783754641110941742) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 1157555955648282638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221207) (lf 3506557) (lf 8707628899397204787226) (lf 221207)) (node (lf 6936804533563976614036) (lf 9298122869240100470812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965263) (lf 9372080995515052818484) (lf 7583965263) (lf 7583965263)) (node (lf 16443416757) (lf 1044925280483049505) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736230924) (lf 9371765723749927010320) (lf 111062620389426) (lf 85837127663781805736230924)) (node (lf 138001528610971) (lf 7379481348182792060968) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 7600977402648716738632) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180221) (lf 1157562556342026308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121824421) (lf 7527055291976643887128) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564861) (lf 8043591158634331406380) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 9372062999808240975958) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 91268592222216) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10537279629) (lf 3359063) (lf 97866467393556) (lf 10537279629)) (node (lf 8781442908838841073806) (lf 7822194192156302082076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 9298140893534214635566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1044916484390002708) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136348821) (lf 7526956208386795044880) (lf 9076545771971115532324) (lf 117110136348821)) (node (lf 135802505322663) (lf 7600833264370896437278) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 7896125297933001785398) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 17248337958) (lf 16712130743) (lf 16712130743))) (node (node (lf 52228882882575) (lf 6346382606463792283672) (lf 134153572876356) (lf 52228882882575)) (node (lf 4094009373) (lf 7896026211044618059816) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 8855419050058031251528) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747998) (lf 1062960569982205985) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9297996777246626889772) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 630578723279699976) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 6051225687487578062860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1215997190170869775) (lf 3244397) (lf 137448886583316) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9371756723147742019612) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 7896044232040197341236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 141303216979990) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711117960) (lf 6198817656675055681552) (lf 97867675353126) (lf 972865490711117960)) (node (lf 12416639157) (lf 7600896314765679738910) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 9150666024534118629430) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775554777) (lf 1157555957527330858) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319071) (lf 6346391613663047041048) (lf 135253487173706) (lf 1319071)) (node (lf 4228341791) (lf 7896125290236420390952) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9298122895628379537484) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 1157555961688080488) (lf 2105597) (lf 2105597))) (node (node (lf 59926403964941) (lf 7896107267041817853976) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661570236615) (lf 9371864818334892130348) (lf 117661570236615) (lf 117661570236615)) (node (lf 974953) (lf 1157506477490077708) (lf 974953) (lf 974953)) (node (lf 3457325) (lf 111060070252556) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1122313) (lf 3522881) (lf 93468018163726) (lf 1122313)) (node (lf 6936768500368374268044) (lf 8043744270026546003992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 9372080991117006307372) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 1157555955514064908) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 13556596758) (lf 82209907429036952849055752)) (node (lf 64325524299813) (lf 7822338307344378200092) (lf 64325524299813) (lf 64325524299813)) (node (lf 131406606491851) (lf 8043735278220454035508) (lf 131406606491851) (lf 131406606491851)) (node (lf 2056371) (lf 1157518573728776228) (lf 2056371) (lf 2056371))) (node (node (lf 119857371906203) (lf 8043555114444149587984) (lf 127554758180906) (lf 119857371906203)) (node (lf 94905178124558541550665754) (lf 9150566932148176764958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 8043744288718243676218) (lf 8120901719) (lf 8120901719)) (node (lf 17114816699) (lf 1157533969039278148) (lf 17114816699) (lf 17114816699))) (node (node (lf 12215189671) (lf 6715389545532692463640) (lf 12215189671) (lf 12215189671)) (node (lf 516145) (lf 9372080988917983051816) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 9298122900026426048596) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 6567671468958578475016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 882786895388655636) (lf 110512261177481)) (node (lf 97318524510351) (lf 6346436651858344083484) (lf 97318524510351) (lf 97318524510351)) (node (lf 119860593524939) (lf 8043699246124900122670) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441399271468) (lf 1157562552718147598) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 5704491029) (lf 3408255) (lf 108861986488346) (lf 5704491029)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 7896044233139708969014) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 1157555957124677668) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 121508719730843) (lf 9298059812248247402512) (lf 134152364916786) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 9371729708147047514152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 9371864833728054919240) (lf 14564270233) (lf 14564270233)) (node (lf 139104127525053) (lf 13288611910) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 97318121824393) (lf 9297942723055982067736) (lf 97318121824393) (lf 97318121824393)) (node (lf 2105535) (lf 9371756731943835041836) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 9372026973210245202010) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 9076599799773481287688) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 8781532965983954173972) (lf 112710479126669)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9372062977818008420398) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 1157559254585868308) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691192343) (lf 8043465042451602014224) (lf 8781451909986754379812) (lf 3691192343)) (node (lf 1107989974287311014) (lf 9297942726354516951070) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135043605) (lf 7822347328837284118582) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 1157559255793827878) (lf 17114783959) (lf 17114783959))) (node (node (lf 86441664369572614550765582) (lf 6862891440528599253016) (lf 127556637229126) (lf 86441664369572614550765582)) (node (lf 12685107373) (lf 7379535391378320605224) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 9372026963314640552008) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 115457138711701987074490430) (lf 1126010965704917025) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 163831125213227) (lf 8043600154838469885976) (lf 163831125213227) (lf 163831125213227)) (node (lf 178126521466949) (lf 7896107278036934131756) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 1157518571849728008) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 6125057699778824273932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113810124972175) (lf 3408241) (lf 9224480003735157653524) (lf 113810124972175)) (node (lf 16174686381) (lf 7822239228152575868956) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898083468) (lf 7822320306140008218676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225898279995991999184976) (lf 1157515274522755098) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 8781541983078813581350) (lf 1269787)) (node (lf 12416622761) (lf 9150422816960100646942) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 7822320309438543102010) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360888) (lf 1157562554597195818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 7526983234382605828120) (lf 9076870052035007725642) (lf 1351717)) (node (lf 8523341879) (lf 9371864816135868874792) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 9150666036628746534988) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 1157555961956515948) (lf 3252619) (lf 3252619))) (node (node (lf 90673421238059478307651596) (lf 7600977376260437671960) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 9298086849239174463532) (lf 1646665) (lf 1646665)) (node (lf 909383) (lf 738678858970333196) (lf 909383) (lf 909383)) (node (lf 3424565) (lf 134149814779916) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 40134926082057) (lf 3227973) (lf 108861181181966) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 9371927857734559154200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 9371756733043346669614) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355549880488) (lf 1157506477624295438) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 6493974569610265067656) (lf 3277179) (lf 16375513110) (lf 6493974569610265067656)) (node (lf 93091568025198314593337364) (lf 9298077833243826683932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405532684431) (lf 8043744285419708792884) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 882795691481792545) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 6862999522521609830416) (lf 135251339690026) (lf 1286173)) (node (lf 138001394393267) (lf 9372080983420424912926) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 9150566947541339553850) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 1157552660737228868) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112241189) (lf 7822194189957278826520) (lf 57727112241189) (lf 57727112241189)) (node (lf 499761) (lf 9371729710346070769708) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 9298239993616737894484) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 6567707497755597504520) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740957921293) (lf 3457357) (lf 7231817312605183361044) (lf 24740957921293)) (node (lf 96218744414351) (lf 7822176177757792567324) (lf 96218744414351) (lf 96218744414351)) (node (lf 14631420107) (lf 7896161322331974303790) (lf 14631420107) (lf 14631420107)) (node (lf 139104127393965) (lf 1157515274120101908) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 3539327) (lf 127553684439066) (lf 46732801187861)) (node (lf 65424633258007) (lf 9372062967922403770396) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448525) (lf 7896107283534492270646) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 1125990074983677985) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939732) (lf 7822347307946563190800) (lf 9076843017243103920178) (lf 8117414157133615939732)) (node (lf 1548349) (lf 7822230227550390878248) (lf 1548349) (lf 1548349)) (node (lf 67626206978075) (lf 8855392028460266979400) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513899808129212) (lf 1157555959406379078) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402121) (lf 7527082313574408159256) (lf 128104447402121) (lf 128104447402121)) (node (lf 2105533) (lf 7896026213243641315372) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 9298276037806919712880) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 127552476479496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758734477) (lf 3375457) (lf 8560181044298291658772) (lf 13758734477)) (node (lf 3288703017) (lf 6862999529118679597084) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 7527091336166825705524) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735727) (lf 141298250317846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 111061680865316) (lf 47832447000599)) (node (lf 3825655833) (lf 7822230222052832739358) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400518164) (lf 7896161326730020814902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371592886) (lf 801734202965245994) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 999903581619609754) (lf 7822122132363240767512) (lf 135253218738246) (lf 999903581619609754)) (node (lf 12685058205) (lf 9371783751342576058408) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331803290) (lf 9298086866831360507980) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099197104318) (lf 15838576673) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102266259734699) (lf 7527109335172172431384) (lf 102266259734699) (lf 102266259734699)) (node (lf 14295867589) (lf 9298059827641410191404) (lf 14295867589) (lf 14295867589)) (node (lf 1810593) (lf 1157552656710696968) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 93467883945996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 113260302041231) (lf 3506545) (lf 1071946878649925654) (lf 113260302041231)) (node (lf 1466419) (lf 7600896313666168111132) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 9371846808334429126708) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 891797397272313882) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 8043492064049366286352) (lf 129753513033766) (lf 3959660571)) (node (lf 16711622809) (lf 8043681222930297585694) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822102) (lf 9371846811632964010042) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056315) (lf 11946696754) (lf 2056315) (lf 2056315))) (node (node (lf 160532187643941) (lf 8855148807692109463576) (lf 130857722298476) (lf 160532187643941)) (node (lf 12819325111) (lf 8043735271623384268840) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 9372062994310682837068) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1126029657402867745) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577771) (lf 8855355973274968883224) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 9298113870836938735660) (lf 57729796874311) (lf 57729796874311)) (node (lf 581671) (lf 1157522970164740108) (lf 581671) (lf 581671)) (node (lf 3522871) (lf 9076842996352382992396) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p33355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499c664860d1ca21dbc67a92451eda18ac5e185e30bba0f2c1e483c5077e08840a18a7b24a205dc3b6877319e21dc4679926719921834290876305da02e43758c69112a060c3c08b550fb2099c00f81aca4d71db43b98cf10ee233cc9338cc90c1a49143b78cf524d61f8c5e1926d0c563db2935c76d19c6499c93685dd0bce49143b6876f19ea1dcc6789267199249ac66a84770ee233cc3068f6d0c56017c5e1526d8ee61dc430e526b8c520f447915267a48a1db43b98cf10ede33d49338cd50c523d82934c7710ede0f141df86b70d22004400982aea4cf499c9228f60a4cf49143b6877319e21dbc67a85e70bba18ac5e183db24cb017c23b4aed8ede1db467a83530aea1dcc67884bd04d205b43b88cf30ec60f2c375888f11221df43bf87b50f3e218c09680930b9a03dc0a5806524562bb20a8c76f0eda33d43b185d507960edc2ba83530b9a04b41d6815101ee057c576525b807a0164497816d24b5497e2f183c523b5496e25e8096a48b1db43b88cf30ee61dbc2f185dd0baa190492285170a3a14846748ce319920f6427292598d1a1422922c7730ede190492286270eda1dc46798cf50ec6178c2ee85d524b202d492d869b0d3a1a7c6718c6909ca032406783cf08be0f644ed8a7b199205ac2ba835324be1df43da88a702561ca407b855719da498e2a18f4aa4bf1db43b98cf109721dc467982ed02d61d8c2f185d50f5220a444780e708121ba427c86b90a1233a292dd259016a4914313876d0ee233cc3b98cf10ede33d43b185e707960f2492d8a7b02d215d41a992570e560e8c17582ed114e22bc5aa89db0efa1e0c43b87bb0cfa04bc25c84bd007a33244978039014d496e92c80b50ee61dbc3208643248a189c3b6877119e633c43b1925b0dd6223c44888970efa1dfc3c188a710f21ebc92f89db02d603ac00b924f125e498613484bd0cf9497e3b7876d19ea1d8c06280c319c631a42b6925d869a1caa92dc2ed05ce276c0618c68a4b31dcc3b786410c861db42ee83cb077e496492d8a7b00c2050a92dd2450c4e1db43b88cf30ee633c43b78cf50ec6178c1e583c50aea0d4c3959257114e0e8c17582ed0efa2d544ed887701ea19f401c84b9199149663b6877119e61dbc67a85e30bba1a6c34e84e919c5495e1a985750dd61cac92ac88f24a722a4453525181e2276a927c5e707960f2402c80a6a49b1dc4925c7730c3d49268e18180a3931f443e9c85d104505ee7588f1f02f61f4c8e483d6a48f1e143d852458eda1dc467987730c0633c2921ce590dc6394275aceed1c2a07a475a52418ee61dbc321523f8bc60f2c1e280f0a47b0cc414543338666045291dc7730eda199244dc5e70bc6003400084288f13226c3c452398532060291bc7730ede190291ac76d0b5e17aa919c6170df948c62b4858d24590dce28b876905c20dcc361922f875a1ba49048810a45b481c09752138baa1db4909522b876e17540b051ff8b9a47fc26f52298eca158c38392258b9a48943a952278b9a4754912d1f110bd381e0b8857d1c0d1fd63fa82a0916722cc45a88a4a44705c41ac837f0799482e1c381912422482a910c26b0439381e2d185ea8d171dcc266868a9c07380c70383cca43f1a4c16a521d87b215fc237521b8ee61a2a71ece3f1c7a0f3290cc4350945203e40783aca42f10d423952158332070a8f9d1f30759484e33384a6a4231a5416b520fa3e21eca906c78510d5482e0c882d0a4131dfc44852078b9a1ed44548860a403158c9005205a3be049a901c8a90fd548062c6920085370dac14d52018a26173426d91ff90c247f6454884890cf1e0c43385cca3f70d448fb51f98ba2128a8fbc5710c5e07e422a87f1108321a442051f585b61b1c1d691d523e720348f8c8b511650a6e1a082db05020eb414d87f51152203a8f7c5350df5186e30d86fca3db260c34f8980a3d709cc1ae81831bef37e46fb83cca3d309cc1ae8183042d3b067608ec30799479e0b991db0bc60f328f2c2a10f6e478e44987f681db05cc076415b82de056a8f0c3d90851477e3dd83ad0f06205276fcee11dbe0f32762cec51d8e0f328d4c42f2352075a8eec1730a6e03ca8edc17301e51e663cc889d1069228642e88a08eaf1d942cb8756900322d440051d9907e21f43dc51d78eca166c3ab51d58eca1d5a8e9c8a90f6947463b5867b239f0eb443d887d102547364548876909f22d44274845916a2112436c89b10d91dd63ef877510da18da6c7c7730ede1db46c986531b1d388e114822f1c451f8e1e483bf0026003411047778eee1f8a6d5c7730ee236aa3bdc77b0fd1472e3f483d323931dec41251c7913a1e62677c7730ee218443098cee9b5718443098daa906f222441b51c58be63dba8e1c77b0fa546668cc86971e0547063b9876f236946fe0c091bd8f961f7a8dcc7730ede46e266dc65b0ca6336a8ddc0431c2946e61028642a36f105430e51b588be19028d9c0bd1cad46c62f185dd001e004c27751af857639ca3e5c89b0f951e3e44d878ea35b026404051ab8d8e315a8d1d1a307a546a63f391a790ba20e28d2ceb9033e3dc28d1c8331037226c40d51a1888a0f5a413c89d104d1f8e3f181d6a33f22243f1519d8c5a18bc6da519b8ee61db41208666a33302cc7435197816239a28cac4b904ce184433d519387920f148c8c1910389) (ReplayFast.packedGroup 6 0x36c292bc62d182d49163b7876d0ee6370c2f383cb07920efc05382211292305c021862d1c2946ce3b9876d236547361fe8f3aa3931dcc3b886250eda37045108b931aae184c8d7c01f1bbd3c4678891af1db146ce314862f1821371e3b987710bce178c212861c9aff138c9344d7b8d3e46ca69bd1c902fd0ae63b98771037e187a131cd37057248dc3b6876f1b021dcc6bd87710bba0f2c1e483bf04c635fc1108bef0c5638546f0800302862a8401f893d005200ac3124d7f84c634dc30082b9246e1dc43b68d7f0ede36043b98d7b0ec6178c1e583c5007a000400492451bc2371c07a862b14062fbc29282ed00a21bac49e889904d212f404b8e2d8f0a1e92131cd370c020ae491b87710eda35fc3b78d810ee635ec3b185e307960f141df80171c5a002407a8a030a4a0bb4131893d00a2013c5f78aa10c56394c92b80b90d360ad464542638ee21db46bf83cb078a005c2f18e2d001203d450182ed0a4a003401e8d37239a180491b876f1b021dcc6bd8269097a006c1318bef00b62a849358c8b0fd649c634f80b91cad49ae1df82b9078a4946157924b8d220ad2131c7630c56098c33e8f2310f20f4c3bf882311221de437587d10d3e05fa716c017078a0f2415c876d239a2ddc0e192370ede36043b98d7b0bce17741e583bf0442029c5f7893d0c563ad470a803f010e2a847168141047e0774086807ca39b1dc40cd924b1a6f0ae491b87710eda35fc3b98d7b07920efc8e6822124a22ddc307889b0002014469b8ddf003a24f2933c0191bbd494615c9237239a0efc1e48221078a00040e651cd857248dc3b687711afe1dbc6c087731af60f241e28bef0c563db4306860f1a6e2ddc01881cc8573002c15c47eb8ee21dbc2f185dd09ce1ada131c2630c560d440fc867d239a1faa15cc7710eda35fc3b98d7b0572183c5bb81850eda1dc46bf87731af60ae43068d370c1e2ddc7bd893d246e1dbc6c085dd07960efc5f7862b1c2a00fc550800f02853dee2f383cb079200dc05342b99eba1dc43b9861f0eda0ae40c38c8a8d831dcc3b881b50c3d0ae67ae92370ee21db46bf876f1b021dcc1e283b70d3e0ae47bd86911e121a3430f8f7d036a499c76942b98ee21db46bf82e70ede36041a68f5d0ee635ec2f383cb07920f141db92510d221a3430f81c1036a029c169893d018a05b413484bd0d823c4476c85f905724742928cf5d0ee21db46bf876f1b021a7c1df923707921dcc6bd862b17de494410e526785a6496e15e80c4a4a338643b987710eda179c1e583c90c3e07040da80a71bce3b5c49e85f9010e3e0c71882430ccd493e1e991c902f949163b8876d1afe1dbc6c083c5077e1a6c34f869d191635ac15a80b5019e03245508a0302d215d41a9812f0a4a0bb40758ddb8f6a22a43d44cf38f0221ea678c52524ad2bb61e483bf03120004110492f9bb637641fd8dde8feb1bac20788950fb321f4416479d8426190a0bdc013000e07320a8c1c5000a072a062c7730ee21dbc3b687630bc6177467a8cf119e6499c66484b90a421834935817b018a276c0b582ed0f3a2f0c131862b0cfa21e43bf87ab1056054407587d9081d05460a8803d0eda03144ed92671992179c1e583c9002e006c053892e82a31db43b98cf124ce332425c877119e618343b78cf50f3a2f0c315876304c619f443d878110ca204c43c877f0f5621dc3be87eb0f6a05ec9228f7b0d3e31a41a880c513b60bb40b5926b0a420f141df81f902ee0ad405a80cf01ce054453d479d8eda05ec935877319e21dc4679926719921834922876f19ea0f141df87f50d3e31a43ce8cd50c523db457680d105692bb63b98771030618923ecc3cf016a13ba3cec76d0ee233cc06289db05da05ac9338cc90a421dcc67884b90fb22bb401e806100b229ec497826924b61e743cf87a10efa1dfc3c087b50f56204c432815101d12bb63ec876d0ee233cc3b78cf50fea1a7c63480c513b60bb43b98cf124ce33243068521097249142f385dd07920efc23b8221079e05dc0c1840f16aa20c413381ad0fbb1e143ee47f58eda1dc467980c513b60bb40bd877319e2499c664860d0a4212e4922876f19ea1d8c2f385dd1ef61bac314889519aa1e0441687d9081e2bb41e784768fb31db406289db24ce332400b801b249e24ba062d26b0eda1dcc678877119e6499c664860d0a4249143b78cf50ec60f241df927124a248fc05a80c9018a31a453d834d05ce1bac3ec888f04421df40bb87f4a4a349ac3b6877119e61dbc67a869f24a231a2938c17b24d61db43b98cf10ee233cc922876f19ea178c2ee83cb078a2f0c3158f7b0d3e31a406484ef24df001c07a417b8ee61dc4933861d02f54946064923e95db00f43b6877319e21dc467992671992183429084b90ec60bb437588910efe1f640b5879f14f601544978269012d1f6601e876d0ee633c43b88cf324ce332430685210ede33d43b1925715da18a4497805919a905ee34d926b09a61db43b98cf10ee233cc9338cc90c1a1484922876f19ea179c2ee8f6d0c5618a45e18cd50fb211dc01e805900c224bc53d8aed05d60b9c5aa8c69030605ea3ecc76d0ee633c43b78cf5248a1dc46799267199218347b6862919aa18ac5e1869b24d614842f183cb078a138c3ec803d00b201844978a7b15da0bb492847d98eda1dcc678877119e6)) (q (ReplayFast.packedGroup 6 0x370c1a9857502d2178c1e583c51be2035451080f1016a4a540958e8f0f761e0c45784e281ab0a9c3b68773076e17541e5815f01aa2c728fbd2550dcd397e3b9876d0022001c1ed83df1aae36848fb92969be302bc15344e386a615d43b185dd0baa1a6c94742a78ede1db43b98dc306a615d40b487711b821d8c2f185dd078a0efc153877d0f6a229c2718df10c4e46bc3958729195a1a6c34e82b51b4202d40958e5f2382139272fc0f70dfe1dcc3b685dd0baa156c9318db69be335ec6f88e6d0eda1dcc6bd83bf0792138c1108c1103e6397a271c00509c54786239877904c539c634f82e70541138e153877d0f6a1dbc3b687731b8615d40b48d7b0ee237042f383cb0792029c4a388491b42138c34d869f195a49cc92e803f1822060c7388d572392032494b4e719af61db43b985e707920f2c05389470ede370c2ba8169054e1df43da84e30d361dc46e0869f195a49cc92e804104c621246d085e31ce24782939c7730eda21246d085e707920f2c6bd80a7128e20f43da876f1b8615d42f185dd078a02d493980f509de28841e783d904c6010425b92a708a9138e3b9876d054e1df44248da10bce0f241e58d7b014e251c45387b50ede370c1a985750ec6178c1e2872b0c4e138c05a80f5144202e465692731ce210a41ec826300824a9e3bc8dd1030600645c952738eda1dcc1e583c50bc602d407a8a21017232b42f383c91af6029c4a38d57239249cc0c1803f1821138e3b687730bce0f241e58d7b014e251c3b78dc30aea05a42ee925d0082098c23b83d91aae4a5c2718f66a52f1db43b985e707920f2c6bd80a7128e178c1e280f51baa006c51048498eda1dcc2f383c9079635ec0538947114e21243da876f1b860d4c2ba81690ee237043b185dd0d3a1474395862723ee497426f8041079e11dc13151f78ee61db42f183cb078a02d405d91f6a4e71db43b985e707920f2c6bd80a7128e1dbc6e183530aea05a42f183c5025e374405a801b23ef03d45104e718eda1dcc2f383c9079635ec0538947054e1df441e87b50ede370c1a9857502d217742ea8e71079e0f641318041096e04b422880f7233210ac70e855b252d39c63b687730bce0f241e58d7b014e251c153877d114e1dbc6e185750ee237043b185dd0c3e37c401f80411822098c0c18477195a189c8d742a78ede1db43b98dc306a605a46bd87711b821d8c2f385e30bba0f2c1e487a9111e4ab465682a71442149417680e901ce005c05a80bb014e36844a3801900362e4c6ab927302ee060c608803f23ee10a473884eea3ef09841e783d904c612dc8fb52738ec60f241e283bf056a0734738c69b0c021baa153c76d0ee64ab4656888f0ee237042f183cb078a0edc0789295019239c46d082a70a3a49cc17092a6a4e70f2c1e285e301e24a541db876d0ee21dcc6e087630dce1ae416a927301894ab63b687710ee637043d492ad144248fc1e483c5077e0edc00191e6a55b0b9c0b485250172039a955c16b0aea02e492e5243a486395a954c5571b6d35fe0b58d7ea54f0314952c68d05a949ce3b687710ee637042f185d51ce6142493952a391261eaa6bdc0090eda1dcc006800b252228843b78dc30ee237042f185dd078a0efc6bd86910ee61db43b78dc30ee237041e283bf0016002400682af195a1a7c3f592a19d72395c1488f0ca50f4a1c7a1529f90220eb26bdc4ef056a36846bd8caca53b1dcc3b68666a4271dcc3b685e7242619aa94dc16b01d6025c3d588930f3d033e6d080cf19594a666d680df01894a5e2a18db6a52b1dbc3b687731b861dc46e0869d0d3e36840648cac8fff1e143ff5293845a3b523fdc8b50ff54a461e483c5077e0edc00091e6a51f156437f8726a40f481c096528d90d21eba945c25d0cf94a267668ee504523cfa943cde707fa3c9a93cc61124f14a163b9876d0492199a941cf3b1e9a11f47b7527d8ee61dbc2208640a4bb0d4c09751af8d3e49726f0c0110ee21db42f385e3084a371c49791af1ab124be6f0892f1e2e100478f51af9b8e0f241e291af0bc6179c2128dc71eba49ee3b9876d24f6183493e527b8ee61db493d8d56a4cf183c93352818f7e217a92bc5cd248b1eac44988628f031e043d051cd8f0a216a3dfc8b50f7d35fe0758ddb025d0ab66bf8003055946ce7368f09078a0edc16a8f7d057e03126ffc3c5076e0b426f0c92f080e4732156c2630ee61dc41e283b71bc2187c30e819b07ee48dc3488dff055a1a3479591b30d820b4c92d8ecaa367491479147798ee61dbc3b691b324ae370a156c2630ef20ab47b092458012208e1e483bf044246cc922477983361dc43b786b709a63d8413187730ede1db4226928107aa208c3bc87d1250605f2940c009001e37e26ffc69104c63c2477c844d250237fc0058e9ca503098c3b9876f0eda4a0426983d510461de43e8817d0d223c24941c62d0c5e370a940c7710ede1adc1538f09089a00246ff527f814e251a6f0c263246e497c6f0527d8c262e4a6f0c3c9078a37848d7c00f039937862f385e308521dc43b7876d239237843148dc51ab628945cb860d235d37862f385e308521dc43b68f6d1e4637842038d5924f7183c5b45279803a377a93bca230d86286a93ac76f0eda1dc46e287731b86179c2f184291ab6183400d8ddea4e71b0c6d6526b8ee21dbc3b68dc50d86) (ReplayFast.packedGroup 6 0x5043b7876d157a1a3c608868d03c607940f38787088232b43da8e931a4608145108ac115721c1454547b58f6a2ae45458109146932b62f385dd079648ac03d8cad07e20f6c2374d238ee61dc473b8e910bde3a2430f861d03360fdc20a924f1cf9288655e868f18221e1c0f281e301921db42f385dd07960f241df83b708e6088421f8cad092648ac12986c10f6a288474547b58f6a2bec07e8d2294433a343388e888f0f17741df83cb028203243b9876f0eda098c156843d0c8234ac51086291a4e1e1a695c0c90ede1db45608ab915161c143148f809a4f36f40818d2c982317742ea8558957b17742ea8abd0d1e156255ec68f0d222af25c9c005042d2af655e85dd077e0f2c0a08c1117263a1a656c495087d2e4e3b68d230baa0f2c1db80fd02be2bea55ecabd17260c4c18a8ee098231dbc3b68ac115722a2c3828abd17273bdc1878f14963b1dbc3b6871a8f0b1e143e44abd9cf23a4c1888e7a94433a2c70a81211ca5251e8e7867c909303243b8876d1a56183c5af47b5820603ec58d477987920efc35740d58d1a033e28483f2819b3b447b982bd1e0d03263b9876d0bba0f2c1df8d7b01922af40a18003019e35ec06680d51c3103366bd876d0ee6032455e83bf0bba0f2c0a180cb8ee21dbc06580cd0d6d035606a876d0ee6179c1e483cb1af6029c4a380cf0bba0efc0648abd0282050c2f18de7010e38c492f8a210036355c008846f084a125421f810f00fd033e1df8d7b0bba0f2c3b6877301922af40a1876f1b861dc46e0869d0d3e033a06ac76d0ee6179c1e483cb1af6029c4a380d5246e17746bd83bf07961db43b980c9157a050c1e482a7801e088206ac2631af61dcc3b7876d182219243bc91ba819335ec3b7876d0ee6370c3b88dc10bce0f2c1e483c5077e0edc15380c9014e479c4a38a2101aa098c0208dd101ca00646f78b93055a386434f8cad0f6a1fde32487791c291ed61e483bf03061abe91b822081ab179c6bd80d50bba397c23740c981aa0a9c3b7876d0ee6370c1a985751af61dc46e087630bce178c2ee85d5002e1abc6d080c91442149417687f70d361ed4131921d08e6189c39588a70efa223c37386b90a1236b427c83f31e711ed60b4876f0eda1dcc6e1857506a637c43da812d1af60f241df8045182249f400282208fef1dbc3b687731b8615d41a980170d5e36846f880c914421dc46e0852505da1dfc05a85e30bba001c27747b58eda1dcc00b86af1b420324510876f1b8615d41a98df10ee2370429282ed0efe02d42f185dd0f6a1a6c27447b58f6a1df4447876d0ee6005c3578da1019228843b88dc10a4a0bb43b186eb0bde1b9a3c3ce83089237ca3bfc1691a4d03266f880d50ede1db43b98dc306a615d40b48d7b0ee237043b185e70bc617741e583c9078a0efc0789295019202d4656812b0f6e1eec3bf87830fee22bc738872b02ee189c11091e08d5f03543b687730bba17541e583b70d5e03dc0af8b1d01fa4aa2357c76d0ee21dcc6e0851d0ede370c34e80d506a615d40b48d7b0ec6179c2f185dd07960f146c88a2101e202d409587b70f761dfc3c1884b115e137c39583cf08de098c156844d1c3103563b7876d0ee6370c1a985750ee237042f183cb078a035407b86af002e1e1c6d08d91144221240784d918a3a05a417680bb1a4f03ac6ed812a9093000c35747878d5e03543b9876d01ee1dbc6e183530aea05a46bd87630bce178c2ee800709ce139405a869b055a04ac23b87bb0c4e1e0c457872a8d5f1dcc3b680d501ee1e1c6d083c9076e0efc1e291e70ee2178c2ee86af239218740e6800f0026139a357cddd0ee61db406a80f70f0e36843b88dc107920edc1df83c5054e479c51082ed0a4a1abc6db85530ede370c1a9857502d21d8c2f185d501ca04ac3da877d111e212430086eb0dd21a6c34f86b9195a1a642848285253121262f385e307ba10a23c3c76d0ee21dcc6e083c9076e0efc1e291e714420bb429285e7079635ec05389470ede370c1a9857502d21d8c2f1869d01762124095877d0f6e1ea4447877f01d61bac425801b0c02137c6ab83cf08511abe3b687730bc617541e583b70d5e163c2c9858d1b222c746d68163092a141a357c53b01aa047c08d853b01aa03dc3b9876d0bc60f2c1e286af1a4e03c43c38a2101720a1c6564de1842e190a693c53b01aa03dc3b7876d0ee6370c1a9857502d202d409587bb0f0622bc6938d7b0bce177421e8e5f08ed349e3b7876d0ee6370c1a985750ee237043b185e30bba189c395843d0d361a7422f84e51b411abe06a80f7023e17541e583b7087e1abc3c3811702c612540018de08f0f35ec3b9876d0bc60f2c1e280f11bde3a3c51046af8ee61db42f183cb078a0efc05a80f1144202e405d8cad1b421abc15940d588560a9c6bd87730ede1db42ea83cb078a0edc0af8b1d01aa36dc07e85931be61e1c51080db018a3a3c05c8cad1a4e3a4c38d8283243d349e3b7876d0ee6370c1df83b70dfe1c14693828306713a3e3b687710ee6370417685250ede370c1a9857502d235ec3b185e707960f2409587b50efa1ea443080eb0b9a005c047927e8f0f1db43b983b70baa0f2c0af8b1d0b2603f43b78dc306a615d40b485e3078a0efc07880b5252a04ac74787b30f0e21542a386ff0e0a349c271c691067103563b7876d0ee6))) (q (q (ReplayFast.packedGroup 6 0x1fd400987a1114f37bc6ea80871c3d1f6e004814f0fb51e9629284bd04d205b4306801b012e103c3d2887b903220c23fac76d0ede0f2c1e285e301ea289427185e70bba10942778d5b1b4a006c05d8dd48fb7138c3b7876d0bce178c006800b084a20b49438d5a829f1dbc3b687711b8a0324510814e8f47138c3b7876d0ee237141e283bf2486395c15a8e3f0d2a32bc1498e408f43138c3b7876d079617741e283bf016a050c15a8ac1017232ba0a7c76f0eda1dc46e2814f0f42053c55f8c11084201643b6876f156225240b680170fb621a43d18095012e1fd443d887d112a1ebc3b88dc50ec6229c5cb80390382289429280eb0dd602d441647f5807a03243b7876d0ec6179c2ee867b0cfa2ae431387f51e2d229e0cd924c8fb71db43b78ab11292053c608842100b22afc00b87711b8a03243b187db10fe19ec32588a7031a06fc5cb82eb03552ac6015814e896b02ec2b78d7e80b3005c271876f0eda1dc46e280c90796179c2f185dd079217142df84bd096a25246c080a3006e00d402c8057007a2e5c5128c1715820bac1a78d7f01762ac2608c5e70bc6053c003842295db394415a8299195d2afe064876f0eda099c1348b97006e252255cc76f0eda179c2ea864b090a129c6c94a3589c61dbc3b685e30bba0f3c26b8a34914f179c2ea83c9076e229a416c4e30ede1db43b88dc50bc617741e283bf056a13bc26accaf0d4236920a7c76f0eda356c00b84e3079617541db8163163e20b4512926d1ee238ac735814f09a920b61e585e3078a000c07844d582ce1dbc3b687711b8a1484064860d0972138c3b185e30bba175417680dd1b62143435c86e91122225444b889310fa21a4431882d0f5e173420780eb09aa0f3c558c0b5146b13bc6d248a7894e094c3b7876d1b26032462c86550ede1db46c9877318b219ac0358e2e8c4b21a43d144f784d212f404944e3914e005c27b860109c61a6c3b7876d0ee2371406487730ec60f2c2ee83bf000e00043f58143158205a451a8d5b0c4a12e4290802d005228944a482ed04d21bac44888930f3e21e404b9261007e189c5768c16946b1dbc3b683bf09c617741e5800102862b040b48005002e13dc300869b0ee237140648763079200bc0158a2512920bb42928269097a1bac44888930f3e21e404b9261007e189c1108c1694470f7493448a7914e178c2ea9258914f1db43b783cb078a138c2f180f5144a1a44346876f0eda0f141db88a689ef138c3b7876d0ee2371406483cb0bc617741e283bf09ee050c51180f5144a28d46ad860d1bbe006c0278948946b0f2c27183bf0bba13dc44d814294470efc27185dd079613dc00081428f0f25249338b9689ef1db43b78787195e138c3b88dc501920f2c2f385e307920f1427b8a2301ea10a45128d5b0c1a377c00f8b97030e0732511c76d0ede1dc46e280c91eba2886306860f1ab600c45cb47f5889a11dc6c044f78eda1dbc271869b0ee2371406487630796178c1e283cf09ee356c51080170fea0bb40788a24944303243b7876d0ee2371430683cb0bce178c1e483c501ea377c512801b1292003405344f78eda1dbc56085e70bc613dc213800d055913de3b7876d0ee2371427b87a185d60bb45cb8039144913de20b801709c61a6c3b7876d0ee2371406487630bc617545108a250a4a3d743078b97006e252413484bd14461b9c35c85051b6213dc6c083d91b4a02ec72644f782d215cc02080970f4a1e8440c887d10d61eb42e684f701d1288e06484bd04d21dbc3b687711b8a14940b48891112e224c434879f0f5e025c0758041017636041ec8da494431dbc3b687711b8a032401c8b970c1e3d723c3c76f0eda2b041468787144228923fac4b90c1a14843fa4a2189c61fac1e583c50bc649ba3c3c7710ede0a34346869109c61fac35b876d1b8a032405c8e510c1a356c1ec8d81246e1e1a453c2d5114d138e00184e30ede1db42f385e31442109c6ad8011125d288627180111b8d24f667a86df0f05229e3c18cf48fef03243b7876d0bce178c1e483c5039a109c5cb87bba4f2356a3bcc1eb1d61138e00482ac87bf15d492e8c110e550ab61ef84e3055a00443bc477d8ee61dbc3fb826289c7138c06283c5076e1a4495247798bce1774920847689c71a341e583c50bc603c41df85dd02860f7c34d80c90ee21db42ea850914421e0c3be862b09c62afc3bc8ab08efb1dc43b68c15180e1de6361877889c71a342f185d50a121a6c1ef83bf0bba0f2c0a183c501e228843c184e301ee1dc43b6877d1b5e037c9208e6c8f071dbc3b6926b0ef236c23bec52505be05ac064876d0ec6178c2ee8cad0aea0d4c55c80bb0e56183c30688a7115e1df43c1888f0f761b9c09686c3180e36645c48d4d007e01142738f7b07b224f2510c0c90ee21dbc3b68763135225ac5118a25143628d41a8857505c218ac28b91f70e550f7e27185e70bba0f7c15680cb002228842374cad8aea0d4c395812b182322bc55ec8690f752ae61768cf09443178c2ea8a2124b20fd2510c5d507960edc24a843502c6045a1efca2107bd28d63b8876d24ed28860c480130fd51e1e064876f0eda178c2ea83cb078a0edc28491b301e20b5431480c524d636c4512877981be39ca1efc7790d221dc43b783c5077e0abc35b83df0fd5138e34783b7077e138c2ee83bf0796) (ReplayFast.packedGroup 6 0x1db40648dbb0c1e2e3a451c8a31c6d330e3b9876f019236d43818d1c98a7076c3214c518ede1db46c48d8b0e02361a618c76f0eda30c46238d1b0e023462625c7450e1530ce2a1843298631dbc3b68c511a2d030694883cb0bba0efc0604b338ee61dc4599414382863c525cac4f91cdd2e1679c8f6909f239a25bdc77316f50af615e8e611e220afc7644b7b970a36ac6a34b538ee21db4064927b172a18446ac4b518c1e18446194b3398a62ccc3098c3091470edc1e282d31c5e38847198e250e8a496a0a1c2bb1ce9030606081428fd31fa4385880b11450b063b9877116a233bc661860f19890af678882bd0582398a5a8c7730ee22d445a9860d16912de673280b11df52d865bc8b7b0c1a2d825cac7710eda49ec5ca4c259cde02c4785493d9e92178c2ea850d1cea13e415f8cd88d871dc43b6893d0d861afc35e8c248d871db43b8893d018a1b0c6254c5983ce190a066c3c5076e0b4c06680c4970f18345c34c519b4e1c0c6d44c478e0e1c1402c4c2f9eee11f479e4c158ede098c68387011a0930463b6805918a21c146174b9d973a19445cd4b979bf607bc7694aed9c3a11247c0465b8cb619540644abf80d201ac56a4ab99aea35c43158be8956311a4320487b82d202ec17480ea8f6303ac206887b0f6128d600d8261007e4a6a133c76b04ce184433e4a218bca17641af8142929309d4051493d985246ac62348a789a209f4052489186ce1cfa416c4bf243104f600080030279208e26385790bd519ee3b5867a8fef05cc0b147f5899e028a3edc76f05f21acc37c47c982e2050a3ddc1db24411ebe1a987288f570bcc07947a38a5216a426085ea82af0f44259845480db059c255806d0b9a4a040ab47a182121c1414090b28f3f05a41a2810302551e1e0a98545239a1f223bec51901ba039a357c16d008215cc09744e382d20d3c01f812e89ab1d9c2b686a30e550f76176852503bb173492280e681e714b407840598eda1dbc0798a25247e000c02c40f380b203cc001805907ba138c72b8005105903ce1ee84e30ede1db41e585e30bba0efc05a84ef0f0e050c3d140598eda1dbc2f383c907961e1c053894902da0f743b88dc50ec6178c1e280f3144a0bb429292750c021df444988910f561bac02c8d5b0036376407580b5146901663b6876f07960f142f180f3144a179c1e48787014e25241ee92750ee21dcc30f876d0ede179c1e483cb0f0e029c4a483dd078a178c0798a2524ea109402c87711b8a1d8c29282ed0c021df444988910dd21ae437587a109aa179c1e483cb014e17742ea83c5077e0edc0e1823f033201f404082d502be1254198846f0d5e077226ac4e30ede1db43b88dc5030e46c426a477d8eda1dbc2f383c907961e1c053894907ba49d430080c9097a09a40b6805900ca1d8c2ee879f10f2025493080190c4e2e5c23b8d810efa061441147a18f421e1e1ee8001001600243c347a187ba138c3b7876d07920efc3d080050006085c4168c171d7238640f48ef08f431dbc3b687730796179c1e483bf014e25243d0877d0c8208723bec76d0ede360460b80430ef91e862f383c90796029c1ee80590ede1dcc2f185dd077e0edc23784770f421254040923b049a0fc421486c11bc11e863b6876f0bce1e841eec4e30ede1db43b88dc50796179c2f185dd07920f141df8007001a004c0088143014e0ad407a8ac1129232bc51280b91cae3754350801b1b4a0f746ad47a5847e07923d1cda501762b023c1c7730ee246da02cc0591c51053e10b846f0c9101660a783cb0bc60f143dd8059083a03cc3b6876f0bce0f241e5814f0f76016420e80a5129210543d284e30bc617742ea83c5077e0edc5128ddd09ca00643d18b970562070c34a81630a122c7c3c1806719ea064462c47a38eda1dbc65787a5029e1eec02c841d082a1e1c2f383c9079602944a484e30ee237146d286a11bce021c0048e188f0f138c3b7876d0796178c2ee83c5077e0ad407a882d09de32bc51287871cad01663dd87a5029e138c3b7876d0ee2371406485e30bba0f241e283bf00b20ad43ed8caf0c1e2e5c0e6841700721e8c2778a250f0f02f46d240598f761e940a7876f0eda1dc46e280c9079617541e483c5076e01643078b97039a00dc01c8949144a058c58f806700d231646c9919307d624f202cc0b50f761dbc3b683cb0bc60f1402c8a25000603ca02cc76f0eda1dc46e28525029e1e1c00b841700b21eba3c3c7a50ede1db43b88dc501920f2c2f383c9078a02940e687868f5f1dbc3b687711b8a0bb46e580c90ec6377c0758abf0f5e21a444b887f0dd217d433d47bb8f7603243b7876d0ee237146ad860d24da377c3d280030fb7138c7b88eb10ede1db41e283bf15d91eee3b7876d1ab60f2c2f385e307920f1400b80a51292006c0798a248f4b003c3b7876d0796179c1e487a51292001405247a5800a002c3b6876f07960f142f180f5144a05dc27180c90bba0efc0a188a7158202ec05c8da5195e13bc3d2803f0082305c6c0818307b22e5c92687ba8f4b0f3c3b7876d0ee2371406483c5076e37443d280191ab62e5c1ec91eb0ef91e863b987710bc610946ad861d125d053e3b6876f0bce0f241e5814f014a25243d08011001e371c3fb47a18fb61db43b785e707920f2c0a780a51292178c2ee83c5077e03d40a18a251582)) (q (ReplayFast.packedGroup 6 0x17d487b4e79a41222e2403c7c7100d39de20a83f29ceb14ac37c4e73888a0f4c6ef881e9ce3089c0ea4e6f9a761d52736c42f08f20fc4735c3f70fe5399621485d30a11398e17882d4865f0c9419783cc9cc316241b387c89cbf223c92987269cab08ec729c1af032938fe1c481629c6f1124719c087009538a60d3817c9c4b066c0be4e1f83d611246ef87cf030137ce12481949be311146da8ddf08f2207c1f883f707a5377e8cf883710ca2de60ea842f0c6a088c5bc4dd58332065c111819b1b9537461fb847907e1372e0ea8dc7a37a05f26e2c1b70329222e334866504461d0c0ea86c911161f926bdc7d10fce35ea6e1c4451b83468c2174db583d636be2228d91885e363e419883b0f9636363bd8d7b82fa07546a3c19b04460652036c37900d934ee43388bc9a5b07bc2248636826304c408d4cf1889210ba656ccf310c528d61bb91f48f63148c3d8478782ce1e1a45ac169245922a60b49204913b05a4918489386e248a2444c4bb14690f760b583dc87bf05a41ef488385e2482a25ac51f096921f62b78d9090f705a46564875879633c2437c51f10f51df60b5877c82af15ac0ab47af8ece1eba434c769235d21761e5928890b31dac94548198ee248ca30dc7710c351bae3b486ea8dd31da437446e58ed21b92096c169025904ae0b4812a824f05a4093412982d204a2097c169025d1d4e3b287528eab1d943aa474f8eca1d3a3a8c7650ea102460b680908dcf1da4373409782da025a049c16d012519de3b586768cfb1dac33e40eb82d603aa073c16b01cd03a60b580e88e4f1d9c393472b8ece1caa394c7670e5119e63b586789013206440447bd90321ef2417c86910b1202e434882e8f8f21a43e3479590161e523c9c85d0f25211e43e8846907f21f441f47ef90fa1fba428c89310a1212e449884a9057224c41547fd91261ff242bc8a910ad20f6454883c900722a44014855916a2152435c87511052196444886e8f2322243c8478b913a1e2a2e6c86b0b99218e43285cc90c3218c2e6485f90c2173240ac85f0b990eb640a83ac9027204c1d6415382ce054a0aac16702a902560b6809484cf12e413347f78b5a1fda09ec171027920b62d1882c9a571dc48f748918ede22424a4c17512911fd60ba87f481e705cc07947bb86ae1eea26ac34d09a913de0b684f68f3f15a43cf4cd98ed64982618c65b1b1d029e0ba80a6814305d4050409f82ea027a052c175014904fe0b8813e814705d4051413b82e204ea0a0c1710281058e0b7816282bf05bc0af46898ee61a22343c7730d0d2e1e3b5919481eb05cc07a40ef82e603ba078c17301e11d063b787408dfb1dc437e47618eda1d8237dc7710df51be63b886f88def1dc437b46f58ee21bd20aec16f02b905860b781608ebf1db43af475d8eda1d723adc76d0eb51d663b687588e7f1dbc39f473d8ede1cf239dc76f0e751ce63b78738914f05d445347ab82e61eaa5c2c3cb1dc920460d583ad10221f5e44987d696f319bc23c8668902f0eb42e6920d102d20361d683171002203249ec80d075922861d68819102d095624f83f4849f093c1d982548fe711141e945078ede3e1c75b8f771e4a3e0c72a871f09ae0a6464d45058572371a242c8b50fe50f2e1e5869716f217dc69643cb9e7235ec28385e70baa0f141db8cd9094e34ec1e582d50a0a3e1c78a8f931c6e121449e45058a0e30945c28d2a8797228469d86c10baa179c2838cd9094e0f2c2ee83c9077e0edc282843b087e156419881e3170e0884030816302292e1e3b987710bce178c22f861d05721092282c5070a0a30c47b545058bba17542aa85e30a0a3e145c38e2e9a77141c69d8c251a8e3daa69dccd90a0e0edc1e482530baa179c25385dd1b1a10fc69d81e49b1b3dac6188d2c99b322841e585e7079236bc11f87a519b207840ca8d8d037e01f402880a69a8f0edc1e282d3057a351c0624daf8bee141c6d6c5ff1da936361e585d5076e36326d5c69516f1228645085071b533cfc6d0c5ed1e753636198815e9b1708fc0414d8786620792450c8a11af71a546acd1971e05355e2118d49800e109a450c5f71a9120e638588a11071353610581e29a93141c7b785070bde3e12695c5e30baa141428385e719b2129c6958d478e8a3da2695c76d1a56362a66cc3c5076e0b54628c23f033130c62f185d50a0a141c2f384a1170a17742ea86ff0aaa1db46288c3108fa0cc47aa8cd90e8a36a269dc3310ab134e611f8289033134b62838f629a5712147144d27845e38a2691c505170a30c2283d19b1a461a543b8876d0bc617541e283b705a2141a691d19b1a463b342fd8ed89a4717fc2fe8f448a0f141c36f479b90ba1e6a0a1c1431db933c67728eeb07f63b8a5cac3cb0bce0f24052800101452cd63b98b35172a184c3078d38972b1dcc3b88d8d0c2234ea5c5c69d1889222e43a888a913f21d444f4b618ee21db47688ed91dba1d140648c570c1e2cda5a8c69f25412cbe3b88b2e966b1dcc3b88b6096672e546788f3e965f2ccc5a88b350c1a2cba5b3cb8b0c1a2d9a677ccef044e08bc7774cefa5263b1a5bdc77116f633ba68dc1eb03ad2e5624184851e652e1e2ea85e700ca129c7c38f3f1ea22e1c23f8c50970f2e5479f4b7b8ee22dec6d58b8699e311fc7a84cef96f635243078b6499b3498c7434cc58ee2) (ReplayFast.packedGroup 6 0xb4e76583c5076e0b4c92d8ef88287050c361c6931c1217e42fa8ed885770cd40f241439c12050c2fc8edc828738240a186950e8a17e476c4143878a0edc168805f1c121dbc3b9864115621dc43b685dd0baa1b0c36f8c210286193462a87010576313477c845f0aa9308e21a8554857739a415d8ece98431dcc3b88c29184e194461183eb0c3a30843068f5c8d87178c2ea8f690a121b0a693cf6719b7135c726405f80be35625cfc3f316c31b6c6d04b2f9e1a02b472b40c5815a393202fc76f0ee6017c0628e090c862ac434a8697173e1254597820503ca0a24143819919b62d846938ece99b706643b9877107920f140e29215083a18725b0c5dd079e178c272924d16c2336c6ffcf690e8a3daa66dc76d00b2307c59b8c450d464692597cab100be2e7c24a876f0ee619041e785e308ce382432185e707920efc10b8185000a49340ca842919b62cbc7ae4cdb87920f141df83b71c4638847624b9f879e017c2ea85e315620fc434b876f0ee6190423386430bce17741e483bf087e15646c3821711470614002924d0851017e1e787730ede190c32085e70bba017a15bcf4b23523ba2062c3cf0ee61dbc32186410bce1774062805f80be11ba062c76f0ee619042338691079e031415b82c1878a0efc15787ea856f2ac415686910d1e1dcc3b783c90d1a0f3c704864108821dc41e28003056e0b040ca819b039a18741fb83d3104a470c5cf91e11d850b062f385e307920f146ff81c3249a10a416088a2818b1dbc3b9868d0d221a3c704864315624a748dc8cdb057a031272cce5b0e8a396266dc1850329228e7ba87451ee503163b98dff018a228c3268c26914703143b98cef19b6125445142b7856e066415e51e19d7a1d141564e09a53a3d8a6d0c5e30baa1422558d29d1c123cfc6d683cb0ee636843b783c9077e1b045588de09c1336848f085e7253a175425083cb07920efc902920b0d82085c5ce85f7170a3a940f48e08a41717dc2fc8ecc9c4f120c23e8e269c4308b41148e20a40b17e455885f71d992ac63b98da10ede2ac42824b9d8ee61db45ce51f78be23cfa8fac695066d47ce62c81d4a3df17745fcc46f0c812e7e3b9876f18b205f20a7c7730ede179c2ee83c9077e053a5cec65b173a2e7a32dc65b0ee61db45fa865317f147ae233843aa3c3473c6d0d29d1b423cfc2f88f6e9b4317dc6d051cfa3820f2c3b987710ede179c2f183c9077e187432186410c3e109423381c1042d47362ff8f3aa393098c3808430a377198c3b051b384de028c00080a4a35f05b443188610f024a8c04a83a301d546ae1388686a34700e417d80f4a3430fdc3105197810601fc13780a68f2b1e5441d519586ba09ac1e64ff79f96135c7fb4e0d83de0752705ce0d1c160f32743ce871d0a0f328c9c4c9243545ee20b81caa1ef14cc0784f3784ee1a1a799c0b121393aae05690549d1f48243754e7381663f8a736c47f085d39ae26183f09be306d40ca4ddfa3e61d526dac4d7234136460f7804a9b1f07bc7194b799d1e20ea09ac5f50269221e1c38250902306446ea46c985ea1be2318c48f03db10641f841359e6607b4872863121b611147558ead0bf617bc86e90e10d1e439c36481ef1fb22044217843108f214ec1f883f50832106c735881f233e221c11181d90602042c853811d023616b409a4887832a186433448119066206c22283d709ae00248234775815e41f2364c5fb21ba11146ef881f110e39b42228833107621b43bd86370c6a075433782230cce06643a182b70fe60f5c1fb869d07e613c436446318d1e1ae42fd85ef21ba438473b841507e211e40068fd903de1124217883310da18d433786210c3a06f473a41ed83d607b4318914d088a17ec8ad8f491b6a075423c822307e206541fb819b249d18c60f685ef22f207ac2fd915b082a0fc423c8d8f085e11240068ff483db18c40f68d910bf618040c68b7903d63cdc79a9141088a39cc6ef87cf103e06040be83d710221a8c3ba4b7983d6363c6f881eb16f21f7c3e5818105261a5c8934b7983d607541118195033605f43e7886516f23fa48458f7b8152002482a41ed8c6236442fd860103d6063437f8f7b1e6e3cd48a084451b6a377c6c78e730f9e207c21883f7095a06040be83d70b1e066c40885630a36219c31087df115e19bc43681ec9ef707ac3478df1229d36462fd86310bde07ac8ab8df1229118c62fd86970c6236447a8d12b1c3f02c48464d9183d617bc70f841507e211e46c88449001a00447f18e91815a3f2a70fce1f226118c6347915d1d2239dc278800d1fee112431847778eee1f3a70fc2931c3e00347f84e918d1e17bc8bd4b7983de11245bc47878b261e1a408c51b05c611140f581d703aa0d041b68e9104b220cc408842f086210142c78563102d3d263f38dd18fa6469c1e98dd1085d3cce2fe90810d2e3c5605890ee9e2317ec2fe90f49dcb13243434ee189861a1a764c5e10a113b1e29585089d6308ec445c1b9032904d609a85ea8c6307ac6ef87cf02fa363c0cd842f032a065c23c8223056e07543ef886d0c6a19bc44586e10c3d07b631a863103da1c9a749c3d300961e544124e9186da1f2c40d886d030205f41e9863506820b8c12c84b923a13a3e3bd81d49d1b0bb440b4e8b88220fc2744c41507e13a0e0ce817c9cfb08b40ea4e7b8bf6)))) (q (q (q (ReplayFast.packedGroup 6 0x3bda32cceb50cb23a5c0f78df88cb307ac0f98dfc8c17010490346098bce17548cd823f0949143644691f10ea511a67ac84451e5d10d61f08417801a11ca0a7c14f0c0a1dcc3b8876f0c1236fa169c153056f1e142e641b38dfe34a20a7c60501921bfc38087730ee217742ea86090aaa36ca02fce23082e3d740a782b70ee61dc46d086090c0a182c5c8805f23723ba202fc14f00be105c3b9877107920f141df83b7038a466c34a868d1d2e3bc476f82b1052632a20a7c1b30cb2143202fc14f00be315c23487730ede0f241df82d30c85017e0d985e70a1a10d42ea84a50ef6017a0a7c05f0366053c2f3850d086a1754252877b847e105c613414f80be06cc15b83f707e610d420b83c9078a1dec0a78001039a2d846d5477b8f3a348a286c2b707ee0fc20d9c4170ef62fe491d81b31b5110062f68f3e83671dec1e58bf92476105c15b843510ea4a0c1f2847d07f610047928de518ae11a402f83c907962fe491d82b707ee1dcc3b785e30baa0efc3218217036636ac5bd86db0a1921d602f82230ee61dbc58e877b17f20f2c20b82b707ee1dcc3b783c9077e21d47758c5708d210046eb8b35036637825fcc43516f3179c2ea84a1250a128a3bdc3cb082e0adc02f82230ee61dbc1e483bf076e093491d92370c8611e422081e716ba21d423482d2882f0adc1fb926c856f1dcc3b8876f082e0adc30e83db0c811b8e14c817e856f0adc7ae4659a46e11e4220842f00be088c3b9876f10761dec8f94417882e19645fc8b7908f21b8c1f84bf9856e19645bc843508f248ec9414b79856e105c32c8eeb086a3d3402f82230ee61dbc58ec64316f2190232cc7730ee21dbc2f385e30c3e18740cd86590a0a10940e092370c8611040f38b1d249e3a542ff8ea4963b141478b85ff1d95196691b84410ee21dcc30f805f082e314c0c886c10ede19647718ea118b2375232cc7710ee6187c62986c103361dbc62c805f044619648e581d49093206c3ef4659a49e3a5a20bc4350ee61dbc2f385dd24821904105846e856f10d43b9876f0bce177415b8c0f1a9a2fe415b8c0f086a19647268b1d0c0221248dc83cb086a017c2f385d507920f140e281cd233608fc20b8cc4981f303c15b4cdb9a4e3c9c66d8f1c9a7f1dcc3b88d4116c6183c69f4e4d8bba17543498554856f0adc711c4351e950ade71187730ede190c320844103ce10d415b84790bda48ec7b14e238cb2388c34987730ede190c32081e7088239341888ee89c9b017c1118ef703aa1f9c8d3842f0bda11e491d8f869c4b02a472d4e23966e1962704c5e70bc6355a694c5dd0baa1552424c8491ed5331625283f08cb33684300843500be088c3b9876f0eda19642f78665246e3d54321847916f311040f38b5d96f210ba424cb5d1091314e02f87730eda0f241db824d0496127c33246e3886a226c37148499092311c6624c0f80be1dcc3b78c52971b065c15e4b2b8ee61dbc595860f181d2d763b987710ede2e3462387011a4a34a43078b5c971b1dbc6618db90c1e2e343818b5a9b731dc43b78db90e06347a6d5c3c9076e065c1264da18c0219642f785f31de6466c76c479d8ee61dbc3ce4d23886a1dcc3b785e723dd315e3b9876f07920efc3248013001a085a62ac5ef0be23d12626cf6f07f63cfa61ac7730eda0f241db824d049612643324435886a473c7ae85ef0be236ac7a24c2587962e142f88eea886b470478e8c290ee61dc421a83f70c3a3d742f68f62886b1dcc3b784350c85196632c8f730bea3dba21ac76f0ee6190423381e700be30a48e085e70bc617541e483bf076e10d4128824d042e125436083f107ea10a40d9819718231b6c28444358ede1dcc320805f185210d48dc8c25047e3044613cc270bda17e47684c27a38a3b52612c44107920edc61282531d6e309c1e985ef104a3dbc8e18e25249930a63b9876d09261992613d19b1f0a3adc34a83d31e1620941499248984b17b47ae8c11888249340cd83d3104a470c0be8eac886b304421a8f668fd31fa40ec4c21913e1f9221ad1c100be1dcc3b783c9078a0efc1db92410c821a443468467086a48ec61083cb042e093400787eb03060b540cb4c21886a1dbc3b9864108ce0ab4610874524761a446124c218d1a3da221ac76f0ee61904233868d0d221bfc21a83cb0926307e1568dff184910d602f83c9076e10d4249849504a110d63b787730c8210d437f83bf076e1a4419b868d0bc617546914c1198221a3c7b54c119f1e30443498f8a98231dcc3b685f51f06199424985fb1e852e2e22083d2963b017c3b9876f18a62c7259bc6951e052ac610581e09147371c0eb46e38ee61dbc2f385e30bba11bc0a788a30c911b0e929885e8cb317bc2f68f8480bf3824066805e85a7004c10b40cd8cb2193c064405f80be2ac4066819502f71e0c0a1c3c9078a05ea02fc05f1e39033602f87710eda178c2ee814300b2315c066868d17162ac43c18f5d0f061dc43b68c5701920f241e28b36819b1dc43b6814318ae032402f8ab107920f140668f2b0f062cdc7b940cd8d861dc43b6814318ae032402f876f0ee6190455883c9078a0b4c22f87830dc6033459bc60f0c1a2cdc8bd8c348dc717742ea86910aaa3d9c3b8876d18ae016434f86e3183e3dd41438c1085a71dc43b68c5700b2178c2ee82d30d222e2e79384e51715) (ReplayFast.packedGroup 6 0x17541df82190aaa2ae2012c2b9018a1b0420080250942180c38f85fd1dad180e2f385dd00be0334062878308da3d2c22282630ee21dbc35d8d7c8943031406687830bfa3b2a012c0c5019a1e0c78e8f4b018a180406687830ee61dc430e861f03360fdc2f385dd00be11b415c8025019a03143b987710c3a10746ee4025888a1fcc40e881f0f1620dc012802323921dcc3b8876f1af212846be444385da149422144a185da149425e826908871ba433d842799e62252200c0cd018a1e0c3b987710c3e003c0c387ea8573017c7b040c980163502062cf5d029e03142ee86ff0baa15547a5805f0bce0f241e2800d0002002c15c8b5308da0734380842116e903162ee86ff0baa1554062805f019210047768f6d084e17b47bb442780be466c2f98ed28803017c2f385dd08e603147a58773080238442248ab904c636846b887bb0c9a4a747b7440180be179c2ee84731e961dcc3b885ed0be610046fe8e17233637ea200c4490801032602f85e70bba11cc7a587730ee21dbc1e483c5077e0edc7ae8f611c16112413187011afa180c6bc40c58dfe017c1df83b7039e3d74064853b188e17bc7b48695066e03142138f60818b3d742f78f69166e002406244279e96017c2f385dd07920f141df83b708e6382c2248c148843017c7b084451e39032637f85dd0baa155406444019ae6180c6b842b98ee61dc41e483c5113600040058d511a9e07343078b6681933d743b8876d057203243018dba85733d740e786ff077e0edc2f782b923ea3da215cccc30c0636e20e0c4790cc9033615c84011e961dcc3b681c1019a48ec333822308f2063402f87730ee20f241e291cd0c3e18742ff81c31e7a2e14752842103d63c5c2228b5c819b109c0e082b9031a10041e585e70baa0f241db84a1049a02042218eeb0ef20332221c7730ee20f241e2861f0c3a00dc0e1442785723d2c2f385d5094648ec213885d079606341e483b70496017c3b9876f0f3a17fc61d8c3d1e7a18ac6f744279e96389c5998e2e83830704200865b0796017c2f385dd07920efc704800b000a004c239821d125e109c5e941c18ee61dc42f385e30c3e070430e42b98bce175415c84a309424a143b987710cd6187430f85e707963d2c2f183c9078a0efc1db8ec5088607060e0801308491416282800d0cb119ae15c840116f23b4232dc05f1eda3d2c2228449198a3c7a15cc40105723b4432d866b0ef6017c2008f6d07963bac7a587730bce178c2ee83c9077e11b42118f1f088a098c5f18b5d1aba34bc10e82230ca6313449791ad24251dee335865b00be10047b683cb0ee61dbc2f385dd07920efc009821917ee2fd4314841717c519ae2008f3b1e961dcc3b6928308fe19ac1248e2a8cb7017c2008f6d07963bac3bc81ef00163842213c5e70bc6109c02f84011eda3d2c2ee846d1e3e24bc5bd42b987963d2c02f87730ee2179c2f183c9078a0efc1db861f0c3a0ae476284430382109432d800d172d196e15c8f4b00be3b4c32d84491bf61dc43b9861f076e0f141df83c907963b1422181c10bce18742f18dd68cb70ae47668773076e0f141df83c907963b143b6865b044619ac2fb8ed48cb73d2c5ae847d1b59110e02f8ed30ee61dc430e83f70c3e066c1e483c51d2a070c0f584211a4e3b2a15cd23b07960efc1e4805f0d8208643b987710c3e3d2c6fb8443185e0ae462c81eb10222e7215cc4431666017c7a58c2f0ee61dc430e83f705721b046fb861f0336379475b8e2f03d605f46ea87cd03221e2c01180850101110e3b987710d8237dc7a583cb077e0f2402f82190c3e066c3b784431eee3adc0f58bf517ee05f43148d2288873d2c6fb805f088617dc79e44438a0a0f3c36087710ee6187c0cd83cb08861f3c2fb8ea503d605f2221c3bf0792017c10c876f0eda467c41b842f08661124221853b18620c04623871b0ef6196c0ea4c3183b2075c12b8c3103d647ea6fbc3cb170a17dc7774dada4763b5242ec5ff170903366d68f4b1bee179c2ea84a11bf221742ff80cd1da937e63b9876f1bde30f26d6cf4b0ee61db423c866b1b5a3b342fc8f3e9b5b11f46d64df780be3cf402f85ff1da537be5ae862918751e760e78e210f3937860f58dd49baf0034212405d80be179c2ee805d08e536ce69080fb156d2d4e1e483c50002226c0e68b5288d3017c2348f809b572fac6bb4d658c5635926d4c62b175536863b782631aea1c0c60a4ab98ee61dbc55c4d55876e0efc1e283c91bee017c11087730ede0ad46f7829919572ed43168caa9a830f241e283bf076e35042248e03088a350602f8f23088e3852698c1eb1a4f11149274d23885e469c3e84beb8ee21dbc6be862b17d533be3b987710ede35e46bb869f190d33160068e10995348244304c599d4e11f47524c578fa60f525bac7730ee21dbc6bc8b750c1e35f2629cb1d17a5309e2fd8f728ef3017c3bc8f6c981f219431a4bf9819218a402c4afb8e022bea5c8c629178d21d623b843c880317c420087730eda199420085e70baa128c9428874880317c42004b358ee61dbc59a4b7b888a2c7259ac62d0c5e355258ec7730ede34c43158d34829f1dcc3b685e70baa033c0a7866509464a142f888758be63b320a7c5ed23ee033e0a78f6b07ee178c2ea8693019d1e766778e2e8ef7017c1e483c5077e0edc7c08ec103d6)) (q (ReplayFast.packedGroup 6 0xf2402e8771004a0f141db81cd16e6050c34b869305aa2e3466841439eea37b40d38ec281ab0ae402f87730ee2179c2ee83c9077e11cc1108daa80bb050c126805d004a1a5c20b405d849a009402f85e70bc617742ea83c5076e017406a846d0d1a1a3c28482d51f2611a415340d5819a178c2ea8a2301a9017602e81438d260ada02ec05d0d3214f40a19199022a1c6408b453d876e0f1416a824d1e96017c2f385dd08da10842f185d50a123da4153c6bd0d7e333a0c3d1f10ea90346304819881972a6c58180fb1a0903065138ad102062b3202ec76f0eda17541db815f01960344086810f0e3600943b785dd077e0174060814308d20a9c50087c91cb603940008dec828717741df8011001a1f22068c0cb0baa0edc0af80cd00be03443c18187001a1f8c0a180130a7a19ac3b78bed1656196a0c3c0d10022009471240d181a2179c2ee805f08da032c15c80250ede178c1e2818708d23cbc15380f11cb6280405d80e507ae37b440f8001000a219470e8ec303e618da153c2b9004a1dbc004800f054e387476181f317d9061e2f385dd00be11b406585d5076e057c7a5876f030e002400782a71a822fb429ec65903130cd40f141878bc60f1407885e70bba017c23680cb0ee61dc43b783c90a7a2804301800b000a029c49d8673191206240c38bed0c3e2dd401f8e108ce71dbc2f185dd051a02e43f58e5709de1a846b446038ede0f241e283bf076e180c71e86730d2e1fac6448e410526395a339c3c5077e1a3c15a46038ede178c2ee80bb09ce35a229ec5e3078a03c415c8f4b0ede0efc2228d411c86002c0008ea11bb2039434b82c11df20acc14889c681a3032c15c8f4b00be1dbc2f385e30bba0f14068846d153e11146a0800901e2390c000896901ca3762068c0cb0ee61dbc55d82b900be19ac3f18a9f0c5a2952065c5d5076e057c15c805f0ee603441a6835106a614f4065866b0c061f8c526862914a5180e012805f07920efc3478d2908d2046c5268a63054e06241608331043103462ea83b702be0934068866b0a7a032c347869b004a03347a5805f1a52180c3c1800d14463dd4576814f1519180e07b802508d22a6c2c885670e4e229442a8544854f017c1e483bf00120a9a065c5d5076e057c33582b9004a1dcc3b7876d0bba0efc06080cb021a043c3e4871b001a000402d8e5b08d237b407289ff0c56266a29ec5d5076e057c3b7876d056e14f4086810f0e3514f615b866b0a7a1a7430180a91cad180e15c8f4b00be0f241df8009001e00446a082211c323ae40f98a4c8a7b0ae47a5805f0ee60f241df853d0c0600240088d4104422a743158a4c8c073d2c29e86030d3e1a5c950466b80be179c2ee81b28c070ae47a58773078a0efc29e82b514d618a4531453d8016004c8d88d41152d105e35d8f92856f00947b540d1876e178c1e483c5077e03448f3800301e103462ba85d5076e057c07b82b9004a3d2c02f87730bce17741e483bf056e11cc068869d0e4e22bc55e812b025a02ec05f844913fe26fc315899b03120882068c5d5076e057c0b18065056e034402f85e70bba11cc7a585e3082e14f400987eb1a8213bc640927113f114f620b85d5076e057c0b18065056e034402f85e70bba11cc30181890a79180e2ba80f7004a1dcc3b885e70bc617740968abd115e004c0c380050e4e187c34d84291c2213bc0a78d3e8a7b0ae47a587730ee2179c2f184490026061c00280a90c3e3944214814f18a5105e2ea83b702be058c03282b701a2017c2f385dd08e615d407b82b9004a0f241df8221082e1c9c4578abd094302a409544178ee60f141df869b0d3e0ad420b8bb10c5e321a20bc6290c562e9a068c05f0bce1774239857501ee00947a583c9077e02d4007812b04421ee455e8781115e1c9c34e869f082e03440018011014e35044918cef174e00fc27b441780be179c2ee847305723d2c3b980111a8235945f242b78aea17541db815f01ee009401e812d157a22bc393869b0d3a1a7c00482b6880336a464c42b785721dcc2f185dd078a0efc15b800d001613bc15a8c810c52326215bc5e70bba017c006846c849b179c2ee805f0572098c0d9c41708d9032609680c589ee1e043dc402580be3d8406680c50f061dcc3b8861d083a0f241e2861f1e9606cc0e180c9036600942f385dd00be0334062878308da1bfc2ea82b70aaa093215bc1b3004a179c2ee805f019a03143c1846d04c61d2c3a4864b0ee61dc430e8f4b0ede1d8c1e483b70a7a150c3808d791afa194c33986511872357c129807b07d601945838d6f02ce055428b82b6849b098c325877307920edc6b886030ca6093461b426397f2098a0d9c0c50d82179c2ee805f019a1e0c23686ff0baa0f241df84a1036608642aa87730ede10045f48c0b0c5230220d9c4a1018a00942f385dd00be03343c1846d1e9606cc21086038ee6098c55c8da11ae2076c3298c36894300942f385dd00be0334062878308da1dcc7a5876f0842098c380864d1af110060f387730ede467455c4025819a03143b987710c3a187c20e83c9078a00940e1840123363d8a200cf4b0572128422280250bce177402f80cd018a1e0c236876f07920efc10c840117da3ba40f58eac8943031406687831e3910060628025079203347a582b9088a179c2ee805f0f0611b413187010dfe) (ReplayFast.packedGroup 6 0x203a1edc57524a6474c9018729025a0c540fb42e785ce1a7c3734129808204a21e6c5ab07161b743ae43cb83ca07841ab827504410f2622f843a878b0d9431f873e877f09f405343b78a7203c219ec68f0e810cee00180010f910cbe6ed80e6858314e437e42bd93122cfc05d8a38857307841c081e2855b19fc33442a788d60a3e33f8644843306f41648196804b00948ca4203804a0cba0e9c0251045070601287a2829f009470340d5804a488a068c0250bd5033e01283cc819b0cec1d7833c80bf07fc0f04059804a07840ca819903fe0bc41e64025804a01643498f690bea17ec7b18c291e7101660678ee9019a033c02f80250ee61db402c8667186a03543608c290a09033606686950ee6035401280cf0eda01643338c350d8230a40688ea50bf63af2068c7730eda01643338025019e30d43b880d51022187a066c025019e1dcc3b680590cce30d43b880d50c3e064436080cd1ed60c440688de11d3903560668f6b0622009402c8c2901aa3c1c2f88efa81ab009402c8c290d2a31546138f3a81a33dac0668025019e0164614805f1dda3cf41888f090d2a17ec7be40cd80be3d8401280cf0ee61db402c8667186a30a47b5876f07920f141df83b7019a30945c286010d8217ec06a8ef30d1a1a5477882b1066e3b7c38f829318e503360e980cf07920efc02f80d1019a0702068c1d3029e009402c8c290bce178c0098005084624bc59a80d11639074e0a7802500b230a4067805f07920efc10c81c103d61de42f88ea48383053c3b9876d00b2199c11180252476126461480cf1ed60efc1db81d30fbe1f94436889f0382110441686370e3e080c19b8bd10e022f2a101c02500b230a410141c1804a016461480cf1ed61dcc1df83b7087a14ec384871f03820cdc101c6910d2a31547b841c197222f320a7c7730eda016433382230ee2187c0cd814f03d605ee6e381d2829f1dcc3b8861d07ee0094067876d00b2199c61a861f03221b04111923b08f230a475285fb03b23af43f086df104e13c41f440d5804a033c3b9876d00b2199c61a8eeb0d823a5a068c5e700be1774005847680b301647b5805f019e0efc1db8ee91ec23d8c15e868d0d2a3d9c19b8f030622053a02ccf6b00be0164068868d1ece1c7c7b040d19ec617d47b440cf804a0f241db80cf07960354068825303c217746ac85d51b0e15640e0843c81a3356401283cb0bba175424a843f0876156419881c103c5033e06781e5077e0f2c0cc828903c2065406a805f0bc617741e483c50fc6061411080092522080c15984e919b6141c34c86b91ec20f141df82b31ed60a3c59740cf8796035402f85e70bc60f241df82b9019e1a4434a80d102f60ab40f1417b8796035415c8025019e1a4434a80d100be179c2ee85d505120cc40cb855902f621d2068cf6b00be1dbc2f185dd078a0efc00680090016139466d82b50a0e3d9c38f805919361d1472c82991d79033e1e582b901aa3dac02f85e30bba0f141df80d10d721a34067800d0012002c94884e50566336c283828f25420a9a147c7730ee21dbc3b1871f00b2326c6cf8da314261d2c338867505ce05ac29286e91132228414b828f1d39033e068868d047e0f2c5ca82b91ed61dc43b785e30bba0f141df82c1082e0ac4200801102f61e0c00384e9032e2d841f983db08421c7c23684691afa1a8406744698ee61dc43b784690d4236fc3168c1288db1dcc3b78cab191110861e283bf056238c470c8f711bce3ae49508087034e241a200c3c501a21a341df83cb05720094160841705620edc0f183391ed6017c3b987710eda179c2f185dd09ca11dc21e843b0222108436f83f30322187c214800319b6033c234871f25421002234c7730ede2ffc3168d9e8843179c2ee805f08ee1a342f184e5078a0efc160841705623dac3b987710ede0f2436d83eb032e18740e6800319b63d9c067871f1aaa2ffc0228aa8882f1a347b5805f0ee61dbc2f385dd0026003c8d8847719b63d9c38f8bff1b3e18b46b442c180be179c2f183c9077e0ab63f182210d8200140c28429173e065a068c69907960b04156800d01a10ab606a82bd05590b061e580d50016307a15ecdff1ec5080e0048202856f36cc58c4203801a080c16042a78bc6177427487730eda336c64e864d1931098e64d89c7017629b2126cd9b194a02f450e421d81fa2a220e0c05f0fc6179c2ee926483671f4c442414f8e3e01643b9876f0c9a34920a1cd3707a90356614802481a3002416040cf8ee21dbc6b48d6716a23202012c0251cd101762cf837d2449009615c80251e9611241e483c5077e0edc705800d0841009602f85e70bba06cc06a82b900ba1dcc3b88d7717d60f241df805f004a0344066c00b0439009602e8f4b0572009402f87730ee21db42f385dd028611b479782631aee03341fb83d3103e20dc326842f03823e1a066c025019a1dcc3b8861d1a66033c7ba4143802603562f385dd00be050c236805d001a03520a1c05d05720094066805f0ee61dc43b783c9077e35dc6be8beb0c5608640688ec30286187c30e878303360fdc9278f2e828700941df83c900be0ae402e87730ee235dc5f5821901a23b0c3b78d7d0c56050c0038f2f1eea053c338924f1f0e067c8cd8edc81a3017406687710bc617541e283b70d2e1a4c16a850919a20fd406882bc8287))) (q (q (ReplayFast.packedGroup 6 0x2ec40b814701cd1b7694686250a461b72543c69b0d6236cc2ba8726950b05d4498826504d22d6c6138d1c94ff17940b782e905ca2b1c57186b5082d1b9e2f283c302de22fc45887530d721be434d86b10dcd28ce2f285d707860ed43688a3197d21be2472c16f02e20dac1b88ae90da61ed229fc2e904ca00641d685410c4a14fa3fdc6b30e811d360b7817101f61b4c3da817511fe12f41a285e5078605943ed86fb0d9230c458c871b0c021a6c7c88727115a22bc67988670e9a143a369c5e50bae0ed43698be90d911c963b086930ebd1c8e2f483c70cbe1a1a373c72716311b7600d84bb01d614fe090809681ff03fc29f4541803209945a880ea8a7f05bc0b88105820a28c21cdc7fb058508762eb83b50dfe2be43ae86cb04390e5e430830390a213fa10ecaf90bbe0ef437f873f02de05c4181821d0212040c3828a32843b1bfc2eb83b50eba1ae43af817502e22a1c1cb821d0dba03f447284bd09622a1432e8a7e843b0e6c29282ed0bbe0ef437f873f043a1d9c2a0853f02ea05940b885e9078e30bc4338601112e486c3738723102e1c9407e88e504d22a12392c17502de23dc1348af4872f177c1de86ff0e7e08741cd85d7076a1d7c325875d0d721c941cb4a8782de05c457b80fd150d08760b7817104391c960ba81710dba03f41bc88e514b612f432f8a848dbb05d40b788f7097a12c457a865d15dd0e6e0b7817102e6255c07e8972872f0e5c1ca839b0a8214fc0b7816502e217a41e38525185e219c300889710fe486c373871f0cf22bd407e8a8486071bfc2eb83b515f21d7c325875d0d72177c1de873f02ea05bc0b285e9078e05cc36e921b155a0c0c57989311a42279468f8d1d0ece0d4c176852504d212f43928e2d248e22840a48145154713dc09080e6860705d40b7816506060c344be80fb162e2c6447f8aa316292ab60ba816502e205cc5418ab7156a23ac4b18ab306060c34551c76705da149413484bd11421c9644c88810dce1c7c33c46dd8dfe175c1da8af90eba1ae43af85df077a1cfc0b781710c0230a41898303061a1c9436e8a59956a03ec58b46dd92fa1ae40ba816502e21da417685250dd2223444a88990ff633cc4508c35185e30e407d859d0b32051c4758aa3155a0b0c12d86630dba296261cc64b02ea05bc47f850f04b62c5432f8ad4986b192c0ba816f186a03ec47f850f09622c5432e8b08986b192c0ba817111d6143c2588ab30cba2a8a392c5df077a1bfc39f816f02e230c455b87210e4a1a347bc4c3181f615d458c497d82de05c40b9897d01f6258a617c76905da149465486e89853192c0ba816f02ca05c40b98af31262348454189e51a3e1d9c2ba82ed0a4a1ba444a889719e6143c68e865d1a1a16742588866984f17a41e38c258c2e486a57cc16f02e21ed42ef83bd0dfe1cfc60f8af902de2bcc0b880f91505307e0b781710e0e1c0c15b4af982de05c4380821d843a2be260aca9d01a1304e05f83d697f309ac1104b9783d205f2497cb97125d2fde11f819497eb3c3c1498eba97db043c5f5c57d02812fa6347875c97cb16b40af4be38a2a16542e64bd380c21e225cfc275014d2e7622f843c972f0fcc26083f4972b0d941358216972310f425f843e971b0cc40f14b858b661d725bdc3c90b4610f2408c3af065a20b44084b79882a18825bac1b50c412dce0f9817c96cf05d40b7849500fd2d8638f84d705321a925a9c12b02a61efc3d94b51a5464a7a59bc32f025d2cd62cf837d02a92cce3768622965f079c0c04b2b86da0eb20a1c0bb0172050a141c283055d2c76179819690bb131442e42f785ee0bbc0cb4b07819e0c7416a4aed822a15f43e44acd883a0fc2355c61f0c4214d417c86ab0df2087e34a82b28437086c1dd821e9577111c749450f84d212f433d450b8a1e17442854ab985e209b40c881ca953b14bc29383f2951b173c2ed84a49513084410680ce94d71dec73586888d171a2c735921a94ab0fc41fa85290851294e92987d4944f09c4283877b07e1288e24c843a93ff395404f493b8a521422497c42907e51e8e11a81db0f45248e0f181e5040207ec11e80ce920f06d417a81969137076c6f847a3836a07840f18773031608f417787a2910b130c28381e103f6081490d4875840a191242ec26f00f2028a416c38f070a0792413c38706fe0792411c38f0ed9204619e871a8fe716bc1c5c38b0eb91fae21d843f07e20fd436fc5a10dbd19c633886348fc7111c1e947bb840a191a3d1c355019d1e7636187268f2f0cd408d47898b0e1f223c1c08700451dee26686888ef309240cc4773836a065a23ac4bf094911c623a85db08e11dc63c487968edf0ff41e9476d8b5e46ea32cc23f0cb21e923b1c1e506ae07823a5c23504f6065238cc24103c11c260df81948dbf14a40e946c184820aea35dc32303c51a762bc846e8ceb082c6a6806306b20444339c009027d19ae22e841301a1196e0f28659832a07841bf82f10c0519360f2860303c118b61c4861b8b5a058a304c38302c5180e1398357019d17ae26b83d48bcf06d431145e382ea05bc2eec23f00f91756321864506c214f62c2873c8a0f130c33082710d111416321846d89921a22235c5a901a111a6222842e82270e0c2d3811302bd108e36a86c8884314ac37d441785fa186a200c0b90a32039a1f4c36b05b6) (ReplayFast.packedGroup 6 0x1bf20a5c57b0e79050e2988818824b0d6c389873c8247097433d410b84da0e1c0c8824a82030f041dd828281970bb4374405d829a0174085805d029a04040654107a3fa1ea2065c14d01960172082c7071559032e0b78171020e28aa049d25701d101760b8805d150605340b7810480bb053402e862702de2adc4be80fb0246050c0658395061a239452c852501260adc61887af11564a8c09280af01d104960a68ab701f605bc0ba88ff12fa048c0a180cb072a0174313830d012630c415b87af115e1b7457f88ad19e60db456a836b15d2005c00c8ac71572180430c8cd91485024e0a68ab712fa03ec09181430196239452c852502de05c41b887b506da2b541b58ae9061205d447f834500ba189c2eb81650bd2049452184bd0296030431f8b03008215cc109887f0c4a2104433809308a61204032842b1612198c252421382ea05bc47f84bd0bae0ed43b6864b0e49052e25e803f03ee1fc4901862510ee025c33e80170032180455c8ac6824b175c1da8124828705d40b7814d156e03ec47f805d02e21dac3b38a43163218e431d8b0300c601046e4412382ea05bc0a68ab701f623fc2eb83b504b609a456a8a430246049632f8724824705d40b7814d156e03ec47f8269148601740b88261018218f458180410c7630c415b834512fa189c1e183bd0e36052c3d78e1b115e35341098abd1dea1abc955830f016a2b8c9258f12819705bc0a68ab701f60d144be816502e20ef42ef80cb0b6e16f428c851f0a4a148c5888b0d14b22bfc5198a7f0f6a228437386ff183e1ac439e40cb82de053455b80fb12fa0174313817101960b7c17682e515d2296457186d30f6a048c15b8c310e36307c3d788af114a47c4092859716221b5449a874d148504960ba816f029a2adc07d88ff02ca219c25e875314861ae449a41238bca0ef42ef87db0d661a4c39e40cb82ea05bc0a68ab701f623fc1a2897d00ba189c2f2816502e217a440988a1101e0eb43f7883f19e622c48e9928d0dba2bfc1ed853f024a050c40b8c310ae6048c2b780cb01d62c3431c801707b2290c2148601128d050e0a68ab701f605bc5638aff02ea23fc1a2805d0c4e17a41e385b507d619e452186190d12050c15b87290296197432f8abf1611050e0ba816f029a2adc07d88ff068a25f402e862702e218ec31c80c1160600fc0fc84e3028611521f5c06502de053455b80fb0bae05c42f483b50c96121c58484a707d62c442cb87250f6904960b28ab7068a203c1ed88a11162204c679878102ea05bc0a680fb11fe017431385d702e20ed409280930b6a00fc02080c1019618fc31e82b714861ca43b686ff0296192c3af43db82ea05bc0a68ab701f623fc1a2805d0c4e05c425b84bd0196290c31c863d056e030401f83da824b204c40b8781024a024a577c5750e552ade0a6816f01f22bca55ac84b09bd251e13484bd128d2ace25e8cad19b120f625b804110be20f42294a4382de05c455980fb162924d60b78171029a175c1da875d0f6a17941e186fb12fa01740ba81730cfe185c30a803b14862ad400c801f1269290e0b78171148603ec5634ab59bd637a43a28de294b3053452c8d1e856f05340b78171056d2ab61b88752954703ec5344a5982de05c452c414982921c6a543c67f12621c343204a85901222c2498c67f0ccd1fee06d82df05891db613486788e47149474646ed88ce10f235ac01b178905360b78171023205322a0c2e90a8118ae376861c86f31bb430f433d890608b45ae421d85da1494917405d82de05c408c805d029b0ed41de83c3078e3a1a0a5c14b0e0a1c0c58d414b95f62bca0a4c6930ed9051605a812a81ff494c394405d81fe042c02e40ff80ba05bc0b880ff020228aa090c8970dd503fe083805d82de05c407f8af30242347402e837d06f21ed43918c2c80bb05c407f8a8302de2bcc2f483c70242347434381451b660d4c2ba864b02e6279402e8d1f0a4a0bb45428175126208740b281490f6a167c3aa88bd117e219c45084b104b634343308c2c829317a41e3868702ea24c40b78af302ca1c8c32e8c2d1a1a096c2ce84b1102d051e72f86ea828b0ef42ef8144824305cc07f89e500ba347c5428171150605d4498816f15e605941de85df024236cc0a2c33d0e7d0486134852505da0d4c090814d0296051c1d68625251a2a8a090c3530aea12f4134852505da205c2e68149028a38b427b812107b9017654280ff02e627940b88a8302ea24c40b78af3043a17941e18165077a177c3fd862b05d20b7c1728b5b197231c461386d31a3a1ed425e859f0d6a1d0437c84171b661ae467d85750a46017235ac17313ca05c4541816f15e6059434d86b50d6634446d9856f0a3e1e72542c0ff02de2bcc10e8171077a177c3b38dcd067a36ca315c0ff156a1fec542817313ca05c45418175126205bc579821d0bca0f0c0b283bd0bbe0f1c1d6880f253e189494686dd24a61f5c67d8aad16b600644378d11150e1d0437e8db30c0218542ba87af035a34740bb84bd0c56025c5e5803d04412ab607f8ab50ff62a140ba8931043a309c55684bd1a392ad60b78af302e20df41ba87b50da632e23fdc17101fe2a0c0b78af3077a177c1a5835318e21fec6d94aad82e627940b88a8302ea24c40b78af30bca05941d6880f251a494c36e8cfb082e2a1c688856f0a3e)) (q (ReplayFast.packedGroup 6 0x183c33e84270dd532ae0b3816b05e225b417a898105de05b446185c90b860e941d089831ace1c0c0a38f8d1d7e184c0cf869112ea3b6c68d87f497d705ac0b4816712960d8c31389730b860e841cc86ff100a260c38d886917d6229407b8caa900b05ac0b4816712960d8c31385cb07520e841cc85890c7605044bf80f70c1e19f440283189afb05ac0b387a51dce05a44a5816d1186078c1b18d3f800a34fa6bdc6290e0a3dfa6acc3d11ab10b460ca82d095ab09d413781e091c307940f1826f06c6033a3d2cee700060bcc47083890abe17440b1815f15fe1e9456a833105a92bfe90882d091c30bcc87b88e084fb134413e48e182da059c017802711f205b40b388fd11c2001c6bc8aff067535e60b681670b0e23ec6bbc3d11e3135ce78c8e4709ae3d926b8c58309d1359e0b5816723da25c2470c16b02d205b40b3894b004e23826b2c16b02d2258c4b4870112d51ebe17787ae93ff08e4729497d92fa27fa6afc5770b4a03426aec23b0372064a6acd0b522a6150c8a2474b8e96199a6aad0a71aa343ac2a190de9a7334e43d24c15982a129a193c327047a07926a7c4c30cc246aa402ccf310092bee57d81149a8343cc82484d72205142e28585090a520fc269fc27500aa088269bc20103c5349e0d78d26961301f458480809a530d046944d338b66057a3ffc7ff117d34be1da85891a9a0502694c2e3127909f613e80a29a4f08d40ca4271870e09c40674d258a6a1bd2691c5770a4e16840684d218b52129220cc4191cd6187268fc227045a440262ac49515e901b62ce806c8e9b165c3a6472582da1c921efc76707bd178e2ff8c548abb178c2ae4d1d871a094a68dcc5117ee1e9456a837f1cc534363368885910a199a5adcc1f1be62d6c654c27b0d15303e0148ac68f07178c60741a7880e069c3c14ad5847e178c56a8ca89a0b124c1fa4cfb883a188a677c4cd1e6d336e56684ed083a06fc2d48ec70c4533660df819699532fdc11f8ca90c99334625988b4998b19fc30e4cc38416191a656cd0f154a03ec585471d8e3a079c3234cab90020c62654c2cf048a066264cc62304f61a1a643d2530e5531c690791d498b3120487c8c558bf217f48b14c5384120c840f14c4d83ce3752623c5ab0eb12d6e24f825504922d6c1f88529091e10a23f4c7450fd130f633f8620987743a42f790e087230e443b04c398836188a571cae30cfe307a61ac2050e3130c610582a681df02d400b80e501dd118e246849101a2118c2a5843c985f17bc8bc47fb8bfa17e48c4457f85261fea1aed247117d04e61ae81390afe034a616c2410bd130a624f8acc984f131c52a402585ee009260fc49f049219a2607c23f0bd12e2e1fb8b8a97d320fc3d64be597222bca5f1c1eb03a92f4e26b904a972311146e84b8586ba0bdc1574b7b961a060224ec49d07e92d9e6e887d096c3154c3764b518aa610f20ddc23503751db62b9876c837708f40dd445b96a2153c2a4845a95c7127c1248df316b62b8c0404b5b893e09246f98081006e0fc25a8c43f150610f258dc49516ce1faa58cd1df0d5d2c5e20d85038a060fca58ac83f10c52c4642584dc961b1e4c3e84b098b62057a583c44d03e60132581c13b15ff0d6457dc36303c52be692388b091031f744404af789ca034a57ac553087d2bce0f58d7a95d30664178819495c709e45634adb8be243c256ac2c903312b1e0ca819905e2073255fc407034e493a2f5c3fd0bd52ade26b91809567303c40f4aad84de033a551c2c703312a36120819888b7116c068848d08752a0e248845a94ff08ec0c941b383662d8252cc1bd03250d761ae835503c5290e43287ce9453091c0cc47af86fe033a22dc45b0f5d042652181091452040c571410982122a8a521ca5f18e203f456d4a358bb62a3452a4a3381624062235c43f172211aa0ddc0cf059206ea277c5cf0ba213ba515c5db0bc213ba0ddc1bb032d27fe6328ad901ba26e24bec97d15c2036c4e1497d81c2037c4b840ef81de27024a3c38d02c524d649a85f50bde40ba49ad0310bda40ca247c48f0d0219a247fc26f014923961ab80629127224c05880b32011224e80580af2021224605880ad200522262bd873890f709043b1420f842a083c0674877a0362106058900e907b09040ca481989261faa409c3fd07a908a611490168aff15dc2bf843c89db10741f944eb89da176427547fb86221ec23edc31103ad1ec60f591bf1a351aee10386ba8f5f119406847a990ca207a3b6c16d10791c8e0b587228e9b1d9451a47258ed62aca10ec16b043915060b685408dcf0dfc58346dd82d61ec2369c59111251ace0b58c2e8cf312b45f1466b800a27fa1f4c34107d1196e208866a8cb3148c44443dd8ed20f721efc35307bd0dd61ba87fa8c4b117c5bd41298ae604a2200c2e5080117a632d819883931d9c43d41758d6605d20a1c2fd0285032e29280ca838f07241e081c68abf0bcc078455d8cb21de229fc2410cd9138e198811c890317f473d44558aea1eba211c2fd1031105e1c48be487d70d8c5e943db87222e121e3c535082d0b0617f82c0878b14ac21143bf89a20efa1dbc2ff076d0f0e2c283c4877b14dc8d143b58b1222421cac4c501450c3633f861e85570aac0c542b78abe173c2ae428387720eec8c842138a421834374417586c20be40a6c73d0bb2) (q (ReplayFast.packedGroup 6 0x26bc4d683d113610f0e0b5816d1196231446382f382f200140018e3b01523972135c8c9118e074446641ab82ca013c0e78121071200041b1815b15fe0d8c067826b1b89056e1e08b92818704841c4816505e62bfc0618363019e06dc13581da818704841c482f30002030c57f818d02ca056c2e483a9074a05b400b83c31216000c016802f0abe0edc482890f0a66246c30989130d421bac0d587dd11310f0e1e1858906ce0cea1e1c0010242030c002816502b615f2061c0c3078515f61c482f302da001c001802d005e1eac2af83b703b60fcc2e885330d6e058c6b9807b128224cc48489250afa24fa1e5c1471d6607a4709415b85e60e2401983cb02b6183e03a81da879700cc17983890c1e0f2c0ed460f85e60e241dd813303b6157c03a85e10145161e0b589a3133a26844cd8999085a0f94798457d82f2183a090c001000a059c0b58121009e073c2c386230afa25ba311c363042d15f60b3816b02da230c014896d000e08dc2be835f05ce25c2307c3e51d4515f60b5816702da230c015897500060cec3c4857c8b0f05b40b3816b0242230c02783bb04ea25bc003800300560cec11b878912ea15f62c1897707a225e2090c003024106b61d483a50c22099c44081ac87970e1c5564121804e04821e1c2f3144203c2090c00105e605b40b383c311e604841b1835f079623c21f5c1a914a61ca21e5c16702da23d4002802d05ce23ba090c38702ce05b40b287c90f1209c4067858911f6240413589030c5204821e1c001009e05b40b383cb078600bc47c43c3800e0f0a1e5c36306b223c40e888f68787059c0b687c90b0635e447e43b58c26188c7ad42379c0207a474f41db85a21a540ca82d6828f07ac0f78df4824319247af409d800604ea027c7a51dce05ac0b4816d009e027409088c103b602640a341db83b61e94090809d009e0e24773862d02c605ac0b485cf0b4e16cc2d8811b12ba10fc19a83210e7e359471a8f5708fe0fd47a341db82d205ac0b687a50242230402781db009e1e94090809d07123b9c0ad814782d205ac0b688c100ea00141e54121809e0e247738121028e08dc00183b5027601d41ac81e4846f013c0a3812103b7026411b41478242013c773810d028e01540f14147871207941378075028e028a090c04f1dce04840ed8ee700060004581413d821e15f409e43b582c2173c09e41db821a078a090c001013a013c3d28ee702d605b41b18bed11ae0014001833b17f2088409d83eb0b120aec13b810d119e237446c8d7b1199027602783890f4a3b9c0b2809d1a9a07940f1826b0412033c17a82ef03b604840018bed02d605b446b88db11960fac3e488cf087a173c2c1858902c61adc469807b0d4223442168f5283eb1adc6b988d283b70e240b5816902da2304090c07503b50276773804f0f4a05ac0b4816d013a082c0fa8121118107d608680031605048602783891dce02740ff81650412033c17882f50f5e08143d2816b02d2254c4b3894d03ea105c11b807702d205ac4ae89610b9617241d28017000600ac4ac83ef0c260f94722840d1d460a64405812083eb05a40b5804f07123b9c04e81ff02ca082406782f10f4a253417a89670f5e254c1028331000600ac4ac86130c463abc72782911e09076e4a481478ba6058a04ecee70c4e013c1c487a507520e941d0816b02d2059400b81e1028e076c03a809d129e08dc62987af019e254c17a82f112ce25340bc81f50fda1f5c0d686130056256211bc38902b5027603a83890139076e31387a50b860ea41d0816b02d205940b688c1118e0d6406a87af05ea0bc446588db118a05e40fa87ef115a21a446e85890675051e0b5816902da09bc11b88c1013b04340ad404f8f4a3b9c0b5816d02ce230c0a3804f15aa0274313816b0f4a05a40b3894b06b205b44618ee702ca03543d782f505e225c44c0896d076a25bc0ed83c302d6059c4c089710c4e17242e183a50b0e260c6b3886924aa1baa2c3c62702d605a40b3894b0b9617241d483a50b1218ec0a0897f057619f439e88790d363a3a1dac16b02ce05b446183a9074a0e8400b817903ea1fb43eb83c303590276313816b0f4a05a40b3894b06b205b446183a9074a0e840b28017007a027402a80d50f5e25bc178897103ee25b43f681790fae06b42f981a8809f05ac3d2816902ce252c0a3835902da230c7738165009e16241da8335028204fc04e8055001e03543d7896f05e225c44b682e782f23aa2027c16b0f4a05a40b3894b028e0d6402789770b0e0cea027c7a5028e059c0b5816912960d640b688c3009e34fc4b7404f88821e940b3816b1306013c0b688c31dce079c31781e110ba10ec1738f4e809f05ac0b48167129605b402788c285cf384c22380071e41051e6be898502da1e940b3816b1186059477381691296209c0f289730b92170c1d283a10c4e35340f188e105ea0bbc178898112da0b9c37f88051306359c0a383c38c2600ac4ba42e782ce05ac4b8898102da230c42e8169129617242e183a50786260c6b388691156482437582e70c1e1ae44bf865f0eb50f0e1b185891a5e0f0c08e843b0b4a15524c2c16d0f4a059c0b588c302ca3b9c0b4894b104e079413789730b9617241d483a5130a35f43138d4d03c623841b1820505ea0bbc178898112e225b45f58cab0b1218ec39e897f0d36) (ReplayFast.packedGroup 6 0xcac1c8462f83de34b438281d68c5313140804611a112423c2038fa48c1f02ec3bf4603868a0d3c1a58ba28bd32df42b58b6e8bcb3c6c90045dfa1b6439c26b90468baf2f4c888430b815a04aa148c30b05220a6489e430ba0e20a4c8284309817a03aa182c30506120c2c85945c98c961d522c1c3ad157a04aa2bec57d03e607a4857457d9faa07ac7e844f98b1a144c588886089e3163c255802c8917146442f43dd814a0e9e1d3807700f22b221d3cacf00ea2e6a071c25d1655030628885d10bc205ac27880c1017202ec5d78ba317562e945d8858d020614c43b585cd10c22ecc3de9247241220ac176860d025a084c01e83dd01d213e420640c18a22178424580c1002e038c60485830ed60294053803d116a16642ca8ad100ee2fca071c0170a2217840b5858d01c622742e6803d0f7a029c3cf86b51219038e071876b179a3034081853101a6046c71c40c18a2205ac060858d0afa17343b583a7179a161e081877e8afb1ef4923879f01d60b945d140c18a2217440b58bcb175e2f6460482e50ed61dfc07580f701f61eb492380c10f0219e40b08bf300ca01dc48b84f584d20252245c51102d61da4176848b01d64a34951889710c216345ec8c090c1a084c27a86dc89171da437084f10a2217442f0801707ba00f445a889d0b321654568858317e601dc05243dd82d6005c053848b0afa160c2b4858d0b0e1da442f91d307ba02e45d2801b12150f761ee80dd025603dc0af80c08b0f2f7400d891a8b072f6400d89168afb15f45ed84bd121d15f600d84b91231122e5eb801b12290ace1dd83c1056511f61908afa827f16241b3813e852b11f47d48fad052a3e7223ec47d1f6a0a647cf447d85260a447d1405d83d238ca012c05d004903fe02e80fe84e30174138446b80ba11aa231c05d1abd116e02e8d2287df01743d743eb80ba3052086c05d02190f2e02e8c2c8787017423141bb80ba06ea1dac05d08b50ea602e8a82874b017440c420f80ba083a1cac05d0dcd0e4602e892286770174544433380ba1b7a18fc05d0f450bce02e864c85a3017430142b580ba196a157c05d0fd50a1e02e85e880b3017402c420380ba080a0e9c05d03a5070602e81c084eb017491a40d180ba0342067c05d019d09ae22b843a84cf017422f83e1082a104c208862510322e74068857b0c82191c13b877a83b71d941bb929e8353366c6ce87031a2105ce0ac919682e306040b2cb0d1c650176733805d02c905be23e8c3280bb00440b7817103b606a4199817300b908de092864283b7076c73341ab83d21ddc5cb405d80ba175c0b781710bbe06aa0fac69f1425076e0578e84836f06740bf41ad948e253c05e8a4e8353399c0588efe82e706a42f281710bbe05cc348828715ed06ae08a85588353399c0b2c0a91c91056e8de8e70828f16243e4413d8362065a09dc5a90a1104360868199071a033a090c5350d9104360cb826d0331040613c80a681ff149c2c080d081870ec41d79250813b0d8439e404f897e11bc23885850c8500be8aa91610a8642da016c42d0aca217c42b8546804f05b40b4809d009e000c016802f004e0edc47188e7076a23b204dc3e50915013e0b5809d02d2059c4a5809b009e18b44b0816902d605b446081cf0b96172400b8005000200a4015827d129a25644b286110186253c0a381ad03d2188470740c384fa2594308827504360e54313895d04ce0f9443f880b0819026e04e816902d6059c4a5816d118201dc4ae807512a2026c1c4804f02ca03fc4a781d112ae044c08080cf06b6030c18e831f082e34cc01589611aca25641f783e51e8d030e0b4816b013a05b44608167129601d41c480c3020305a40b5809d05de254c07f894f05e20bcc4a640ff82d205ac0b6809d1182026402781cf01fe0ee40ad40ff813a05a40b58167129605b44608075071200a40ed40c380520b4204ec121071202741af816505de033c061809b0219030e061812100020d7c5f6816b02da235c1c4816505de033c2e183a107320014001833b02020ad4157813b0b12233434d827f01ee23743828727150a0c5a04ec0c30002048402785c307520e941d0816b02da005c0d581f5031a001404e835906ce08dc0db88cb118e233446288dd028e05e409e81a911ae1f5438280fe836f08dc0db809d077204841c4860e846f02741ac81f50356030c027816b02da064411b41b7813a0d9c1ac83bb035607d4002818d0186013c0e7816b02da06dc0858237805209aa0dbc1210c5a030c000804f0b860ea41d283a102d605b400b813d0786232c46388cd11ae231446e814702f21c141f5409d82420e2404e810d8676173c0b1409d8002030c04e8121021a2fb40d581f5000a0e24027816b02ca05b40ac81b705ea0bc41648df3072208dc03a88cb118e233446b88c511be0cec0bc87070b121c6c75f4237821a2fb40b5816d046e09aa0dbc0cf036e08e40ed41f583ea04841c48afe878709f405187f5072a132c21c83ef0c920f2c2c341f58356030c0008121009e05ac0b683c107720bd417883c3000e000c19d85db0b06162405181f487870f0c086c10d01390f0e5f683c300ea08de03b816b000e0014001833b00561e242c1858908721adc31482370afa27744ef83d113c118a64d18995133a26944cc899b133e10b435083d1228d15f60b5823703a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16541d68bb10b9a09642558b21174e186431c919288730bb43bf842581ee03ec0af8aca806f0d841b28035132a00e41b38a4706b60cfc1dd80d1084a1fd40538065002e00dc59082e9087202d423987ae88732e8c52384950efe04ac28c87b3175a1efc21c449581f6040c56585a7175d11ce1dd8425014e00e400384e6884b000401c836106ca0d9c1ad83b9067e0eec052800900ca0344523800d00a610945d385ad0b4210e408484e70f82474c2394425893a109221cc58b174616b42d08acb02120ef61b78154806b0ee401a91dc80730d9c1b28361148e0d6c5d183b9067e0eec2ec85850b021cdc2bd8ba7175e040c23987b70f724a8c3c083bd007210e401a80a7001203d221ccba3148e2ebc0818bab174e034c4ca85bd014e0294006811b207e109482284452082125421c45bd802e00dc4378b208073291c5d383bd00c6242c02084b70072034c7e54039a3ba005c01c809704ca2c821dec0b50f5e03d41de8017006a2c844858041096e099404b4473825a04ac02080b50f5e242c01a80f485d712841b2836103a6049c5d4835b17460dbc1b38a4701f605a419f87c10f8e474c45e812d02561fb42398ba50a8e03442c28581174e2eac02082eb1215151e29785370f5d11ce19f84a106ca0d6c1b08ba306ce291c07d87c123a604b401e878503a6049c5d4876902d20eec29085cd097612cc25c890b174e2ec405185850c721a1c24c847289430d941b081d3024e2ea41ad8ba306de0d9c52380fb077615842de856f0ae615a45d58ba7175e168c22d80d1175a14cc2978995174a037417681530f864a8c36480170036242c02980a683a70d941ad836117460dbc1b38a4701f60ebc2e985e1094215cc2b48ba7175e074c26584c9097e2e944858bb11752183403481550f8a33cc287864b0ca22edc387875e894312a41b2835b06c22e8c1b38a4701f61da40b483b9067e12843e087bf23a6205409585170a4a02d4257c6131759128625485db17460dbc07d876902d2055425091d310be148428b8ba5175a07042678ba900d2242a250cba306de03ec0a9833f094105165d180fb0ed205a419f8bab0a3a217c2e691d30f0a04ac05a80890f5d049e1b2835b06c22e8c1b78367148e03ec3b48169067e0eec0938bad028a12bc3d991d323e21efc42a815500ca01a448580a5002e151c5d5851d10fa217c4ca84ad006a2e922a3c36506b60d845d1836f06ce291c07d845b01fe2ebc2d58bb70a4f1c1c3aa84830a8d05161b08365024e2eb41b38a470ade05142938baa895f0d841b28127175a0d6c5d18367148e03ec1dc833f025602d425787d581e61eba257c36106ca049c5d687690772116c07f8baf0b562edc25785250c2703cc4ca44af86ca0d6c1b08ba30e0e0dbc1b38a4701f605a419f83bb0faa13c43aa8ba70c9619445d883b78c721a1a093c36506b60d845d1836f06ce291c07d876902d20ee419f83bb0a2e049c3e087bf23a6184c0968815007a12c425784ab12162ec45d383b7014d184e1dd833f07720d841b28367148e0d6c5d180fb06de049c3e188510a2e0ebc2b7856917562ebc0a285d10a6614bc4ca8ba501ba0f9428086b90d7a2edc387875c828b0d941b08367148e15a45d78561028a0342093c5170ed205a40aa815300ca01a406e890b132a028c0528033007a005c01a8b21174a184c25683e5081a20a43ec91d310c6049c2b780b521ee2eaa3eac169116e22f48e987c710ce04b40aa84b1007a01943ea414586ca0d6c1b08ba306de0d9c52380fb067e0eec2d085a5175a2edc28b86bd028a475c45b88bd23a61f1c0aa815300ca01a407080dd12162e844ca80a30abe00f405a8126828b0d941ad836117460d9c52380fb0ed205a419f83bb0c9619445d886870d1218e43008ba70ae612ac40a885f0d661efc8e98995028a02223f6c58b0b5e168c2d48bb7175e2eb438386bd0ea51fae35886f882c303ec0818acb175e169c0b042eb867e1f048e9812d007a1e143df836506c202fc26987af016a0ee41dd82eb01e11f761b28361095212cc25c8ba717620ede2c28639000e11da175c5e10a7214dc29680a717662e945d680330ed22c8433c82eb175224f442e8259173102265d1836f01f6059c1dc833f0776054c0aa806501e203b41db80f30bc2144429b8bb3175a2e943b480e117420224485803301462c8401e82eb0c2604b43db8abd0f7a48241d686790dd209645d486b90d7a2e644118bb681131da45d1836f01f6059c19f806709762e6442f91d3025a022440b82eb11062c823ebc4b310be474c096803d00821f56051890a8f5f1e944ca80bb17551e9605f80b9133d15f62be8fcf214a07bc85447a380ce096c04a479d8f3a1e8c54b856315351e8e2b2856b154d1e762b785730ad2358a3bbc0db05be03a21cbc58d072d1d6e1ac88e48e7f14e417f86f88e4f1b1c3a947058e0a1c9c4c880e113151c9e06d80dd169d1c16562896d01be2b0a04dc59501351bae3b385670b221c043ce46e782d6149443346e188b615dc264843b0aa91b7e1f280df0a011b46368852b0b5628c227ac4d5017a15b43518ab5115512f625e84f486130b9418446dd897e485a364c0dd01d11ad634686fa8d43159c395469fa02a347c876405984820794546837f00b119f633f86648cb72bd415d8553066a0522326cd27019e) (ReplayFast.packedGroup 6 0x49c346808a824f022430085d90d720d941ad836117460dc400c8ba500722ecc290802d011e0d9c523816907761a1c313872f0c722e9c259812702c22eb42cb881510c61acc8f8883f132a1d4c299870717562ebc1e885550856113a0b0c36506c200645d28ba7096600b41b38a4701fe14b45d583e1132a1ebc06983d10d661d2482d412786ca0d8400c8ba5174e12cc1ad8ba306e200b40478367148e05a4913859701c72eb407f852d17560f843d780d307a2415a045c5d9198a1a4c39c40898bb21ae41b2835b06c22e8c1b88019174a00e45d98521005a023c1b38a4702d20eec1d786892436192c3978639174e12cc913859f0b3616445658ba9175e155424c8162807300b4047836506c200645d28367148e05a41dc83bb0072486c04487330c722edc37e82c10dee2e9c28885310a5626543d786cf09662eb45d0859705be037c0ee403986ca0d840168039176e185c590808f00322e941b38a4702d20d6c5d186a701161ae437886cd01a22eb42c285810af6145404acba717562ebc25986d281170d941ad836117460dc41b38a4702d20ee419f8e750df21cfc5d685110a6226543d785971756007c1748541096a03ac485803d25460efc3ee886080730ebc0458038811f0d841b283af0ed61d943b48bb1176e2ecc01c808901171bc4386875c81130eec1dc921b0e661b2c37b4039875e034439880358d961d72016c36506c200645d28367148e0d6c5d1833f0776173c2e88495006a2e9c01c802d0eca2edc2d982750b4a2ea45d78119085a10dc74040398ba2173c1b283610772146c290852317562ecc4ca86b123b6001c272402d896612542c581690fae17340328785077a2b2c2d385b30b622ebc5db8ba90e0e00b201ac36106ca0d6c5d18367148e12542e8858b0b9e00645d28169067e0eec01a890b00722b2c1b78089117e022c04785cd095a12e45d48bb104ea168c31c8bb7175e1a1c38385c8811f0d841b2835b17460d9c52384950ba2173c5d28765176e09d42d285ab175204645d683e507da39fa045c5d10b160d941ad836117460ee428d85210a2a2eac5d98bad0fd616842d586b9175e2edc383875281130cfc1dd87bd0f0a04b41de803d00ca028a01cc49502d2169c2d985b10b5a2ebc5db8ba9175a1c1c3b283710cf220243de830b062d00d61b0836506b62e8c1b38a47092a162c00c8ba502d20ee425d80350072265429180891596169c2d985b10b5a2ebc5db8ba9175a1c1c3b2837107ca2184433882b117a10342f78752811317442c585cf06de02240348ba904ea16a45db8bad0eca0374169408982aa1f143df8781102a0eac04a4039867e0d9c1b28361148e0d6c5d1849500322e9401c812b016a0ee401a84bb0b1605a41dd808f1596022404587c505d61e045d984bd012a2ec41328639184a2c82047c5d10b16169c2d985ad0abe2ebc5db8bad17421c1c3b283710a2a34ec393408b897617442c585cf02d201a40448ba90f7e09d42d48bb7175a1d9428a8814807312ec5d18a47092a17442c585cf02d21ecc3de80e323e221540b08acb00d22ea413a85a9176e2eb43b285150b9900d62e880170036476c4ca401986ce0d941b08a4706b62e8c1dc833f007200d4485801901a21254047812b025a02d401e8041174e022c00b80f50f5e0f64277873308ed022e19f836106ca0d6c5d18367148e05a401c8035121600640688495011e04ac0968041174e022c2c583bb024e2edc2d9827515962ea41b7815509621f143c084bd0f462ec45cc865f076d049e19f836106ca0d6c5d18367148e05a401c8035121600640688495011e04ac0968041174e022c2c587650382169c2d1833315962ea45d68b35024e12c43e287bf176620543c085130a3212f45d5899517621ac430a82c083830cfc1b0836506b62e8c1b38a4702d200e401a890b0032034424a808f025604b40208ba70116162c5d787070a8a0d941ad836117460dc41dd885b105e38b445e84bd0eaa2ec432583b6811703442c5808b03822b2c2d385b3175e2edc1b887070a8a216c40480ad062d0706068858b06de01a45d481c104ea168c5d68bb7175e1d94383854510b621544178785102a22f40a984f30ea5023e5d18a4701a212542c587b323e221540718161159601a45d482750b46023a0b0c58b0b4e16cc2d88baf176e2ea41b8852681c71ecc42a87bf1746291c24a858b077a2b2c2d385b3011f2ebc5db87070a8900661b08365006a242c01c8367148e0d6c5d1833f07760ebc2e885110a6a14a429b854717662eb44ca82ed011e019400c8d7f01d600f402087ad174e1e0425e8bb10c72486c20f8476811f023409587b725461df40b18aca811b03dc0b0401986c20d9429b89950a6a2ecc17687690a522eb41b38a470a8e14442e8816906b62e8c1dc833f07760ebc0328019011a023c0718425884a04aa071c7b7157a474c95183ad10be1df41b68595006f2b2c5cc807b1751006629b899500322c8400b853517660bb42948bad0a8e144409787b30f6e1ee424292a30f02039c27b80df17622e8430c8ab903961dec5cc818d0c960db412d8232806b0d9c1b28361148e05a41ad8ba3067e0eec1d78035132a00dc2e885110a6a14a42a38bb3175a1da41768439002e029c052803d025e1edc55e87bd25461df4565807500ee2e645d4836d01c6)) (q (ReplayFast.packedGroup 6 0x5a41dd83af10ce0514392887f121619dc42c864b0ca22e645d483a710ba353412842758a2205a42958539175a1ebc2cb80898b9a1ef4212403786ca0d8400c8ba500722ec425c802d011e0d9c523835b17460cfc1dd83af0c02022401b86270e5e1cdc3af80d1176e1874298851102d214ac29c8bad0f5e165c43385cd116a1c9443f87bd007a242c33b88590256028c32880fb074d00de044836506c200645d28039176212e4016808f06ce291c0b4835b17460cfc1d7827517660b4c5db8371024e034428886f30a5614e42988739175a1ebc37f859710ce173445e87bd0eaa04ac328865301f600dc0464127805a023c1b2836100322e941b38a4706b62e8c19f83bb0b0a16042bd8ba717562ebc28d812685a70ebc3af87610e621bc40684275811218041b28361005a0ebc0b08bb70e1a1d7a0b0c36506c200645d28521005a023c1b38a4706b62e8c19f83bb02c203442c2857b174e049c5d7416186ca0d8404a8bab06b62e8c1b88019174a148401c8bb1097200b40478367148e05a419f83bb075e176413a8bad0a5a26543d782d30b36167c5d48acb02c22e8435f821d019609a412e888f12162e648e98079011a04aa169c2ed02d2218439188b5254609a401e80eb1216005c05342758b2e1af443388bd112e1d4c37286ff0d361ce204ac36506c200645d28039176212e4016858101fe03445d685330b2e1af4359899481130d941b0801900722ec4016808f012a15ec06880890a22192c300836506c22e9425c8367148e05a41d786270e5e331433b86f10a5621fc3ae8bad10ce165c5db408986c20d9400c802d011e00e404a857b01a214443258ba5176212e41b38a4702d20d6c5d183af01122edc1b8861d0de614ac39c8bad0dfe165c7374095812a18041b28361175e09d4091c64b06ca0d8400c8ba500722ec425c802d011e0d9c523835b17460ee419f83bb01a216142c08ba717560f4428d8127176e198c5cc812310fe2af4405879f081e02d43d7801701e909d61b2835b06c20d9c04a84790c96180400c8039005a023c19f83bb075e038c0e085390c3907065d585111746291c5d78103174a2ec425c8169132a1ebc060879f175a1ee48e9852b19e6217c5d9850f0246164c43e890b02ab005c1ee40e386ca0d8400c8ba500722ec425c802d06ce291c1ad833f07760ebc07f8154812b192c300836506c200645d28039176212e4016808f06ce291c1ad8ba3067e0eec1d78ba901c602545d780330b0203fc0688155975a14cc060899481c70ebc397867d006a331204ac665011315ec387875d0c561ce2019cbab0a3612e40b481030b1e219c2e6887f0f7a2e1c287879f025a2c8448587af007a00cc0804039805a023c1b2836100322e941b38a4702d20d6c5d183b907760ebc01c8bb30a4202245db80e30c96197c32e81df17322ea4256809502aa486c30081c1175a07745d7858f0b9a1ef43cf80b50fa907762bd870f0eba1a3439c41c1895a0f942ca8861102a20ac422840d0136005c032806b04e905561b2836117562ea45d2835b17460ebc39786390eba2e9c1f0869507a21b5c5d683ed07ca44948a18311221d02561b2836100322e940448bb7005a038c32e8ba9095a00e45d98521011e0d9c523816907760ebc2c080ff01a22eb42998995012a486c2ca872f10c21d7442886b90db21b7c5d040e387760ebc3af872f0d0d02562c0865f0cba0ab4356870d0e7102261b2836100722ecc016835b17460eec1b8809501a2038c5d3863924361a1c300864b011203fc2998bad132a165c35e91d51cf2032a044c3bb06ca0d840718ba70c721a1c325921b0c0200b404a80d101120d6c5d1837100322e9401c8bb30a420ee41d78155175a165c35e91d51172482437486e505c21a6c5d087390d2e0b520aac36506c22eac31c835b17460dc41b38a47067e14b44ca87af03821afc5d081dd159603ec2cf82eb10fa055400b801b00ca09d6453890a83bb058428541c186e2032c446888f23e2474c8eb879f025e2ea45d7803d0db9038e016809501a202241b2836100722ecc00c8ba506ce291c19f844101c6167c2cd859715962ea45d680ff0a5a2eac4ca87af01a60f440b08ba10d7e0f8482c41618c5a105c03b80f71216006c43e40e386ca0d8400c8ba5096600b404a80d106b62e8c1b88039176614840478367148e05a419f85cd102a1ef48f880e30c96475435e86bf175a2e8407f852d028a1ebc565812b01ee105a071c1c106ce0d941b08a4702d200b40478019174a00e45d98521096620548f88441012a03441ad8ba306e20eec344860102c2475435e80e282c30d941b086ff06ce291c0b4802d011e00645d285210966218441584410e8a1acc0b08995175a14cc5d583d107ce10220e0c36706ca0d845238169005a023c00c8ba500722ecc29084b3102a47c4220809501a20d6c5d1837107761d4c3aa86bd0c962eb434380ff0a5a1cbc5d587af01a60f841e8905a824f12cc0b481030e0e13c42c887d71752173403287bd0f0a0ef40968acb008201dc485409586ca0d6c1b08ba306e200645d2803917661484016808f06ce291c0b483bb0b0a1cdc2bd8ba70d0e2ebc259864b0e0e022e2c88e6e81130d941b08019174a00e45d98521005a0d9c523816906b62e8c35c808901a216142c0857b0129022601c80190112) (ReplayFast.packedGroup 6 0x3812019ca47006a2eac2b785e1006603d44ca80370ed6374c5d8801b099a2e9201bc5e1095205a445a85cd00821ef45d3812b098e02345d28065006e46ba019ca47175615bc2548169002e02445d8876b10c617343c087bd097a00cc0954091810a2eac52384cd09922e940038ba700c60f440208fc8811f0ee452385e1007302d407887ae806b2eac2f085b70a36147428f8513174a2ecc4ca8bad098e130426784cd0da22e9c5d4890b17622edc1b88651006a1abc05a80f2806b1ecc3dc91f119e6475428786b90c021bea016c01906ce0d941b08a4702d20d6c5d183b9067e00b45d884cd09a213245d2890b174e00d42e385210a2a148c5d98bad132a1ac41e2814321ee2e8459080b506d6099416e8b18806b0d9c1b28361148e00640168bb109922e9c2b984c31752134448584cd174a174c2548169067e00d405a86af0f721ef43c080390b9a19e42cd858f175a2edc5d7870f0dc100e61b3836506c2291c00c802d176213245d384d1121601042668ba509521da41d58bb3012e1ac40a1801d164100d61b3836506c2291c00c802d176213245d3857309a2242c02084c31752018c2668ba50bc212a40b4835b17460ee419f83af006e00d4421803910620f3c205845108f617340038dce807300642f085db09cd00d63de8e2d025a0244019c065011900b600c85e109520d9c1b28361148e05a41ad8ba307721dac0168baf0ad200cc26584c7097e242c5d28ba90b1e00d45d686790a2a0f943de88610f3e20ac05a8037081610341e7860d14561ac45d94037802e006c07a8994806b0d941b0802d175e006401984bf1752163c2638ba50996242c1ad8ba306ce291c2b4876b0bc2174c25485db02d20ebc01a879f016a00dc5d985210c1a219c43f850f0c9619445db875f0e5a13a201bc0190bc20ee436687ea806b0d941b0802d175e006401984bf1752163c2638ba506ce291c2b4876b0bc212a40b4835b17460ee41d787b323a647c442f852117661fac36886b9020a2eda019c36506b60d845d18367148e00b45d781030ad20064254833f075e2e9c019858d0b1e164c5d68ba915961314260890b174a0104134812d01921ee403287810fee025c00d899480670d941b0803317660d841b2835b17460d9c5238019095217843b5802d175e00d42ed86ad09d100d62b48169016a1e7c8e9885f0a4a031c4ca403386ca0d845d38033176e00642f083b90d961faa019c36506b60d845d18367148e00b45d780190bc2176c1dc83710e0e16440198bb30d621fac35c8753116e474c3cf80b509d100ce2c8836506b60d845d1870706e20d9c52385690ed60064254816907720cfc1d781d3159600cc05a8035117a219c3738517095d00d63a987550d7a1afc3288653175a2e845d48b9900f618b2019c5910e0e0dc4081879f00661ecc3a988010d721afc18b8ba104fe0b52016c0190bc2176c016872d09ca004427440338ae612a40b488b7117a474c43386af0a42242c2678ba4805b00642e985db00661ab4016873880671ab41b2866f0032176c3228738805b11642aa401986c20d941b38a4706b62e8c1dc80190ac216d42df856f0ae615a45d58ba7175e00cc5db8371005a2ecc29886b101a21fac37e85a30d7218045d48037176219448ea88bb19e619dc3138034806f18e401ac693111100b61b2835b06c22e8c0198bb706e20d9c52380190ad22ebc2b78bab08b62eb42b98ba70b8216d42b0833f07760ebc25086bd1596169c068852f0a66265401a8bb10c72464c01686010dfe1434065403585da2e945d686bd17460dc43068213043a2234134825d23e2242c5cc91d500ea192c0f18250805b18e4016403386ca0d841b38a47003215a45d78573174e15bc5d583af0b4a118c29785310a662e945d9899500662ec431c81dc80670bb41d7836506c20d9c5238569175e1694387875f0eba1ae4325856f175616fc3068213112a33cc33b8627005b1ab4444401986ce0d941b08a4706b62e8c1dc833f075e00645d2802d011e00e45d88037012a2edc01a80d10e62160439a857b0ebe1bf45d7864b176618340918033175100d61b28361012a2edc00c8ba500722ec425c802d06ce291c1ad833f07760ebc071852b0a722eb44ca80c10e1e00d2071c36506c2144404a8bb700322e9401c8bb1097200b40478367148e05a41d78bb30c1a038c4338815112e21fc42a80ff0ebe1d7432586b90cf60e8c37440ff86ce0d941b08a4706b62e8c37f870f175e040c2a240e386ca0d8404a8bb7005a0d9c1ad83af01c6192c3af870f175e164c565811b02bd038e1b2836100322e9401c8bb1176618340718095176e00b4047836706b60cfc1dd83af01fe2eb429681270e1e2ebc2c781c0824f1b5c3ae40ff86ca0d845d28bb30c1a0d9c5238169067e0ebc2c685950b322ebc5d48acb0e1e0f6c3af8663173209741b986d91741038e1b28361012a2edc00c8ba500722ec425c802d075e03fc29880e30a662eb45d9870f132a18343af875d0c961ae422186b304ba16545cc8663175102561b2836100722ec40168019174a049c06881450a622ecc3068094828b00b409380d10a2200dc1b2836100322e9401c8bb10972023c1b38a4706b62e8c19f83af04ea2ecc30681610c4e1cbc0a28597175a14b44ca87af01a641d43a387490196109c33b41458c4e))) (q (q (ReplayFast.packedGroup 6 0x27d450189e9142a0a041e890d2830f05ac4ed89c9132627a40bc82811d31022e204808b081e061c17386c717ea3e22173c16b05ce262a0c3c3490b2e1d94213825f0e9a061c65c8cb3196a272c25983d1017a48020c3c76506e2061c69444278eca104c3aa88bd117e228412b8427085a15942b58b7e885b2dc42b18b6c884f1d94433806309662dac2838b3088270dc41bb8b46881f165c3b284250eaa22f4207841316862cf42b284b310cd103e0b585c30b9626e44df89c107a2103a209c25f0b2e10943aa88bf0eca22841a189bb003e104a212c37106ee316a209c5970eca1d5445c88bf25462284074834301be316a045c7650116097c2098c9f1906270c63785910aca12cc0b583710686205a045c765169e2dbc2f4899117060ddc259816b0115104e1a4825f02f2104c65b8ce513aa0dc42c8816b0191104e3b283770826345c68189e30b221594259816b102d104e14090d488131d942048cbf18f234f44f78cf916ca05ac05e825f02f20a6a204c7650b2e102462e8c6b167626f41bb834304be05ac6ef440988122d5c2098b4888130d2412f8179081233044f8840d82d61d32204c59721d23aa43638cb106e203220a3c42d028e1e74204840d0f5e180c0b4842513422ca46018bc9003e161a212c7650b2e1094259842710c2267c59392a3003e03aa216cbc3176e2fbc5e88be118020a041e89126828f051c206cbb9174a2f5c2098bc4828f1d940a389a117f62ca45f38c03175a05ac00f856b0966164492b8308828f1d942cb84250966051c05a840d084f12cc3b283d10ad6103c4cb8bc102d64802207c5970eca0ddc3638f29244d051e0a3803d081d10965dd8bc7174e104e36382812271103e2cb87650966102c206cbbd133e2ff41bb86c702d61594913440b896635cc0ab856b162910265248a4d1496034c52b879d14a2293c1bb84b31ae61d942cb86c7244d1006294852b19890fee22b80d084d7123413543ef88ba115c24882b50a06034209dc3f302760fc203dc5b100f6251a175c4c505d50fa60d882c90325029645380a5099619121f3c0af21050f7605580af20750f66163813c877f17848fc431786820a041f48803062d0ef616f80df01cd03f607e812a876f0e0416843ab82d6122a1aac35507dd0e9e25b860a8747165428c816b095a0f9440a884f09f90dce05c834b0802376c09543618b4612fc06841fb83f620b406743338a6a1be2197c44d03de18da185c11d022e0d643c442ed889a1dba175c07911fd09b613681c30762092a174c1e903a90b862418447085d0b4e13c809e8563214445c42698c0202b405885f30bde17c42f6903b21024284846909d0796420c00486931f9a428c18882b10db60fcc1fa8d0507ee11e484b82752116104c13442b180123f341e590830332065c111819b03b21f7c3e58b97001e41f213ac4471b8109a60088003125d0996058907884bb02c40599078843b045c304811a842707a43ed412783c607841958321024d07761dd83c10561074e18881aa8383154c3cb416187f6101c7dd41458162425a093c235019d048e0568105816240ea07fc5c50b7e2cda07acddb025d03ce1ad91f481e30d1407d80dd16a5038e05d856f065e04aa065c0fb0255026e256809a81931d941a087071bbd031e2ba8353025903162f0852b07e6129a060c3af0776094204bc38f0eb902563208b950c8902468db8b7905fa39d473b408f9a920f82046c37f05a102261ad80ce810b0d64088814123d60ada03ac35315dd018e2cd8039895a219a01bc1690aea1b0c22a403584f618643bd40338a360f448ff402d8c2a34aa00cc36506c20d9c1dc8a4700321784016803906ca0d8400c8033121600b45d584cb09a22ec43b584c5075e0cfc1dc835b17460d9c52380350ade174c25485db02d200dc2e687bd02561e7c07b8baf0876155a01bc36506c20064019890b098a2ea42678ba509a22ec41b38a47005a2eac2b785d3095205a41ad8ba307720cfc1d7859b0b2a163c2ce8bb7175a2ebc565870f0da20f343af875d17662e8432586b905c218341b5821323a2223c12e91d3173204ac03a808c806700b400c836106ca0d9c523835b17460ee419f83af011e00cc2dd8037174a131c26084cd174e2ea45d880410d5e166c2ca858f04d21ee45db8bad175e1e0438786d109ee0f345d9806517420b84046836b115100de1d7833f07720d9c1b0836506b62e8c00c802d011e00cc5238035175615bc01b808d02561edc904884b00c62ec40428ba9097e2e9c1e884da810b00642e9836106ca0ee41d7859b0b2a163c2ce8bb7175a2ebc565870f0da218b43ae8bb317421ae4170821280c70cfc1b3836506c2291c0168bab0ade0d6c00c808f075e2e8c01b808d02561ee441f87b710960ee40198035098613245d48ba70b36163c02083d1176e2ebc0ab84df0e1e189c34d8888806f0ebc19f83b906ce0d841b2835b17460064016808f006616ec2e984a90bb6291c0b48065006e2ea42cd85950b1e2edc5d68baf0e1e1b441e6875f17662e8432582e106d6018c5d884c90cbe2e9c5118b990082156c12d80f71151018e134860d23a100de25f84c3174e2ec402080c50d5d00ce5238035175615bc2e984a902d200cc01b8bb10ed6022201bc085148e2eac2b784a9099a13245d28ba700c60f4402088b50022) (ReplayFast.packedGroup 6 0x413c096828119f203d4681412d999e03d465f40459ae6053405f812d008a03d61e89054808b15bc0978be113ea332402280f5077904be2b78597030e2ee4658804506e231c409741878ade03fc45b88b923a64a8c09781a1008a2662096c0bf0346061c4f5812d1975068e5018cd51a120b941de80df06d60a041cd87a6830f15bc05f87650b2e061c5dd89cf19660b941b8865923aa489c078892b116e12b457291d3199601dc097803d04f9061e3b2856f017e03fc3a688b7117222f48e992a300c604ac0d089f701ee266c4ef85070ab2095c3cf8c36829b05340c38aa112b629d405e812c829b2a545398a7d029a25620c3c56b09660f440ab896b14f62a2c05e82812099055e3b28597244e0dc41bb8a7081c735cc1b3835b067e00640c380e3035a322c4e48c6918fe01140d08be902ad061e6418a67138631e42b580450176055c8ec812e81fb034c32580fd033e325207ec64b01fa29dc5528aab12be2a040a6c2db01fe0ddc06f828111721ff416140fd8c9603f40aa80b9029a061a0aac16913da28544fc89e109661d942cb857306e2489a0a6c64b017205346b5812d1999053605c82e50ae601140978d7f0f6e005c95181cb077a1df43bc816315cd03f65fd8d61141a34f466f8d0f0ae6011417280b9050235fc82884072099007e1f0836701a6062c07e801f192a2a940a68a0c803f0d9c1ad801f02aa2dbc5a78a4116b22d9405f81a2803f0d9c19f801919062d046328a671386007c63c40fd86ce034c1ad833f01fa00640cf8d7303b6038e5378a6314c21d942cb842501c5076e0d68c8b168a27246348c7f003f011416e801f096906b62b787650b2e10948ea88b71172474c95181ad01760684097804518bd06b64df89bd008a102a0d0c0bb0779067e4e08c8114ca318c64e8c7702d615cc1bb808f8eca165c04740fd81a603f40cf8a77155628fc4af8a8101fe0ddc3b2816b23e2293c12f8d28833f35cc0aa8a3d148a28ec2b587650b2e104c04740fd81a603f40cf80bf0bbe15bc0aa81ad03420b6c172898a835b2ddc5af8b5516d2068e14083d1209906860b487650b2e104c8ea88b7117e474c45081f1025d067e0cf8b6d1702263c5b18573008a1d942cb80b919a1067e0b4825f029a28543a689d2829b02e407940fd82d2034c0a687af01fa061c0aac5df0522067c0cb8d4081fb265c4d4899b133e26643b2859706ee038e2b5808f8966489a021c1470d12192c09f863b0c720b040ba86b90e7a052c2b085d90b02162421186fd01a6062c16c80e300860534047894f03422652047c16b011e301c5288bad17f6300c5df876506ee0d2c3d7851f0b2247549138541116e22e445f84ab122a474c95188a101fa21bc12c8154811f14640d18bb7148e2e8407f87af011d068e06981a1035a03ca0d0c7af01e5061e5de812d180105e61ae80fe829b2c845968b23165228dc4c38b270f4a144c096c0ff011f0d741de4043827e18e431d814b0e7a15842ec85810b12038c16c83b10316034c2e786b90086023c5a28a3916822ce459f82bd13121d941a780450b2e144c06f8186811f023c51f894d017a03ce823906b0526413a047c3490c96189c022808f017e04bc3d987b70f7247c4951883f02ae03cc4c58991132603fe1bb875681e7147c073870502c609546ab8b65077a2d22047c16916fe2d345be8b81131e16441bb80df0a321d9405c80ff244d010e09f86390c76052c39e85610b02162407182d90316034c325862704be05343b280f3069205e40218169008a07e43f89203157a203c0978377017e02e44e9404382f20d2412f864b0086177c53b895f081a2a92021c1790bb2173c047800d04ce065c12a800704fa0684021821d1aaa23aa079c6b901e629a45338a6512a629742c8851306ee037c8ea82b109fd03ce3b282d907621ae40b4834f008a03cc096812f01ee0ce421281a3114202ec45f8c970b2247520d1c9c5020626ea079c76505b20ec43dc8abd0fde0eb40fb8425039e03ca0a6c0d3029a329c64e8ca314de272463485130b1a0d3c02280bb01be392c0c3c0ff1169053612f8179029a2aac4b580bd208d05361a4804503f21fc455e812f017e02e450a40e38316034c0718b771542322c5f78d6b02f2061a071c2d90316192c0a6843d01c506860bc82951fb606847eb414d81a62e9c5268b250f4a2f9c5dd816906961d3482381a320c9038e06980e3029a076c5318a9912b629d41a4840c83b705a41a782e71906317c64089bf03b6144c05d82f9a5460ef2173c34f02d21d940bc82e7199e35846b68377017e35442c142e782d21d346668187817e411a0a6cb6f167a2d2c51e834902d21d32071c0d3073e097c5b78b3d16962dc45b68a3d131a037c05f851301c6418c2a1906e828f0eec1e0814c827f486c1dd873a8117022c35386f681170f041dc82d905fe0be417e82f524361a2431386390c76192c0c586a71a4a1bd42ec85110a5614c439e812507c21bfc38686970e22051c0458187027e31d45a28c7f1916329c6348c9d19460d0c1b5825f096615941e8858d1e36205a09fc2e7027e332466a8ced19c6276c14d8ce885cf2ddc5c78b8116d22e244c9829b89660f4405e85e4827f097c0bc82e7027e345467f8d0907a2436a09fc28106d63a6c86990d9062e0a6c26b80f7016a02e409f8aaa85cf)) (q (ReplayFast.packedGroup 6 0x1a3c37d85d10bb2038c08f8559011a18f41f086890c9610f40a180cf0712031e063811082af073400082168287134c0698627042207340a1906c828f09c41088282823f023413d921b0c7a1a243258627023e155421d85070cba124c0f28147041e0cec0e686230006050c0944147811a0ebc1c4811500b6061410b414389a607dc00b8027028602fc05d81f11385050e26981f7057a0b642cb827723aa22e495181570966298c05e895a823f04741c480cf06c6046a049c2fd00aa007c13d921b09a61a3437d85d10bb21084071868f0c7a0f8434480930eba19741ed8385075e10ec2aa80c7023a0bf437d85d90ba2155407181110ce60502088c4d301a641b407980bd12c6256c6ac895881e7298c5348d5914c1031e269811f01a6046483680bf017626fc4e28d591379024e2e885d904f6486c31e84d307c21a243258627012615642aa80f70856288c21d8507092603cc0698109025207dc088816904b6031c05d8142825341842f89072818f05a42b584b70082114c42187bd018e04a405f81a0828705a42b588df05f22352088c2c302da05ac460410984f61a2490d8109014503ce1b18111021e0e4c06740938c96189c0e580170536024c0798143035a061c0a341438286097c2c884d5116647520a1c14702ce050c63f414793ea050e1e8915081e70a6c04980f30286287c65382b11aa5050e12f84d5114a22ac8f892a323aa04bc14a40f3853606b46de405584f6486c31e86890c96189c17e801f05821bdc37e81430d721a542ec85d10a560f8434986cb0d9e051c0e5801701e60d8c067836900aa05e414dc5630ada15ac6ba4179812605e40d6825f09aa229445591f125461d448ea812f0e020a562cb8a1684bf097c4e189bd1aee07c212fc16b03b616e425991d518f2317445c80df0605076e3b28277244e164464f41ad8346475445c92a3035a05ac0978151096631f20d6ca19035a27cc6bb8276834716442cb8da682f305e46de8a25030f32bc6ad8db102d60a6a0bcc76702f227246538ca318fe31a40b584b301be0e5a0bcc4d50d4622ac951812f13ea0f448a740938126322c50181671b01024e0498c891ade28046698179025d024e0498c8513fa059e0978af909a9024e2c8870123aa22dc45c925325461ca426a839d190626fc62f80df01d101561b180cf06d2192c31380551ac635ac6b48c810ace164438091d5069a22cc394405586c6033c1b480170c96189c0b3809303b601540bdc187001e1f22049c0931b2e36546cc8a0d0ece16440b59226812705ec6ce8da5142a338c64e858d0ece05ac16d80df012505ee2cb827723aa05ac1d088b7141e284c92987010e51059e2b285711b3505360b3816b12f103ce13d921b0d1218f42ec85d1028e072c00b83e10c96189c3ce80d301e60534168838306d2068c0bd8209952e2a94555808f151d05ee15e82d90b2e09dc8ea88b92546055c2598a7512b61ddc516415792b204bc530414d81a605ec6b982bd05b205340ab8a63096629820bdc1f912be2a5c5528aab151e05ac04740f381a609ec90d863d0bb217440a383e101e60da4168817b03f307e41b5837119c507e668a8377196905ee1b482d10676071408d81990446033c10481e70336177c021830502f503ce13d921b0bb217440a38689039600a407941f1937e26f404789c8833f0d2c16e41098016083c51481c481e705a4069863d0f3a09ec0e580170ba2192c079819f01ee000400281c5030e06343bc835702ba1ed465682b30b2e09dc8ea87ff03e103ce31e827b0396005c2e8864b0c4e07e407b8001000a07140c3877906ae057408480bf01e5072e0e581cd14520cea0fcc2e703f20d2c05f82ff0256165c63841f9852a07e412f89be852b05a414a8277194e32bc494858d0ece0d4c1d3414784f6486c31e85550876141c0cc8185028d0bfe148834b017e0b7451242f98eca165c13b876d09660a54148893684b7096c0fc429589660a52173c2e7194231944e1835305be183a173c291069602fc50c82dd85ca1dfa161c2bd05860b665338a99155e25841588a908587165c13b91d5116e494c16181f909aa298a161c4b3096e239a15ecaa112d62a545378ac105630f4427a419f83ee0ac40cf8a97154a2aac0ed8276833f07dc0cf8d97192a28341a982bc833f0ac40cf834b05660af617280b90efd0ace50a88d313da12ec13b42b182da05a447441a194da31f40d08ca0852b31fc49084b704ed06861e884b3089e09dc42189c918d2491c0d042918d4602fc0e442778b2e054212dc35304be280c4fd89cf135e233c4df825b0e99097e1a980bb039204ac35187b719060be462f41f9991228046b78a9f19a6037c1b941f783ee07e42b6856f153d07e60fb8a970aea35a20fbc56b0ae215cc55441f183b62c041ba8ccc83b712cc25b8932835b280425989f28347059c0b58d7312f1061e0e28059042d05d613b863b243505463b29226828f09ec0e2413f8eca166c2e6412f8a3e0c22019c4b30ad600ca096c76506f64a7a07ec7651bbd038e29c82ff0df5022e17e8150808b062c00782b28087175c88e401f81161a4c04586b902ea1a3434a86cd0d961b3c160813f0c4e18e431d81470d12192c02183af067e0ee41ad83670e6e1bf42e885110a6214d406983e1003e03f40718045025a02fc05e8960825b) (q (ReplayFast.packedGroup 6 0x5ac034408d942a0234509406984f6486c348869b0c4e023c6008da5193a31143b386a105ca095c45880691141023e2c6827b0d221a24325808d17fe326c62182e506f6095c0648d1306fe0b52046c58d04f6486c348869b0d12192c31387010d4222948f8875500d30da416a40559b2e2fec64a8d99141a30fc6ca835102d60b941bd82570b221c0407e40418ba21764611403f84f61a2401b921b0c8e192c3bc81990a0e091c067833f007e0734020816307e6015463b8c8d18c625f464e83e50d8e424a02ac3f300aa014c0514055829a005c0468001000e11bc215843f0ab203dc02a89ed017e25e446983e500d2408a02ac59505ca016c07487a7108a1efc02a806d87ca12b4244405595fa35141be81528083005c6cb8bfb192a36645068d3d1b06337c3b3816b05ca12b41bb86eb1b2a1554233827d128209841d68163251a1ddc585403f867e1de41f986470c96189c009800b000a19ac237843f02c6156407b805500da0d6401f8d97141a2a9405c81c8807f0534046804113da257c05f899f11a60f9401f8fec80db05340368a15142627b450680bf13c2281438183e522c901b60208d971b32343c5858cdf0e06036c14090868083016c046804117aa32f46a2806d126502365f88d85127e335c036c2610e99016e06e80df15cd015663b8c95191a25f4020c3e50c2100de32f838b033100ce17e8036805b0bf401680330a2200de35a8422805b0bf4016868d078d00ce13d921b0c7a189c34482fd003e015434d80330d521a3c34686910df610842ec85d101c6016c04680d303ee00dc64d8c81138231dc64a8a650ece0d4c395816b096622bc43385970b2a327432e8c8c806f09ec90d863d0d12189c047806d0082285450989ed12be28344fc89e10eca1c0c2cb84b3006d010613d921b0c7a07dc1f086890c96189c0498341017635a46a18da51552365c259876506e21b1c2cb80b9116a3384078803d0082051c58789430cda01dc05140bb86820b9439588a5115647c495191e3017636645528d3d0e0602e483a905b080e03aa05dc0bb15560dc438185970ea902ee1a082e50172072414f831320dd024e0fb8a811a2a34046878d1319ee0d2c3b285970e5612cc92983aa80db07dc13d865d0cbe0f6c1c5843b01e615540bb8119012602ec6808d0f1a262bc46858c2b01ba1d9c03640bb868202ec3fc91e3157a22ac3958b0f155202e406540bb86820b94150829d01720a0453b408f8c7a192c047865d07b60e2c21d8555023241b404980b914ee2aa45178a810f422a9a049ca1312f227844e987a1141d023e31e808f12be0554506408f8c7a07dc1f0862702d6024c05c905920ee41cc82980bb011e369468a83130391023e05c816b011e1c0c1898d43080e067a047cd011a1e023c67b40bb83f20c1c0a38d1506f630aa049caab04120dc4540408d8d521a3c34882fd011a0edc07987bb019a03dc0bb82d106d20e0c1c2868d0df61764210869b0c9602ec0a680c700b607dc1048093142a27b4506808f13f1031e64d8c8115be31dc64e85710b3e12cc0a840bb85fa02341688385076e1a6c35c86fb08421764298805b0d1e07dc34880f302ee1eec06680f7017602fc0498c95193a1b1c63140bf942a283436389d2817729dc55286c71555024e172834b017203d2019c0550d3609ec90d863d0d12192c31382fd003e134c1f0868f0d1a1a4407186fb084217642e8809300b6034c0fb803305a20edc1c28383011a19b407981770f76033407b80c702d2045c2aa8a230926042412d80bb01f60d2c05f82e501eb479409540bb92fa03d405d90390be240f207ac9c313921b1c4dc40c785b20af436380c681e706640e2405b86c6016c0bd403389a609ec06981f701e600cc07a811113be280414880f7020615644fe41118066134c06981f701ea02fc1a582e5023e0444683812901ee040c2ac8d74825334d43bf840707fa0fcc82f40f581f6047c05f834b01ea33f426e906f209e213418987bd0255044605f905481f702fc07d80f513e503ee05f81690ece0a4403a83df01ee22ac2ac884b09be0f4422589ef09f227c2019c4d303ee00cc4df89c7137a01d41e888ab10961362019c4d303ee02ec0198111191631b464483db039203ec56e411189a6034c0888caf18fa0f6c1c583d112fa40da019c0bb02d2134c0fb87650252322463e8ca10b2e00ca094c0bb022301d458888aa81e7134c0fb827b05b203cc1c582bd0eca165c0888a6314da29844a98a5f09660d1c64383aa82231d94088816b017a047c54f80331525047e05e82e509aa0d340b388ab002e478c0e68177054104463b284d303ee256c4ac896912ae12cc1e884d50e063cb436140f385b2134c06980c70d8e0af432e83db0876155408c80f30222258c4b4894b0f42255a088c0df017a40ea063ca7514e6255453c82b114b9024e17e8055003e09ec90d84d30d1a1bec2e885d90842038c347863d07c21a2404983690676033c16881c506c604443bc81990a0e10ec2aa811b02ba031a088c4d304f60da4067836301a6486c1f985d10eba0b4431e8627028e04a408880bf017626ac1bd89c882230af41b8837b14b5024e17e8055003e09ec90d868d0df617442ec842101c61a3c049811f071604441b181410016082c0ab4111803e09ec90d805509a61a3417e84210126) (ReplayFast.packedGroup 6 0x213c04d86df0a02019467a80dd070e058c58f4017817a04bc1de8017157233d202ac2fd0dee006c36580330a6a14e4298852b0a22189c3b38055142a27d44e4856d0d461354457803f0a0e0fb4505859507ca12b47a0886680ab0bf437b801b04f6015c01b80330a6a14c43658d450d7214442e885d90c9609ec2838d850b2a01546ce808b0d26064467185550dbe10ac429884700d9015625683e50b2a05ac3b3856700a9015e0b5876705fa1bdc36586b9006614d4288862704f615b401c8c7f007e141c649859507ca12b402ac815109e13ea01fc2fd0dee09ec01bc6cf0332022a00dc6cb006614e4298852b0c4e09ec17e801b1b3236c465180391435006e35c80330a6a14e4298852b0a2217443258627006e00fc6cb8ca11a96006c1bb86cf19cd006e602816b0eca1d0c325827b00ae2c4c00d80551892369c0d185070ac601d46c4405785ca0d2405e816b0eca167c8ea88b9117e4a8c450812f01ce095c00b80db18922ae4673405582d61d943a1864b04f6006c6248507071a36242cd84ad02a215bc557810f02bd006e1728c05069205ac11182570cda0eb4946812f002e006c4a28077014900fe313864b0066144429585310a7214d401b816b0eca1d0c35c827b00c6015c111803f011a2fec64a805504ae0b9449e91f123aa1d442cf87031616044c687403f84f600cc295853100c605ac35c85110c96189c17e856d00722eb41a88257007e16e42cf81db15c2021439488b30ea10216381811318dd00fe019852b02d61d9435c864b23aa22fc45082df007d015e0b587650c96189c13d82fd00ae15b401c8c791832141c647859b00eb12b4913405782d61d94325827b011a2fec64a8d3d187e0b942838d830b3612b48eb8151117e15c42ba88a11ac22a9413089410116015c124827c80c7189c17e8377007e00e43678cde807f1b3c63240398d46047a01bc765141a270c4f78a1909aa15b445288af23e200dc1cc837b00c626cc2838a06806f1ae48ea87510b3e1644381897b142e044c4f1402784f6486c34480330a6a14e4298852b0a221744016864b0c4e0bf400f869b0dde1a3c04586470d2200dc01f8027007202144e189ef143213542b688a5115e47c405c8507008226cc03a8a1681731d943368a070492018c0b691b311a9021613d86270d3600e432385110ba2176432580b9180a32846a58349017a02fc3368d890322091c67380cf018e158c2b78da7155e1564042810f02663464589828101b640d2063c377095a166c172816b0eca018c09f92270ff2491c14f82bf01cd02fe17280bd069205ac3b285110a0e01046248da703460dec12b856311420eb440b884d251a137c202812e817305ac3b2851104f615b408f8bad18f20d4405f88a5115e47c40318c8f0a0e010460c8c9f00eb0dec2c887010ea900e66d88ca3023e286a013c01f05fa00b413d921b0d1200cc29585310a7214d4377808b007e1744347803707e60634348869b0a2217643258627004e141c0c882470492033c19f80750146031c06480391ab636f46578d930aaa02f42ca842b01960ef201cc16b0ece15b405f811f017222bc649859500710326634811f19e9031e067833f0b2e02ec06380c918ce023c66e8ceb017a0b942aa80e70856032e3d3884500d903263b2816b0ada02fc08f88af00c63182063ccc7023e317205dc6c706ee0b7c06f80930ffe0b12051c0a3017627344f98093116602fa05dc5970176229405f89d9143a024c2aa88bb0856211c0368a08817f15b439540bb8b2e47c4422809313a2275c1f284ad0aaa10ac24440a3943e289405c8a0b0aaa15b4395859507ca12b421588a5108a1222049c6c701fd01d6067833f0ac601a403a8765012627cc4ec8a090d8e0f948af4093811e024c63e83a31921023e06e80df02c62baa03accf5195e289406f809280d316342b187670d42229445588af24a647c442584d9014602e405d886707563cd41f28a0a804f191c0c685110ba2192c313866d0332010403485630b1a01d404787670d42229445588af23e2212c26c80a3017202ec433802702c23d6a05dc3f90806455a05ccc7f023e27d2051c58d0e021b143a7408f8ac6023c63e8caf138e1d940b580b901aa034c13180a2817330745da81df017231ca047c0750ac6023c16a837f0712077c05d816b017a0b9404984dd01ba212c58f8ad704ae04b205dca25136e279c05cc1d10e0e4482051c4f920ca0ffc82e4093817a0b9426e810701cd023e2b189a7182e2f7c0b580bd05ca1d9427c84dd0976213448e92470efa2b4c1c4807702c501d619f80cf06fe01d4047834906822f3a047c075176a0d0c639407586a20d341a38ba280d301a403a8351069a2eba03acc0b06923292034c51100d209346278a1d1b7a302c652837b04ae05ac1728765075a4a3406c80e680d3144431387670ada1cac452925323e212140348c7b138a306c6538baf02d60dec12b859710be08cc25d8065124e0efc23380a280d3047c4da8a1f13460dec12b85970eaa08c438181cf13ca033406a80f70522258a01fc27b0d12174490d868f006e1a44323869b0a2217643258627007e0644336804100aa02340348bfd141e366c64b8d9d188205ac3b382e50b2e0dec12b88a101fa22c40d4807501aa2a9a046c08d17fe0d2464d408d86a20d345d54069811a))))) (q (q (q (ReplayFast.packedGroup 6 0x13340158051173d0b8e059808e85bf07a418788a285bb1a4c89c42db815e023a16cc69322510b5e056905c85932ccc677837880ef01dc89b42c58bf244b2161c0ad20c50b0683482bf8152427215ec00901e23f8a15ccfa101523e9a159c0b121150ac609182a7a09e0a860549084853f02b4897429d9f9602a47e6429ba0aa02a48454297a12e0a560549062852302c4134909884bf097c2fe8693050702c485042818d2640b213ec5fd22dd0596223816502f909e6576811c84ef111c7a4425f8d2e097a085c10b024109be241842e84cf02cc897426581623e9a131c6931ff1026e0f981650135097e349814c849b17e484e41c18162420a030cb51038201840c441a1816241ea076c55316a20cd415d818901da196c1c7871a80730684126819f007106862f085d9074a00b40d181a11ced096633f8095150d0936248854f087d08ce0f98670844302cc8954217815e4232104c25d2269059e0549004811f0994131808e81f70fc409d85a90bc21292047c08f0442093410490ba811f088410b80fb02ce07e4047825904bd023e0478a8c8443085c07d816704660f2c7448e770b521e0c76484a482cf08840b342638d2a42c20c8c6d51ba9059e0c88166849f19fc3214191a18a0644862824f217a07e407d8217214e42b412c869101223a240068d4f08f215f40ca819b02fa1f443e791a7233e219421990c7218218bc7e9424f81f61a4412c80910cfe093a130c2391115097e86485ed2195096e0df8709083a2b346a7862082c302ec60f81611be503ee11080fb218a09662f790be84af177411f8bf704f2303a126c5fb0bde42e207dc0fb046743140c8c5fb216d03ee0fc90a7042e42f486290b501f643045f290ad0796093a07dd0c501f602fc12740fba15a059c8628691046603ec12681911262093e2fa90c2849b43142fa8121218508ce6ea81e703d23f4c2fa90c30cfe049615385d50c8604941454231837e33ea05fc0bf151908be41c8432842f088410b4229851a2cbc2ea42218d2a059a10bd0ab0bfa4312107c301051508262f890c884030ab43f9893083f7111c6e841f98d2e059a05fc24103ed023e120800701f6065405f808e83ef24c40b982ac83e306fc20e8c3c824330f4090830c83bf161423740178986005a0dcc0cf03720b5a0edc5af0eb107460f581e91fc905ce2d78172839b1dc403941cb89860f220a5d1b5173a19141b2814a814f192c34f822f0451014e3e4811a805309e426580530052029a0e4c69522bd071e17981e10ec60ecc11041c5838a3fcc0f490e2838b07bc0ae8fd8835f40a40438fc2835b0c9c06741a98bb61784274841107c212fc74541a3882a03220d0c26b0a5603442d0846a833f11741fd4039887600e421e4187878610ea0bdcfbd010e40920bcc26704d6116c5ce41738db20e2a0b6c0b302d702bc842416784ca42c20b0c619195104ae226812a82a711340a9415d83e607ac7ef4157a2421c7c88e41558bfa447a0a9cab307a5054678a9080829b17f489c4147815241920a1c1430be617bc8824143a1fa17f48be414187ba410a09fc0a9214104be059910a825b419c55b914a8257472c70641298162420208fd0830162442a08bc0632109044e0d781b1019d04460f491c31b19043e20a80ba821302c48514107815e428a081c3c505ea0ccc1f940ff888a18da00ec7e70fbe1e4c3e987cb00960f4c00e817c81fb02bc7e640fb879a1fcc1fa40f59d0646f40ea40f39a8e0ba2078c44716ce2e5a044c381011103b61b2863f17f103ae01584cf014d03a622681f302ca2dca073c0af214d038e86a80e1816241f206fc2c7019d03761fb847907d9036e06a80ec8033006439d40d585f62c72066c5ed2261032e0cc8ae9158e0ecc16a40c999321872062c5350189031e10081fa8173174c0b9405990f60162020c0410171005e30b8016817f08d43a540bd863634da05dc49f07e102e62bc836080bf08d402f40a5944e0652051c1eb0fa21f9c0be818103ae0754171825905260a5c1b6880c813707cc7414093849e09bc15c8252811f07340e382f1033102362d485ab0cd9022e2d485ab0cc9021626184a480ef413c26b912680eb054c403831880db400c055900880d301540588063815e42c202dc5d90bc211ba02bc0af2185015681d80ab20f100fe05790c48073168c2a4848d01a100de099831d022900ce16782c9019d00b658d826b173a18941e48267074a15dc1f54027865a033a00fc1f31c6d006e1c6861a802f007c17e827b24361a24313864b005a00cc2ec85d10a2214ac29885390a6a009c37b86b90d96006c00b859700aa06341f98037007e141c0c8824704921a4c0b18039029a015c4e98a0513da25e404983e501c222e4428850080af02ec02d8cd715ce32f41be84ad07ca09dc8488721212900e6067833f00ae00e435180690145015e0b1859700ae475445c885112fa13fa02bc37d06ee058c56c4037806614d402a82fd0dee006c00b86b90a7214c428885d104f600dc0c685970c96141c0c882470492015c1bb8093017622e44e387fd05b60b1407081631305015e67089d918ce3374663808f05ca02f41f280e70a02213c3d3405584f6022a00bc2fd0dee006c36586b9006614d429c85310a221744325827b00aa28946ad8caf1b4a00dc2838d930b2a0f9400b87a7108a) (ReplayFast.packedGroup 6 0x2cc89a816f225d08fe059913a82b301f419e802980fa00a40ac869502be08261a7915a82bf1a541a9415982b208842fb820882b3430c2fb90b6820308fc58486290202057c6c540d383ae3084625407d827e0a7c15a8695001201f40b080d302b2098417ed11f057f17d488d426196361a541b780f31fea17d47fc42498bea45aa0acc16105fa4392069c29f00fa058409f86950022020e8a885f5229901f609f829f0012000c34a826101a60afc8af85f50bde456c8ab82490106056403e42bf856a1a5415f83758bf6447a15fc6950012000c15281e90be20d4c2fd81111baa09247e2917d104a08041769182854b17ec7fc40d3827e0a7c001800921ba034c12485f100fa43840ac808284c304fc14f80110d2a4504099c5fb22a1020e3bc82cb04922a8c6f9869504c206e41ca82a50266020c08d429f9a3604fc008829f00120afc1358351221644bc893836d81e63f8a1a8c0dd028909ae13590d4857f2c6c14fc13f00060afc09f8011053e44ac8978fb3224e43541fe8009224e3f8c1a488250fc50a7e09f80e3053e37cc0cd8009021202c484181d31f990afe01482bf22560c462fb9134857f00a414fc0b1211a08be2fb909c81a70c4486e4083805215542ec857701aa034a03ec08300fa18a40ca413f86da058414f813f20d21a541a8413f86da058415f813f053d00d62a183150e8a08bc3f484790caa088c1f88db7006a065209fc6950bea04fa14fc29f06e7020481d429f853e0db406e82a0853f0a7c58d836d86da0d821acc3590be242621b6c36d0d2a0ac21b6c36d06e317ec850436fa2d617d48b7436d81520dae2fd906c86d34274058913486c34234054905c86bb02a483643598be2051a1a9c5f706a50bc6178862086a717ec8c443518bea41b2014c499049200a4511434f8bea457a1a6c291054d0d267f1811122150c5e27083e086170c5c2f086f1083e0322040c0a90162413a014c0810052065206fc33b0c8901ee1438327171a0abc11a802500f648f423e80de856b08fc6c3415f8ba6057a118c23109da1a3c1e28cd8814b029413d8a6a81972d840f683b5018a106c064401b95ea154c5a8800d056a0fbc185801b019509ae06e90de833f00b413584151cee3a240d18491018a1424068819f0d1a152c1f08d7104390d1e3e982ec81271bb410584671562024c33a42fd8d2a0bf21a1cd8717f22e32030c06104b9072e1e486250296072c2534341875e0eec129876280c301840764317862e1a62117c7450a8608ba19fd0cd0bfa06da19ec775011d0cb60549046845f0c5411743178bc2107c37980c886230c442fb90d7016241fa188c69505c50c0e87282fd8bea43a2171c5fb21d103a6074904684df119c66141b78d2a43a2074c0a920f9037607080658606063c137802b0162403c0328309052209bc0588fa7056617f485080ad01621a340ce909f20760a4c0db87d123861f4c0048fcd088e03a43f180dd21360fdc17e426f80ca0936058824c80cb063c03283cb02510196032826f0522063c215827f1a3639dc74485a90022105423a8085094a0f848db86a90351077e33f81df051d01960948065031e02c43c1900e80cb04a418b818f039e10ac18482e300ca0aca137c0ad002241220c7c0e1061209bc0e0818f001a04a4132819d01620c4418dc1e91f990c4612f80b111460c44851418f838209bc18b82690252067412f80b10636063c7e6431ba2a6074c7f44319801240ea18bc30904c90c4e82a8be520cd09be13783038022048a137c1c104d202c415980f31f9909a600481228117022c04b4065879601940568313060a11145c8826910e202c481d800904de0c0c0d7917901d207cc0cd8635157619bc8d0426f888a09bc419878f003e3f32189c0ad07960a1c1118313016242742418fcd010e0b843cc80728627314c02f8287047a033c1e5800920d217d4836821905210c16058909a82c32b8c0b0414d86120534897416d860a336a0a6c007061205b489380011fc6111c00185f322622b3423c842f1066206c1eb80770d1a05320b6c00702d908ce0f48447067905b618490ef224e0014184816d00023f8a0ddc5ed226905b618490d502da03cc885416d888e0c2486a816d21620f2c89a8dd110e20c4c89c8305037644c4119913286270c24187c5f52269063e2238f4905d2063c07843098006048a0ebc1e903ad0c1e2f685ef20010c162768cd90daa08c2181cfdf07963fd217fd11f0bde445a0ddcc5303760a1a03fc3f500fe05642854257a19a43441e590e480773fc42f78ff8806300ec5fb8c5104ae00c420b83f2807713b420e8acd0076336217ec6cd1989076e0ed85f50bda45f217dc0af2101076e617918883570c540d54137826e046a01dc1bf0e12000c3d5803a812f0ab404b867c80f3311c0ed83f4807701e401d40d581aa476a0efc1df0c850be62fa85ef22e50ad61f983f509220ad20f6c48d03d90bce42483d485e30ccc30f4167815e059a173c67f01210b9638f80fe84b70cc400784e3017a2bb2035ccf1089238340358d9084871814303802281bb20ec412842f01ba0f4a03bc3cf00ed06e617881b8838b073c0e2414b88be052a062c5d1018905a60b4858280eb0dbc03a4085810a3a220f8d00b0152401a079c44701e23d24079405183e2096a015c49f0176090c334808103c2)) (q (ReplayFast.packedGroup 6 0x420c00a847f016209947e680592136034405f829081a308bc00a401b8d2602c484182bb04820d4a00cc841003200d400d80b1015a0c6414990a300c63f3203ecf9900c63f1a00dc0150162420c1e5822e8033006404280150aa600d4149801b00fa2d8434980b1015a426c3d8830102620daa03ec29316a2110405886931f4e0a940f48170803701f40688b6100361a4c2fd912281a303b4349837480fb189c03e801b038101f614980ed0d2601f40f981810fa244441a38fb080fb17ec7f0401b96a2119457a85530d760aec19a88110e82052200cc84100320054042826507c6006c03e8035052603448c28063001a3fca068c57f0211006e2a98b51173a110423081c500360a4c0c087d10f261a4c71982a480371a4c2fd918c8033005400c9017001a17dc00d9028803300541f1808504ca034403e8305002a021413280d107c601f401a829301aa055c006821b1fbe05740438019123a2ed40ee809e81ab02b42fb8011079641a2068cb5108c203b480b8553173a2d44230844122323f7c88e815d1c660a4c5bd407d80fa072a066c2ed0f520cba042c25d022d020623f83fd1b850076226801c80fb0f240a586830cfe1984563407980ee204a037c1f70331012631881de802b0054071401f803e112438f879310e201f200ac015009244aa031c21303d246fa02cccf10f2a007a024c0151c3d006e120883d00b22ba40e34015802a406c00a80810036012400a806306da44ba031c015003605ac01cc011054d006e0318049002a006c0b68fb301020e9489a822d1fc600e40f4808703aa449c3f087e7003a17d48e387930882113489c806f008e44cc58b80f9030e42c201cc3a503da39dc01c8179034607440c84063802a0204024801500c605348988fe31f6601d604381e91c521f343e7878b233e090c0ea8223032a2b1c169827b04e62462024c049002a406a024c015221601e406680150102053400a8fb31fc602140b58075225e111c043848305c217d441a88332272471c3c7821900e238cc02480f903ce049c0474085882a39dc74483cb00c216a423a808507c21aa48db4079819a005400d83a502da442c7d9913501a2449c2fa9139162e01e43469085209e2e1489b807709d60a6407740d183da0e9420a8e77007200b436680c8819b00540318101002a033403a4063a2620e940dd402f834e021c0e6401590820d4400a802f052205b403180ad01a22c5c0588fa72076002412e8fcd03f211042268187213503462fa828280c70a4405682b3074a00440cf814080730e9420a802d061604ea00ac0dd028a00e41488015005f0e947994015838205b414382af046a08f417585f501a20054004802f162e08641d48063019d005600a80791ff1034601e80150162428403cc2af09220a1c11a823d03da2c5c10c80d501a204e40674063840e1d6c0f14039807200440b04039874a0a44008819f04b9006e071801b00f244aa00dc68f00f2406c00d842b007201e4031816b01e6032e7f18081a10a02a4004904e80c710ac040913100c21a4c006809100c619fc89940818d2617bc89c40638856053409a8af31f6e3f9c3c9801e803701e401c901b225e0e9489a90850036449c0578081216200245a88fe30882000c0fc8fb28037001c00d806280f3387c01c81cf00f2032c0c79024819701e41d290290bea0a0203cc03900f2032c0c441a1889a363a065c0e3019608c40d040cb874a0684799825d16a2110406580b10d2606a40eb8fcd03f307a400e8e7c83af17d48a841a98bea3f12065caf5074a032a0d0c3a50d26076a03cc039039e063c03c81448313073c0c7814480f3001c00d825c80c3004473b8e890352348201cc061221600e403ac3cb226900e634985f52271006e01c80110035018603a90d103420184135407580f201d4056904a80f3018403a807902c302b406e906280f30b5c03ac07500f200247ef40799c3e002406e80611fdd01d60e080b301624234001868f00c2037401e86ff03f23ef4812916d0576062419a83cb010e0a4c111823d046a079c012916b0302027c3e687d1123e471c3c9807300de011c243834500e900a6014869700521a4c03c8b1b02c20dbc06e81ab861e44e20b7d13700ee413c14c92390e3a1a920b5d14501ba449a0acc0a9062504de2a68203026d04fe17c91770bea17b48ba407980521a5c03c412f8d2a4282083c217216d01f60f5863680f301e4895807d01fb17ec89c40799c3e00a4349807881a7426c054906680fb1a4c014407981620dc201ac0b1213d00c62f885fb227d00be056906c805304fc03e80290012058406980fd006a00c4628802f17ed00d604781070d2a0bf434a8079056e04bc0ac816b1fea00d47fc416b8a860c5407981d70fce1f948d3889f18661c2c32b80112299056634a836e825f462c2fa918e820f023c13380dd02d5040688580dd222903f603e80d3011e0adc014816121d609ac87290df0d2a34e403c90e9006a4342069cb1b005301f409f8029001231445fb8003005f209c080402980fa00a404783e700fa00a40478159027e00bc6f9819b0012041c0d580fc805f00bc88985f7223500be083812f00120c5434a815f22b63fac01780d322bd04be0b780091be6066c110812f035639ca110d1211ff60b7c89d416f801208fc09782211ce60c540eb87e7234e) (ReplayFast.packedGroup 6 0x1ec00c801500ba006e348801b0796005435c8021010202a401d8009010600fe038805700de065c22082230336374401f40838bde419201dc02101e6007435c83cf007618c40388c4d03bd00ee35c803a810303cc5f283cf1fe600240ac401b803a0f2c00a86b900420f3c00d91190d2202a482580091fbe07ec3e885ef222e18c4038867f03be06640cb8229037a0edc145401b8796189c5c888710152412c00486910036055c07f405d80f60064010808101e602a42fa805c810300740108015015e023c15f8025010217d48bf4081972221c405486910bea462c8c3906905ca00240f98ff480f7006400e8021002a09241e58691222a45c48b6807b22d202046ea81e91fde002414a40818d7201c42f7916680f71c7c054906300123fbc0888873065d01767fa800920d1015e0388c4d051d00fe3e887e702fe020c0ec401d802a007402b805d074a00fa02bc015012a04bc00a809500ae1a54054800320d9015e00a801d00ae01ec04a8697039e02dc34880bf0d2a01c4054906d1baa002404040bf8d2a01e205bc0150d2a0054010805700f6025434b8691231e3f148c1918d01521c7c83680cd00123fe204ac5fb00f700741d28015039200741d2908d003a0e9403d80a90006417203dc01d074a005401080570152417403d80091fd607a46ea407b874a3eec34b85ef22ae1a44054905d0d72073c038915915e600243c981a11fd5015e00a801d00ae025403d80a38d2a447a03dc32704821a5438c807b03ca064c03c81bd05a1025600a801d0bf6015a03dc2410512079202bc3a5222601f4083403f8bf6407a00ec01d002a017400e85f52051007600e803f025e005201fc01d006f17d484e401d802a057c00e402f8d2a462200ec021002a015c01f81c90d2a462405790c5003a460c15783c3018a1a5411680af218a0abc23c80a920da000c0048fc51ff200bc0f4917d006e375200ec22d03d62f8c054906d000600247e2801d1ff100fe0e48695223e01ec01f405780ae1ae42fa915b0d2202bc86180a920d200247fa81e91baa076c081803783da0b2c14482af092238fc01b8115023a06e461c814e80af17d48ad911b00f6015a041c28d041d01f61208d86804301f401080150d2a04ca03cc5fb00f101f600a869500f902060f48ff880fb00841b880210bf602a4008906c80f317c48be407580d64282039c6912319017634a902c808f1a542fd902c805b057c00a40218042407c010802d203a005434a805f205a17bc813402d8042407400a869500ba00b4023405d8042005434a89348043008402e914080c7169c0b1405da11a02a4008905c80a3424c2f7908e8043005434a8019002a0084031805f00a23ee402e83a5228a422c34880731ef63fa2039d14f2222454c0f4801f1baa452c038c10b0401018e02e8063229217bc8a8406385fe018c8be800d000e3fe403a8fc480c7018c035c5ef2131018e2f780a900224192030c5ef223d017e20a8e770276105431883a50bb22a74200843480bb0f2c010c0150d2a008410440398bea456a010c0150d2a00e40108083008f3a2420a8e7700c216a423a83170a1100961988c531b0e078c02f823d004a033c163923c807300840168023010500b60f680151d12105434a802d0276031406440238d2a0052010c0150d2a076a00cc697002b038c0118039002a008400c8047224e0f2c0008349104a17c489881bf0e1219fc61e8b8b0129011e011807c8073008c01080190072011a02cc1eb08fe36ba023d1272266442c0008fe3089a0d2457988250f260f5c58380b70006413a01cc023003200542f885f7226244d40df883c80470c2400c4021800e006200dc15d038a446200cc0192036005400d847f003200847d983fd04ea032a010c0390032449a00dc073003200e402c8fb3224e44bc00a801900360084233800900f2209441091c310d605ba010c015010a006400d80810be2018c02e83fd01ee3c047f191312216021c33f807103d2027c84280a900421e343c58791233e1f3440e8e33008e07545cb8181102615ac1a5822b044a01aa010c0230042066c06c80d70c3e1b3c366892c80c7017c031913081031a6402ec3fd0d822d445b0844107a6207c3c885fb0d260172031cc530482018a00dc039002a0064040801a80c70794195806281033ecc8998081224d006e0398015010a006401c80591f66028c89383cb226e44cc89d910b00361c7c82780cd00123f8a051d12f0d821bfc00a80f716a2110405f83fd07a61f4c77e8f01226e44cc051910a817f17ec16c407d86220052039c68d002a006407e405da21a01747f34071847607dc6ae406b834a05a201cc0190071018e0198a59019d016600a8019062100d6058822e803302c400c80150d1a0dc200dc1b30bd500664208015003602c400c908b04d211fc7d383fd04ea3f3200cc0b10032425a00dc0150032021407b801b016202b401a9097001a11fc14985f700b201f403187d106360602031c79b234e10bc219856500c600447e54063810e018c0354059852601643e885fb030207a4131405980b21bfc23f81cf0f36469c21784330882159403580710d2601cc7fa85f104b23fc2039c0870bf63f12038cff3010e3f02035c07300e208ac3c3405983d606043e887cf0f26469c8cf806b1f99006e00680150032021400d80b1212e))) (q (q (ReplayFast.packedGroup 6 0xfe81180170bea408200bc017203e005401f81b50be2409a01fc0530d1a03d400a805301f600fc07c80fd067503e60c582f7043d03d600a803f0422062c15180f480a7065c00a803f01f6002c07c8195048208ec02982110556062c151869880a7005406783d9066e224c13c8e3f0b9e169c02940fb848e0652036c291203500fe0078014802f005400980150016005407d8e55074a03e4002803f032a0664574848f14aa126c0b98667002e01b402d8c11125d005e0028a5504220cec0c1817500660b2c00b86990d6e2a74083c429027501b601f80f903320054323810707e61b6c316800f1cc201b434880f480db1a64144811500d9041e1d280f9002a03ec002803f091e295424d84290bb215540078e61043a01b2027c11b00d900fe00a80fb000a041c027803f0c89013e1d281090cc2013a084cc2707e1037e0d880de820f091c00a833b001e03f61ec80f481f70e940da80130c6237c4186800b03be091c483833a81f31a5c43b40f78d2240aa07ac89103e103ce12886850c3d03c60da8d27040a03be0f1877306aa062a076c00f0039035e18e82a30515024e063809301ad039e69380bd07b206b2063c01d04821c6443d808903ca20b406383d90671038e0f38b8c8113007438c824103ca226c442853e80f7349c61a820503c2078c18f80e3011206c40c582a900f5038e10285050f75035e06b87190482079444d8d0d105a031c1f4875c81c307fc68e8278804f349c013839080af1c5c38a870d00ad01c6076807081bf0bdc0c540278646009a06bc55d002901be349806e8197001400e406f836a1a3c186890700dd02ee34b80708133093c29e828e80bb01743ae89308127125c2a8843e811b01cc824408b85f642aa039c0a9210101c687780b32155015e0f2843f0e3620b40a4403b890244242fb8c5880732ac413784670dda47ac2bd867501260264175400d8bf2000489a80e1001a067406f80010be644c401c901b044e035c0654039874a44bc08782a7057a449a006c0df0002001e1d2814d1f65000601780df01c2003400080070bfa097c0e7803b0d2a40b411380f503ce07ac03991830d3619fc03881248003001c2fe869500023f12003c007074a17f434a902d22de3fe411384471e920ba2003c007033a17f434a902d00ae3fe2003c5fd00721a5400391508073039c7dc400d81be2c6c01c80df01c200340468009011617e4160408b811a02ec1fb80090bfa097c0c680e30d2a050c045918281c706746988296811b06742fe869522de03c47fc400d81c200e406f800d011a17e48a68011058102360ce849f04aa17cc07180d704461a54046850a8073037c0c680ef007230a401740ef8bfa0192045c255093e022a073c01105710036004800d0535038e7f4810f1fe1038604e90d50bfa02740db408b8d2a19fc04540df8bfe011c89540d982420a2a06bc1e91b9501b60b3806c813b003c091809d001e0a9a06ac0cf0d06037a02ac14101520152068c69522a1033606689471b0d03362e785a70f920cc408d40c98152427a062c5fd015204ba05fc6951ff102e61ae90a0816f051c84c409d801e17f409780a90129025e2fe80958d2a41b2041c49f0176095405c893a810302b4153407d9dc23b9421d407b8baa1a2423685db013a1eea016c02d222501e634981aa80df30f4199830c80d745141d2914c80cb1a547e2402f8bf217f4017405f81621a54897405d855a16bc49840598bfe0b1202bc1e902b62e5a023c5ff0bfa072201dc18d00731a540a14037870e0cea016c3a5223500a61dc8136804b0054136402382ee0192010d0cd003b00a400a4019802a433400c90dd003a437c1d285f921c9007600c90dd085609ac00a833e8033038400c869521a9006600a8018803719fc6a6820b186208da00cc5ff0bf6433a00ac01500321a5400e40198032404c00c907d004600640c6801b0c96095c00c80e7002a1a5c00c80230036009486e83a521be073c00a90db005a00247ec84471e9230ec66d86311f5602840438021038a11c410d891080433ac40e7803b03be065c01091e9051500b600c832c804b006401182e2803b0064874801d003217ec86e402186020c7419481d9019e088c52c401d8036006402f8c3a80370c0c00cc021201e008400a8047002a1a54010901f003200748128015205a17d400d90288043005434a8021006e4282010c0150d2a005400e8037003200b40108025007211fc1f180af011e01f488f8059230601e433f803b19b23f141fe8dc104ea11047fc86450c820854348873d0b9e176c2518096807701f43488070805b00b401240378bf6009600a8037039200dc00e8021002a0094097869500720f2c01d4025802a1a5401b90a1006e00740108015004a1a5401c803ba23e03cc7fc800906b9009600a8021003a00dc01c8695002a462424180af011e00948c184451b820fdc07d83f280731a548b740378072423400a8691006e007400c8039212e0f2c01d403f8d02198452a403b802a008435c806b21062f9401f909a806f00dc01cc03b002a008400e801900f600e402b80af216e1a44889916122ba01748ac806f1fd602a4004905c80df444c35c81e91baa17bc038915680bb1ae457981eb088a17bc8d38dd501520b948ab8431058e41744398eb10a760e5409881111fd5015e03e82da8077) (ReplayFast.packedGroup 6 0xb0200ac09d06a1003e00785ff0069003e007801d036a17dc00080151be60b0200ac0150d2a000404085f7000241a400e800f036a005434a80010ee639541678033004a062c1ab8363003d0096000835506be007e0318068802b17ec00080b8801f00041ac4009848e0052000c0ed008e003c04e801f001a0004012814d001200a412f80dd1f7a45c40ce81d28053000404e826a80130094007801f001a0274023800901ba3fba012c00f003e003402383a50499007e02383e30076003c2fc802d007602d403c800f013a00ec0808046801f00ec8768151008e003c87d83a500d5003e007802100be02d40428029202a08cc8808447009a441c01d86950d22050c8818003004a3ebc00f90fe80530bec8558009008e000c34a802901064402035c0292201017e0088047007643cc888809d0bf2003406e806a8077011c0088027013a17e42fe803b00d64544215869502d500ee0048047004e17f404e807d074a00ec7fc8fef01ba1a547f1403b808e01f401583a5004e01ec2fe80110076050c8b7902d0006111c7e2809b033a460c0b281e7009100ee1d2803b212e0e9402f403b80560e9403d802704be17cc04e80dd088e1a540a6901b1f6644c404d819d0d1a42148998165015e079c01d808e80fb009c2fe85f923121a541b4407b804e17e404e801900564392023c07b0bfe011c7a8407b82a2011e02380f880f3412c03c80ed21d901e62fe80a280e3004c00e4031801e412a00ac779002a044c53f80ce804b19fc018802505e101be11c8245019d016e17981d48077314c04c4039804e00e458d8079031a00ec02c403980f200e4153403b8d2a00ea01cc055004e06341a0805b00722e3419880e11b0d016e013818d00e22c6c1a0807b00e22c6c013809d031a016c5c68d8700fa0d0a02dc05b00de02ac861407d80fa07f4413825280e301c41b0407d804e06341a0807b013a2e346c38343247a07f4061825280f7009c2fc913500f302b403740718bfe009a037d06900b717e4013c0710246009a02bc05b01bd009e03882a700e201bc0058055004e34e403780bd00ad01c6007806f803a009a027c05b036a0bc4677804f1e6d016e029890719de179a02bc00f00f1009e0138035a10203ec78a4027804e0044046402781c6009c87a90fb00b6023401380d90115009e0138035220a015c07a90f480af009c01a85fb220900d6013869502a100a62fa80f6804f0074013807b005200d2013c0270112015c0494027803a349c03e8071004e014c0374071803a039c007834c80a706c407e404d802a097c80a804d21f601fc3e891a71cda43d434b805a809b014c00a825f202a006401e83a5220201c405390ed03d207540fc87e70fbe3ebc3c987d30f9601340c08c1300064122029c01504be43d42fd805280ff005412f9015003210ac34b90ef00b643d473680b3106617ec047881b10da441401490ff014a01fc07f40a583e643fc01480ba810b3f74004904880bb01748ed400184fe000203fc68d07ae0604351910280f3033412d40718d2e01c2037c64d06420e4202ed1dd0a5a0fca012c1c3004a0ecc02e405b81ba43ba013cd2701e206d401380c700fa016c0774027836a03c4693802700ae241c044807d0c3d016e0da861f1136241c1c8403581ce0212018c3b10782092c02e402984be00c434b807f006a00a4052806f00f100d601a807f04be00c434b90ef00de0c4201ac07f0062016c037803480ff097c00e81290d2e007412f90ee806301fc1f18031014b1a5c12f802921dd01fe018807f04be43d203fc25f00621a5c56d803100b7097c094403185221a5c34980310d2e063401482dd0bde44c2029c693220900a670f812900fe0074349868f021e002c02d81b500de1dcc029810318aa27fc30f841908de18f401480df007d016e00e800b0196043c08484bf00b60eec108872f064a190c236865d074a1a7438d405b821e0074349800b01da032c084878900b6154c58d84910439016e08484bf00b6041a03fc01d001e0074349868f001601fc06f86470c8a1cbc73087130e2200fc08c80a50216035203fc01d0d1e1a5c0058b510d26043c106829100de1dcc02981030bce0fdc075807f08f203cc74882750585043e12f8697002600740a8410d860e3ff42fa8ffe82170ebc1c4810c81fb241c30f40e380e6003c82440d9a1e643ec0048697001e0cc47ee910700421a4407d910321ea000c7d780e30d2a111c55f90fd220a07ec2fa87d110e244040c0817d05ca0a340cd80d921fd03ee1f180f99e2203de34a91048077178c01d40f5874a17d488040638236018c08a40f39d56449a036c63314860602027c5e10df2179a01fc1b50ee600fc6f84041925e399409d401790ee005c07b403f84e20bc200bc03f002e17dc814403f8d36005c00a803f00da014c05280f300f6003c15780f50c8a190c020853d06b60d9c02740f5802a08340c28195110e065a079c69b002e00fc0798053802a06d4078877300a60b3402240f3802a03cc01f806d0d36001400b80a501ea28d407c8195030a191207cc01510ea030439e8649041a0614128819705960116022819681eb042423a85a90ba224ba079c013002901b600b869b0d26014c34b806c808b00540ca838704a208340224053802a06d407887731be2040c1c380f2807f00fc80686951465)) (q (ReplayFast.packedGroup 5 0x3e6c203902680170014011862707ee00940058f99080e3fc2011c0050002008c013c00b0539008e001812b004607bc22682230cde0f4c327881f0f2220dc02581af074a19a423c846902f5008e00181ef02a5006e6f88029006e012200ac007036a37c41c38030801300ec00880230002065c0da86950362066402a81db01ae0022007c003002200ec00c800f0ef21dcc005801b000200cc0cc822300de0d3434a82a305160c0458d81d9027e09dc00a400f801e0a14015800f003637c403782a300020ac2007c01b005e06d46f8818b1be6091419d800f0d2a1a44027400f805e06d40c5801b1be2091419d800b0446001400082d50006079c6f982c9001e3fdc013804300b5009e7ca80b11f2d003e01383f7001e00b2021c3f707fa00b6012802c805f00040158695016e00bc05480398bde41b2017c5f103b62d6c028402b80020d3200ac00f002a0432013c00303aa04ac3f3812d18ad006e000801b027a009c00182f50bce06c4177818b00a637c41fb863b0446079c1ec81d50fce1f4c00f83d509a61adc03b402780020f641a6402380021dcc1a6401b836237cc1ec800100ae0d3200cc001053500565ad802c80271a4434a83d9036a37c43b982f1059609c419d82a30315004601d8001013a412404e8072800f073c001c003000e004c0088015224d004e09182a7000f004c0138007000617f40684007802600cc0138011000e1a5c04e818d0036023c011802b0d221a545c6801903ce17f40a1906d231a463c17380910532460c337871f00d9008e01780268037004c01380110156025a001c0130006009c00085fd012a03140134007874a00e2001c01b002600547d98007004e000c02c40158026009c0c68014800705340018038800f009c0c68015001e001c016401b8026003c016801b074a000401c401b804e010c007818d0036000400a904f015200b484b80232109006e34a8691004e010c0ce801b0fa200042fe906d0dc6463200dc02704fa1f4c0138691008e00042fe87fb20da46346da84d723060f5c00d8447017d011e013818d0285010e013803f813a00ee00080e880632c6c1d2825101821a1410686ab0315004e08f86912106004c1e7803b21a2011c04e90ed005a00c405a869507b2447402184eb009a445c00281b5007e1dcc7d8805d0546040c072818b138228441b281f4809b1a5403040478d2a0dd2009c03b21a2004c888403b823e1a540bb801d02aa00d6000808c8067003c016c00106c100a600e800b036a06540c680270772037c483830d2441009600e81b5032a0fc46a78b74803f02b40008104802b003c00082d7025217e40008015074a) (q (ReplayFast.packedGroup 3 0x740bb803f0042000404e807100690006019803b002200640078009000a00040134005801600040698001000a001c83586910561001e0028001007a1a6c003906506e61a5401c4007800e004a002c007000200140058023002e021c01e80250d36135c27580ad0052004e0da8013002a006c022402985421a5406d80410bc2028446980e500e9009601286910191009605682a080473f047d080231f7e02b47d985ef00c9008e00980ad1f65002e0018001000a189c01183f7004a0fcc1f8862d08f200a4005803d03de11340158fbf0bda3f0c1d28e551f7a11c404f868b16ba181449c8067160900ae20380b68053) (ReplayFast.packedGroup 0 0x1f000200340014001806a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33355 : (runProg 6 (evenMask 217) (s33355,get4 s33355 0) p33355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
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
  intro h9 h41 h50 h51 h66 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have good : Claims4 f s33355 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3589,Z7032,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1126,Z5027,Z1126,Z1126⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨Z2628,Z6061,Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3832,(R (R (R Z7325 u41 41) u75 75) u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨Z1255,Z5141,Z1255,Z1255⟩,⟨Z1992,Z5618,Z1992,Z1992⟩,⟨Z2869,Z6319,Z2869,Z2869⟩⟩,⟨⟨(R u9 Z625 9),Z4780,(R (R Z7614 u41 41) u105 105),(R u9 Z625 9)⟩,⟨Z1466,Z5278,Z1466,Z1466⟩,⟨Z2214,Z5718,Z2214,Z2214⟩,⟨Z3108,(R (R Z6507 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4934,(R (R Z7824 u41 41) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z5816,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3637,Z7141,(R (R Z163 u2 2) u3 3)⟩,⟨Z1147,Z5053,Z1147,Z1147⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨(R (R Z2677 u114 114) u115 115),Z6120,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z401,Z3871,(R (R (R Z7381 u41 41) u75 75) u105 105),Z401⟩,⟨Z1333,Z5164,Z1333,Z1333⟩,⟨Z2024,Z5641,Z2024,Z2024⟩,⟨Z2962,Z6364,Z2962,Z2962⟩⟩,⟨⟨Z676,Z4828,(R (R Z7672 u41 41) u105 105),Z676⟩,⟨Z1500,Z5314,Z1500,Z1500⟩,⟨(R u48 Z2259 48),Z5745,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3164,Z6549,Z3164,Z3164⟩⟩,⟨⟨Z999,Z4960,Z999,Z999⟩,⟨(R u32 Z1634 32),Z5431,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z5849,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,(R (R Z6757 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z262,Z3677,Z7194,Z262⟩,⟨Z1187,Z5082,Z1187,Z1187⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R (R Z2781 u114 114) u117 117),Z6192,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z496 66),Z4733,(R (R Z7469 u41 41) u105 105),(R u66 Z496 66)⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R u112 Z2061 112),Z5667,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3008 51),Z6398,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z721,Z4883,(R (R Z7734 u41 41) u105 105),Z721⟩,⟨(R u32 Z1520 32),Z5346,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,Z5771,Z2311,Z2311⟩,⟨Z3210,Z6589,Z3210,Z3210⟩⟩,⟨⟨Z1031,Z4984,Z1031,Z1031⟩,⟨(R u96 Z1652 96),Z5449,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2463 48),Z5870,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3462,(R (R Z6864 u41 41) u105 105),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z293,Z3759,Z7263,Z293⟩,⟨(R u32 Z1215 32),Z5117,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z5590,Z1957,Z1957⟩,⟨Z2823,(R Z6244 u75 75),Z2823,Z2823⟩⟩,⟨⟨Z531,Z4751,(R (R Z7546 u41 41) u105 105),Z531⟩,⟨(R u32 Z1420 32),Z5241,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z5691,Z2176,Z2176⟩,⟨Z3052,Z6452,Z3052,Z3052⟩⟩,⟨⟨Z774,Z4915,(R (R Z7781 u41 41) u105 105),Z774⟩,⟨(R u96 Z1558 96),Z5374,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z5796,Z2348,Z2348⟩,⟨Z3262,(R (R Z6636 u41 41) u105 105),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5005,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5472,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),Z6012,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,Z6980,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3596,(R Z7053 u75 75),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1130,Z5034,Z1130,Z1130⟩,⟨Z1839,Z5499,Z1839,Z1839⟩,⟨(R u51 Z2636 51),Z6068,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z356,Z3854,(R Z7353 u75 75),Z356⟩,⟨(R u121 Z1293 121),Z5146,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z1998,Z5623,Z1998,Z1998⟩,⟨Z2891,Z6328,Z2891,Z2891⟩⟩,⟨⟨Z634,Z4792,Z7628,Z634⟩,⟨Z1480,Z5287,Z1480,Z1480⟩,⟨(R (R Z2238 u75 75) u105 105),Z5724,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6516,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u66 Z926 66),Z4939,(R (R Z7828 u41 41) u105 105),(R u66 Z926 66)⟩,⟨(R u96 Z1604 96),Z5407,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z5826,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z6701,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3653,(R (R Z7154 u41 41) u105 105),(R u66 Z179 66)⟩,⟨Z1161,Z5060,Z1161,Z1161⟩,⟨Z1870,Z5529,Z1870,Z1870⟩,⟨Z2748,(R (R Z6144 u41 41) u105 105),Z2748,Z2748⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3875,Z7406,(R u9 (R u1 Z408 1) 9)⟩,⟨Z1348,Z5176,Z1348,Z1348⟩,⟨Z2030,Z5647,Z2030,Z2030⟩,⟨(R u121 Z2975 121),(R (R Z6373 u41 41) u105 105),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z693,Z4837,Z7695,Z693⟩,⟨Z1504,Z5321,Z1504,Z1504⟩,⟨(R u112 Z2273 112),Z5750,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z6561,Z3182,Z3182⟩⟩,⟨⟨Z1010,Z4965,Z1010,Z1010⟩,⟨(R u32 Z1639 32),Z5435,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),Z5856,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z6795,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3708,(R (R Z7220 u41 41) u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1193,Z5090,Z1193,Z1193⟩,⟨Z1934,Z5575,Z1934,Z1934⟩,⟨(R Z2786 u114 114),(R (R Z6206 u41 41) u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z501,Z4737,Z7477,Z501⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨(R u112 Z2070 112),Z5671,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3022 u57 57),Z6408,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z738,Z4903,(R (R Z7748 u41 41) u105 105),Z738⟩,⟨(R u32 Z1530 32),Z5353,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,Z5776,Z2329,Z2329⟩,⟨Z3225,Z6600,Z3225,Z3225⟩⟩,⟨⟨Z1039,Z4990,Z1039,Z1039⟩,⟨(R u96 Z1656 96),Z5458,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),Z5879,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3467,Z6907,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z309,Z3763,(R (R Z7274 u41 41) u105 105),Z309⟩,⟨(R u32 Z1221 32),Z5122,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1969,Z5597,Z1969,Z1969⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z6268 u41 41) u75 75) u105 105),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z590,Z4761,(R (R Z7550 u41 41) u105 105),Z590⟩,⟨(R u32 Z1430 32),Z5253,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u105 105),Z5697,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3077,(R (R Z6468 u41 41) u105 105),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4919,(R (R Z7798 u41 41) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z5800,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6648 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1101,Z5011,Z1101,Z1101⟩,⟨(R (R Z1787 u3 3) u33 33),Z5476,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),Z6022,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,(R (R Z6994 u41 41) u105 105),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3616,Z7071,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1139,Z5039,Z1139,Z1139⟩,⟨Z1845,Z5505,Z1845,Z1845⟩,⟨Z2647,Z6080,Z2647,Z2647⟩⟩,⟨⟨Z375,Z3860,(R Z7367 u75 75),Z375⟩,⟨Z1315,Z5151,Z1315,Z1315⟩,⟨Z2014,Z5630,Z2014,Z2014⟩,⟨(R u121 (R u113 Z2928 113) 121),Z6344,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z654,Z4804,(R (R Z7645 u41 41) u105 105),Z654⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u121 Z3137 121),Z6528,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z967,Z4946,Z967,Z967⟩,⟨(R u96 Z1608 96),Z5412,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z5834,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,Z6710,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3660,Z7161,(R u66 Z183 66)⟩,⟨Z1170,Z5068,Z1170,Z1170⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5547,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6160,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z3879,(R (R Z7437 u41 41) u105 105),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨(R u48 Z2039 48),Z5653,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z6380,Z2984,Z2984⟩⟩,⟨⟨Z702,Z4854,(R (R Z7712 u41 41) u105 105),Z702⟩,⟨Z1509,Z5331,Z1509,Z1509⟩,⟨(R u112 Z2280 112),Z5757,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3194,Z6569,Z3194,Z3194⟩⟩,⟨⟨Z1017,Z4972,Z1017,Z1017⟩,⟨(R u96 Z1644 96),Z5439,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z5862,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,(R (R Z6822 u41 41) u105 105),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3719,Z7242,(R u66 Z285 66)⟩,⟨Z1198,Z5096,Z1198,Z1198⟩,⟨Z1946,Z5580,Z1946,Z1946⟩,⟨Z2795,Z6212,Z2795,Z2795⟩⟩,⟨⟨(R u66 Z505 66),Z4743,(R (R Z7505 u41 41) u105 105),(R u66 Z505 66)⟩,⟨(R Z1407 u75 75),Z5217,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2076 112),Z5677,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,Z6428,Z3031,Z3031⟩⟩,⟨⟨Z743,Z4907,(R (R Z7752 u41 41) u105 105),Z743⟩,⟨(R u32 Z1534 32),Z5359,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z5780,Z2336,Z2336⟩,⟨Z3233,Z6616,Z3233,Z3233⟩⟩,⟨⟨Z1044,Z4994,Z1044,Z1044⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z5956,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3816,Z7280,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5127,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨Z2841,(R Z6284 u75 75),Z2841,Z2841⟩⟩,⟨⟨(R Z614 u75 75),Z4769,Z7582,(R Z614 u75 75)⟩,⟨(R u96 Z1444 96),Z5261,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨Z3086,Z6484,Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4924,(R (R Z7802 u41 41) u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5385,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z5807,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6664,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1107,Z5016,Z1107,Z1107⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5481,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6040 u75 75),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3533,(R (R Z7016 u41 41) u105 105),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3620,Z7119,Z158⟩,⟨Z1143,Z5045,Z1143,Z1143⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,⟨Z2673,Z6092,Z2673,Z2673⟩⟩,⟨⟨Z380,Z3864,(R (R (R Z7377 u41 41) u75 75) u105 105),Z380⟩,⟨Z1327,Z5159,Z1327,Z1327⟩,⟨Z2019,Z5634,Z2019,Z2019⟩,⟨(R u121 (R Z2942 u105 105) 121),Z6357,(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4809,(R (R Z7668 u41 41) u105 105),(R Z667 u73 73)⟩,⟨Z1490,Z5305,Z1490,Z1490⟩,⟨(R u48 Z2249 48),Z5741,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z3150 121),(R (R Z6541 u41 41) u105 105),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4956,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1630 32),Z5418,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),Z5842,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R (R Z6724 u41 41) u105 105),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3668,(R Z7179 u75 75),Z187⟩,⟨Z1180,Z5075,Z1180,Z1180⟩,⟨(R (R Z1919 u69 69) u97 97),Z5557,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2774,Z6175,Z2774,Z2774⟩⟩,⟨⟨Z471,Z3883,Z7455,Z471⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨(R u48 Z2047 48),Z5658,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z6392,Z2999,Z2999⟩⟩,⟨⟨Z716,Z4872,(R (R Z7716 u41 41) u105 105),Z716⟩,⟨Z1515,Z5340,Z1515,Z1515⟩,⟨(R u112 Z2287 112),Z5764,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3205,(R (R Z6576 u41 41) u105 105),Z3205,Z3205⟩⟩,⟨⟨Z1022,Z4979,Z1022,Z1022⟩,⟨(R u96 Z1648 96),Z5444,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z5866,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,(R (R Z6841 u41 41) u105 105),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z289,Z3739,Z7255,Z289⟩,⟨(R u32 Z1206 32),Z5103,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1953,Z5586,Z1953,Z1953⟩,⟨(R u51 Z2805 51),Z6228,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u9 Z516 9),Z4747,Z7519,(R u9 Z516 9)⟩,⟨Z1413,Z5235,Z1413,Z1413⟩,⟨(R Z2157 u41 41),Z5681,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨(R u121 Z3038 121),Z6444,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z765,Z4911,(R (R Z7777 u41 41) u105 105),Z765⟩,⟨(R u96 Z1548 96),Z5367,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u105 105),Z5787,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3258,Z6628,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5000,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z5992,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R (R Z6952 u41 41) u105 105),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z336,Z3828,(R (R (R Z7300 u41 41) u75 75) u105 105),Z336⟩,⟨(R u96 Z1244 96),Z5136,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,Z5611,Z1977,Z1977⟩,⟨Z2864,Z6304,Z2864,Z2864⟩⟩,⟨⟨(R u9 Z619 9),Z4774,Z7603,(R u9 Z619 9)⟩,⟨(R u96 Z1452 96),Z5266,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨Z3101,Z6496,Z3101,Z3101⟩⟩,⟨⟨Z894,Z4930,(R (R Z7819 u41 41) u105 105),Z894⟩,⟨(R u32 Z1580 32),Z5393,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z5812,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,Z6678,Z3326,Z3326⟩⟩,⟨⟨Z1121,Z5022,Z1121,Z1121⟩,⟨Z1819,Z5487,Z1819,Z1819⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6048,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3569,(R (R Z7020 u41 41) u105 105),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3591,(R Z7037 u75 75),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1127,Z5028,Z1127,Z1127⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨(R u51 Z2633 51),Z6062,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3847,(R (R (R Z7336 u41 41) u75 75) u105 105),(R (R Z352 u67 67) u69 69)⟩,⟨Z1281,Z5143,Z1281,Z1281⟩,⟨Z1993,Z5619,Z1993,Z1993⟩,⟨Z2870,Z6320,Z2870,Z2870⟩⟩,⟨⟨Z628,Z4782,(R (R Z7615 u41 41) u105 105),Z628⟩,⟨Z1476,Z5280,Z1476,Z1476⟩,⟨Z2223,Z5719,Z2223,Z2223⟩,⟨Z3109,(R (R Z6508 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z920,Z4935,(R (R Z7825 u41 41) u105 105),Z920⟩,⟨(R u96 Z1601 96),Z5403,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z5817,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3639,Z7143,(R (R Z164 u2 2) u3 3)⟩,⟨Z1148,Z5055,Z1148,Z1148⟩,⟨Z1865,Z5524,Z1865,Z1865⟩,⟨(R (R Z2678 u114 114) u115 115),Z6124,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z403,Z3872,(R (R (R Z7382 u41 41) u75 75) u105 105),Z403⟩,⟨Z1338,Z5167,Z1338,Z1338⟩,⟨Z2025,Z5642,Z2025,Z2025⟩,⟨Z2965,Z6365,Z2965,Z2965⟩⟩,⟨⟨Z678,Z4829,Z7680,Z678⟩,⟨Z1501,Z5315,Z1501,Z1501⟩,⟨(R u48 Z2260 48),Z5746,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,Z6552,Z3165,Z3165⟩⟩,⟨⟨Z1002,Z4961,Z1002,Z1002⟩,⟨(R u32 Z1636 32),Z5432,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z5850,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z6761,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z263,Z3679,(R (R Z7195 u41 41) u105 105),Z263⟩,⟨Z1190,Z5083,Z1190,Z1190⟩,⟨Z1927,Z5570,Z1927,Z1927⟩,⟨(R (R Z2782 u114 114) u117 117),Z6196,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z497,Z4734,(R (R Z7470 u41 41) u105 105),Z497⟩,⟨Z1383,Z5196,Z1383,Z1383⟩,⟨(R u112 Z2064 112),Z5668,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z6400,Z3009,Z3009⟩⟩,⟨⟨Z723,Z4887,Z7740,Z723⟩,⟨(R u32 Z1521 32),Z5347,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z5772,Z2315,Z2315⟩,⟨Z3211,Z6592,Z3211,Z3211⟩⟩,⟨⟨Z1036,Z4985,Z1036,Z1036⟩,⟨(R u96 Z1653 96),Z5453,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2464 48),Z5871,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3463,(R (R Z6865 u41 41) u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3760,(R (R Z7265 u41 41) u105 105),(R Z297 u69 69)⟩,⟨(R u32 Z1216 32),Z5118,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,Z5591,Z1958,Z1958⟩,⟨Z2833,(R Z6252 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z565,Z4752,(R (R Z7547 u41 41) u105 105),Z565⟩,⟨(R u32 Z1424 32),Z5242,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨Z3054,Z6456,Z3054,Z3054⟩⟩,⟨⟨(R Z775 u75 75),Z4916,Z7792,(R Z775 u75 75)⟩,⟨(R u96 Z1559 96),Z5375,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z5797,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R (R Z6640 u41 41) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5006,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1765,Z5473,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z6014,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R (R Z6985 u41 41) u105 105),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3613,(R Z7057 u75 75),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1131,Z5035,Z1131,Z1131⟩,⟨Z1840,Z5501,Z1840,Z1840⟩,⟨(R u51 Z2638 51),(R (R Z6074 u41 41) u105 105),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z357,Z3855,(R (R (R Z7355 u41 41) u75 75) u105 105),Z357⟩,⟨(R (R Z1301 u73 73) u81 81),Z5147,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2002,Z5624,Z2002,Z2002⟩,⟨Z2892,Z6332,Z2892,Z2892⟩⟩,⟨⟨(R u9 Z637 9),Z4800,(R (R Z7636 u41 41) u105 105),(R u9 Z637 9)⟩,⟨Z1481,Z5292,Z1481,Z1481⟩,⟨(R (R Z2239 u75 75) u105 105),Z5725,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6520,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4940,(R (R Z7829 u41 41) u105 105),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1605 96),Z5409,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨Z3352,Z6704,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3654,(R (R Z7155 u41 41) u105 105),(R u66 Z180 66)⟩,⟨Z1162,Z5062,Z1162,Z1162⟩,⟨Z1871,Z5535,Z1871,Z1871⟩,⟨Z2749,Z6148,Z2749,Z2749⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3876,(R (R Z7416 u41 41) u105 105),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1351,Z5177,Z1351,Z1351⟩,⟨(R u48 Z2032 48),Z5648,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2976 121),(R (R Z6374 u41 41) u105 105),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z694,Z4840,(R (R Z7698 u41 41) u105 105),Z694⟩,⟨Z1506,Z5325,Z1506,Z1506⟩,⟨(R u112 Z2274 112),Z5751,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z6564,Z3184,Z3184⟩⟩,⟨⟨Z1014,Z4966,Z1014,Z1014⟩,⟨(R u32 Z1640 32),Z5436,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),Z5857,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R (R Z6799 u41 41) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3710,(R (R Z7231 u41 41) u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨Z1195,Z5092,Z1195,Z1195⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨Z2787,(R (R Z6207 u41 41) u105 105),Z2787,Z2787⟩⟩,⟨⟨(R u66 Z502 66),Z4738,Z7484,(R u66 Z502 66)⟩,⟨Z1397,Z5209,Z1397,Z1397⟩,⟨(R u112 Z2071 112),Z5672,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3026 121),Z6412,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z739,Z4904,(R (R Z7749 u41 41) u105 105),Z739⟩,⟨(R u32 Z1531 32),Z5354,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,Z5777,Z2330,Z2330⟩,⟨Z3226,(R (R Z6604 u41 41) u105 105),Z3226,Z3226⟩⟩,⟨⟨Z1040,Z4991,Z1040,Z1040⟩,⟨(R u96 Z1657 96),Z5459,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z5930,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3488,(R (R Z6910 u41 41) u105 105),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z310,Z3764,(R (R Z7275 u41 41) u105 105),Z310⟩,⟨(R u96 Z1229 96),Z5123,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1970,Z5598,Z1970,Z1970⟩,⟨(R Z2838 u115 115),(R Z6272 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z591,Z4763,(R (R Z7551 u41 41) u105 105),Z591⟩,⟨(R u32 Z1431 32),Z5256,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2186 u105 105),Z5700,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3078,Z6472,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4920,(R (R Z7799 u41 41) u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1573 32),Z5382,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z5801,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6652 u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1102,Z5012,Z1102,Z1102⟩,⟨Z1796,Z5478,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6026,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R (R Z7002 u41 41) u105 105),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3617,(R (R Z7088 u41 41) u105 105),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1140,Z5040,Z1140,Z1140⟩,⟨Z1846,Z5506,Z1846,Z1846⟩,⟨Z2648,Z6081,Z2648,Z2648⟩⟩,⟨⟨Z377,Z3861,(R Z7368 u75 75),Z377⟩,⟨Z1316,Z5155,Z1316,Z1316⟩,⟨Z2015,Z5631,Z2015,Z2015⟩,⟨(R u121 (R u113 Z2930 113) 121),Z6348,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z660,Z4806,(R (R Z7653 u41 41) u105 105),Z660⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z5736,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z3138 121),Z6530,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4951,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1624,Z5414,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z5837,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,Z6712,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3661,Z7168,Z184⟩,⟨Z1173,Z5071,Z1173,Z1173⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5548,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6164,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3880,Z7443,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨(R u48 Z2041 48),Z5654,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,Z6381,Z2985,Z2985⟩⟩,⟨⟨Z703,Z4861,(R (R Z7713 u41 41) u105 105),Z703⟩,⟨Z1511,Z5336,Z1511,Z1511⟩,⟨(R u112 Z2281 112),Z5758,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3202,Z6572,Z3202,Z3202⟩⟩,⟨⟨Z1018,Z4973,Z1018,Z1018⟩,⟨(R u96 Z1645 96),Z5440,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z5863,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,(R (R Z6832 u41 41) u105 105),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3721,Z7246,(R u66 Z286 66)⟩,⟨Z1199,Z5098,Z1199,Z1199⟩,⟨Z1948,Z5581,Z1948,Z1948⟩,⟨Z2796,Z6216,Z2796,Z2796⟩⟩,⟨⟨(R Z508 u73 73),Z4744,Z7512,(R Z508 u73 73)⟩,⟨Z1408,Z5220,Z1408,Z1408⟩,⟨Z2136,Z5678,Z2136,Z2136⟩,⟨Z3032,Z6432,Z3032,Z3032⟩⟩,⟨⟨Z747,Z4908,(R (R Z7753 u41 41) u105 105),Z747⟩,⟨(R u32 Z1535 32),Z5360,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,Z5782,Z2341,Z2341⟩,⟨Z3234,Z6617,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4995,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5464,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z5963,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R (R Z6939 u41 41) u105 105),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3817,Z7281,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5128,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1974,Z5606,Z1974,Z1974⟩,⟨Z2843,(R Z6288 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R Z616 u75 75),Z4770,(R (R Z7590 u41 41) u105 105),(R Z616 u75 75)⟩,⟨(R u96 Z1445 96),Z5263,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2199,Z5706,Z2199,Z2199⟩,⟨Z3092,Z6488,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,Z7804,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5387,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z5808,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6668,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5483,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6044,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3536,(R (R Z7017 u41 41) u105 105),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3632,(R (R Z7121 u41 41) u105 105),Z159⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨Z1852,Z5516,Z1852,Z1852⟩,⟨Z2674,Z6098,Z2674,Z2674⟩⟩,⟨⟨Z385,Z3866,(R (R (R Z7378 u41 41) u75 75) u105 105),Z385⟩,⟨Z1328,Z5160,Z1328,Z1328⟩,⟨Z2020,Z5636,Z2020,Z2020⟩,⟨Z2946,Z6359,Z2946,Z2946⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4810,(R (R Z7669 u41 41) u105 105),(R (R Z669 u69 69) u73 73)⟩,⟨Z1497,Z5306,Z1497,Z1497⟩,⟨(R u48 Z2253 48),Z5742,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3155 u117 117),(R (R Z6543 u41 41) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨(R u32 Z1631 32),Z5423,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),Z5845,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R (R Z6741 u41 41) u105 105),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3670,(R (R (R Z7181 u41 41) u75 75) u105 105),(R Z192 u67 67)⟩,⟨Z1181,Z5078,Z1181,Z1181⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5562,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2775,Z6177,Z2775,Z2775⟩⟩,⟨⟨Z472,Z3884,Z7459,Z472⟩,⟨Z1374,Z5188,Z1374,Z1374⟩,⟨(R u48 Z2048 48),Z5663,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3004 51),Z6393,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z718,Z4874,(R (R Z7717 u41 41) u105 105),Z718⟩,⟨Z1517,Z5342,Z1517,Z1517⟩,⟨Z2295,Z5765,Z2295,Z2295⟩,⟨Z3206,Z6580,Z3206,Z3206⟩⟩,⟨⟨Z1023,Z4980,Z1023,Z1023⟩,⟨(R u96 Z1649 96),Z5445,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2459 48),Z5867,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3456,(R (R Z6849 u41 41) u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3741,Z7256,(R u66 Z290 66)⟩,⟨(R u32 Z1209 32),Z5104,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨Z2807,Z6232,Z2807,Z2807⟩⟩,⟨⟨Z518,Z4748,(R (R Z7524 u41 41) u105 105),Z518⟩,⟨(R u32 Z1414 32),Z5236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u41 41),Z5683,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u121 Z3041 121),Z6445,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z771 u75 75),Z4912,(R (R Z7778 u41 41) u105 105),(R Z771 u75 75)⟩,⟨(R u96 Z1549 96),Z5368,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z5788,Z2345,Z2345⟩,⟨Z3259,(R (R Z6629 u41 41) u105 105),Z3259,Z3259⟩⟩,⟨⟨Z1070,Z5001,Z1070,Z1070⟩,⟨(R u66 Z1751 66),Z5469,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2478 112),Z5996,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3514,Z6953,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z346,Z3829,(R Z7311 u75 75),Z346⟩,⟨(R u96 Z1245 96),Z5137,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1988,Z5612,Z1988,Z1988⟩,⟨Z2865,Z6308,Z2865,Z2865⟩⟩,⟨⟨Z621,Z4775,(R (R Z7605 u41 41) u105 105),Z621⟩,⟨(R u96 Z1456 96),Z5267,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2210 u41 41),Z5712,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3103,Z6500,Z3103,Z3103⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4931,(R (R Z7820 u41 41) u105 105),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5394,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z5813,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩,⟨⟨Z1122,Z5023,Z1122,Z1122⟩,⟨Z1821,Z5488,Z1821,Z1821⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6052,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3572,(R (R Z7021 u41 41) u105 105),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3594,Z7038,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1128,Z5029,Z1128,Z1128⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨(R u51 Z2634 51),Z6063,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z353,Z3848,(R (R (R Z7346 u41 41) u75 75) u105 105),Z353⟩,⟨(R u121 Z1284 121),Z5144,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z1996,Z5620,Z1996,Z1996⟩,⟨Z2879,(R (R Z6322 u41 41) u105 105),Z2879,Z2879⟩⟩,⟨⟨(R u9 Z630 9),Z4784,(R (R Z7616 u41 41) u105 105),(R u9 Z630 9)⟩,⟨Z1477,Z5281,Z1477,Z1477⟩,⟨(R Z2236 u105 105),Z5720,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3115,Z6509,Z3115,Z3115⟩⟩,⟨⟨(R u66 Z921 66),Z4936,(R (R Z7826 u41 41) u105 105),(R u66 Z921 66)⟩,⟨(R u96 Z1602 96),Z5404,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z5822,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z6696,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3641,(R (R Z7145 u41 41) u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z1151,Z5056,Z1151,Z1151⟩,⟨Z1866,Z5526,Z1866,Z1866⟩,⟨(R Z2680 u114 114),Z6128,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z404,Z3873,Z7399,Z404⟩,⟨Z1339,Z5172,Z1339,Z1339⟩,⟨Z2027,Z5645,Z2027,Z2027⟩,⟨(R (R Z2971 u50 50) u57 57),Z6368,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4831,Z7688,Z680⟩,⟨Z1502,Z5318,Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z5748,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,Z6556,Z3166,Z3166⟩⟩,⟨⟨Z1003,Z4963,Z1003,Z1003⟩,⟨(R u32 Z1637 32),Z5433,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2430 112),Z5852,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R Z6770 u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3680,Z7197,Z267⟩,⟨Z1191,Z5087,Z1191,Z1191⟩,⟨Z1930,Z5571,Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),Z6197,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z498,Z4735,(R (R Z7472 u41 41) u105 105),Z498⟩,⟨Z1385,Z5202,Z1385,Z1385⟩,⟨(R u112 Z2065 112),Z5669,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3016 51),Z6402,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z736,Z4892,(R (R Z7741 u41 41) u105 105),Z736⟩,⟨(R u32 Z1522 32),Z5351,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2318 u41 41),Z5773,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3222,Z6596,Z3222,Z3222⟩⟩,⟨⟨Z1037,Z4986,Z1037,Z1037⟩,⟨(R u96 Z1654 96),Z5454,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z5872,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3464,(R (R Z6867 u41 41) u105 105),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z300,Z3761,(R (R Z7272 u41 41) u105 105),Z300⟩,⟨(R u32 Z1218 32),Z5120,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,Z5592,Z1959,Z1959⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6260 u75 75),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z567,Z4757,(R (R Z7548 u41 41) u105 105),Z567⟩,⟨(R u32 Z1425 32),Z5249,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u105 105),Z5693,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3073,Z6460,Z3073,Z3073⟩⟩,⟨⟨Z777,Z4917,Z7796,Z777⟩,⟨(R u96 Z1560 96),Z5376,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z5798,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6641 u41 41) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5007,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1770,Z5474,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z6016,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,Z6987,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3614,(R Z7059 u75 75),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1134,Z5036,Z1134,Z1134⟩,⟨Z1843,Z5503,Z1843,Z1843⟩,⟨Z2645,(R (R Z6076 u41 41) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z365,Z3858,(R (R (R Z7363 u41 41) u75 75) u105 105),Z365⟩,⟨Z1307,Z5148,Z1307,Z1307⟩,⟨Z2004,Z5625,Z2004,Z2004⟩,⟨(R u121 (R u113 Z2921 113) 121),Z6336,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z647,Z4802,Z7641,Z647⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨(R Z2240 u75 75),Z5727,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3132 121),Z6524,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z936,Z4943,(R (R Z7830 u41 41) u105 105),Z936⟩,⟨(R u96 Z1606 96),Z5410,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z5832,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3353,Z6705,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3656,(R (R Z7156 u41 41) u105 105),(R u66 Z181 66)⟩,⟨Z1164,Z5064,Z1164,Z1164⟩,⟨Z1873,Z5537,Z1873,Z1873⟩,⟨Z2750,Z6152,Z2750,Z2750⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3877,(R (R Z7427 u41 41) u105 105),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1353,Z5178,Z1353,Z1353⟩,⟨(R u48 Z2035 48),Z5649,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2978 121),(R (R Z6376 u41 41) u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z695,Z4843,Z7701,Z695⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨(R u112 Z2275 112),Z5752,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,Z6565,Z3191,Z3191⟩⟩,⟨⟨Z1015,Z4969,Z1015,Z1015⟩,⟨(R u32 Z1642 32),Z5437,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z5859,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z6803,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3715,Z7238,(R (R Z272 u2 2) u5 5)⟩,⟨Z1196,Z5093,Z1196,Z1196⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨(R u51 Z2792 51),(R (R Z6208 u41 41) u105 105),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u66 Z503 66),Z4740,(R (R Z7494 u41 41) u105 105),(R u66 Z503 66)⟩,⟨Z1401,Z5211,Z1401,Z1401⟩,⟨(R u112 Z2073 112),Z5673,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3028 121),Z6416,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z740,Z4905,(R (R Z7750 u41 41) u105 105),Z740⟩,⟨(R u32 Z1532 32),Z5356,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,Z5778,Z2331,Z2331⟩,⟨Z3228,Z6608,Z3228,Z3228⟩⟩,⟨⟨Z1041,Z4992,Z1041,Z1041⟩,⟨(R u96 Z1658 96),Z5460,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z5951,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R (R (R Z6925 u41 41) u75 75) u105 105),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z320,Z3810,(R (R Z7276 u41 41) u105 105),Z320⟩,⟨(R u96 Z1232 96),Z5125,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1971,Z5599,Z1971,Z1971⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6276 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z612 u75 75),Z4765,(R (R Z7571 u41 41) u105 105),(R Z612 u75 75)⟩,⟨(R u32 Z1432 32),Z5257,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2187 u105 105),Z5701,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3080,Z6476,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4921,(R (R Z7800 u41 41) u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1574 32),Z5383,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z5802,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6656,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1104,Z5014,Z1104,Z1104⟩,⟨(R (R Z1812 u97 97) u115 115),Z5479,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6028,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3530,Z7007,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3618,(R (R Z7100 u41 41) u105 105),(R u66 Z87 66)⟩,⟨Z1141,Z5041,Z1141,Z1141⟩,⟨Z1847,Z5507,Z1847,Z1847⟩,⟨Z2671,Z6084,Z2671,Z2671⟩⟩,⟨⟨Z378,Z3862,(R Z7369 u75 75),Z378⟩,⟨Z1317,Z5156,Z1317,Z1317⟩,⟨Z2016,Z5632,Z2016,Z2016⟩,⟨(R u121 (R u113 Z2934 113) 121),Z6352,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4807,(R (R Z7660 u41 41) u105 105),(R (R Z665 u69 69) u73 73)⟩,⟨Z1486,Z5303,Z1486,Z1486⟩,⟨(R u48 Z2247 48),Z5737,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z3143 121),Z6532,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4953,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1628 32),Z5416,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z5838,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3380,(R Z6715 u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3663,(R Z7177 u75 75),Z185⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨Z1899,Z5550,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),Z6165,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z3881,(R (R Z7446 u41 41) u105 105),Z459⟩,⟨Z1359,Z5184,Z1359,Z1359⟩,⟨(R u48 Z2044 48),Z5656,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,Z6384,Z2988,Z2988⟩⟩,⟨⟨Z706,Z4863,(R (R Z7714 u41 41) u105 105),Z706⟩,⟨Z1512,Z5337,Z1512,Z1512⟩,⟨(R u112 Z2285 112),Z5759,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3203,(R (R Z6573 u41 41) u105 105),Z3203,Z3203⟩⟩,⟨⟨Z1019,Z4974,Z1019,Z1019⟩,⟨(R u96 Z1646 96),Z5441,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z5864,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,Z6836,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z287,Z3733,(R (R Z7250 u41 41) u105 105),Z287⟩,⟨Z1200,Z5100,Z1200,Z1200⟩,⟨Z1950,Z5582,Z1950,Z1950⟩,⟨Z2797,Z6220,Z2797,Z2797⟩⟩,⟨⟨(R u9 Z513 9),Z4745,(R (R Z7515 u41 41) u105 105),(R u9 Z513 9)⟩,⟨(R Z1409 u75 75),Z5230,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2155,Z5679,Z2155,Z2155⟩,⟨Z3035,Z6436,Z3035,Z3035⟩⟩,⟨⟨Z748,Z4909,(R (R Z7769 u41 41) u105 105),Z748⟩,⟨(R u96 Z1546 96),Z5362,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u105 105),Z5784,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3235,Z6624,Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4996,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5466,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z5964,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3509,Z6941,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z334,Z3823,Z7282,Z334⟩,⟨(R u96 Z1241 96),Z5129,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1975,Z5607,Z1975,Z1975⟩,⟨Z2844,(R Z6292 u75 75),Z2844,Z2844⟩⟩,⟨⟨Z617,Z4771,(R (R Z7598 u41 41) u105 105),Z617⟩,⟨(R u96 Z1446 96),Z5264,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z5707,Z2206,Z2206⟩,⟨Z3099,Z6490,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4927,Z7806,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5388,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z5809,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,Z6672,Z3318,Z3318⟩⟩,⟨⟨Z1117,Z5020,Z1117,Z1117⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5484,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6045,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3564,(R (R Z7018 u41 41) u105 105),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3633,(R (R Z7130 u41 41) u105 105),Z160⟩,⟨Z1145,Z5049,Z1145,Z1145⟩,⟨Z1854,Z5519,Z1854,Z1854⟩,⟨(R (R Z2675 u114 114) u115 115),Z6100,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z391,Z3868,(R (R (R Z7379 u41 41) u75 75) u105 105),Z391⟩,⟨Z1329,Z5161,Z1329,Z1329⟩,⟨Z2021,Z5637,Z2021,Z2021⟩,⟨Z2958,Z6360,Z2958,Z2958⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4811,(R (R Z7670 u41 41) u105 105),(R (R Z670 u69 69) u73 73)⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨(R u48 Z2254 48),Z5743,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R Z6544 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4958,Z992,Z992⟩,⟨(R u32 Z1632 32),Z5427,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z5846,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z6750,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z247,Z3672,(R Z7182 u75 75),Z247⟩,⟨Z1185,Z5079,Z1185,Z1185⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5564,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2776,Z6178,Z2776,Z2776⟩⟩,⟨⟨Z475,Z3885,(R (R Z7461 u41 41) u105 105),Z475⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨(R u48 Z2050 48),Z5665,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z6396,Z3005,Z3005⟩⟩,⟨⟨Z719,Z4875,Z7720,Z719⟩,⟨Z1518,Z5343,Z1518,Z1518⟩,⟨Z2303,Z5768,Z2303,Z2303⟩,⟨Z3207,Z6584,Z3207,Z3207⟩⟩,⟨⟨Z1024,Z4981,Z1024,Z1024⟩,⟨(R u96 Z1650 96),Z5447,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z5868,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R (R Z6856 u41 41) u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3756,(R (R Z7258 u41 41) u105 105),(R u66 Z291 66)⟩,⟨(R u32 Z1210 32),Z5115,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5588,Z1955,Z1955⟩,⟨Z2821,(R Z6237 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z519,Z4749,(R (R Z7532 u41 41) u105 105),Z519⟩,⟨(R u32 Z1418 32),Z5238,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u41 41),Z5685,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3044,Z6448,Z3044,Z3044⟩⟩,⟨⟨(R Z772 u75 75),Z4913,(R (R Z7779 u41 41) u105 105),(R Z772 u75 75)⟩,⟨(R u96 Z1556 96),Z5371,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u105 105),Z5792,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3260,(R (R Z6632 u41 41) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5002,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u66 Z1753 66),Z5470,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2479 112),(R (R Z6004 u41 41) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,(R (R Z6964 u41 41) u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3830,(R (R (R Z7313 u41 41) u75 75) u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1247 96),Z5138,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,Z5615,Z1989,Z1989⟩,⟨Z2866,Z6312,Z2866,Z2866⟩⟩,⟨⟨Z622,Z4777,(R (R Z7612 u41 41) u105 105),Z622⟩,⟨(R u96 Z1457 96),Z5270,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2211 u41 41),Z5715,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3104,(R (R Z6505 u41 41) u105 105),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4932,(R (R Z7821 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1582 32),Z5397,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z5814,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z6684,Z3331,Z3331⟩⟩,⟨⟨Z1124,Z5024,Z1124,Z1124⟩,⟨Z1822,Z5489,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6056,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3575,Z7023,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3595,Z7042,(R u66 (R u65 Z65 65) 66)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨(R u51 Z2635 51),Z6064,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z354,Z3853,(R Z7352 u75 75),Z354⟩,⟨(R u121 Z1287 121),Z5145,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z1997,Z5621,Z1997,Z1997⟩,⟨Z2890,(R (R Z6324 u41 41) u105 105),Z2890,Z2890⟩⟩,⟨⟨(R u9 Z631 9),Z4786,(R (R Z7617 u41 41) u105 105),(R u9 Z631 9)⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨(R (R Z2237 u75 75) u105 105),Z5723,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3121,Z6512,Z3121,Z3121⟩⟩,⟨⟨(R u66 Z923 66),Z4937,(R (R Z7827 u41 41) u105 105),(R u66 Z923 66)⟩,⟨(R u96 Z1603 96),Z5405,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z5823,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z6700,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3644,(R (R Z7152 u41 41) u105 105),(R u66 Z178 66)⟩,⟨Z1160,Z5058,Z1160,Z1160⟩,⟨Z1869,Z5528,Z1869,Z1869⟩,⟨Z2734,Z6136,Z2734,Z2734⟩⟩,⟨⟨Z405,Z3874,(R (R Z7404 u41 41) u105 105),Z405⟩,⟨Z1343,Z5173,Z1343,Z1343⟩,⟨Z2028,Z5646,Z2028,Z2028⟩,⟨(R u121 Z2973 121),Z6372,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z692,Z4833,(R (R Z7690 u41 41) u105 105),Z692⟩,⟨Z1503,Z5320,Z1503,Z1503⟩,⟨(R u112 Z2269 112),Z5749,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,Z6560,Z3181,Z3181⟩⟩,⟨⟨Z1005,Z4964,Z1005,Z1005⟩,⟨(R u32 Z1638 32),Z5434,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),Z5855,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3432,(R (R (R Z6772 u41 41) u75 75) u105 105),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3684,(R (R Z7208 u41 41) u105 105),(R (R Z268 u2 2) u5 5)⟩,⟨Z1192,Z5089,Z1192,Z1192⟩,⟨Z1931,Z5574,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6205 u41 41) u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z500 66),Z4736,(R (R Z7473 u41 41) u105 105),(R u66 Z500 66)⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R u112 Z2067 112),Z5670,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z6404,Z3018,Z3018⟩⟩,⟨⟨Z737,Z4900,Z7745,Z737⟩,⟨(R u32 Z1523 32),Z5352,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z5775,Z2319,Z2319⟩,⟨Z3223,Z6597,Z3223,Z3223⟩⟩,⟨⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u96 Z1655 96),Z5455,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z5874,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3465,(R (R Z6868 u41 41) u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z308,Z3762,(R (R Z7273 u41 41) u105 105),Z308⟩,⟨(R u32 Z1219 32),Z5121,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1960,Z5596,Z1960,Z1960⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z6266 u41 41) u75 75) u105 105),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z588,Z4758,(R (R Z7549 u41 41) u105 105),Z588⟩,⟨(R u32 Z1426 32),Z5251,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u105 105),Z5696,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3075,(R (R Z6465 u41 41) u105 105),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4918,(R (R Z7797 u41 41) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1561 96),Z5377,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z5799,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6644 u41 41) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1095,Z5010,Z1095,Z1095⟩,⟨(R u51 Z1773 51),Z5475,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2484 112),Z6020,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z6990,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3615,(R (R (R Z7061 u41 41) u75 75) u105 105),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1137,Z5037,Z1137,Z1137⟩,⟨Z1844,Z5504,Z1844,Z1844⟩,⟨Z2646,Z6077,Z2646,Z2646⟩⟩,⟨⟨Z366,Z3859,(R Z7364 u75 75),Z366⟩,⟨Z1314,Z5150,Z1314,Z1314⟩,⟨Z2009,Z5626,Z2009,Z2009⟩,⟨(R u121 (R u113 Z2924 113) 121),Z6340,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z648,Z4803,Z7643,Z648⟩,⟨Z1483,Z5296,Z1483,Z1483⟩,⟨(R (R Z2241 u75 75) u105 105),Z5732,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3134,Z6525,Z3134,Z3134⟩⟩,⟨⟨(R u51 Z943 51),Z4945,(R (R Z7832 u41 41) u105 105),(R u51 Z943 51)⟩,⟨(R u96 Z1607 96),Z5411,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z5833,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3658,Z7159,(R u66 Z182 66)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5541,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3878,Z7429,(R u9 (R u1 Z417 1) 9)⟩,⟨Z1354,Z5181,Z1354,Z1354⟩,⟨(R u48 Z2038 48),Z5652,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2982 121),Z6377,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z697,Z4848,(R (R Z7705 u41 41) u105 105),Z697⟩,⟨Z1508,Z5330,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z5753,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3193,Z6568,Z3193,Z3193⟩⟩,⟨⟨Z1016,Z4970,Z1016,Z1016⟩,⟨(R u96 Z1643 96),Z5438,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z5861,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R (R Z6811 u41 41) u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3716,(R (R Z7241 u41 41) u105 105),(R u66 Z284 66)⟩,⟨Z1197,Z5095,Z1197,Z1197⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨(R u51 Z2794 51),Z6209,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z504,Z4742,Z7499,Z504⟩,⟨Z1404,Z5214,Z1404,Z1404⟩,⟨(R u112 Z2074 112),Z5674,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z3029 121),(R (R Z6424 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z742,Z4906,(R (R Z7751 u41 41) u105 105),Z742⟩,⟨(R u32 Z1533 32),Z5357,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z5779,Z2335,Z2335⟩,⟨Z3232,Z6609,Z3232,Z3232⟩⟩,⟨⟨Z1042,Z4993,Z1042,Z1042⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u112 Z2472 112),Z5955,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,Z6932,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3813,(R (R Z7277 u41 41) u105 105),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5126,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z5602,Z1972,Z1972⟩,⟨Z2840,(R Z6280 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R Z613 u75 75),Z4768,(R (R Z7581 u41 41) u105 105),(R Z613 u75 75)⟩,⟨(R u96 Z1440 96),Z5260,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2188,Z5702,Z2188,Z2188⟩,⟨Z3081,Z6480,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4922,(R (R Z7801 u41 41) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5384,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z5805,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6660,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1105,Z5015,Z1105,Z1105⟩,⟨(R (R Z1813 u67 67) u97 97),Z5480,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6036,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3531,(R (R Z7009 u41 41) u105 105),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3619,(R (R Z7111 u41 41) u105 105),Z141⟩,⟨Z1142,Z5042,Z1142,Z1142⟩,⟨Z1848,Z5508,Z1848,Z1848⟩,⟨Z2672,Z6088,Z2672,Z2672⟩⟩,⟨⟨Z379,Z3863,(R (R (R Z7370 u41 41) u75 75) u105 105),Z379⟩,⟨Z1325,Z5158,Z1325,Z1325⟩,⟨Z2017,Z5633,Z2017,Z2017⟩,⟨(R u121 (R u113 Z2937 113) 121),Z6356,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4808,(R (R Z7667 u41 41) u105 105),(R (R Z666 u69 69) u73 73)⟩,⟨Z1489,Z5304,Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z5738,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3144 121),Z6536,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4954,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1629 32),Z5417,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z5841,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3382,Z6720,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z186,Z3665,(R Z7178 u75 75),Z186⟩,⟨Z1177,Z5073,Z1177,Z1177⟩,⟨(R (R Z1918 u97 97) u117 117),Z5554,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6168,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z466 9),Z3882,(R (R Z7454 u41 41) u105 105),(R u9 Z466 9)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5657,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2998 u114 114),Z6388,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z707,Z4866,(R (R Z7715 u41 41) u105 105),Z707⟩,⟨Z1514,Z5339,Z1514,Z1514⟩,⟨(R u112 Z2286 112),Z5760,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3204,(R (R Z6575 u41 41) u105 105),Z3204,Z3204⟩⟩,⟨⟨Z1021,Z4977,Z1021,Z1021⟩,⟨(R u96 Z1647 96),Z5442,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z5865,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,Z6837,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z288,Z3735,Z7253,Z288⟩,⟨(R u32 Z1203 32),Z5101,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5585,Z1951,Z1951⟩,⟨(R u51 Z2804 51),Z6224,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u9 Z515 9),Z4746,Z7518,(R u9 Z515 9)⟩,⟨(R Z1411 u75 75),Z5233,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2156,Z5680,Z2156,Z2156⟩,⟨(R u121 Z3037 121),Z6440,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z749,Z4910,(R (R Z7776 u41 41) u105 105),Z749⟩,⟨(R u96 Z1547 96),Z5363,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2343 u105 105),Z5785,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3236,Z6625,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4997,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5467,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z5984,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,Z6946,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z335,Z3827,Z7292,Z335⟩,⟨(R u96 Z1242 96),Z5131,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1976,Z5610,Z1976,Z1976⟩,⟨Z2861,Z6296,Z2861,Z2861⟩⟩,⟨⟨Z618,Z4773,Z7601,Z618⟩,⟨(R u96 Z1450 96),Z5265,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,Z5710,Z2208,Z2208⟩,⟨Z3100,Z6492,Z3100,Z3100⟩⟩,⟨⟨Z883,Z4928,Z7813,Z883⟩,⟨(R u32 Z1579 32),Z5389,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z5811,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,Z6676,Z3322,Z3322⟩⟩,⟨⟨Z1119,Z5021,Z1119,Z1119⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6046,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3566,(R (R Z7019 u41 41) u105 105),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3635,(R (R Z7138 u41 41) u105 105),Z161⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z1858,Z5520,Z1858,Z1858⟩,⟨(R (R Z2676 u114 114) u115 115),Z6104,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z400,Z3870,(R (R (R Z7380 u41 41) u75 75) u105 105),Z400⟩,⟨Z1330,Z5163,Z1330,Z1330⟩,⟨Z2022,Z5638,Z2022,Z2022⟩,⟨Z2959,Z6361,Z2959,Z2959⟩⟩,⟨⟨Z671,Z4827,(R (R Z7671 u41 41) u105 105),Z671⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨(R u48 Z2255 48),Z5744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,Z6548,Z3163,Z3163⟩⟩,⟨⟨Z993,Z4959,Z993,Z993⟩,⟨(R u32 Z1633 32),Z5430,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z5848,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z6753,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z261,Z3675,Z7192,Z261⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5566,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2780,Z6180,Z2780,Z2780⟩⟩,⟨⟨Z478,Z3886,(R (R Z7468 u41 41) u105 105),Z478⟩,⟨Z1376,Z5191,Z1376,Z1376⟩,⟨(R u112 Z2058 112),Z5666,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,Z6397,Z3006,Z3006⟩⟩,⟨⟨Z720,Z4876,Z7721,Z720⟩,⟨Z1519,Z5345,Z1519,Z1519⟩,⟨Z2305,Z5770,Z2305,Z2305⟩,⟨Z3208,Z6588,Z3208,Z3208⟩⟩,⟨⟨Z1025,Z4982,Z1025,Z1025⟩,⟨(R u96 Z1651 96),Z5448,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),Z5869,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,(R (R Z6863 u41 41) u105 105),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3758,Z7259,(R u66 Z292 66)⟩,⟨(R u32 Z1212 32),Z5116,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1956,Z5589,Z1956,Z1956⟩,⟨Z2822,(R Z6240 u75 75),Z2822,Z2822⟩⟩,⟨⟨Z522,Z4750,(R (R Z7539 u41 41) u105 105),Z522⟩,⟨(R u32 Z1419 32),Z5240,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2162,Z5687,Z2162,Z2162⟩,⟨(R Z3050 u115 115),Z6450,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z773 u75 75),Z4914,(R (R Z7780 u41 41) u105 105),(R Z773 u75 75)⟩,⟨(R u96 Z1557 96),Z5372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u105 105),Z5794,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3261,(R (R Z6633 u41 41) u105 105),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5003,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u66 Z1756 66),Z5471,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2480 112),Z6008,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R (R Z6975 u41 41) u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3831,(R Z7316 u75 75),(R (R Z348 u67 67) u69 69)⟩,⟨Z1254,Z5140,Z1254,Z1254⟩,⟨Z1990,Z5616,Z1990,Z1990⟩,⟨Z2867,Z6315,Z2867,Z2867⟩⟩,⟨⟨(R u9 Z624 9),Z4779,(R (R Z7613 u41 41) u105 105),(R u9 Z624 9)⟩,⟨(R u96 Z1458 96),Z5272,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u41 41),Z5716,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3105,(R (R Z6506 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4933,(R (R Z7823 u41 41) u105 105),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1599 96),Z5398,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z5815,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z6685,Z3333,Z3333⟩⟩,⟨⟨Z1125,Z5025,Z1125,Z1125⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6060,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3579,Z7025,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33355 ok33355)
