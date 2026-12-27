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
private def s17097 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 76974940848136) (lf 1155209) (lf 1155209)) (lf 8389107757) (lf 139654084813006) (lf 9371756733043346669614)) (node (node (lf 14295670933) (lf 1261716) (lf 14295670933) (lf 14295670933)) (lf 128107668906183) (lf 69827243663423) (lf 9372026963314640552008)) (node (node (lf 92919941079177) (lf 130853024677926) (lf 92919941079177) (lf 92919941079177)) (lf 16174948553) (lf 3227973) (lf 1157552656979132428)) (node (node (lf 7583703081) (lf 1071954579258458154) (lf 7583703081) (lf 7583703081)) (lf 106390194915959185433296928) (lf 9372080982320913285148) (lf 1157552658723962918))) (node (node (node (lf 1188989886728896521) (lf 9076707886164538376200) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12819292335) (lf 9445818463007429755056) (lf 9372062977818008420398)) (node (node (lf 1279072875734892573) (lf 891803995617148966) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1679437) (lf 3482023) (lf 9298276018015710412876)) (node (node (lf 11678351531) (lf 15570714728) (lf 11678351531) (lf 11678351531)) (lf 1108007568621101254) (lf 3227987) (lf 1319060)) (node (node (lf 64325524299813) (lf 1108013063628308584) (lf 64325524299813) (lf 64325524299813)) (lf 860231) (lf 8043618178033072422952) (lf 1157562554597195818))) (node (node (node (lf 95118293082253) (lf 130851279847436) (lf 95118293082253) (lf 95118293082253)) (lf 2105521) (lf 8121147447) (lf 9371900852629469298742)) (node (node (lf 270361) (lf 1108013061615042664) (lf 270361) (lf 270361)) (lf 8707854109071898132676) (lf 3424537) (lf 9372026971011221946454)) (node (node (lf 130304007577765) (lf 130855172161606) (lf 130304007577765) (lf 130304007577765)) (lf 6241869899) (lf 3277173) (lf 2105522)) (node (lf 9076653869361651925158) (lf 62129453998121) (lf 9298140890235679752232) (lf 1157554859760517188))) (node (node (node (lf 113261375897743) (lf 1107966881724022798) (lf 113261375897743) (lf 113261375897743)) (lf 118211393167559) (lf 2056315) (lf 9298239979323086733370)) (node (node (lf 1368103) (lf 16510042230) (lf 1368103) (lf 1368103)) (lf 131405532684431) (lf 3162411) (lf 1157532865501102088)) (node (node (lf 131403519221927) (lf 135256305746036) (lf 131403519221927) (lf 131403519221927)) (lf 14832853149) (lf 3383707) (lf 141299190890532)) (node (lf 1531963) (lf 139104127393965) (lf 8855355984270085161004) (lf 1157562556744679498)))) (node (node (node (node (lf 1220749) (lf 9933225992) (lf 1220749) (lf 1220749)) (lf 12685107357) (lf 1974385) (lf 9371846805035894243374)) (node (node (lf 10330573028833030774792) (lf 1458324) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 8560262142083443769540) (lf 1056893) (lf 9298086866831360507980)) (node (node (lf 128104447402121) (lf 11946770474) (lf 128104447402121) (lf 128104447402121)) (lf 185823505596500) (lf 3162439) (lf 1157560353560641548)) (node (node (lf 11879702673) (lf 1044942877635706948) (lf 11879702673) (lf 11879702673)) (lf 2105567) (lf 8043555127638289121320) (lf 1157560355305472038))) (node (node (node (lf 13490266249) (lf 9933258764) (lf 13490266249) (lf 13490266249)) (lf 17114325167) (lf 2056439) (lf 9298077846437966217268)) (node (node (lf 121508719730837) (lf 108863597740102) (lf 121508719730837) (lf 121508719730837)) (lf 59928551710733) (lf 3211529) (lf 9298239990318203011150)) (node (node (lf 24741897609229) (lf 16510238838) (lf 24741897609229) (lf 24741897609229)) (lf 1108007568621101254) (lf 3514795) (lf 17248436372)) (node (node (lf 103915996995733) (lf 9076843028238220197958) (lf 103915996995733) (lf 103915996995733)) (lf 909351) (lf 9371783751342576058408) (lf 141300533182534))) (node (node (node (lf 112711552966797) (lf 882803392895287308) (lf 112711552966797) (lf 112711552966797)) (lf 46734412161093) (lf 136905775308983) (lf 9372062982216054931510)) (node (node (lf 1319065) (lf 1126035156705951862) (lf 1319065) (lf 1319065)) (lf 1695823) (lf 3522847) (lf 9298276025712291807322)) (node (node (lf 8707709976289488486564) (lf 127556905664586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610245001371) (lf 3424633) (lf 17248911468)) (node (lf 3825639465) (lf 136355549880488) (lf 9372026945722454507560) (lf 1157562556342026308))) (node (node (node (lf 82209907429036952849055752) (lf 108861181181966) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1646665) (lf 69827243499579) (lf 8855355999663247949896)) (node (node (lf 100067236446375) (lf 107763145932836) (lf 100067236446375) (lf 100067236446375)) (lf 8781650092566125265038) (lf 3309867) (lf 1157555955245629448)) (node (node (lf 131404458746027) (lf 1062947379601047588) (lf 131404458746027) (lf 131404458746027)) (lf 14832738461) (lf 8043735258429244735504) (lf 1157552658589745188)) (node (lf 103916399648939) (lf 138554371571884) (lf 9298086849239174463532) (lf 1157560359734657128)))) (node (node (node (node (lf 1613973) (lf 107761266884616) (lf 1613973) (lf 1613973)) (lf 16980091061) (lf 111225898279995991999184976) (lf 9298086850338686091310)) (node (node (lf 102815008792731) (lf 15570468968) (lf 102815008792731) (lf 102815008792731)) (lf 1663051) (lf 2105597) (lf 9371900864724097204300)) (node (node (lf 8560118009301034123400) (lf 127554758180906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134704470204565) (lf 3162443) (lf 1157518572252381198)) (node (node (lf 16174686381) (lf 1044943977147334726) (lf 16174686381) (lf 16174686381)) (lf 1810593) (lf 9150368779262130241576) (lf 1157532867782803498))) (node (node (node (lf 1155085) (lf 91268860657676) (lf 1155085) (lf 1155085)) (lf 1564861) (lf 2007157) (lf 9298239976024551850036)) (node (node (lf 10551960982613844549646) (lf 130853830295662) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 130306155323595) (lf 3293453) (lf 9150666041026793046100)) (node (node (lf 90673421238059478307602444) (lf 127556503011396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8120901705) (lf 3309933) (lf 141303217291374)) (node (node (lf 9002857885867424759956) (lf 9076861044835752968266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1908841) (lf 9371846801737359360040) (lf 130853829984289))) (node (node (node (lf 43432789811215) (lf 1098976175009464332) (lf 43432789811215) (lf 43432789811215)) (lf 117111747322053) (lf 66528440393833) (lf 8043699252721969889338)) (node (node (lf 160531650773029) (lf 1458330) (lf 160531650773029) (lf 160531650773029)) (lf 61028197523471) (lf 3260709) (lf 9372081028500401651824)) (node (node (lf 26941189349391) (lf 135253487173706) (lf 26941189349391) (lf 26941189349391)) (lf 1126020867820175514) (lf 3539321) (lf 16509747233)) (node (lf 12416639157) (lf 1941613) (lf 7600842279266732589100) (lf 1157555959406379078))) (node (node (node (lf 7674638256168252850312) (lf 135249460641806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 57729259970569) (lf 1144052860663316666) (lf 9150512912042392404040)) (node (node (lf 1384489) (lf 130852890460196) (lf 1384489) (lf 1384489)) (lf 5436416017) (lf 3359035) (lf 141297580081164)) (node (node (lf 131403384938639) (lf 8560181054193896308774) (lf 131403384938639) (lf 131403384938639)) (lf 14967038159) (lf 9371864807339775852568) (lf 1157560355171254308)) (node (lf 105015911211163) (lf 7584210991) (lf 8855419034664868462636) (lf 1157560360003092588)))) (node (node (node (node (lf 22541666230281) (lf 1044932979212484616) (lf 22541666230281) (lf 22541666230281)) (lf 12819325111) (lf 132507192107241) (lf 8855419035764380090414)) (node (node (lf 102265185861787) (lf 16509993078) (lf 102265185861787) (lf 102265185861787)) (lf 120410416455883) (lf 3318163) (lf 9298140910026889052236)) (node (node (lf 163831125213227) (lf 137450362978346) (lf 163831125213227) (lf 163831125213227)) (lf 9003002018649834291348) (lf 3293515) (lf 1157554856136638478)) (node (node (lf 12550840499) (lf 1107994371930636358) (lf 12550840499) (lf 12550840499)) (lf 2105553) (lf 8855256902879259574312) (lf 1157554858015686698))) (node (node (node (lf 42334217805837) (lf 108861046964236) (lf 42334217805837) (lf 42334217805837)) (lf 1548449) (lf 1675407238955171892) (lf 9150485880549023481910)) (node (node (lf 999903581619609754) (lf 1107993270405742660) (lf 999903581619609754) (lf 999903581619609754)) (lf 121509793849485) (lf 3408145) (lf 9372081013107238862932)) (node (node (lf 130303739125925) (lf 135253084520516) (lf 130303739125925) (lf 130303739125925)) (lf 16711885015) (lf 3441009) (lf 1319066)) (node (node (lf 135802102669479) (lf 9076870068527682142312) (lf 135802102669479) (lf 135802102669479)) (lf 8121032777) (lf 8855401018067335692328) (lf 141303754408054))) (node (node (node (lf 113811198828687) (lf 8781695091172493295628) (lf 113811198828687) (lf 113811198828687)) (lf 116561924391109) (lf 136905775554793) (lf 9371909862027747311674)) (node (node (lf 11611218085) (lf 15570518120) (lf 11611218085) (lf 11611218085)) (lf 131405532717255) (lf 3424553) (lf 141303082745889)) (node (node (lf 61026049777679) (lf 130857722298476) (lf 61026049777679) (lf 61026049777679)) (lf 8389369885) (lf 3277179) (lf 17248436378)) (node (lf 12416622761) (lf 68726792233005) (lf 9371765739143089799212) (lf 1157552661139882058))) (node (node (node (lf 117110136316053) (lf 8781695092272004923406) (lf 117110136316053) (lf 117110136316053)) (lf 119310502125765) (lf 9445872513900345000124) (lf 9150566955237920948296)) (node (node (lf 89464347826477860678582280) (lf 11946737702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 16174948559) (lf 3522881) (lf 141299190693900)) (node (node (lf 8781505959783715618958) (lf 9076870032243798425638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14966972575) (lf 9371765730346996776988) (lf 1157518573862993958)) (node (lf 9224227824150620029098) (lf 8523735087) (lf 9298276000423524368428) (lf 1157562559160598638))))) (node (node (node (node (node (lf 1220745) (lf 9076428662987640897544) (lf 1220745) (lf 1220745)) (lf 8389107741) (lf 139654084812974) (lf 9371783754641110941742)) (node (node (lf 954862087519273109) (lf 11007066148) (lf 954862087519273109) (lf 954862087519273109)) (lf 128106595147913) (lf 9445881521099733975230) (lf 9372062992111659581512)) (node (node (lf 128104447402149) (lf 134151559610406) (lf 128104447402149) (lf 128104447402149)) (lf 712789) (lf 3260741) (lf 1157554856002420748)) (node (node (lf 7583703057) (lf 1107983376277487658) (lf 7583703057) (lf 7583703057)) (lf 1827037) (lf 9298077834343338311710) (lf 1157554857747251238))) (node (node (node (lf 1188989886728962057) (lf 9076870015751124008968) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12819292319) (lf 2023669) (lf 9372080992216517935150)) (node (node (lf 10478164998020239958028) (lf 1107976777731325990) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 59928820162635) (lf 3514795) (lf 9372062994310682837068)) (node (node (lf 12483657899) (lf 15839150188) (lf 12483657899) (lf 12483657899)) (lf 122060287959238) (lf 3277139) (lf 2105492)) (node (node (lf 11363716799950966136868) (lf 1071986465632534636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 860199) (lf 8855274917277769089064) (lf 141300398964804))) (node (node (node (lf 112710479126669) (lf 134149814779916) (lf 112710479126669) (lf 112710479126669)) (lf 2105505) (lf 66528440148023) (lf 9371909859828724056118)) (node (node (lf 270353) (lf 1099008061383540844) (lf 270353) (lf 270353)) (lf 8117504253868195217548) (lf 3490073) (lf 9372081014206750490710)) (node (node (lf 130304812884133) (lf 134153707094086) (lf 130304812884133) (lf 130304812884133)) (lf 67626206978123) (lf 3252619) (lf 17248600134)) (node (lf 1107989974287311026) (lf 66527500509225) (lf 9371927866530652176424) (lf 1157555959272161348))) (node (node (node (lf 1187857) (lf 10335928334) (lf 1187857) (lf 1187857)) (lf 13826064583) (lf 69827377979483) (lf 9298276008120105762874)) (node (node (lf 30239724216359) (lf 16778477690) (lf 30239724216359) (lf 30239724216359)) (lf 8781650092566125297862) (lf 3195179) (lf 1157533965012746248)) (node (node (lf 105015105904807) (lf 137455463252086) (lf 105015105904807) (lf 105015105904807)) (lf 14832804045) (lf 8855211853688846254096) (lf 1157532867380150308)) (node (lf 67624059232299) (lf 138554573168844) (lf 9150503889449974857772) (lf 1157554862176436328)))) (node (node (node (node (lf 1351821) (lf 97866468098056) (lf 1351821) (lf 1351821)) (lf 16980091067) (lf 62129856946281) (lf 8043699246124900122670)) (node (node (lf 972878685320454292) (lf 13154549828) (lf 972878685320454292) (lf 972878685320454292)) (lf 7969930299079227113608) (lf 1056889) (lf 8043735291414593568844)) (node (node (lf 128104447385737) (lf 107763548586026) (lf 128104447385737) (lf 128104447385737)) (lf 1744981) (lf 3457353) (lf 1157562552583929868)) (node (node (lf 16174686383) (lf 1071964475399979076) (lf 16174686383) (lf 16174686383)) (lf 1810649) (lf 7379481348182792060968) (lf 1157562554328760358))) (node (node (node (lf 110511187435657) (lf 97866468130828) (lf 110511187435657) (lf 110511187435657)) (lf 17114325151) (lf 2023603) (lf 9371864822732938641460)) (node (node (lf 8117414157133615939732) (lf 111062620995658) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 59928551661581) (lf 3326217) (lf 9372081009808703979598)) (node (node (lf 59926403964965) (lf 16778674298) (lf 59926403964965) (lf 59926403964965)) (lf 135254830145734) (lf 3539297) (lf 141300398719044)) (node (node (lf 134702322573461) (lf 9076870049835984470086) (lf 134702322573461) (lf 134702322573461)) (lf 974919) (lf 7600959370658021179432) (lf 141300801617994))) (node (node (node (lf 918828892453732493) (lf 1044932979480920076) (lf 918828892453732493) (lf 918828892453732493)) (lf 178125984563269) (lf 17114783927) (lf 9372080996614564446262)) (node (node (lf 1319057) (lf 11007115300) (lf 1319057) (lf 1319057)) (lf 61028197556295) (lf 3178789) (lf 9372063002007264231514)) (node (node (lf 8707709976289488486540) (lf 129755928952906) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 138003407790235) (lf 3449251) (lf 17248927854)) (node (lf 8120639541) (lf 131957033337000) (lf 9298275998224501112872) (lf 1157536168196784198))) (node (node (node (lf 79724190736521) (lf 111060204470286) (lf 79724190736521) (lf 79724190736521)) (lf 57729259987013) (lf 1702428837122097210) (lf 9298077857433082495048)) (node (node (lf 11678318759) (lf 108862657576996) (lf 11678318759) (lf 11678318759)) (lf 7583965263) (lf 3326251) (lf 1157559253780561928)) (node (node (lf 131403384971407) (lf 1107983375874834468) (lf 131403384971407) (lf 131403384971407)) (lf 14967070935) (lf 9372026932528314974224) (lf 1157554857613033508)) (node (lf 103916399648923) (lf 1135039063399170220) (lf 9371873825534146887724) (lf 1157562558757945448)))) (node (node (node (node (lf 1613989) (lf 130851011411976) (lf 1613989) (lf 1613989)) (lf 12684992669) (lf 111225898279995991999184944) (lf 9150539919346505515054)) (node (node (lf 120407194837147) (lf 15838904428) (lf 120407194837147) (lf 120407194837147)) (lf 181424653697099) (lf 2105593) (lf 9298122895628379537484)) (node (node (lf 8560118009301034107016) (lf 130853293113386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1098999269854716100) (lf 3195211) (lf 1157532865903755278)) (node (node (lf 11879653521) (lf 1062958375656849478) (lf 11879653521) (lf 11879653521)) (lf 1777873) (lf 9297942731852075089960) (lf 1157533967294447658))) (node (node (node (lf 24740957921293) (lf 93467883945996) (lf 24740957921293) (lf 24740957921293)) (lf 1564857) (lf 68727597867093) (lf 9372026952319524274228)) (node (node (lf 105014032031887) (lf 135251876806774) (lf 105014032031887) (lf 105014032031887)) (lf 114912724082829) (lf 3326221) (lf 9298239993616737894484)) (node (node (lf 130304007577771) (lf 129755526299716) (lf 130304007577771) (lf 130304007577771)) (lf 8120901657) (lf 3342701) (lf 141303619944564)) (node (node (lf 9002857885867424645268) (lf 9076870052035007725642) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8121098345) (lf 9371864816135868874792) (lf 130853830140014))) (node (node (node (lf 43433863553039) (lf 1107983374264221708) (lf 43433863553039) (lf 43433863553039)) (lf 13758963909) (lf 113643749955258445950812216) (lf 9298077849736501100602)) (node (node (lf 160532187643941) (lf 13154598980) (lf 160532187643941) (lf 160532187643941)) (lf 114912858300615) (lf 3309861) (lf 9372081032898448162936)) (node (node (lf 25841409253391) (lf 137452510462026) (lf 25841409253391) (lf 25841409253391)) (lf 1126021967331803290) (lf 3187075) (lf 17248993398)) (node (lf 12416639145) (lf 68727060930637) (lf 8855220876281263800364) (lf 1157559257941311558))) (node (node (node (lf 7674638256168252833928) (lf 1044932979615137806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 99135754491495030974873608) (lf 68727732084845) (lf 8855401035659521736776)) (node (node (lf 22542605918217) (lf 134151425392676) (lf 22542605918217) (lf 22542605918217)) (lf 7583965201) (lf 3350935) (lf 1157515273583230988)) (node (node (lf 7010555477762724118670) (lf 8781541983078813581350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17114587351) (lf 9298113859841822457880) (lf 1125990077601628196)) (node (lf 102816351084699) (lf 69826572574799) (lf 9298140892434703007788) (lf 1157562559026380908)))) (node (node (node (node (lf 40133852274697) (lf 1071954576976756744) (lf 40133852274697) (lf 40133852274697)) (lf 12819325103) (lf 132507192107217) (lf 9371927869829187059758)) (node (node (lf 119857371906203) (lf 16778428538) (lf 119857371906203) (lf 119857371906203)) (lf 13826097355) (lf 3350935) (lf 9150666036628746534988)) (node (node (lf 163831125229611) (lf 13154795588) (lf 163831125229611) (lf 163831125229611)) (lf 1761367) (lf 3342667) (lf 1157555955648282638)) (node (node (lf 12550856883) (lf 1071967773934862410) (lf 12550856883) (lf 12550856883)) (lf 9445732885817342951584) (lf 9150404808059149271080) (lf 1157555957527330858))) (node (node (node (lf 1207006484530069517) (lf 111060070252556) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 2105533) (lf 1135043461982617780) (lf 9371846809433940754486)) (node (node (lf 999903581619609742) (lf 1107994369917370438) (lf 999903581619609742) (lf 999903581619609742)) (lf 130305886871693) (lf 3440913) (lf 9298140915524447191126)) (node (node (lf 103915460059277) (lf 137452107808836) (lf 103915460059277) (lf 103915460059277)) (lf 14564368585) (lf 3457393) (lf 11007172644)) (node (lf 105015642841255) (lf 7047028777) (lf 9150548923247225389096) (lf 141304022843514))) (node (node (node (lf 95668115996815) (lf 9076842996352382992396) (lf 95668115996815) (lf 95668115996815)) (lf 1630279) (lf 136905775456473) (lf 8855419042361449857082)) (node (node (lf 12148088997) (lf 15838953580) (lf 12148088997) (lf 12148088997)) (lf 113813078204559) (lf 3457321) (lf 1157502079175065608)) (node (node (lf 97318524510375) (lf 135255768875116) (lf 97318524510375) (lf 97318524510375)) (lf 14832853205) (lf 3391869) (lf 141302814687336)) (node (lf 16711622837) (lf 1639378441600868396) (lf 7527172396562072010796) (lf 1157555959674814538))) (node (node (node (lf 12147990677) (lf 9076842997451894620174) (lf 12147990677) (lf 12147990677)) (lf 128106595147973) (lf 2089087) (lf 9298140907827865796680)) (node (node (lf 89464347826477860678565896) (lf 107763280150566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14027448465) (lf 3547567) (lf 882794047046451212)) (node (node (lf 3288719405) (lf 891810594163310634) (lf 3288719405) (lf 3288719405)) (lf 17114587295) (lf 9371864809538799108124) (lf 141299190906918)) (node (lf 9224227824150620029082) (lf 69826438094895) (lf 9372062976718496792620) (lf 1157560360539963508))))) (node (node (node (node (node (lf 1351817) (lf 8781289765007005958152) (lf 1351817) (lf 1351817)) (lf 12685107381) (lf 131957436039342) (lf 8855337970971087274030)) (node (node (lf 1261056277933719577) (lf 11141283878) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 128107668906181) (lf 9445881518900173848766) (lf 9372081006510169096264)) (node (node (lf 128104984289447) (lf 135251071254566) (lf 128104984289447) (lf 128104984289447)) (lf 745557) (lf 3293509) (lf 1157555955514064908)) (node (node (lf 11879702701) (lf 9076870034442821681194) (lf 11879702701) (lf 11879702701)) (lf 1827033) (lf 8043735266125826129950) (lf 1157555957258895398))) (node (node (node (lf 11342585993) (lf 9224479997138087886856) (lf 11342585993) (lf 11342585993)) (lf 17114325175) (lf 2056437) (lf 9371765743541136310324)) (node (node (lf 10478164998020239958028) (lf 97867944591402) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 59928551710789) (lf 3547567) (lf 9372081008709192351820)) (node (node (lf 12483674283) (lf 15973367918) (lf 12483674283) (lf 12483674283)) (lf 135254830153943) (lf 3342675) (lf 93469294100522)) (node (node (lf 101716973740181) (lf 1099009162908434542) (lf 101716973740181) (lf 101716973740181)) (lf 974959) (lf 9150422822457658785832) (lf 108863597101089))) (node (node (node (lf 112711552868493) (lf 135249326424076) (lf 112711552868493) (lf 112711552868493)) (lf 9445588753034933305504) (lf 13798732086666477617206) (lf 9150666024534118629430)) (node (node (lf 1319071) (lf 1108015260638298220) (lf 1319071) (lf 1319071)) (lf 8707854109071898132620) (lf 3391773) (lf 9150666044325327929434)) (node (node (lf 130303739076749) (lf 135253218738246) (lf 130303739076749) (lf 130303739076749)) (lf 8255135819) (lf 3277175) (lf 17248632906)) (node (lf 1107989974287311014) (lf 132506789159081) (lf 9150666016837537234984) (lf 1157559257807093828))) (node (node (node (lf 9346855575561) (lf 11946541070) (lf 9346855575561) (lf 9346855575561)) (lf 14362935495) (lf 69827377979451) (lf 9372062984415078187066)) (node (node (lf 1324087980348211239) (lf 91270471270436) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8191291231262545068174) (lf 3244331) (lf 1157552656710696968)) (node (node (lf 96218744414351) (lf 130853830344814) (lf 96218744414351) (lf 96218744414351)) (lf 16980353237) (lf 9371765723749927010320) (lf 1157533966891794468)) (node (lf 67624193450027) (lf 138554573168812) (lf 9371864818334892130348) (lf 1157555961688080488)))) (node (node (node (node (lf 1613965) (lf 1107966881321369608) (lf 1613965) (lf 1613965)) (lf 12685058221) (lf 62129856946257) (lf 9298077843139431333934)) (node (node (lf 972878685320454280) (lf 13288767558) (lf 972878685320454280) (lf 972878685320454280)) (lf 8560262142083443769480) (lf 1056881) (lf 9150539935839179931724)) (node (node (lf 6789194545579406164104) (lf 108863060230186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7852433477) (lf 3490121) (lf 141297177444366)) (node (node (lf 11879686313) (lf 1107993272419008580) (lf 11879686313) (lf 11879686313)) (lf 1810641) (lf 8043564134837543878696) (lf 97867944697898))) (node (node (node (lf 110512261177481) (lf 1098959682335047692) (lf 110512261177481) (lf 110512261177481)) (lf 466993) (lf 2056371) (lf 9298113875234985246772)) (node (node (lf 8117414157133615939724) (lf 127555295412328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 100344827939109294114897932) (lf 3178765) (lf 9150566961834990714964)) (node (node (lf 59926403964941) (lf 108864805060676) (lf 59926403964941) (lf 59926403964941)) (lf 8120901719) (lf 3178861) (lf 141302814638184)) (node (node (lf 6936804533563976614036) (lf 8781695125257353756746) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 974887) (lf 7896107275837910876200) (lf 141302814883944))) (node (node (node (lf 1171471) (lf 1062947377990434828) (lf 1171471) (lf 1171471)) (lf 178126521434181) (lf 16577650871) (lf 8043681238323460374586)) (node (node (lf 1351717) (lf 11141333030) (lf 1351717) (lf 1351717)) (lf 43435743043599) (lf 3195173) (lf 9298276037806919712880)) (node (node (lf 8707709976289488437388) (lf 130855440597066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1126021967399051466) (lf 3473785) (lf 16375881844)) (node (lf 8120639529) (lf 136355079848104) (lf 9372062974519473537064) (lf 1157552660871446598))) (node (node (node (lf 6493974569610265067656) (lf 127552879132686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 40136939708425) (lf 140204713140443) (lf 9371864833728054919240)) (node (node (lf 12215189671) (lf 111061680865316) (lf 12215189671) (lf 12215189671)) (lf 7583965261) (lf 3506477) (lf 141297177427980)) (node (node (lf 105015105872015) (lf 8781415882289246978086) (lf 105015105872015) (lf 105015105872015)) (lf 14967070927) (lf 9372080975723843518480) (lf 1157555957124677668)) (node (lf 103916399583387) (lf 1957999) (lf 9298113870836938735660) (lf 1157555961956515948)))) (node (node (node (node (lf 882795696851353736) (lf 135249057988616) (lf 882795696851353736) (lf 882795696851353736)) (lf 16980091053) (lf 111225898279995991730552880) (lf 9298113871936450363438)) (node (node (lf 120409073885339) (lf 15973122158) (lf 120409073885339) (lf 120409073885339)) (lf 181425459003467) (lf 2105585) (lf 8855419052257054507084)) (node (node (lf 1400875) (lf 134151828045866) (lf 1400875) (lf 1400875)) (lf 990910679573102740) (lf 3244363) (lf 1157533965415399438)) (node (node (lf 16174686377) (lf 1071965574911606854) (lf 16174686377) (lf 16174686377)) (lf 2105561) (lf 9371729708147047514152) (lf 1157536166317735978))) (node (node (node (lf 42333143965709) (lf 11946524684) (lf 42333143965709) (lf 42333143965709)) (lf 2105535) (lf 68727597867061) (lf 9372080995515052818484)) (node (node (lf 122606218076303) (lf 137450900062330) (lf 122606218076303) (lf 122606218076303)) (lf 130305886871749) (lf 3162383) (lf 9372026969911710318676)) (node (node (lf 103915460059301) (lf 130855037943876) (lf 103915460059301) (lf 103915460059301)) (lf 14564384981) (lf 3285391) (lf 141303754162294)) (node (node (lf 1499191) (lf 9076897073632771997770) (lf 1499191) (lf 1499191)) (lf 7584161865) (lf 8855364989270316662824) (lf 141303217537134))) (node (node (node (lf 1216014783430656015) (lf 1125997772773736460) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 14295834821) (lf 113643749955258445145505848) (lf 8043744288718243676218)) (node (node (lf 160532187676709) (lf 13288816710) (lf 160532187676709) (lf 160532187676709)) (lf 131405666967751) (lf 3326245) (lf 141296371245064)) (node (node (lf 61026049810471) (lf 130857453863016) (lf 61026049810471) (lf 61026049810471)) (lf 8389369941) (lf 3219847) (lf 17249026170)) (node (lf 12416639129) (lf 68727060930605) (lf 9371729710346070769708) (lf 1157560357452955718))) (node (node (node (lf 99516339658901) (lf 9076680867865308987406) (lf 99516339658901) (lf 99516339658901)) (lf 99135754527527676485861384) (lf 114852675792889672658288700) (lf 9150548940839411433544)) (node (node (lf 57727112241189) (lf 135250937036836) (lf 57727112241189) (lf 57727112241189)) (lf 14027448525) (lf 3375425) (lf 1157516373094875148)) (node (node (lf 8781505959783715651750) (lf 9076689888258703278118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14967038111) (lf 9372026936926361485336) (lf 1157562554194542628)) (node (lf 138001260109995) (lf 69826572574767) (lf 9298239971626505338924) (lf 1157559260625666158)))) (node (node (node (node (lf 40134926016521) (lf 1107983373995786248) (lf 40134926016521) (lf 40134926016521)) (lf 12819325087) (lf 9445818464107209818288) (lf 9150666020136072118318)) (node (node (lf 119859250954395) (lf 11946639508) (lf 119859250954395) (lf 119859250954395)) (lf 14631403723) (lf 3416479) (lf 9298239989218691383372)) (node (node (lf 102816082665643) (lf 13289013318) (lf 102816082665643) (lf 102816082665643)) (lf 7986667591) (lf 3490125) (lf 1157559254183215118)) (node (node (lf 102266796671155) (lf 1107996570953891914) (lf 102266796671155) (lf 102266796671155)) (lf 909417) (lf 9371765736944066543656) (lf 1157559256062263338))) (node (node (node (lf 11611021453) (lf 127552744914956) (lf 11611021453) (lf 11611021453)) (lf 1515681) (lf 2023543) (lf 9371864823832450269238)) (node (node (lf 270367) (lf 1107996568940625994) (lf 270367) (lf 270367)) (lf 130305886822541) (lf 3522833) (lf 9371927891819419615318)) (node (node (lf 130304812884139) (lf 111063962566726) (lf 130304812884139) (lf 130304812884139)) (lf 16711885001) (lf 3482023) (lf 11409825834)) (node (lf 135802505322663) (lf 66528037642313) (lf 8855419032465845207080) (lf 1157533969039278148))) (node (node (node (lf 113260302041231) (lf 9076870017950147264524) (lf 113260302041231) (lf 113260302041231)) (lf 47834058006599) (lf 136905641238745) (lf 9150566947541339553850)) (node (node (lf 12148121765) (lf 15973171310) (lf 12148121765) (lf 12148121765)) (lf 131406606491851) (lf 3506473) (lf 141297177395208)) (node (node (lf 131403519221931) (lf 134156391448686) (lf 131403519221931) (lf 131403519221931)) (lf 14832853197) (lf 3416479) (lf 1157516374705487908)) (node (lf 12416524441) (lf 1639371844329504812) (lf 7600977387255553949740) (lf 1157559258209747018))) (node (node (node (lf 14295474325) (lf 9076870019049658892302) (lf 14295474325) (lf 14295474325)) (lf 110514274869385) (lf 69827243729007) (lf 9371927884122838220872)) (node (node (lf 97318121824421) (lf 108862791794726) (lf 97318121824421) (lf 97318121824421)) (lf 14027432137) (lf 3178821) (lf 1157532865769537548)) (node (node (lf 3288719401) (lf 909824992672825386) (lf 3288719401) (lf 3288719401)) (lf 761937) (lf 9298113862040845713436) (lf 1157532867514368038)) (node (lf 8389107765) (lf 132507191861423) (lf 9372080991117006307372) (lf 1157562559563251828))))) (node (node (node (node (node (lf 1613961) (lf 9076437670186895654920) (lf 1613961) (lf 1613961)) (lf 12685107373) (lf 1144046262788145326) (lf 9150485876150976970798)) (node (node (lf 10330573028833030774792) (lf 11409719338) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 128106595131529) (lf 2105473) (lf 8855365009061525962828)) (node (node (lf 128105521160359) (lf 137450094542886) (lf 128105521160359) (lf 128105521160359)) (lf 745559) (lf 3342661) (lf 1157559254048997388)) (node (node (lf 11879702697) (lf 891820490304831556) (lf 11879702697) (lf 11879702697)) (lf 1827025) (lf 9372080983420424912926) (lf 1157559255793827878))) (node (node (node (lf 13490069641) (lf 78074720927756) (lf 13490069641) (lf 13490069641)) (lf 12819226783) (lf 2007219) (lf 7822338320538517733428)) (node (node (lf 103914386186389) (lf 107764086112324) (lf 103914386186389) (lf 103914386186389)) (lf 42336231399437) (lf 3178761) (lf 9150666037728258162766)) (node (node (lf 1417261) (lf 16376021108) (lf 1417261) (lf 1417261)) (lf 135254427492550) (lf 3318163) (lf 141298653888554)) (node (node (lf 103915996995749) (lf 1108016362163191918) (lf 103915996995749) (lf 103915996995749)) (lf 909383) (lf 9297996775047603634216) (lf 108863597584454))) (node (node (node (lf 13758734477) (lf 137448349712396) (lf 13758734477) (lf 13758734477)) (lf 1613893) (lf 16712130775) (lf 9372026953419035902006)) (node (node (lf 1319069) (lf 1108019658684809332) (lf 1319069) (lf 1319069)) (lf 8707854109071898083468) (lf 3490077) (lf 9298239996915272777818)) (node (node (lf 6936768500368374268044) (lf 137452242026566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 121510733373595) (lf 3408249) (lf 17248878696)) (node (lf 8120639543) (lf 136355549880520) (lf 9298239969427482083368) (lf 1157560357318737988))) (node (node (node (lf 82209907429036952849072136) (lf 107761669537806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 14362984647) (lf 68727731871803) (lf 7600977402648716738632)) (node (node (lf 100617059377319) (lf 11946721316) (lf 100617059377319) (lf 100617059377319)) (lf 8781650092566125297806) (lf 3260715) (lf 1157554855733985288)) (node (node (lf 131403384971431) (lf 891810593760657444) (lf 131403384971431) (lf 131403384971431)) (lf 16980353229) (lf 9371864802941729341456) (lf 1157536165915082788)) (node (lf 1414197357364871227) (lf 131957301805228) (lf 8855364991469339918380) (lf 1157559260223012968)))) (node (node (node (node (lf 1351829) (lf 11946491912) (lf 1351829) (lf 1351829)) (lf 12685058205) (lf 62129856946225) (lf 8855364992568851546158)) (node (node (lf 7969822190145161560200) (lf 13557203018) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8560262142083443753096) (lf 2105599) (lf 9298113888429124780108)) (node (node (lf 8560118009301034123428) (lf 111062083518506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 134704738771141) (lf 3539273) (lf 1157516373229092878)) (node (node (lf 11879686289) (lf 1126007670928523332) (lf 11879686289) (lf 11879686289)) (lf 2105565) (lf 8855220874082240544808) (lf 141299190939690))) (node (node (node (lf 110512261243017) (lf 90169349013516) (lf 110512261243017) (lf 110512261243017)) (lf 96718788214909369626001440) (lf 137455464251570) (lf 9298140896832749518900)) (node (node (lf 8117414157133615890572) (lf 129754318667884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 114912724082885) (lf 3244301) (lf 9298140914424935563348)) (node (node (lf 59926403915789) (lf 111063828348996) (lf 59926403915789) (lf 59926403915789)) (lf 8120901717) (lf 3244397) (lf 141303083073644)) (node (node (lf 9002857885867424759972) (lf 9076843030437243453514) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 581671) (lf 8043681228427855724584) (lf 141303083319404))) (node (node (node (lf 25840603766799) (lf 1071954577245192204) (lf 25840603766799) (lf 25840603766799)) (lf 178126521466949) (lf 1144050661371592886) (lf 8855337977568157040698)) (node (node (lf 1315079681447624741) (lf 11409768490) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 61028197556239) (lf 3227941) (lf 9372063014101892137072)) (node (node (lf 1433647) (lf 134153975529546) (lf 1433647) (lf 1433647)) (lf 1126021967399051418) (lf 3506553) (lf 17248977012)) (node (lf 8120639513) (lf 1117024664621220008) (lf 9372080988917983051816) (lf 1157554859894734918))) (node (node (node (lf 7674638256168252850316) (lf 130851414065166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 57729259986953) (lf 16980598971) (lf 8855365006862502707272)) (node (node (lf 12215238823) (lf 127554355527716) (lf 12215238823) (lf 12215238823)) (lf 7583965257) (lf 3391797) (lf 10805673996)) (node (node (lf 131404458746023) (lf 9076563787469136674854) (lf 131404458746023) (lf 131404458746023)) (lf 14967070879) (lf 9371765728147973521432) (lf 1157559255659610148)) (node (lf 105015911276715) (lf 8523751535) (lf 9371909854331165917228) (lf 1157559260491448428)))) (node (node (node (node (lf 1122313) (lf 9076545756577952743432) (lf 1122313) (lf 1122313)) (lf 4228341807) (lf 111225898279994892218925104) (lf 9371900848231422787630)) (node (node (lf 120409073901723) (lf 16375775348) (lf 120409073901723) (lf 120409073901723)) (lf 181425459019851) (lf 3252619) (lf 9150566957436944203852)) (node (node (lf 163830319906859) (lf 135251339690026) (lf 163830319906859) (lf 163830319906859)) (lf 1098999269854716052) (lf 3260747) (lf 1157552657113350158)) (node (node (lf 12282405043) (lf 1098987172675878982) (lf 12282405043) (lf 12282405043)) (lf 1777825) (lf 7379517376979811090472) (lf 1157552658992398378))) (node (node (node (lf 42334217707533) (lf 107761535320076) (lf 42334217707533) (lf 42334217707533)) (lf 1548473) (lf 66528305913909) (lf 8855337975369133785142)) (node (node (lf 999887088878043278) (lf 1062957274131955780) (lf 999887088878043278) (lf 999887088878043278)) (lf 130306960629963) (lf 3211535) (lf 9298276022413756923988)) (node (node (lf 95119232770189) (lf 134153572876356) (lf 95119232770189) (lf 95119232770189)) (lf 14564384969) (lf 3408241) (lf 141304022597754)) (node (node (lf 101717107957927) (lf 9224480033421971603530) (lf 101717107957927) (lf 101717107957927)) (lf 7584161833) (lf 9150512894450206359592) (lf 141303620190324))) (node (node (node (lf 113811198713999) (lf 9076680866765797359628) (lf 113811198713999) (lf 113811198713999)) (lf 14295867589) (lf 113643749955257345633878072) (lf 9298122885732774887482)) (node (node (lf 99517413531813) (lf 13557252170) (lf 99517413531813) (lf 99517413531813)) (lf 122609439695047) (lf 3211559) (lf 141302814277665)) (node (node (lf 61026049810447) (lf 135255500439656) (lf 61026049810447) (lf 61026049810447)) (lf 8389369933) (lf 3244411) (lf 141298385502246)) (node (lf 16711622839) (lf 62129722466349) (lf 9297969755648862617644) (lf 1157562556476244038))) (node (node (node (lf 117108525703317) (lf 9076707889463073259534) (lf 117108525703317) (lf 117108525703317)) (lf 114912455614661) (lf 114852675792886373586534460) (lf 8855419050058031251528)) (node (node (lf 57727112224777) (lf 137449960325156) (lf 57727112224777) (lf 57727112224777)) (lf 14027448521) (lf 3473729) (lf 1157518572118163468)) (node (node (lf 8781505959783715651726) (lf 9076843010646034153510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 17114587343) (lf 9372080980121890029592) (lf 765703206922960934)) (node (lf 138001260044443) (lf 62129856700463) (lf 9372026947921477763116) (lf 1157560360137310318)))) (node (node (node (node (lf 40134926082057) (lf 9076680864566774104072) (lf 40134926082057) (lf 40134926082057)) (lf 17114325179) (lf 9445818464106941382832) (lf 9298239972726016966702)) (node (node (lf 119859250970779) (lf 130852219682926) (lf 119859250970779) (lf 119859250970779)) (lf 14631420107) (lf 3449251) (lf 9372026965513663807564)) (node (node (lf 102266259734699) (lf 13557448778) (lf 102266259734699) (lf 102266259734699)) (lf 135804250415303) (lf 3162451) (lf 1157562552718147598)) (node (node (lf 1482805) (lf 1071984266609279080) (lf 1482805) (lf 1482805)) (lf 974953) (lf 7379535391378320605224) (lf 1157560355573907498))) (node (node (node (lf 13758505101) (lf 129751768203276) (lf 13758505101) (lf 13758505101)) (lf 2105529) (lf 8523817079) (lf 9371873831031705026614)) (node (node (lf 270365) (lf 1071984264596013160) (lf 270365) (lf 270365)) (lf 130306960629901) (lf 3408153) (lf 9150666042126304673878)) (node (node (lf 130303739125901) (lf 127556637229126) (lf 130303739125901) (lf 130303739125901)) (lf 1794139) (lf 3506545) (lf 1458337)) (node (lf 855785096552530086) (lf 66528037642281) (lf 9150566937645734903848) (lf 1157552660737228868))) (node (node (node (lf 113261375783055) (lf 9933275150) (lf 113261375783055) (lf 113261375783055)) (lf 1468220762757857351) (lf 9445854497302812229816) (lf 9150666026733141884986)) (node (node (lf 98967590600869) (lf 16375824500) (lf 98967590600869) (lf 98967590600869)) (lf 131405532717199) (lf 3522857) (lf 1157518571849728008)) (node (node (lf 97318524477583) (lf 135255903092846) (lf 97318524477583) (lf 97318524477583)) (lf 16980353243) (lf 3506557) (lf 1157518573728776228)) (node (lf 16711622825) (lf 1639378441399271468) (lf 8043699245025388494892) (lf 1157560357721391178))) (node (node (node (lf 117110136348821) (lf 9224480000436622770190) (lf 117110136348821) (lf 117110136348821)) (lf 128107132035271) (lf 69827243663455) (lf 9298239987019668127816)) (node (node (lf 101716168335525) (lf 111061815083046) (lf 101716168335525) (lf 101716168335525)) (lf 14027432081) (lf 3195205) (lf 1157533965281181708)) (node (node (lf 7583703085) (lf 1044932981494186026) (lf 7583703085) (lf 7583703085)) (lf 729169) (lf 9372026939125384740892) (lf 1157533967026012198)) (node (lf 4094009373) (lf 140203773255855) (lf 7822230230848925761582) (lf 1157562559697469558))))))
set_option maxRecDepth 524288 in
private def p17097 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x125432384930c9200d431d83bd0e59092624784950c8e124c32480350c760ef403a84910c9609242cf85d904a20f543f14249891e190401a8251071e0e6403a848f0922192c24a8647006a18ec124863d058e124c32483bd0fc60f5402385d884a3125424983c684930f4c12487c0806b01d424784930c92125432384910c96094431e83d3006a190421984a389721fba035c493092208fc11d843b084e004400981ac806b123c24a86470922192c128863d07a601ac00b80750732090c12084a309b601cc3818565006a01f42bc44db8012128e24784950c8e124432582510c7a0f4c03a872e84a3128c03a82510fde01d425cc4270f5d094603a848f09261924248864b07320e541c7843108661904128831900120b1a251c075091e125432384910c960e641c783d50bb2094c23bc047058d028e248848f0c96080c1ac80c30926192424384570146151a035c075091e124c32484950c8e12443258399072a090411f806b07620efc2ce84770dce0a3c08983d507a6176431e80d704a2189421d84350dd511de24784950c8e124c324806b077e00a42ce406b80ea123c24a86470922192c1cc838f00d60f541e985d90c7a136c23b84a3058e00c402280490aca15e4061818306b2080c20984b90147127426280a289b7123c2498649072a08fc0e7855f0a7a15ba23bc48f09261924320832f0922192c21984950c8e01ac1e9863d07aa176403a8487048208ec22b8549093e12ec23b86e513f61bac2b281830876104c0a684d981ae0f2223bc48f09261924320832f0922192c219848708ae153425084db0a92127c25d84950c8e01ac1e9863d07aa176403a8399071e090411d855b08260b1c0a68287019a1f9c07d843b01ae1672209c031008a1594061847680d701d424784930c92125432384910c96121c37387e305060a1c2ad806b0a72127c2a4855f08261904219832f08ad104e24784930c9201d4373855f0fc60a0c14384950c8e156c0358539093e13643e78413066615bc017859d075e03e2284c24d09fa14222afc1cd039e1674017856e882701d437387e305060a1c24784950c8e156c0358539093e152426086d909261924248864b090e0e541c78457086210d418c8625010e01e42b7406b80ea123c24a8647090e0e641c78389082e104c17682eb05e60fb431e863f0aca0b1c03582e88ab706040c1859d005a1592263c395047e14f2251c075091e125432384910c96094431e83d30dce0a1c3f1447785e601a203ac48f0926192424a8491072a0e3c1c483e300ea0cb419783310c86190431d8251062608b6211832480eb124424784930c92192c5008075086610d4320862500f201fc2b7857901820d64101822d093a1314050422d891e124c32481cf018212fc042407593ea0f4424784930c92125432384910c96121c1cc8243048201d42bc80bf06b2080c4ff8477045a07340e7855b0abe16742b7849d094614dc2638417014a0bbc17980310c761594017807280eb280424a849107c60f944fa83d1091e124c3248647090e280c22b85470a92153c24e849f0946156c29c84c300ea15bc0608089002e27ec2b2835583060bcc20b40758922123c325848700ee01d4320862506aa07f423b4a03839e072c2b780750c49280624a849107c60f94247838f048608ec5008a030af201240574a0393ea0f4424784930c92125432384910c96121c1ca8243047e0d64101847713fe156c11681cd039e12742ce856f0a6e023c20b802f05de18ea500c48f09261924248864b072a0e3c2188433062e19024ffc20306b2115c23b854713fb15742ad49fb8732090c120804500e527e624989f7892a0f224f2c4d309ab149c28240cf8ed21efc06784d513ca093a4fac48f0926192424a83b30c8d27ce3f589f1868a1f624f7c73508a21cb24f6c7990e0604a43b549eb892a12441f249e9872a090c11f808a8f1f07cc0ce478d892a123c200455387320e540068001051d129e2a984a68eef125424883e289df063406b810c84030e242478200834713bc0d146fd818e082410c82448df706140a54421892a0c04210451d8df61bf412244ed892a10821abc427062d0ab6077810c8403100c174413184020d5c1ec8131055a13b4294851c8ee71dcc3ba82448e4f032429e839504891c9606b820d035d1c463c7878d04891afe3bb8779048915863928727048914f6064808c89e3158427841f583ea049227bc48d082a08bc29d853d09ed155e2a185568d531384296c5530a59169624a8491091e1aac1fa86a88b4705540ac87108b3f090411d8013001a0532272c495092616942cf83bd0b45125e24b84e489d7125424986be8937126c27549e789d6092c4f2c49b0a0d12de2aa84b68c8b125424983c10786191235fc3c107861afa28ac5430a29278e1d187e493c3126c26a49d5892a12444ea49df81aa277626584e08a3f13f428f49d9892a12444ec49db806e1c0a291c5350a45276609c83e493af09ec1e349d5856a0f8a4e9c395071e003c00983188997154c26544ad8aa612b24e8c06b00bd273e28c8296939b0a9414a89cb938a092a4e4c4e90a33149c28c40f58ede03d43f349c7852a093c4e2c51109fb154c27e49c3854a093a272c4e5023127062a184e4937f0f5c1ec86c689af155426b49bd892a123c0b384029377090411f80e7021d) (q (ReplayFast.packedGroup 6 0x125424784910da2124c367823f0476002c004800d035a110431944db89b61f4a2aec1b3082e18ca2adc495091e100a100c495091e0e64100840680ff1ad403f86328a77124424784950da2124c3678433086a1ad403c86328a1f055c3c24505848208fc11d823500021c9a26fc77f0f2605543e844db8dd609b43e2449f8782136a24cc495091e05c420143318f9a1f6416587e48623125424882a107c5020618880810f7a09bc3df42758fce0e843e940cf892a123c06783bd04e9033e24a848f09be1a02052c3bf066101ae04480cf0149007e0358003003d0c4604082710621007e24a8493003e0f241e380f104d21ddc24c41a3892a124424781a3093e1b42209c241047605340d184128933109c01987af0f460aac24c86f900161d8224cc033092a1244247850f06160934282849909a6034421387af07ae0f64368450f8926124421d81ab0f5e0aac00486f8803f00cc3bb84c7003d09d61e185c8803f090411f801f001e044a00fc399072a0a3c2498491091e09d428783d30da61a142bb85cf077a007a287c399072a0a3c249848f0fc61f04373827109be1a0a285c7c7054a1f7a26fc3bf0b61136e00e86e4897b124424784930da612543688399072a0a3c34283bd00361b92251c4430d8112862498491091e1b4c22186c2893f0f5c2fe44138922123c24a86d10732090c120823b00e605342b685fd006e0f5c38141a3892a123c0d1431184da1f3213ac49509260f3c24786cf0aea172434083c3003f007c37241a387a60f642fb40fb892a124c1cc839505160f1a035c31100d502463ee83450ff901a624a849302120f22019c27503461ddc24784910d4a125434f8493071e090c120823b012201a40a685e507aa1c0c3738003015e15ec0198567004a009c1e74069812209d41d881a30eee124c24786a309221a9424a869f090e0e54121823f0062000400480fb0dce1b5404783d50ae2179419981cf007a115c2b3855103060bcc03484a509790246249848f0d460244004800d09221a94209862b0883070420bc4350e65104e11d81a3047e0bbe0d684270365024600b823f0482068c24782ef0b6604343bb84910d4a125434f8399071e090c11d814d00e617942b383d513da1c0c01980650af61c640568165023e024402d42ef892603c44fb827583461ddc249848f0d46125434f8241047609d40a682ef0b660efc2a98001007a19b4372801d0acd0cc600c86e485df068c3bb8275047609040a6823f0002044a13ac1a30eee123c24986a309221a9424a869f048208fc2f283d50fc60ef41df866d0b6600a408941a38016068a0e0c49309220e541c783150875068e249848f0d46125434f81a3077e16cc06c848f09261a8c24a869f03460ef433683bf0b6607042b3877709221a941c78243047617941ea8703006615ec00780ae83830e641218241005a01ca0d1c1a3092612541e4848f0382036c3154249892a124c08183c883831ddc249848f0d46124435284350946124c24786a30346125411f82350492109c21183c90206070401a84410f7109260d18493091e1a8c24886a5086a08ec3bb8241092a1a7c1ea85e502961c1c24a8493091e0e6412182410792042c08180730dd61e1c2b383a900ca1fd438e816b0805068e3bb848f09221a943f181a30fce11cc3f5842d0f59068e21387ac82ff092c0a2c9e501a103ee249848f0d461244352823f047610c421a84330c561a440d9807f00f215ec2b880bf06b2080c0528333039e0224067c4c50aba12fa051c4a10a75021e00581b281031b8c370826b0dc901de0a283e480eb004c00381128083090411f810f000a044201ac48f092a191c01a863b05de124c32483bd0922192c02085d907aa121c0bf84170a72127c26080770ade073c06083310109010624780cf0492125432384930c9200d431d83bd00ea1244325823f0476010421a8625010e18f41e987e3014602040d940a3892a124c06b83ce810f123c249864900ee15bc0e780c1006a18ec19884950c8e028c07d80450aca060c20984bb093e130404340fb8146123c24986490922192c02084350c4a01dc2b781cf092a191c01a863b077a0cc4177807507320e3c120823b058e053412380cd01ae09d42ce850f030203ec25284de8083123c249864900ee15bc0e780cf092a191c01a863b077a0cc417780750922192c2438399071e1fbc22b83d30a9a18f4250850b014609d40208247058d028e24780770ade00d431d8017003627ec2b240778492123c24a86470926192401a863b077a0cc403a84910c96121c120823b0ab6136c4f4807900ee18942bc81fd0396115c0518547029a127406681a289b7092424784930c921244325843509b618922adc0cf0492123c24a86470926192403a84910c960e541c78243047e17641ea87ef086a189403c8319000e023a067c495092600d41e380ce89b701e44f440418062123c24a86470926192401a863b077a0cc41778487039e115c2a4849f0146030425d8579008215940c18068814700c424784950c8e124c32480350c760ef419884910c96121c4ff80a307a61594022863c819f10c4124830b091e125432384930c9200d431d83bd066201d4248864b07320e3c3f183d507a6176431e84db058e00c402280490aca15e405181cd0396167431280d7019d136e1248311091e) (ReplayFast.packedGroup 6 0xe2411f823b046a04340b280ef00b6017c0e180b905b607cc161808b023d00d60508491091e124c36980db13a6080a00cc48f09220e641208243006201cc2b68043097a0ec403c82f30306030c014804d090e0e3c25d853900ce0d5400c83d10b9e0b1c352803501b2104a017c02f0063010c0058009006100be02180a10922123c120823b005e00140018147045a17f43b7870702521e72017c491091e12541218399048208ec039856d005e00d41f1814a806b123c24886a50bfa00dc01a402f873209041218073008600a42488495072a0e3c11d823505860b1c01782db00be1e340ba8263051e0924042402f891e12441cc802f00870284248848f09261b4c1218399072a090411f823b000e0034009801100e606cc047856d0c6a15dc39986dd086e006c02186b880a70044396404384aa1a12015c165024900a6248848f09261b4c03c8241047e00a4021802b00a601fc38b83bd077e1a142e7827d022501fe24a849313ad01be0a2824c80a700ac38980a100a61c72035c14705860faa015c02904860e5411f806f00560a0c046848f09220e641208243005201bc015828300e215b413d804301420e541c78389047e08ec11a857700d60c4c00c807f0b9e06bc086842b01760c942c381ab009e192c073862280ff123c2488635008600a4037802b050609ec01883990482090c038856d0142124c36986b9086e1bac03280090e0d00c6050822d0e6500ae018806f008600a4248848f09261b4c03c82430712090411f823500560efc2e78113005a15b405d8587009e014431186ab1376098406e402b80de12442478243072a08fc015857700060232015c491091e124c3698333014a005c015807e814b010c248848f09261b4c03c82430732090411f80710226029203fc491091e124c36981cf0dae01e424386e50112095c26185290a9e14fc22a83a5082901be03780790922123c24986d30d0a0ef412886e500061cb2037c491091e1a141218399072a090411f801700e215b400d808d0aed01ae37080a10dd6014e248848f072a0e3c189830d0d71010e0078491091e090c1cc8241008615b40028070808700140058042805f1254249839505161a141e380808053123c24883990482090c01480710ada00bc008800f01f601fa017c02f091e12441cc8241048600a4038856d00871bb436e80650e1900be0048029014212442478399072a0034005828b045a136c34240298922123c24986d300f200a401740318142124424784930da615942158728805f124424784930da6071c0d181c70632123c24880310ada030c00b80430a52130c24986d300a6173c017857706660222029c0f113f1010e2478491006215b40e383190056095c00b84930da601e424384dd0a7e10541f6805301c204242e781cd01f100c601381c68057005c248848f09261b4c03c8243073209041bf837d05e60bb42b686a500de00b40158045008600c42e785770bfa16040e681ff00d50c661cc8395038e001c144425780f2124424781810306173c016856c80a70e641c48241046a014a116c0a10922123c24986d3072a0e3c11f823b03660c64101c635086e1ae20e3c2510e8d014e17481790922123c35580790c460fdc248848f0d561254311840700a61c6a050c0a1072a0e2411640a1884e108c248848f047e08d405040a58ada02942e74029877a0efc34280290b9d068e0e681cf0b9e00bc2bb40a18386028206ec64b089e06aa050c1ab0c9501fe03c8491091e0e641ca8241047e044c14685cf093e1a1203dc12b0ed100d624a8491014200ca00fc01f006a08fc11a84270ab9007e2118395003e01e41c48325035601fc1ea807a80ff124c24785fb0bde110c3a9407b803e27ac3a4401f83460e641c7807f003e01ec00882c3072a0e2406e822d04cd03761c48243046a0b6c14c80bb013501fe03f80dd002607020d5c4a10ea501fe03f84270926124411f823b035a10ec12b81c08347109c3ac40bf8922123c23840ad894a1322049c0790926123c33283bf0b5101fe120823b011501f6192826480f31254247838f048608ec22080790afe02bc001807f088201f4049870680fb1104247849500f215fc11d838f048602bc03dc493092201ec03e843a812702fc247849507320904121844100e615ac03f838f047601e42bf80ad015e0e5437580650e3a131c2ba801b0d020044161828b05b60a7c049805c80ff08ec220838f0486123c24a80790afe02bc24886d109261b3c219843500fd02fe247849507320904121844100e615ac05f8777071e110411d8243091e125403c857f015e0904007814c817f00cc22084950922123c2fb83eb0346276a050c3eb03461c0a045c777029902160a383e480f301e424e84c5091e125424886d104060d6405f80a080f3123c24a80bf09261b3c25f80790aea0ccc0e7808480f3123c24a85670c66151c24986cf072a090c11f8235011614ec03c874f0d6a06ac1978453038e157a229c243047e0e54045853b046a123c24984950d9e121c229843d0386128c01a4567891e124c24a86cf097e159c2ba89e9048208fc11d823500061c9a2b3c1cb017e0ccc042456593de1cca035c0c100d5157e01a855d8846070a251c48f09261254367839507121d4c19284a28883002424784950016124436884930d9e08fc11d855d084e))) (q (q (ReplayFast.packedGroup 6 0x52a2a7c18b0839152e13483ca8a93018402e818900e5151e10681850489139e096811689830eac2604439861a10e2088c27d022113060c084e70982002c007842d1152151c4538341022e04b4415454785520a94424454183221072287c2f904c513be08180ea89cf0e7c0a781810a1e03ac08184e6898f04b401d44c18026060225fc5410a3512ce07384da892f075c22f447b85aa09fe13f826288eb125c267434189d20c6626a8519049611ec149430387560e7c4b84181830213ba117c339064906061d28547075606044a0812b084a24b4152822f0a02093c186894285d705840fec10501d5060628784c10a8e0c0c1d8812b097e12f414a829306820b241318269030212cc49a4181825612f414982c909b606d4230822f099e034406a80f101d6053c08b84e10a5a0f741ef840903020bac0fe8319005e10d423a44bf854a0aa42a388370012222a181c31d0256131c25f892d0606250225fc4c7063604ac25f8266898f0a9418e812b098e24b22a3c50f0982151c21683ab123a04ac13d8263097f0b2425f4547855210b40068011105515161d289008a87092c01d84a90a0d150624d81168a7709dc131453984f6098a29bc0f301a114d60ab81168a5f0b1412c452b87560e944b94303845e1404181824e8a5309ec13245278672117a23ac47513fa14da287c3ad09150c161278305052914360a9811689f70a3c1c38324816703bc07580b309f3074c0e144f582c203f407544f3855213c6032803a89df10b447344eb81ee0342273c42d1241137e07880d0898313041cf89548967092c28085071382278425944c189820e7c1d5893e89830e7c26f88ef0256130449844df91de04ac25e84df055208bc14984cf0592034413180f104fa03ac2168819029e05c44398065022e00ec272c4a309d1137e006883c89bb05c407544c1854a130411782c90a02098c134824a845f270428a849f022e0a4c1ee814f045d136e07780ed029e03c4222447b84d20b241314445822e27740684319880a10040a7847b022e111418c84e68993134c27484b2898f0c6c13382c9060e131625e82968987272c14944c182560a9425fc293097b144428d84cb0977126c259c0d1022e12c6078814f01d512be09682a907bd12361548292891710b447c4355837e0d52244c1bf09bd11562458454882312342084475891211d2255c5290a1912a627984b2894b13cc25544a38a4e12c2250c5350a81127e2a1852e893b150c25744858aaa12a21c0c52b070102c605e80b08037081c00d448383b213ba23cc1d90e4911a602185a480e7032c039406d819601b2038c0cb00e102ae06380aa8177031405d40b9818a02e220fc495083d107624a841c88cf123c242445f8926117a05bc0c5016d115e247848288a7124423c4443837e1e4a117c409059210120f3c22f03ce13c427a4441845e13ec27c443b85c2099a219c2a5049503ee03480fa837f1d0c1d381be882b0ebc3c244138fa20fee1ce87cc87ef07cc09243c388561d021bfc289000e0a320dfc1bf0e950df609f812286bb11f43dc435982ca03ba190c165033603ba101c3c109c902be1908203015d06fe4de8359085606fa191c30d049906fe249848f072a0e2411f8235037e0c8a1acc9bd06b21dfc1d5878886b30ebc1d687d486470c8c22743558f261e5c1358790823f125408f835507860efc3374355892a124c35383c10ce10cbe2198616863314d42a242fd8a6a15620e3c493091e1e043c4878b08fa01e431083bf0b29068e24981a2823f1254249811e81f303e417e87d08347068c0e38591077a162a168c5bf077a16ba12bc25702a605643cd42578a1e1de2061c4930186095a07cc2cf05a21f2a061c49301f213ac06142fd859a1f6a12bc0f90cea0efc2d642558926123c03c86cb077e170a121c495092201e436384650cb508b608e83e4828b033c1fa82430459038e067814501c61d5a121c3f508c602943ad40af8922123c05780a10cb2118c32b40af8922123c0578654845b125424986770d8a0f0c2de41a3892a124c0d142038e860c743a940f9892a03e20ffc2c9029e101a0e6c0cf092a124c052846509ca197c1e1864e814b125424984910149038e24a849101c60fd42e384630b7903e62dc84eb0ce5033e249848f00f2033c07c83c10d05071e1df83c10c0d06ae248848f0b2a164c231858c834718742c783c30c09051624a8493028a191431b83bf0c71051624a84930b32166c1de8596823f16d42db83bd0b5503e6249848f019e173206ec12707c9030e1de85ba815f1aec23286bc814b1b342e383c30cfd028623484670031023e3f682cb0f9d023624880330ca6118c328408b891e006430d84670c0502262e983f30ba1019e37a812d0f05010e1fd83f700f100de34c869507aa177a01ac2bd07c500c617e835d073500be24684148053031c057401b823a1bea00cc0190006006402180a10e6600141164019891e12441cc8241048600c4039856d0186124c3698395047e02342bb81cf066600642a584c100521a1400d80888053123c2488243047e0e5404685770732090401880730ada010c25e8493092a0f24247849107320904121803100e615b4021823f072a02342bb84bd051600a424986d3090e0ccc0e783b10032152c2a48455087a115c0178035073209041218073071e) (ReplayFast.packedGroup 6 0xd40a784950922123c0bb839f08021ddc3ef83e5059215e61508127097f12fc14940938af2024a156c035092a123c120823502ea05cc170840084ab02bc2a982ac8127024c05082548af700d4116c495092208b22bcc495092612442bc80a108c6198433183bf0b4d15e624882430ad60efc2e084650b4115ae24984910d92119432e4565848208d407681748abb0ec40bb839f07461e7c4de878880ef125424880768a4702bc24a8491073215aa1f5c4950922090411d83eb002600340a345038b021e6a26fc491091e193433e84650cf509d61cf83a10fa906663f2826b0fa1038e24a848f048208d40ba817305be1002057c0af0aba038c1d0874281c71f341d580e2815f27541fd80af0f860e9406bc1590f8d02be1fd80af0862275424a8493072a0e3c06b8269078e05dc21583130f5a0ee41da830d0d61035e24a849101ae0f920bbc1990fd20e943f240d7892212541f182bb024e00d41fd89d507320e541c48241047608d406b817702ea051c16d824904c6099c147810101da113419240d7892212541f1803507f602bc1ca838913b209d416d816504c6099c192843d01ae0fe61fc839d07521e021fcc9e30f0909d61508241046a09d40bc876d07f2092c1cf85070fca278426f89f887f7125424782d908010fe64de87f708561ed206bc241047e27e414180d7021909d624a8493048208d41f6839d074a05e407180d7078d038e3f4842b0f59035e1508493091e27e407880e701ae113c18d8261053e0cfc12585030a460fc206bc17f0ee102be4ea8035092a124c2488241046a0fe405787c501ae09d416c82db0fea05dc4ec839d0fce27e41f183e5078e03c4150812704d2038a13ac3f9015e157413a40d787f202bc06b8267072a0e24192842b0f6d035e1fc80af0f1a1fd42ae83fa815f275401a84950922090411f823b046a27ac1f1842708460aec057878d0aca06fc0a38175001e070406b81c301d915960578491092a0f8c15d801f0aca11f43c6874a8acb108c21387b8815f124424a83e30576108c21380af037e0b6423cc01f08a30d743a540af806a090411a80af05b20b6c0bb40af892212541f1829908c208ec11a842703f2108c1ca8389015d0fe61fc8425084e1eea1fcc7fd07f210a43fd43f9892a123c1d287f508020b641d587d2817f00d424a8491045a02fa1f8c30d06110cbe1ce83a90fd609243c542ad892a12441cc8395071e0b0c035857b07d506ae4e784e883330e7c1ce87f68223028408c40358aca011c01a408b8026051a023c3f907e201e201ac047006a022c075809180fe01d6120823f00e9011e02385650122056408887c682b310ac3d1411188fa1f2421687a28123022c07580ef008e125424883e50926123c11f82350032188404881110f8a109c0e14111886210d4300819708f10246249848f0c420064215842308f205643e2408b808e124424a83e30926123c1ca838f0356006431082ad0116108c1978035091e0e3c1c482b500fe0d3430d89f300fe124c247862100f2090411f80908117124c24781ab0c4201e40238035048208fc04587c700fe02443f4408b855a124c24781ab0c4201e40238491092a0f8c01a8241047e15e415a807f01161eb4048c3bf077a165408886088117123c1c78389084e0d3430d80910926123c3108019086a114430087eb0332022a2bcc493091e188400c8395071e1e8c213832f8f8a0c4c19741ab83560ab621482ad0ac9157e1d287fa855b0ea41d28788838f07dc09241ab8aca06ac1d4878a835715940d5842b08fa0ea43c441ab808e1594248849507c60e3c1c487bb07de187c23186190f460ad41a641a3861a1cca0acc4350c01011e0238740828b0ea43bd413984ca03d6226855e81c705fc3b74047892212541f180470af2091c2b283e5006a0e641ca842b085a15fc14c82db034604e409283f70336066407781ab13f203d4071828f0006071a071c0e302b21e040a2878a81c71c7c0718716838f1d5c0ac870c835703bc24a8493048208fc08782ad05060f1a07ac38f048e0e541898493092227e40e380f5061a184c30a84350bfd03d63fe80f50355068e01a80470afe0b6c248849507c6091c1ca82bb0aca0f941cc82410476051c00780d9000a27e4075828f0b0e068c3964587848208fc11d82350b46055435f45818f4211f43cf457f848e011c1c48395006a098c2168491092a0f8c15d83e507320e3c120823b053e0d3c1fb81470af7036400289f9051d011e123849509220f941f18399071e011c16141ad847e08ec0d681c08af3109c3a045758e6e11f439a45658ab61d2a2afc39507120c9201ac55b0aca1f4420a81bf092a157c24882410476092401a80848acb157c2b283990ab60e2417181bf048208ec2ba85790492051c04483a708861d9409486fe8af30e9c1d4877e8aef0b3c165871482ab055c0aa870e8aeb0ea401a83a70efd00d624a855f092200d407d4089892a123c044457187421f422b7c42b03f115b606e81168ad70e3c2b3c2c307c501ae24a849107320e3c120823b00d5022602180890ba9010e0218495091e179c1fa85ea8acb15742afc55b07f61f441d087e487f70e9c1fd455d93aa06fc24a849309220e641ca824104760f1c1f283e307920a2c15d810b028d15661d787cc88cf00cc231829487ff0ffc23345558426)) (q (ReplayFast.packedGroup 6 0x1e0c03482a90dea124c24a83c9046a08fc11d8241037e1afc031810b07320f1c1ca82ac80d3010c3bf8495046a08fc11d8241037e1afc2478069029e101c1d3878480d31d1425f82cb0621018e01a8783092a124c1e38269079203c4120823f0eba0434095828704ae1df2021c78d037e08ec12080350492052424a849307921d141948043011e018c0ff812b09660222031c04301f200d43a2808f092a124c1e3826900d2092419483c901e21ba43b6871b0256034426d84cd01ce1214010806300bd010e24a849304920ca43a281bf0476090401a8149079203c424880430fda1db409585e70bd203441e9825080871d14194803500860e9c3e7404381f6091c1248493092a0f2407881bf0086133c1d3876502560342021c23b048200d40a48491091e270428a8293052e0aa4151833f026207840508471019e010c08b4131823604640bd8469025604c2194c1bf08860e9c3cd43118f1a1e12178c3af0885011e188874505e20e641c482e3065212241d780470f090ca624a849102ee1842188c745092a123c164840706221dfc1d487d086230b2c20a42f1806a1f3c01a83af0f0505de25f83d30c1d055601a8176820304540aa8100858700d43f8812d0e110af609584da855b0034145427d83c202840464273847e08ec12082350ac1023624880330d3211940464037892a124401b426f8bae0f5c318426b848208fc11d823504d60aa428e82a504d700d43e082a70e0509760958257854a05fa128c2930a32134a116c6f301ee1b6a101c00d0e0107fe3b382cb0ec907e626a824c839b0eac3f4407b806a01ec3f141778fe204ac3b8411187da05da087c07907a60062061c2c7053901f61d080c3092a123c20080c307320e24172849900f9030e1d080c280ef0a9424a84910cd20f54335406b892a123c1cc838900d601dc20082e509320e8403ec3a30efd01de1ce857100d701f403583b1021e10ac03b410f80d61eec03ec269072a0e24214807c8203095c38d40dd885a1eba067c035048208fc11d82350fe61dcc09587a0817f27b405f875f025a1bca05fc12b025e1bda057c03507320e3c056c259014b0034162406b80d60ed424a849309220ee43664093815a0e02042c4610b2101ae1da807908c2118c24a8493071e0e241dc834d0d89014e0888495091e045c0ff82968083109c0fc4035892a12441cc838f006a02bc020826901ba014c3ec806b010a1f841f183e5027e0474161827d019e02940e6846504050216029858680d702bc029879501ba1f642bf842b0f55014e0298085020201ac17083ed0592096c06e8041015e00d40a783d1092a1244188810f0f2e1c5c4ec89bd09be024c14987690f0202fc28985110fd612dc265834500aa0bc411684110a7e12ac2b3824704e60f940938536845b00d41168242821f014c02084950926090411f823b046a15741dc83b50776171408789d90115043e029806b01ba090411f823b046a043c4de808b88561c4203bc58b0fd5014e0428053020101ae035807707d60af424a8491048208ec04583e480ef02141cc8101015e0e241738077006901ae01a808500d60e6408080af07120b9c03bc16501ba0fe2035c035010a01041348265015e0374120823f00ee01ac000811301ea1592052c2690926124405283c1077a172a03bc0770a45047e3f5839d0ff10406020826904c5021606e82510ada1e34042841281870e743e8408584a206fc2b6878d01ba0104057808506620974165826b04de1f0c37483eb057a00d412081bf0ada1e340208269092a12441ca838904760f940a381010aca030c2268328810b00d40a7849509220ab4128856d037e03740208269092a1244120823b06aa1e5c1f582bd04de1b7c08f8101010915b6057825587320e24171849905c909460df80dd008200d40a784950922090411d823502ea1e343bb83e505920a8409384bf06aa0af404540dd808209a41284041892a124c24880dd00820f1c12983e280a71ddc16482a104aa0a4a020c04100a6037212ac035029e1254248851b093615b206ec56701ba15ec2bc82c904aa098a2bdc04101ba15e405782c90f1a0cc22bcc0410ace03743cb80af0fb200d40a7849509220ab61f2857907c5037624a849309220e641ca83c9078e03c406e80fb0516042c3bb83e50542049c156817f0eba0ebc3b242ad81f61ef41d7877c81bb1ddc1508493092a0f2401a8567055a039c12484910af61e443b180dd09b515ee249849507920ab412480f10922037401a814f0af6279c08b458189fa13822bdc17f0ebd159e057849509220e641c789eb07c604fc16144df8fd205dc1d689bd0f010106057849509220e641c7804109be0df42b3804109be02bc2c08093017e0ec4215858f04fb27640df80af006a0e641c48241047e043c08989bd02ca09f42c644df8af601020d1c1a30f8a0c343954093871e0e24214834c8083160411d8235008210a42b740418b020104215839d0f6901062c084290b26024c05780350926123c1c783890f1a010415680e708560d3422787ab068a098426f40418f1a1604214859301260ec4057803507320e2417281710081164e21587ba812710a4057838f07120d34049437f87320e541bf4591871e0e241a6458f81261eea2c6c2e704c5162e1cf87fe8b0f02bc21687aa8b0315742bfc3b1015e) (ReplayFast.packedGroup 6 0xe641c78035008601fc16084610712090411d8063008e05241a68495092200bc2ef85f307a617c2023c0630082008c1cc838f006a010c03f82c10e8a021401b82a502b2142a01bc495006600dc0468695023a0fd4305402f824e125424889bf006d008e1cc838f006a010c020807f0582125424983c704d20f24078828308c21d141c48241047e011c011810d00a60a9401789bd0eda05fc1a2812700d500be02980750e8a011c1528399071e00d4021804100fe0b042308491071200ba029c0530082010c03f80d680a7124c24a8041079209041e38043050608fc011810d008e03c403f874500f21f0c3b189bd0f2204ac06884cf097a2704029407989260104021804707320e3c01a807f05821d1424882a5006601e41cc838f006a010c020807f05821d1402382a50066124c24a83c904820f1c141823f0046043413480f100ea26f43b6817f07aa10fc34d40758082008c12080430e8a011c1528399071e00d403f82c10066118c230838904760524035c34d006d008e0238041049201ac011807500f611cc1d6878680f70e641c780350086010403f82c10e8a0a940198493092201e621f86a080eb0104021807f075a1df2011c06b008209240238399071e00d4021807f0582125424983c705060f24230874509220e541c480230f8a11cc1a68313068a1a6436386c90d5e0f5c21b85f3090618ba011c74500820ec4021807f092a124c1e383c901e209a41cc838f006a0b04023806b054a008c1cc838f006a010c020807f0582125424983c7050611843a2849107121bac239802f869a0d1434c4023854a10cc27f8501090a1454011802108ce125424984910d3a1a840e7833305e6060c22a802f01461532035c043008201fc24a84930792003c06d81c0808f00d43f6804709721d1401a8345071e11841c4834d0086010403f87c107320b041ca87ef06260c343458067801609aa023c745006a0d141c7846107120d34021804100fe1f0424a8493078e0a0c1e480f109220e54120823f021a1dac4de804709a6034406980bf033e019c3f78313061a1abc21a86ac80cf0104021807f00120702023c745068a146402382968083019c02080090e59019e0358041071e11841c4834d0e8a0d1403c4041871e11841c4834d008200d403180670f321f8c03a839d0fd901d601a89bd07461e0a033c03507320e3c16280410e8a12540338701055200dc019808d0d2a006c1f7855b0fc9019e01a8399071e0b143a2849509260e741d180670dee1c144de86f480d300443764067855201a2031c3450e8901063a2834508c20e3c1c4834d008200d424a849307320e3c03182c100ce01a634b83b30d29019e0318041022a1d14249848f00d2019c03a4069822a043c1528461047608d41cf80690ade1f1a03cc4950926090411f85530002002c33c867702260efc168406380c6045401a8241047601e403d807d006e00340a5407d806a0e641c780a480f30104249848f00e9018e0208493091e018c03ac07907661b2a031c007008204543a2803500f60aa4031830b015e004c2a980750b3e08b405f858880f7010408a806788c200d411d8235073e01a42b787f080c71d14021806706120c6c13382c9052e145c28d82fd093601a40f0806280cf148403381e100d3090c1d9856a80cf155c4e0806382320f6423540418e8a00d43f1806300820aa4101404188c20e3c1c4834d0e8a27c414a851b0936145c17e8063006a0e641c78041014a09f2031c9f10086018c164826304d200d43f18745139a1efa031c0350fc61d1403180690525018e3a28461071e0e2428885170a3614b417e849b069a0d140208063006a1f8c3a28399071e0b043df82a504f9018e3a280350fc6018c232800d095e1c02020c0350fc60454230823b046a11ac08c847307aa1f9c020824280c700d43f18399071e043c0528032808f125424782c90801010e021807d0e8a12542478063008e1e34201814f0592038401a84950926090411f855907920f1c1d7810d0f9e110c3b2828702561ef415284be808f019c031804301c201f40df83990712090411a82e302ea017c040879700f6011a040c4950926090411f83c9078e00b4086406780861d141cc838905ca1e3403382f1037e0384120823502e600d424a849102020ebc30786110f9e0f540bb40678e8a15dc07c871a80c7018c03e8089037e00d41cc838f048208ec1bf800b000a004c162814b0102019c2ed4063892a124c1cc8395079203ec1e3404387320e2402182e505c6126424a8493011e0f1c1e48399037e1d141ca8241047e08ec11a86bf00c603ee08580130515028607d800d017d023e021807d04aa1e02044c0350fc61d14034c2a50552080c3df404380fa010c3c080690112023c01a807d0fc606fc3cb8745092a0e641ca838f048208ec16082890f7e0a9401985dd097e1a1c333814b029e0fd40cc808113a20802047c08900d200d403e87e3037e12542488399071e090411d8013029217a42f383d3014a1772044c07d0f9a1d1424a848f06620b3420381710e2d01de0a784be80d300d403e87e3037e1e5c03d812d00161c02033c399072a0a3401a807d0fc61d141c782c10f7e020403b4043837e1d1401a849509260e641ca8241047e08ec11a83c9078e010c35f806302160a2c034800d00cd01a60218745006a)))) (q (q (ReplayFast.packedGroup 6 0x3d616f829a81c70cdc19240dd851e099206dc0db01d5036608181d701d9035e114821f0249034e1bb80cf844a115a061c29b053e00c6131826706d600c2060c2a7049502fe0fb809c817b0da401440b9895214ca058c271049502be032802081570c0420f40a582e203ba051c10301d9028617a82e6812f12942834095894e12d2049c37707fd024608480ea80630cdc018408f83ee027a046c167038d012e09f837d0096082404a80090155020609280eb024208640e9808081170494040812081130dd405d408584460de405d4081831a081c011407f82060f3203ec0c5018e07cc04c407b819603140b2805a80f30f941f3821106ce114a03bc2f907fa062c20f407586ea02da035c21d06de025c05c4069856a0a6a033c12d098e139408b406388321012029c2bf008f10641f34039820e06e407640198032151a018c019006100de00c86fc806b00641cd40238032091200fc133024100663a0842d048208fc11d8235003e00d401b8023003200d41fd83ab088500d601c801f006a008c24a848f0032100c071804704920fec0504039807210ac24a80470046007c24780190806038c12483fb00a61d941d5877080a7125424780190806008c00f80e30926011c25983c88073008c00f8495091e006420180e30926011c1e480e7049200e415e8760808f008c00c83fb008e1eb41d087a8808f008c00c83fb085609d40e687cc8073008c00c83fb006a1f3c3d7842b07561fc201bc08b0f3d006600c84270f6a00642138423074a1ee2017c33f05920a7a00cc02f0072006401b80470f6e10ac2af404780720064017847300c500de01a80370fd900e61e1803880830cfc14e40398e9600bc23e80390ff6109c2284039806a00bc23e87f1003e140c24a849108e60fbc01c80410bea055400582c2808300d400f84950926090411d814909b2044201cc431085e00d43f8802f08e60e541c7803906ae00441894039892a124c24886cd0c6210dc359403788e61fd200fc023048208d400f81bf008200e40bc8121071e00dc1c483f7069e014c14e4039806e008c0df838f07120b6c14f829b069e07cc0298122806f06fc02087b5028a007e00f8125047606fc077819b024203ac0208035072a0e3c120859f01b20534004850500ce0c5c0d18731085e10f43d7823f047606c401780470f6d007e0df8041006a0e641ca82410476018c00f8427085600e40348037024501a60df804100c6008c00f8427085600e401a8399071e0e240cd81f301da0d3c04880c2807300bc00487310e6611cc2ba8018803f06fc0318041005e0e541c7823f0476007c21e842300720034004800b0a0a0c4c0d881a30e621ccc023c495092612442438473003218b435986b70ae61204205840f0396030419984550aa211040d087608073007c21181bf00c600bc2498491072a0e3c11f823b00d201ac0d780390022024418b80ed01ea0994129873308e601dc03a86a1086e011a03ac4950926124403a84370d9a0f5c2fc4077892a12441378628807308fc00f8423047606fc031802300d201ac0d78235024607ec0178035092a124c2478399072a0e3c18982c7053a0a6c04a8039089e099407383c9051e000c0d1804700ea11cc3994075892a12442f683d70d6500e61cc838f006a0b1c2118395062608fc11d806900d606bc017849509261244120844d04c203b41e381130006068c399804708e61bb42f680390af901ae211802f006a12542488399071e004c00789d3058e068c39984730bda1acc1eb868e80d300d41cc8395048208ec01bc59f029a092400280d9051e04e4076401f885e06fc034801f001a00da00fc041003e1ed41ae802e80d306fc020802f001611e2033c009001a04dc0d64063806a1d22029c0350b3e0e641c78476806711d406a402f892a124c01987d70082047c1e48495092600cc3eb8041023e0f1c14187f9065e090411f80f1005e0432020c3fb004500be01987d7005e00d43f9849509260f1c03f824904d21f243ba80cf02fe0aac029870a806f00240d64033805e1e8424a8493091e0e841d783a70fd61e2c3fc83c904921dd406784b3080500be01181bf07f61fe41d285930ffd008e0118755006e00cc0068395071e002418a800b005e1d1402081c10346011c152872a808f124c248868f0d1a105c3134033806a090411d8033029a003c391403380ce00bc0238033025a018c01a80bf001e09ca019c03300c710b409181f70eb100ce01784930bc600cc2148063087e1e7a031c02f00661d1424a848f00c613043fb878d08060b2403b4047805e1d14023812303ee1bc2033c02f0e8a0aa4034826a80c717841f983f5097d014e0048736808f1bdc26084290e11010e0fb8122808308fc11d8425036500de01a8399071e0294160402f804600d406e87f2804700d43a48043008201fc24a8493078e0a0c120823f07921d14017810d00ce00bc0118399071e00d4021804100fe0b042308389008e0d3401b4047805e008c1cc838f006a010c020807f058200cc240847f07da125424983c70e8a12442438241046a0d0c231869d0d420fd420683f30c1a1a240bc805904c201342c18693017a02c41968092806f00cc1f68495048208d434a803707ea05d4305402f80460e641c780350086010403f82c1006611f40174033821e00ca017c0410492) (q (ReplayFast.packedGroup 6 0xaac09780c5021502be13880ae825b04b414c41dd836e008a0bac175053a0adc01a40b7823a099a03ac075016e0de4133413f83ba04fa0f4c2d9078d079e19e82b4818f0e1c063401b8436006a09ac1e9026906861708262803f056c00f407780ee03aa0bec12b09a613a406880d50232045c0e4817d0342085c0f341b986e20dcc20041a3814e07ac04c414b837a06e4011406980ba03240c1814b00d202ac0d7835b03450bde41882ef854e06420f6c48d0552019428884ad098d04ee11b813b03d9089e09784f28113089c04442e5866e0ce417240c985a60322104c2650612098a102c37900b2084202bc2fb00ad06960db830a8033069400c41d1840a07420c4c33d08bd02f604f809b041202f202bc05703110b3e094811685270b3c153829280db064c036406780ca0aa403342e9854e130a15fc2d1079d08ae152822a857b0e8c4d441ed824604840f881ed057902fe1a580be857b056c01142b587260ce413282e8855f0db417341df8452115a0a3c3e3028e0f9a0a4c9d70292077c2938528808b0bfc022429588321002049c255038e0d2c0fb809284f30bec177426f867a0bdc01a426b91fa0c74482426184c222da12bc36d04cd07ee13682cd03f500660f9812500320562121c1ed04d504e609484f0806700cc09c415d80660572110c033044108f60198242803700cc00d41d1806607420d1c0330345061e019818683af00cc0eb423980660af2100c033057d00c60198030835f00cc1004137806604da086c0330219030e01980c2810300cc04040198066006201ac0330069008e019802283230c344e340c9855e0a6a055c033056a096413d827904ee052c1008183006a0d7c1f183e9032202aa022c045031d031e05a8548818b09bc2784087868a0a5203ec9df0a1900ce019874d084e1cfa019c431019200cc377823d04720024043403380661cec0078720806703240cf8431047a08e406681af0e720314063807d01321cf40f08129006503261888431072e031c1c880c904ae1c82188c0110e4106ae0d58116861703fc076430986e20c920c3c18701de089c0114303854e271a17cc33d092d061e076818701dd0bbe0c98072843f08cc11882ee83a3074410f42998532045a00dc10d003505760b4815c80570c8401541a383460ba20f7c1ef02c60492168c2f907fa153a135c26b0131047608e8325066e098a09ac13502450aee07e815b01d50886110818b00450a8e20c83e707c608541b2845284870d6c19a836b006908d6153829484330dc417341b1875e0b42025c2bb009606c20ebc1d7069208d20ebc235068e075a0ccc359033200ac045821909f105760ae8022805b0ab426e802d01f7065407d407b80f60a8a07bc27101ee02ba045c16500f6090c04542f385060f32178c3010a8108be09881d9050604241b8822f07990b8e08480ec811706640b282e301150b9620c83c685c706f40b680ee85b30f340ca841c85ab073c4ba82d187520eb44d542cb928a0a3e1d28940827b04f40f681228407049c26d402d85c210ec0b8802d04c60cdc101828e858f10641e542498492106415642c592aa0e944ab42c3873e257a160c35f07c50afe16982d7006a0adc1a3829c84570a9c41f41ff83fe0ea41d6898483ff25b41d2896e815308ac05481ff01050af60b3808085730e8c45f42b385c204c209cc13900310ab6170817108090a8e0b2808085331aa41ee428b8516094a146c12b022d0a2e152831885130c642694287869606c213ec34b053909d64c0839d12fd0926170817109ba00b4124805e805b0b840b884dd00be00b41314235853e08d414e405d85b60174061406b80d60182018c299006109ce140831f04c909be25184d284d7084c0914261861a230a12fc30d1059095e189808284ab0d2c14f425382561322128c0ef03a603aa124c193022509162398438848706e4077411381d603bc0e9811280df0c340374241836e03ba11fc16701dd075e0eb803505a60a6a11dc1e9041a048a11ac2d703ad058625e829481d30584074422d820e03a2115c20d040a048a112c47308d5087e10c802283af0acc0eb421d81de13e4075410f871a043c07c4211844e02ea105c20b074a0e7c43c420b90f60e7443e420385aa106c2024189831201c2100c2d9018507fe1ad8363053907ee12689c5052d0766141826483af0ae401a4137843204da0a5c2b50295020604080ee83ab07cc04f41cf875a14aa0e6c3ad060505561158154839710641e441c186a60e0c1a84173841611bc22940e7830e088407381728127024c23841bf8832100a0d9c2df053d06c615d829c835b11641e440938852024a0d1c111006905360c2814c833704a406840dd82f603720ccc16501d5063e0c7807283070ad414e417f82d604920bdc26505ee099a0a3c215030a051a0bbc50904bd05d614e82f5053d05660f9812282ab0dec22b414b80d20db414e414984f60f2a0a2c1030795042e09780d081970c3408583f080bb032c06282db00b9050e22c83cc8283049c06a413f83aa03b209cc1d903a203b209bc02303d6070a099c09906c200a2098c28304c5047e1538542823b0cac1c2832682230cec19a8264821f0e0c1c682e6821b050c0a080228217147c12641018156143c20f40fb8842143c27640f984c6099c19b828e80ef062c03b80ab04c5) (ReplayFast.packedGroup 6 0x2474048c3a7124901be012806100de247c4848091124613740788101085202f2080c171001a10a4003821c812310a404840bd898204ac4c680d113c20422048c969098225aa037c02500c2118448f806f012202f44bd8993132e1e943d38101026e261a080c011115102f605e806108c204041d387b30f62262c4d189a5026f0c340be410180220e9c458409180c2009448f809112f6264c2608423133102460308025012202f61d389808123247c1d389a30982108c4d34045837e1064048846d07ca01141f140b382e202ca012c91d020201c40308049017a000c01283a71302259440d898b109e09f413682990542141c12540bd91a210a405e825501650406012806e80e30044444406180c2013c02e813700c2013a037c1c512cd0186037842b045e0024030810100ba01440388191042a0ab44894215842a254403a8844842b08541d28840842b01d418841a992a6246403a8846832301c400488f711da20bc1538345014f0644124407180a2029a030c22f00de00240808071026e06a40308947127a243441c80fb868a04a425e823480c308bc0378009000610ac030842b01f506a61178011125a08bc008806f085605561d58938826f01bc012842b01f60b2a082c3ab108903ee1d380b58756257a053c42b0022020e10a893480e308bc004800300de10ac11780fb00c305c426e8061016a05540388113032a100a038c0a5037605c412084dd085601c408281370352029c041809c81f70714475406f80f608bc008800900de03ec48d406f80ba08bc001806e81f7239c045c92b106a247c045834501f5022e4848299106901be037808b04b101be117800904b208bc0088285123a2494473891b09ba03c4484880f106a09b4094806f04f3108c4934259845e002412c8279050b0e9c48e4279932a0eac4d34083804a0d341c5835b027e020a12cc171043b03bc10e822300c3018402d827901d508be117888900a210ac44a83a5113108be446822f08562222117c3ab113103d618983ca804b0b7c0b8802501e907be187825880bf08bc1c9845b050a07a2012c05f004a03aa04dc10d07cd00de04f80370135077604081ef02b2030c0ad8033040a1e3c12181dc820305941fb407780ee0654080414d87ee05340ac409387160e141a640438086024a117c22f085d095612a8059017b09f41a580bc8493109c479422f87260a1422e81e8838b0e9c47841b9838a1e3a097c42b11e9031603280c481630a9c058411f8372077a062c0c5025e03c41ee811f0812152a028c24900a107660ec822e863f26241ce898a863b213c1ce884a8633000c444411982520462179c39d073e21720ecc1d905c61124179412d881604b214ac2ab1295077e03181df05290c5e1cf8910862b24a41cf8920827f04fc29e42d3874a0e7c4d6427f85a609fa126c58104990c4e0c483c886230e944a6430988320522182c3ad0752257a01dc47300750c061d28958826707cc00781d5026a04ca17fc23912490bee1cf893885f30e7c43842c3873a0b0a010c3b5076e0082082c1d30209079e1c281e684af0dac12b41c1875e070216cc01111590af649483a512490ab61d28916854b151448242a3874a23d210ac3a51271063e1d2898c82430e944294075854e066c1a08214807b0bec03a402785c206840b5840500be04841808027007a063a149c19b106906b61d683a3135d050e0a182f103590a0e099809e847f0a9c1a04229875a08a2073c0e705f108a62168429125102fe12789c5052502c607b8097016101260048888808709f405f80490085042e1ce892081270d2c13e81f7038e010c0858093045211c202ac2c900a907f61d683a9074626e20e0c3ad0579013e188804e8357112426d404f8356013c008889c835706ac47083ab11a906ae470804f0356109c17f852904f6004429c8201001a0dc4192838b022214ba0d5c04f084e0bfc008814908320e9444f4109854a0b62027c311009d03ee28d8234809f013c1d588e080e3057c0fe404f91962354469804f05fe2382027c309009e01c203ac10901220a0c09882d1079501c6470807104720c4a038c8d7119e0a2c46d405183420ab407d84dc809f23441828309009e08fc18988e0809f238446b8309060a109c0e08315074a08bc03a88dd08f60bac0388863119e238c46f8345061a064415082a3008e16142b4812700a2013c0d5431584920c4e1d288dc85ff0e7c46c417382e60672179c10905e508fe17f823e86130c24188c42b11a105060cf814100f105f64e184d502f90c2e0958153051a277429b4309919a0eb447040d380c6034c0df4305885a234217fc16700e706fc039806285f7042414182c685f30b1c17c81ca820b008c08281c485eb0ebc45d427786e200d2067c15310c902560958129109901ce1bb80ce807f025402a402583260bfc01f802500e508f60f7802284030e341c9831704ee096417a853a830709ec0f440c984020a6a055c0ab019208f40c142d98a36141c18240cf8896033a15bc3a3112103ee1e280fa856b0aac15a42b1856e0ac401a42b593ce139a14ec0fd01fe008a14cc12913c212ea144c27b034100ee15283de803b13a427084a309aa132c01d824b003a0342115c837045620ea10dc26d0645085e29b89dd022d085625882ce83370a9c144819a821708541f0814c818b))) (q (q (ReplayFast.packedGroup 6 0x2542019c03300ae0764147403380ae00cc1d28912806700bc00a8033004200bc1888301074a204c44a8009003a210202bc43d00a100be00a8057005e01061d5842b10e100be02b804b0082008400a806f075602040418073010a09b410d85010a0e270424f855713c200bc183842b074210c408a83ed0ea2255c44c804512b6106401a8141033a078408c8009020901160958225051a11cc06880d503c607940a883db008a072417684f6805f0c34065802f02ed02162158814810710ac4b14081884e10ac4b040738856000c44c406f80ae010400a83ab00ca10ac02f88e080cb10ac48b40578082008400a806500ae06bc0374057802a015c1868015035e2354446839f127e06bc00482eb107204a414c84db0a0e06ec0db824f00460a840d18085053501be215894480af06bc02b4065808206bc00a890d035e017c46a4041802a10ac02080b5074e010202ac3f703aa081414f4041802a10ac020806110e101060208945051e0106020895f00de055c44c800300122054422812900ca14d427184b700aa030a037c01511c2077448b4041802a00840378427074a257418688950012210414c85250a0e0c8c12782690542099418d804107e101be1d2801511ba0774489405f82ce0fda010c0150856017c0aa802080bf017c0104069908a002444c405f80be0eac008889880c30e944374021804221a4010806110ce00542158071002a10ac17c886c80c300844338015085601a4030806e80d3008400a842b041500f61b780ba8043008401e892c80af109c4a1403d8022223201cc945073e24fa010c0150856008201ac0e701a5008602b8069004201c40258073002a0204485803d1022222c2138009126e20dc0948039006a24cc1508042810306bc4974073927601c613d8529041209ec23d81af0716044417280ac804301a401082fb12610086038807312ae0034422800700422052039c39f00222242038c317122d01a611c8057802a10ac1658015085601a402b808300df14e413d852900de0dc405081ef064900ce027801f83e604f41fb8123003e058c0198023036e1e3a036c957073a257a034c05700be020c030c27f002a14e413d842b00d208240f381e880bf10ac00a4057802a10ac028c2c30589012e21680148087017c021401591ce0c64432801507560204025801500a2015c407826d059a0ba4024885510a20d1418681fa80af0054214806080a301c448d404b80da01c4025880f1236247c024801511a201cc02b83a100a220d4484892704360a642834051803e01444904057885e09b4046827d050e0a841258501093a0eac214805680a304f40b3812503e20142039c06d00e50206211892880e70054038804b101e246c11c892304da2424493832309aa094a036c423002a01861d5892880af260c09c885280a3052c11680228097024400a404380e603ba00ac01511cd00e611382a908e6128c2988044802b005448e4035868a058200ec2a7044e02e4062401590ca012400e80150086012c00e8015008600d401c891b002214e4455882b05920d1409484c4807302244c7401d802a010c01a81d9007201240d7880f00a209cc41a88d1124a007415082ab0192248a028c1af057900e601c800d0012229a01cc91b035e09fc29480390156060c04a81aa806b012401a801480970454045402180ca008201ac835007e0c640328921004304a427584cd099e12144e08021022e053c075811300da06540c68562802b21944848015006a012417f83a51252247c41a8051061a09e201fc319101d00d600a803f1236004411c806f084602a41d288b2802b00fc00a809f03b2020406180570096234200ac03f03b2010c48481af00c224941d28015006a24a2030c27f035e09ec294803900d2111c0f4403f807e0184047809f80122292047c239011d018648480610216027c11c899e813f027c05980b10472213a059c2391335018603080b30472262a059c23901530044458409f863208e440d406180c20e7416c403f807e06bc047c0091162002404f403f811e00fc00181af1162000c04fc39d115900fe0d78275035e203c18e80c3059202040a7803f1241023e0d7831f035e0044456839d1161022600888b4807f03dc032803e80bf10640a34039835e09ec034805f041100d606182d70102056c0b1827f04e600e409f80350152008a025c08102b6058c06181af0276075c011838b0502079c083804b057d010e473891d084a010a03dc2ab00f5010e43284290112010c0478049123601d441a408f81120a44021808f062a0c24037408f8022003445783190302094c40e88530946089a044c089035e247a044c429057901ee0ab812c803b04a400e853480df0044294853904020862030c39d1311010e48e8909047210a4021804f03ee071c030826702f60814157808e80c3022404f8257023a0c941c982ae8087010c4684051854e02fa012c061085a0184214807b1212009402888e700de02cc03a88890012048442740b380ba247a037c061085200940288071031e262a02dc2d313660e941ce89ae804b0094030816503ea0662012c061085a0092022c12b07bd0096012806100de02f42148101009e26640b8825109ba0294059805b032600dc022839f13210406030804f02e2094426e80a50166016c0c98037008a0e841d589a0817b) (ReplayFast.packedGroup 6 0x10ac1d5890480cb00444854061884e221c004890b122a20cc1868061085a2462009c013004900560528015053a03a4011405382be05b4011404b849a045a015c47307b5006644a83a9001f003c444800f00a6002c44080190056014c09a804a80ab01b41c9806e801f003c029c025003100d601a810301ea0bc40398540806b00d406c82f100fd012e0078080803b221400488308033006447f88f9085a014c03c4019803a006201ac0ff00f90076012801d0109006600c808d11f1006647c88cd013a10ac01a809f0032049201ac05d00ca00d200cc0550692025410882430a8a06bc450804b001200640a6409f8856241204ec427120610ac04e825b00aa09ac19f80cb04da0eac40b80031145027602288fa811b07cc466404b839a02344ba40198096006203ac10300e902361d7808c811308cc0444097809a00ba040c08102650256007888481230de41ba8266811f0094472405380a6241a025c229085a23e4047842d004a012c2148091001e22ca048c3a5001e22c2047c42d08520c52046c25b039a0e844bb408b85e621641d2885a811308c4111818680fb03641e44079884e240a01ac1b1006900f604e803d013101d607a818b01b501ce1c9845f00fd01be06e84fb041101b608780f905ce0e1413b80dc80d70054007885e80d3003c012401f83d6069c0ce401d857604d40d2823c803310ac00e8169027a07cc034801902ba06740e9801e809710a4081842503960364025406582d605fc16f806b0365014e022834511f60bdc00488848093122c48340458022221201ac1cf12f20e9c16a400d87520034492800d0092008401a80f3008a0e8c0068053106a003401080cf0111014e0d789211112247c14480090526246a01ac03f001b0ea41d6800d0856257a006c00d075a0084022806500da01bc2158229022a21c40a98217024e01cc2138419006a014c1f2807902e501ce185895a80df01941d18009112101b603283ad0856000440a4065835e0eb4114806d00de03cc215884502520224068815309a621dc032887e80df01b40d783ad085601bc09480750006218403988bc80eb08a44108807104a0d140a9807c80e708fc286406f9052000c401406d875a01b4079842b00de02240a9887500222182037c8290022215a036c3ad085601b440f8003117101b6008800710190036022805d00da01141d48021001a01bc004889500de00240798229034209a415b808b11260974447406f81e60ea4037894d03362102006c06d008a01cc004800d111501ce1d4806f126a004444a406f802e01ba036c045009a01d40d782db00da04c4001807280db0ea40364075808a02341d48075011e000c44a408f8566000c15b407580de10ac03a406f80e2013c215806e811b00240008808811710ec170808a804301c4010408b8856106408f4065854e019203cc22900f10226094844480fb08d44e482ce80f3067c03c812700f9021e027807180e20216007888880e310b40384081805208441fb402987060dbc014808081070d14177408183e60272039c3a9057101c60388073001e0ea40d7889480eb0eb41d4882280e7003c21583ad05e901c6213800b001e223c0078071112e0c344148303068a226a038c013001e222a037c2e1034210ec06380e280db06bc02e880480d30a7c1a481de808301044bd40658a32021a031c42b075a24e2030c3450605017e13880af012e030202bc14f0569012e16381890395011e2158304808b010c1d7891c808710ac1d683af128901064be81af130100ce0d681fd035e0702012c025002900be00a88e500430eb409788e6803f0b7420c81cb058e0cf413782b1058205d200ec063037e0b7406b8456802b005400e842b0041007600a842b003a23d400f801d002a012c47488ed11ee0d144418009105e0a9c053401f8756007400f81af11d5008600e88f500420eac00e88ea8043007447a801d003e01c41cf88ee803f007415188f0803b005400e8041003a21a4010802f003a21ac00f8075104e002442f401f802a10ac00e8871002a0074025801f005e21ac11c806c803f018400ec015085600740218021003e00cc00a83a7059a0e84216895f12ae258c1a282970a22145c28d84cb09fa14b417e849b008a109c171896104362052022c42712c6255c3a88115006a2584022895a803f0054215801d074e00cc017895f003e005200ec015085600cc4a280210066010c00e807500d10076019802f002a0074215801f803e245a021c033005e015c00a403387560084017804b00ca00cc49e894701f620e4004888c8067005421380210066012c017805f00ca01bc1458073061a01d421e824701020d144e382a1073e011c004822b008620f2023c893112200d41018046810306a4004889a80e701d44218009112d01be0328015004200bc02f80330096109c4a7830d087a223c004883b02520a6426d839f0a0e252412780350529019600a805f00960194036c427004224541868919110e0d14004830310650196017805f121d00ce21e8033059600840328075074a2104004889480cb00bc188405f875604540178015003a007e02f804e803b00cc00e80150856251400a842b03b201b200ec033003a019400a401d806600840178015085601bc40a8951009e007c44c895b00120074422406f802a10ac03640578856)) (q (ReplayFast.packedGroup 5 0xe4c07c82c910120004447889303da20a200ec8ad0002202c138801d01e203ac4158057115d0076415805f115500560368007006600240768103085603fc077888100a2007c00a40178002001c0368019003a0294051800b0046002403080ef029e014c444842b034e06740f0805d0236016c11f8016803b00740cb8032803b008c014810309de037c26e816d021a0074215842700690076014810301be008c277816d021a002c0a780050012070c000812709ba050c00e825f100200b4025401d804e09a400e802a805b09a4136802b80820122014c009006610ac44883a100a200b401c4017803a005c04540278002045c15a84e904c207e2011c1a500650066004888a802f00b402440118856069408180a301be06ec0d380750045003e213842b034a040c27780a301ea06ec110810d034e037a003c00900da01c44424003822a00060008003000e004448d40079112000e0008065001e018c03280110032001c032800f00c2004401f8087001e0e8c1d68071004e00bc2138011085a10ac0ac8127101a231c46488c10a6e0c240a484cf118a102424f802a8003019400b803b00e6010c00e804908560004007807101c2013c0018029046208dc11d81b880530fdc0f982830052084402c80b68087003c00483ad0856203201fc1af003100ee01f801780ca005c019c0091111005e007801d009210ac00b8009075a011c0138860802f003c038809701e601342158073085a005c0708009075a0e8c02781f302b20fdc2138127029e061406884cd099e134426b849f094203940da819d033e0834241821f004605e40ed803b008600cc4da8245039626c201dc8c1118e23240e5803b118901ce00e8049035e011a036c009110501a6048808901750196004888680c30074024c0091119010e4ce842d136d0106012810301d6098c1688144803b00741d7803d8012221200ec01d004a040c1d38009007a137444a403d874e002444a8025003a040c020842b014613d40de814b0086037c10382130079010e0e8820f007b00f446840418756002444c401d87420eac00488c1085622b200ac16f00290026034801d001a010c12d8009003a0ea402481af03fe0a44215804080930024008804900c2243a024c0091211007647c801d00da23fc03284270092020c481406d808606bc21582a480cb019400888fa80cb002400680648013002400783ad002224e4215891a80130024007804304520eb402381af00da10ac213884512c62584041895080db06bc0078229075a247c41a892b12520d1421182ef124d011e00783a9124a011c007404380da0ebc021891c80db23e4021c04311fa) (ReplayFast.packedGroup 3 0x3001a0002001c03d004a0334010808f000601c400980448007018403680070032005c00a806b001200140018033034a10ac007806900de004402a842d09ea024c0054011800600cc0dd8069034a04340078009035e01dc0cb809b01be00c407e800b806e2202001c00b001200440d78003003a006c415401d801210ac44c839f1121006e00088ad115e01ec458400380120104277800304d2053c000882b056a22ba008c001000a002400e84ef029e000c40588ab1056019c4574003800613bc0818009034a10ac21380f500d200440c5801b0aaa0264440401d8012001400e842b00de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17097 : (runProg 6 (evenMask 217) (s17097,get4 s17097 0) p17097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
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
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have good : Claims4 f s17097 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z6715 u11 11) u75 75),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R u32 Z1534 32),(R (R Z2834 u115 115) u117 117),Z5520⟩,⟨⟨(R u66 Z505 66),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u66 Z505 66),(R u66 Z505 66)⟩,Z1852,Z3226,Z5785⟩,⟨⟨Z1018,(R (R Z7328 u11 11) u75 75),Z1018,Z1018⟩,(R u112 Z2073 112),Z3635,Z6080⟩,⟨⟨(R u32 Z1219 32),(R Z7639 u25 25),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2471 48),Z5192,Z6428⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6861,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1603 96),Z2892,Z5585⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z7218 u10 10),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1924,Z3335,Z5814⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z7347 u11 11) u25 25) u75 75),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(R Z2236 u105 105),Z3701,(R (R (R Z6170 u10 10) u11 11) u75 75)⟩,⟨⟨Z1325,(R Z7721 u25 25),Z1325,Z1325⟩,(R u51 (R u49 Z2578 49) 51),Z5368,Z6492⟩⟩,⟨⟨⟨Z287,(R (R Z6928 u11 11) u75 75),Z287,Z287⟩,(R u96 Z1656 96),(R u51 Z3008 51),Z5692⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7281 u10 10),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1971,Z3434,Z5859⟩,⟨⟨Z1134,(R (R Z7366 u11 11) u75 75),Z1134,Z1134⟩,(R u41 Z2300 41),Z3847,(R (R (R Z6252 u11 11) u25 25) u75 75)⟩,⟨Z1408,Z2647,Z5410,Z6552⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7051 u10 10),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1796,Z3105,Z5748⟩,⟨⟨Z936,(R (R (R Z7305 u11 11) u13 13) u75 75),Z936,Z936⟩,Z2022,Z3517,Z5992⟩,⟨⟨Z1181,(R (R Z7395 u11 11) u75 75),Z1181,Z1181⟩,(R u112 Z2378 112),Z3881,(R Z6360 u25 25)⟩,⟨Z1466,Z2780,Z5477,Z6628⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u96 Z1548 96),Z2840,Z5550⟩,⟨⟨(R Z591 u10 10),(R (R (R (R Z7177 u10 10) u11 11) u25 25) u75 75),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1865,(R u48 (R u32 Z3280 32) 48),Z5794⟩,⟨⟨Z1025,(R (R (R Z7332 u11 11) u25 25) u75 75),Z1025,Z1025⟩,(R (R u41 (R Z2104 u33 33) 41) u57 57),Z3642,Z6096⟩,⟨⟨(R u96 Z1235 96),(R Z7691 u25 25),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2475 112),Z5322,Z6444⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u66 Z183 66),(R u66 Z183 66)⟩,(R u96 Z1607 96),(R u121 (R u113 Z2930 113) 121),Z5623⟩,⟨⟨Z716,(R (R Z7239 u10 10) u25 25),Z716,Z716⟩,Z1934,Z3352,Z5833⟩,⟨⟨Z1101,(R (R (R Z7351 u11 11) u25 25) u75 75),Z1101,Z1101⟩,(R Z2240 u75 75),Z3763,(R (R Z6192 u10 10) u25 25)⟩,⟨⟨Z1339,Z7785,Z1339,Z1339⟩,(R u51 (R u49 Z2588 49) 51),Z5372,(R Z6500 u25 25)⟩⟩,⟨⟨⟨Z293,(R Z6982 u25 25),Z293,Z293⟩,Z1723,Z3035,Z5706⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7292 u10 10),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1977,Z3467,Z5866⟩,⟨⟨Z1143,(R (R Z7371 u11 11) u75 75),Z1143,Z1143⟩,Z2336,Z3860,(R (R Z6276 u11 11) u75 75)⟩,⟨(R u32 Z1424 32),(R (R Z2676 u114 114) u115 115),Z5414,Z6568⟩⟩,⟨⟨⟨Z379,(R (R Z7059 u11 11) u75 75),Z379,Z379⟩,Z1818,Z3121,Z5757⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7310 u11 11) u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2028,Z3524,Z6016⟩,⟨⟨Z1189,(R Z7517 u25 25),Z1189,Z1189⟩,(R u112 Z2389 112),Z4884,Z6380⟩,⟨Z1497,(R (R Z2785 u114 114) u117 117),Z5486,Z6668⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z6769 u11 11) u75 75),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u96 Z1558 96),Z2861,Z5564⟩,⟨⟨Z647,(R (R (R Z7182 u10 10) u11 11) u75 75),Z647,Z647⟩,Z1871,(R u112 (R u96 Z3306 96) 112),Z5801⟩,⟨⟨Z1040,(R (R Z7337 u11 11) u75 75),Z1040,Z1040⟩,Z2182,Z3661,Z6124⟩,⟨⟨(R u96 Z1242 96),(R Z7699 u25 25),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2480 112),Z5337,Z6456⟩⟩,⟨⟨⟨Z247,(R (R Z6919 u11 11) u75 75),Z247,Z247⟩,(R u96 Z1643 96),Z2946,Z5648⟩,⟨⟨(R Z748 u13 13),(R (R Z7244 u10 10) u25 25),(R Z748 u13 13),(R Z748 u13 13)⟩,Z1953,Z3378,Z5847⟩,⟨⟨Z1121,(R (R Z7356 u11 11) u75 75),Z1121,Z1121⟩,(R u48 Z2259 48),Z3816,(R Z6220 u10 10)⟩,⟨⟨Z1356,Z7810,Z1356,Z1356⟩,Z2628,Z5381,(R Z6517 u25 25)⟩⟩,⟨⟨⟨Z309,(R Z6989 u25 25),Z309,Z309⟩,Z1749,Z3054,Z5720⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R (R Z7296 u11 11) u13 13) u25 25) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1996,Z3493,Z5871⟩,⟨⟨Z1151,(R (R Z7375 u11 11) u75 75),Z1151,Z1151⟩,(R Z2346 u105 105),Z3864,(R (R Z6285 u11 11) u75 75)⟩,⟨(R u96 Z1440 96),Z2734,Z5423,Z6588⟩⟩,⟨⟨⟨Z404,(R (R Z7066 u11 11) u75 75),Z404,Z404⟩,Z1834,(R Z3155 u117 117),Z5765⟩,⟨⟨Z989,(R (R Z7316 u11 11) u75 75),Z989,Z989⟩,(R u48 Z2048 48),Z3589,(R Z6044 u13 13)⟩,⟨⟨Z1193,Z7599,Z1193,Z1193⟩,(R u112 Z2432 112),Z5028,Z6396⟩,⟨Z1506,(R u51 Z2794 51),Z5499,Z6684⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6833 u25 25),Z158,Z158⟩,(R u96 Z1599 96),Z2867,Z5577⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z7186 u10 10) u11 11) u75 75),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1899,Z3326,Z5809⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7342 u11 11) u75 75),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2188,Z3668,Z6152⟩,⟨⟨(R u121 Z1287 121),(R Z7703 u25 25),(R u121 Z1287 121),(R u121 Z1287 121)⟩,(R u112 Z2484 112),Z5359,Z6476⟩⟩,⟨⟨⟨Z267,(R (R Z6923 u11 11) u75 75),Z267,Z267⟩,(R u96 Z1650 96),(R (R Z2971 u50 50) u57 57),Z5669⟩,⟨⟨(R Z773 u75 75),(R Z7255 u10 10),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1959,Z3393,Z5852⟩,⟨⟨Z1128,(R (R Z7360 u11 11) u75 75),Z1128,Z1128⟩,(R u112 Z2274 112),Z3828,(R (R (R Z6234 u11 11) u13 13) u75 75)⟩,⟨⟨Z1395,Z7838,Z1395,Z1395⟩,(R u51 Z2636 51),Z5404,(R Z6528 u25 25)⟩⟩,⟨⟨⟨Z346,Z7023,Z346,Z346⟩,(R (R Z1759 u97 97) u114 114),Z3080,Z5742⟩,⟨⟨(R u66 Z921 66),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u66 Z921 66),(R u66 Z921 66)⟩,Z2015,Z3510,Z5934⟩,⟨⟨Z1167,(R (R Z7388 u11 11) u75 75),Z1167,Z1167⟩,(R u48 Z2364 48),Z3870,(R (R Z6308 u13 13) u25 25)⟩,⟨(R u96 Z1450 96),Z2754,Z5453,Z6608⟩⟩,⟨⟨⟨Z501,Z7159,Z501,Z501⟩,Z1846,Z3207,Z5780⟩,⟨⟨Z1014,(R (R (R Z7321 u11 11) u25 25) u75 75),Z1014,Z1014⟩,(R u112 Z2064 112),Z3619,(R Z6060 u25 25)⟩,⟨⟨Z1199,Z7628,Z1199,Z1199⟩,(R u112 Z2436 112),Z5137,Z6404⟩,⟨Z1514,(R u51 Z2805 51),Z5506,Z6700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6729,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u32 Z1535 32),(R (R Z2835 u115 115) u117 117),Z5541⟩,⟨⟨(R Z508 u73 73),(R (R (R Z7174 u10 10) u11 11) u75 75),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1854,Z3260,Z5787⟩,⟨⟨Z1019,(R (R Z7329 u11 11) u75 75),Z1019,Z1019⟩,(R u41 (R u9 Z2087 9) 41),Z3637,Z6084⟩,⟨⟨(R u32 Z1221 32),(R Z7641 u25 25),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2472 112),Z5283,Z6432⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6879,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1604 96),(R u121 (R u113 Z2921 113) 121),Z5586⟩,⟨⟨(R Z695 u13 13),(R Z7225 u10 10),(R Z695 u13 13),(R Z695 u13 13)⟩,Z1927,Z3337,Z5815⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z7348 u11 11) u25 25) u75 75),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(R (R Z2237 u75 75) u105 105),Z3703,(R (R (R Z6172 u10 10) u11 11) u75 75)⟩,⟨⟨(R Z1333 u10 10),(R Z7723 u25 25),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u51 (R u49 Z2579 49) 51),Z5369,(R Z6496 u25 25)⟩⟩,⟨⟨⟨Z288,(R (R Z6929 u11 11) u75 75),Z288,Z288⟩,(R u96 Z1657 96),Z3009,Z5697⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7284 u10 10),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1972,Z3437,Z5862⟩,⟨⟨Z1139,(R (R Z7367 u11 11) u75 75),Z1139,Z1139⟩,Z2303,Z3854,(R (R Z6260 u11 11) u75 75)⟩,⟨(R Z1409 u75 75),Z2648,Z5411,Z6556⟩⟩,⟨⟨⟨Z353,(R (R (R Z7053 u11 11) u13 13) u75 75),Z353,Z353⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3108,Z5750⟩,⟨⟨Z941,(R (R (R Z7306 u11 11) u13 13) u75 75),Z941,Z941⟩,Z2024,Z3519,Z5996⟩,⟨⟨Z1185,(R (R Z7397 u11 11) u75 75),Z1185,Z1185⟩,(R u112 Z2385 112),Z4809,Z6364⟩,⟨Z1475,(R (R Z2781 u114 114) u117 117),Z5478,Z6656⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z6753 u10 10) u25 25),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u96 Z1549 96),Z2841,Z5554⟩,⟨⟨(R Z614 u75 75),(R (R (R Z7178 u10 10) u11 11) u75 75),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1866,(R u48 (R u32 Z3283 32) 48),Z5797⟩,⟨⟨Z1031,(R (R Z7333 u11 11) u75 75),Z1031,Z1031⟩,Z2136,Z3656,Z6100⟩,⟨⟨(R u96 Z1236 96),(R Z7693 u25 25),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2477 112),Z5330,Z6448⟩⟩,⟨⟨⟨Z185,(R (R Z6906 u10 10) u25 25),Z185,Z185⟩,(R u96 Z1608 96),(R u121 (R u113 Z2934 113) 121),Z5624⟩,⟨⟨Z720,(R (R Z7240 u10 10) u25 25),Z720,Z720⟩,Z1943,Z3359,Z5837⟩,⟨⟨Z1102,(R (R (R Z7352 u11 11) u25 25) u75 75),Z1102,Z1102⟩,(R (R Z2241 u75 75) u105 105),Z3764,(R Z6196 u10 10)⟩,⟨⟨Z1343,Z7792,Z1343,Z1343⟩,(R u51 (R u49 Z2589 49) 51),Z5374,(R Z6504 u25 25)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6986 u25 25),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u121 Z3038 121),Z5707⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1989,Z3488,Z5867⟩,⟨⟨Z1145,(R (R Z7372 u11 11) u75 75),Z1145,Z1145⟩,Z2341,Z3861,(R (R Z6280 u11 11) u75 75)⟩,⟨(R u32 Z1426 32),(R (R Z2677 u114 114) u115 115),Z5415,Z6572⟩⟩,⟨⟨⟨Z380,(R (R Z7060 u11 11) u75 75),Z380,Z380⟩,Z1821,(R (R Z3130 u53 53) u57 57),Z5759⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7311 u11 11) u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u48 Z2038 48),Z3525,Z6020⟩,⟨⟨Z1190,(R Z7520 u25 25),Z1190,Z1190⟩,(R u112 Z2428 112),Z4900,Z6384⟩,⟨Z1498,(R Z2786 u114 114),Z5487,Z6672⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z6775 u11 11) u75 75),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u96 Z1559 96),Z2862,Z5569⟩,⟨⟨Z648,(R (R (R Z7183 u10 10) u11 11) u75 75),Z648,Z648⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u112 (R u96 Z3309 96) 112),Z5805⟩,⟨⟨Z1041,(R (R Z7339 u11 11) u75 75),Z1041,Z1041⟩,(R Z2183 u105 105),Z3663,Z6132⟩,⟨⟨(R u96 Z1244 96),(R Z7700 u25 25),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2481 112),Z5338,Z6460⟩⟩,⟨⟨⟨Z261,(R (R Z6920 u11 11) u75 75),Z261,Z261⟩,(R u96 Z1644 96),Z2958,Z5649⟩,⟨⟨Z764,(R (R Z7246 u10 10) u25 25),Z764,Z764⟩,Z1954,Z3380,Z5848⟩,⟨⟨Z1125,(R (R Z7357 u11 11) u75 75),Z1125,Z1125⟩,(R u48 Z2261 48),Z3817,(R Z6224 u10 10)⟩,⟨⟨Z1359,Z7813,Z1359,Z1359⟩,(R u51 Z2633 51),Z5389,(R Z6519 u25 25)⟩⟩,⟨⟨⟨Z310,(R Z6990 u25 25),Z310,Z310⟩,(R u66 Z1751 66),Z3075,Z5723⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7297 u11 11) u13 13) u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2004,Z3495,Z5872⟩,⟨⟨Z1160,(R (R Z7376 u11 11) u75 75),Z1160,Z1160⟩,(R Z2347 u105 105),Z3866,(R (R Z6288 u11 11) u75 75)⟩,⟨(R u96 Z1444 96),Z2748,Z5427,Z6592⟩⟩,⟨⟨⟨Z405,(R Z7122 u25 25),Z405,Z405⟩,Z1841,Z3163,Z5775⟩,⟨⟨Z992,(R (R Z7317 u11 11) u75 75),Z992,Z992⟩,(R u48 Z2050 48),Z3613,Z6048⟩,⟨⟨Z1195,Z7601,Z1195,Z1195⟩,(R u112 Z2433 112),Z5040,Z6398⟩,⟨Z1509,Z2795,Z5501,Z6688⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6835 u25 25),Z159,Z159⟩,(R u96 Z1600 96),Z2869,Z5580⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z7187 u10 10) u11 11) u75 75),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3328,Z5811⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z7343 u11 11) u25 25) u75 75),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2189,Z3670,Z6156⟩,⟨⟨(R u121 Z1293 121),(R Z7708 u25 25),(R u121 Z1293 121),(R u121 Z1293 121)⟩,(R u112 Z2487 112),Z5360,Z6480⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6924 u11 11) u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1651 96),(R Z2998 u114 114),Z5671⟩,⟨⟨(R Z775 u75 75),(R Z7263 u10 10),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1960,Z3394,Z5855⟩,⟨⟨Z1129,(R (R Z7361 u11 11) u75 75),Z1129,Z1129⟩,(R u112 Z2279 112),Z3829,(R (R Z6238 u11 11) u75 75)⟩,⟨Z1397,(R u51 Z2638 51),Z5405,(R Z6532 u25 25)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7025,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1765,Z3086,Z5743⟩,⟨⟨(R u66 Z923 66),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u66 Z923 66),(R u66 Z923 66)⟩,Z2016,Z3512,Z5956⟩,⟨⟨Z1175,(R (R Z7390 u11 11) u75 75),Z1175,Z1175⟩,(R u112 Z2375 112),Z3874,(R Z6328 u13 13)⟩,⟨(R u96 Z1452 96),(R (R Z2756 u50 50) u53 53),Z5464,Z6616⟩⟩,⟨⟨⟨(R u66 Z502 66),Z7161,(R u66 Z502 66),(R u66 Z502 66)⟩,Z1847,Z3211,Z5781⟩,⟨⟨Z1015,(R (R Z7322 u11 11) u75 75),Z1015,Z1015⟩,(R u112 Z2065 112),Z3620,Z6062⟩,⟨⟨(R u32 Z1203 32),(R Z7634 u25 25),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2437 112),Z5164,(R Z6408 u25 25)⟩,⟨Z1515,Z2807,Z5507,Z6704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z6744,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u96 Z1546 96),(R (R Z2836 u115 115) u117 117),Z5547⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R (R Z7175 u10 10) u11 11) u75 75),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,Z1858,Z3262,Z5788⟩,⟨⟨Z1022,(R (R Z7330 u11 11) u75 75),Z1022,Z1022⟩,(R u41 (R u9 Z2090 9) 41),Z3639,Z6088⟩,⟨⟨(R u96 Z1229 96),Z7683,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2473 112),Z5293,Z6436⟩⟩,⟨⟨⟨(R u66 Z179 66),Z6883,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u96 Z1605 96),(R u121 (R u113 Z2924 113) 121),Z5597⟩,⟨⟨(R Z697 u10 10),(R (R Z7227 u10 10) u25 25),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1930,Z3339,Z5816⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z7349 u11 11) u25 25) u75 75),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(R (R Z2238 u75 75) u105 105),Z3706,(R Z6186 u10 10)⟩,⟨⟨Z1336,(R Z7727 u25 25),Z1336,Z1336⟩,(R u51 (R u49 Z2586 49) 51),Z5370,(R Z6497 u25 25)⟩⟩,⟨⟨⟨Z289,(R (R Z6930 u11 11) u75 75),Z289,Z289⟩,(R u96 Z1658 96),(R Z3022 u57 57),Z5702⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7285 u10 10),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1974,Z3452,Z5863⟩,⟨⟨Z1140,(R (R Z7368 u11 11) u75 75),Z1140,Z1140⟩,(R u41 Z2312 41),Z3855,(R (R Z6264 u11 11) u75 75)⟩,⟨(R Z1411 u75 75),Z2673,Z5412,Z6560⟩⟩,⟨⟨⟨Z354,(R (R (R Z7057 u11 11) u25 25) u75 75),Z354,Z354⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3109,Z5751⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7307 u11 11) u75 75),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2025,Z3521,Z6008⟩,⟨⟨Z1186,(R (R Z7440 u13 13) u25 25),Z1186,Z1186⟩,(R u112 Z2386 112),Z4848,Z6368⟩,⟨Z1481,(R (R Z2782 u114 114) u117 117),Z5480,Z6660⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z6762 u10 10),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u96 Z1556 96),Z2843,Z5557⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7179 u10 10) u11 11) u75 75),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1869,(R u48 (R u32 Z3284 32) 48),Z5799⟩,⟨⟨Z1036,(R (R Z7334 u11 11) u75 75),Z1036,Z1036⟩,(R u41 Z2144 41),Z3658,(R Z6104 u10 10)⟩,⟨⟨(R u96 Z1238 96),(R Z7695 u25 25),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2478 112),Z5335,(R Z6450 u25 25)⟩⟩,⟨⟨⟨Z186,(R Z6914 u10 10),Z186,Z186⟩,(R u32 Z1636 32),(R u121 (R u113 Z2937 113) 121),Z5636⟩,⟨⟨Z721,(R (R Z7242 u10 10) u25 25),Z721,Z721⟩,Z1950,Z3372,Z5844⟩,⟨⟨Z1105,(R (R Z7353 u11 11) u75 75),Z1105,Z1105⟩,(R u48 Z2248 48),Z3810,(R Z6212 u10 10)⟩,⟨⟨Z1354,Z7804,Z1354,Z1354⟩,(R u51 (R u49 Z2590 49) 51),Z5376,(R Z6512 u25 25)⟩⟩,⟨⟨⟨Z300,(R Z6987 u25 25),Z300,Z300⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u121 Z3041 121),Z5712⟩,⟨⟨Z883,(R (R (R Z7294 u11 11) u13 13) u75 75),Z883,Z883⟩,Z1990,Z3489,Z5869⟩,⟨⟨Z1147,(R (R Z7373 u11 11) u75 75),Z1147,Z1147⟩,(R Z2342 u105 105),Z3862,(R (R Z6282 u11 11) u75 75)⟩,⟨(R u32 Z1431 32),(R (R Z2678 u114 114) u115 115),Z5416,Z6580⟩⟩,⟨⟨⟨Z400,(R (R Z7062 u11 11) u75 75),Z400,Z400⟩,Z1822,Z3134,Z5760⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7312 u11 11) u75 75),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u48 Z2044 48),Z3533,(R Z6036 u10 10)⟩,⟨⟨Z1191,Z7574,Z1191,Z1191⟩,(R u112 Z2429 112),Z4903,Z6388⟩,⟨Z1500,Z2787,Z5492,Z6676⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R Z6777 u11 11) u75 75),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u96 Z1560 96),Z2865,Z5570⟩,⟨⟨Z654,(R (R (R Z7184 u10 10) u11 11) u75 75),Z654,Z654⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u112 (R u96 Z3310 96) 112),Z5807⟩,⟨⟨Z1042,(R (R Z7340 u11 11) u75 75),Z1042,Z1042⟩,(R Z2184 u105 105),Z3665,Z6136⟩,⟨⟨(R u96 Z1245 96),(R Z7701 u25 25),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2482 112),Z5339,Z6464⟩⟩,⟨⟨⟨Z262,(R (R (R Z6921 u11 11) u25 25) u75 75),Z262,Z262⟩,(R u96 Z1647 96),Z2959,Z5652⟩,⟨⟨Z765,(R (R Z7247 u10 10) u25 25),Z765,Z765⟩,Z1956,Z3382,Z5849⟩,⟨⟨Z1126,(R (R Z7358 u11 11) u75 75),Z1126,Z1126⟩,(R u112 Z2269 112),Z3823,(R Z6228 u10 10)⟩,⟨⟨Z1360,Z7815,Z1360,Z1360⟩,(R u51 Z2634 51),Z5393,(R Z6520 u25 25)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6991 u25 25),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u66 Z1753 66),Z3077,Z5738⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7298 u11 11) u13 13) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2009,Z3496,Z5874⟩,⟨⟨Z1161,(R (R Z7384 u11 11) u75 75),Z1161,Z1161⟩,(R u48 Z2360 48),Z3868,(R (R Z6292 u11 11) u75 75)⟩,⟨(R u96 Z1445 96),Z2749,Z5430,Z6596⟩⟩,⟨⟨⟨Z497,Z7135,Z497,Z497⟩,Z1844,Z3181,Z5776⟩,⟨⟨Z993,(R (R Z7318 u11 11) u75 75),Z993,Z993⟩,(R u112 Z2058 112),Z3614,Z6052⟩,⟨⟨Z1196,Z7603,Z1196,Z1196⟩,(R u112 Z2434 112),Z5053,Z6400⟩,⟨Z1510,Z2796,Z5504,Z6692⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6837 u25 25),Z160,Z160⟩,(R u96 Z1601 96),Z2890,Z5581⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7191 u10 10) u13 13) u25 25),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3331,Z5812⟩,⟨⟨Z1070,(R (R (R Z7344 u11 11) u25 25) u75 75),Z1070,Z1070⟩,(R u41 Z2203 41),Z3677,Z6160⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7710 u25 25),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u51 (R u49 Z2576 49) 51),Z5362,Z6484⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R Z6926 u11 11) u75 75),(R u66 Z285 66),(R u66 Z285 66)⟩,(R u96 Z1653 96),Z2999,Z5679⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7270 u10 10),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1969,Z3399,Z5856⟩,⟨⟨Z1130,(R (R Z7362 u11 11) u75 75),Z1130,Z1130⟩,(R u112 Z2285 112),Z3830,(R (R Z6246 u11 11) u75 75)⟩,⟨Z1404,Z2645,Z5408,Z6536⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7032,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1770,Z3092,Z5744⟩,⟨⟨(R u66 Z926 66),(R (R (R Z7303 u11 11) u13 13) u75 75),(R u66 Z926 66),(R u66 Z926 66)⟩,Z2017,Z3514,(R Z5964 u10 10)⟩,⟨⟨Z1178,(R (R Z7392 u11 11) u75 75),Z1178,Z1178⟩,(R u112 Z2376 112),Z3875,Z6352⟩,⟨(R u96 Z1456 96),(R (R Z2757 u50 50) u53 53),Z5473,Z6620⟩⟩,⟨⟨⟨(R u66 Z503 66),Z7168,(R u66 Z503 66),(R u66 Z503 66)⟩,Z1848,Z3222,Z5782⟩,⟨⟨Z1016,(R (R Z7323 u11 11) u75 75),Z1016,Z1016⟩,(R u112 Z2067 112),Z3632,Z6064⟩,⟨⟨(R u32 Z1206 32),(R Z7635 u25 25),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2462 48),Z5176,Z6412⟩,⟨(R u32 Z1532 32),Z2823,Z5508,Z6708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z6746,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u96 Z1547 96),(R Z2838 u115 115),Z5548⟩,⟨⟨(R Z590 u11 11),(R (R (R Z7176 u10 10) u11 11) u75 75),(R Z590 u11 11),(R Z590 u11 11)⟩,Z1860,Z3264,Z5792⟩,⟨⟨Z1024,(R (R Z7331 u11 11) u75 75),Z1024,Z1024⟩,(R u41 (R u9 Z2096 9) 41),Z3641,Z6092⟩,⟨⟨(R u96 Z1232 96),(R Z7688 u25 25),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2474 112),Z5312,Z6440⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R Z6885 u11 11) u75 75),(R u66 Z180 66),(R u66 Z180 66)⟩,(R u96 Z1606 96),(R u121 (R u113 Z2928 113) 121),Z5618⟩,⟨⟨Z703,(R (R Z7238 u10 10) u25 25),Z703,Z703⟩,Z1931,Z3351,Z5832⟩,⟨⟨Z1095,(R (R (R Z7350 u11 11) u25 25) u75 75),Z1095,Z1095⟩,(R (R Z2239 u75 75) u105 105),Z3756,(R Z6188 u10 10)⟩,⟨⟨Z1338,(R Z7728 u25 25),Z1338,Z1338⟩,(R u51 (R u49 Z2587 49) 51),Z5371,(R Z6499 u25 25)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z6931 u11 11) u75 75),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1712,(R u121 Z3028 121),Z5704⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7290 u10 10),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1976,Z3456,Z5864⟩,⟨⟨Z1142,(R (R Z7369 u11 11) u75 75),Z1142,Z1142⟩,Z2330,Z3859,(R (R Z6272 u11 11) u75 75)⟩,⟨(R u32 Z1420 32),(R (R Z2675 u114 114) u115 115),Z5413,Z6564⟩⟩,⟨⟨⟨Z378,(R (R Z7058 u11 11) u75 75),Z378,Z378⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3115,Z5753⟩,⟨⟨Z967,(R (R (R Z7309 u11 11) u25 25) u75 75),Z967,Z967⟩,Z2027,Z3522,Z6012⟩,⟨⟨Z1187,(R Z7513 u25 25),Z1187,Z1187⟩,(R u112 Z2388 112),Z4875,Z6372⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z2783 u114 114) u117 117),Z5484,Z6664⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R Z6768 u11 11) u25 25) u75 75),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u96 Z1557 96),Z2844,Z5562⟩,⟨⟨Z617,(R (R (R Z7180 u10 10) u11 11) u75 75),Z617,Z617⟩,Z1870,(R u112 (R u96 Z3300 96) 112),Z5800⟩,⟨⟨Z1037,(R (R Z7335 u11 11) u75 75),Z1037,Z1037⟩,Z2176,Z3660,Z6120⟩,⟨⟨(R u96 Z1241 96),(R Z7696 u25 25),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2479 112),Z5336,(R Z6452 u25 25)⟩⟩,⟨⟨⟨Z187,(R (R Z6918 u11 11) u75 75),Z187,Z187⟩,(R u32 Z1642 32),(R u121 (R Z2942 u105 105) 121),Z5645⟩,⟨⟨Z723,(R (R Z7243 u10 10) u25 25),Z723,Z723⟩,Z1951,Z3375,Z5845⟩,⟨⟨Z1114,(R (R Z7354 u11 11) u75 75),Z1114,Z1114⟩,(R u48 Z2254 48),Z3813,(R Z6216 u10 10)⟩,⟨⟨Z1355,Z7806,Z1355,Z1355⟩,(R u51 (R u49 Z2591 49) 51),Z5377,(R Z6516 u25 25)⟩⟩,⟨⟨⟨Z308,(R Z6988 u25 25),Z308,Z308⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z3050 u115 115),Z5713⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7295 u11 11) u13 13) u75 75),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1993,Z3491,Z5870⟩,⟨⟨Z1148,(R (R Z7374 u11 11) u75 75),Z1148,Z1148⟩,(R Z2344 u105 105),Z3863,(R (R Z6284 u11 11) u75 75)⟩,⟨(R u32 Z1432 32),(R Z2680 u114 114),Z5417,Z6584⟩⟩,⟨⟨⟨Z403,(R (R Z7064 u11 11) u75 75),Z403,Z403⟩,Z1828,(R u121 Z3138 121),Z5764⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7314 u11 11) u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u48 Z2047 48),Z3564,(R (R Z6038 u11 11) u75 75)⟩,⟨⟨Z1192,Z7576,Z1192,Z1192⟩,(R u112 Z2431 112),Z5001,Z6392⟩,⟨Z1503,(R u51 Z2792 51),Z5498,Z6680⟩⟩⟩,⟨⟨⟨⟨Z141,Z6816,Z141,Z141⟩,(R u32 Z1574 32),Z2866,Z5571⟩,⟨⟨Z660,(R (R (R Z7185 u10 10) u11 11) u75 75),Z660,Z660⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3322,Z5808⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7341 u11 11) u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R Z2185 u105 105),Z3666,Z6148⟩,⟨⟨(R u121 Z1284 121),(R Z7702 u25 25),(R u121 Z1284 121),(R u121 Z1284 121)⟩,(R u112 Z2483 112),Z5353,Z6472⟩⟩,⟨⟨⟨Z263,(R (R Z6922 u11 11) u75 75),Z263,Z263⟩,(R u96 Z1648 96),Z2962,Z5668⟩,⟨⟨(R Z772 u75 75),(R Z7252 u10 10),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1958,Z3384,Z5850⟩,⟨⟨Z1127,(R (R Z7359 u11 11) u75 75),Z1127,Z1127⟩,(R u112 Z2273 112),Z3827,(R Z6232 u10 10)⟩,⟨⟨Z1388,Z7817,Z1388,Z1388⟩,(R u51 Z2635 51),Z5394,(R Z6524 u25 25)⟩⟩,⟨⟨⟨Z336,Z6999,Z336,Z336⟩,(R u66 Z1756 66),Z3078,Z5741⟩,⟨⟨Z920,(R (R (R Z7299 u11 11) u13 13) u75 75),Z920,Z920⟩,Z2014,Z3500,Z5930⟩,⟨⟨Z1164,(R (R Z7386 u11 11) u75 75),Z1164,Z1164⟩,(R u48 Z2362 48),Z3869,(R Z6300 u13 13)⟩,⟨(R u96 Z1446 96),Z2750,Z5441,Z6600⟩⟩,⟨⟨⟨Z498,Z7150,Z498,Z498⟩,Z1845,Z3184,Z5779⟩,⟨⟨Z1005,(R (R Z7319 u11 11) u75 75),Z1005,Z1005⟩,(R u112 Z2061 112),Z3617,Z6056⟩,⟨⟨Z1198,Z7621,Z1198,Z1198⟩,(R u112 Z2435 112),Z5056,Z6402⟩,⟨Z1512,Z2797,Z5505,Z6696⟩⟩⟩,⟨⟨⟨⟨Z161,Z6846,Z161,Z161⟩,(R u96 Z1602 96),Z2891,Z5582⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7198 u10 10) u13 13),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3333,Z5813⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z7345 u11 11) u25 25) u75 75),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z2223,Z3697,Z6168⟩,⟨⟨Z1307,(R Z7719 u25 25),Z1307,Z1307⟩,(R u51 (R u49 Z2577 49) 51),Z5363,Z6488⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z6927 u11 11) u75 75),(R u66 Z286 66),(R u66 Z286 66)⟩,(R u96 Z1654 96),(R u51 Z3004 51),Z5686⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7279 u10 10),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1970,Z3433,Z5857⟩,⟨⟨Z1131,(R (R Z7364 u11 11) u75 75),Z1131,Z1131⟩,Z2295,Z3831,(R (R (R Z6250 u11 11) u25 25) u75 75)⟩,⟨(R Z1407 u75 75),Z2646,Z5409,Z6548⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z7037 u10 10) u11 11) u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1787 u3 3) u33 33),Z3101,Z5747⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7304 u11 11) u13 13) u75 75),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2019,Z3515,Z5984⟩,⟨⟨Z1180,(R (R Z7393 u11 11) u75 75),Z1180,Z1180⟩,(R u112 Z2377 112),Z3878,Z6356⟩,⟨(R u96 Z1457 96),(R (R Z2759 u50 50) u53 53),Z5476,Z6624⟩⟩,⟨⟨⟨Z504,Z7172,Z504,Z504⟩,Z1850,Z3225,Z5784⟩,⟨⟨Z1017,(R (R Z7324 u11 11) u75 75),Z1017,Z1017⟩,(R u112 Z2071 112),Z3633,Z6068⟩,⟨⟨(R u32 Z1216 32),(R Z7637 u25 25),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2465 48),Z5189,Z6416⟩,⟨(R u32 Z1533 32),Z2833,Z5514,Z6712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17097 ok17097)
