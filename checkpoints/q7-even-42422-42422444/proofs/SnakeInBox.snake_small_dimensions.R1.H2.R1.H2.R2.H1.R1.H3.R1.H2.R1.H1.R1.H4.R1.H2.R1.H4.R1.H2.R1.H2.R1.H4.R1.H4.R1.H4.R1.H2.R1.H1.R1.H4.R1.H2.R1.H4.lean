import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26147 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9372080975723843518480) (lf 1071964471373447236) (lf 1122313)) (node (lf 11879702673) (lf 7822347324439237607470) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470487) (lf 1157518573862993958) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 78073245089806) (lf 2039929) (lf 2039929))) (node (node (lf 97316511015053) (lf 6862900449926877265948) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107741) (lf 9298276015816687157320) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1157554860163170378) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 127551268519956) (lf 3449251) (lf 3449251))) (node (node (lf 122058542678175) (lf 9298239962830412316700) (lf 122058542678175) (lf 122058542678175)) (node (lf 125358554316997) (lf 891801246032773128) (lf 125358554316997) (lf 125358554316997)) (node (lf 66528037642313) (lf 747672310437429256) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 882798990016725018) (lf 3195205) (lf 3195205))) (node (node (lf 129205167038635) (lf 9371783751342576058408) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 107762944606228) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 8781541968785162420236) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539321) (lf 1062939679261343780) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221197) (lf 6862900447727854010392) (lf 1062960569982271562) (lf 221197)) (node (lf 12416622757) (lf 9150512902146787754038) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 882798996258062378) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 93461307146260) (lf 8523833403) (lf 8523833403))) (node (node (lf 1252047979033116695) (lf 7895963154052764991516) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 14967038159) (lf 127554154315880) (lf 14967038159) (lf 14967038159)) (node (lf 3326229) (lf 90165456699414) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 6862999530218191224862) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 88520081457164) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 1044909887320637448) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244363) (lf 1126007667169984538) (lf 3244363) (lf 3244363))) (node (node (lf 130304007577771) (lf 9298113868637915480104) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300615) (lf 10805198870) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452463) (lf 765690004797292558) (lf 140203773452463) (lf 140203773452463)) (node (lf 5756068777307456864272) (lf 882796794349125670) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 112710479126669) (lf 7822239225953552613400) (lf 137447141720146) (lf 112710479126669)) (node (lf 8120639529) (lf 8043699252721969889338) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978123) (lf 1157562554597195818) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 1062939679260966932) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 7896026204447548293148) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 9298239993616737894484) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 7305541231908302716936) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 1062958370958917654) (lf 3227941) (lf 3227941))) (node (node (lf 100067236446375) (lf 9371783745845017919518) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443769540) (lf 1157554856002420748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 738667307118788620) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 1126027458379579418) (lf 3408225) (lf 3408225))) (node (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 141300532297754) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 1125977980355690510) (lf 132507192107185) (lf 132507192107185)) (node (lf 6862900443329807499280) (lf 882798990956462122) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 96217938927759) (lf 7896161310237346398232) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751532957843482) (lf 9372062984415078187066) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 1044943976006484038) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824415) (lf 107757643005972) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120958896832669) (lf 9371846795140289593372) (lf 120958896832669) (lf 120958896832669)) (node (lf 1515697) (lf 9372063014101892137072) (lf 1515697) (lf 1515697)) (node (lf 15638241477) (lf 738665108095582216) (lf 15638241477) (lf 15638241477)) (node (lf 3506477) (lf 130849803452438) (lf 3506477) (lf 3506477))) (node (node (lf 97318121824393) (lf 9298140884738121613342) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 88520216166414) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 6272631652368769122316) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309935) (lf 882795692421578788) (lf 3309935) (lf 3309935))) (node (node (lf 131403384938639) (lf 9298086849239174463532) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 882795697723179044) (lf 16174948553) (lf 16174948553)) (node (lf 15369674933) (lf 765690009897746446) (lf 15369674933) (lf 15369674933)) (node (lf 8043618164838932889616) (lf 1044928579958013994) (lf 8043618164838932889616) (lf 8043618164838932889616))))) (node (node (node (node (lf 40134926082057) (lf 6715317487938654404632) (lf 909835984299442246) (lf 40134926082057)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907479) (lf 1157536166049300518) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712016089) (lf 1071934784559497230) (lf 16712016089) (lf 16712016089))) (node (node (lf 29139004497941) (lf 7822131141761518780444) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9298086866831360507980) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 127554154201170) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 91262015455254) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 6715371534432717832222) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 88519813513224) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098120) (lf 7453367386077380771848) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342661) (lf 1044928579017981978) (lf 3342661) (lf 3342661))) (node (node (lf 128655344107691) (lf 9298059825442386935848) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707854109071898132676) (lf 17247649812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740367253582) (lf 909804098462236684) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3391869) (lf 1044925281423130660) (lf 3391869) (lf 3391869)))) (node (node (node (lf 352271) (lf 8855148807692109463576) (lf 8707908148962381332554) (lf 352271)) (node (lf 1482917) (lf 8043744286519220420662) (lf 1482917) (lf 1482917)) (node (lf 8120901657) (lf 909820594022334506) (lf 8120901657) (lf 8120901657)) (node (lf 139105067163835) (lf 5503139860) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 84628054252200188107210760) (lf 7895981168451274506268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 9298122896727891165262) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 1157555961956515948) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 91267384262678) (lf 3408153) (lf 3408153))) (node (node (lf 125355869667493) (lf 7896026205547059920926) (lf 125355869667493) (lf 125355869667493)) (node (lf 99135754527527676485877768) (lf 1157515273583230988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 1125974681821265928) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 108859570569242) (lf 3490125) (lf 3490125))) (node (node (lf 103915460059277) (lf 9298122875837170237480) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439695047) (lf 130852689133590) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 1125977980355641358) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 7379382255796850196496) (lf 909818389697478694) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 112160656195725) (lf 9297978751853001097240) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622839) (lf 7896161328929044070458) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 1157536168062566468) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599005) (lf 909818389160312852) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107389979) (lf 7822257242551085383708) (lf 6107389979) (lf 6107389979)) (node (lf 466993) (lf 9298140915524447191126) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 738665108095533064) (lf 1777873) (lf 1777873)) (node (lf 3211559) (lf 111056177938454) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 9298077834343338311710) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1125988426924900364) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 76973732954124) (lf 68727060930637) (lf 68727060930637)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 61026049810447) (lf 8043618180232095678508) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 17247649818) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 738668409717555214) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 8043492064049366286352) (lf 882798993372381226) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 95668115996815) (lf 8855401009271242670104) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325099) (lf 9150512912042392404040) (lf 12819325099) (lf 12819325099)) (node (lf 6241820701) (lf 1071965573770756166) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708313116862) (lf 108857154650132) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 34636696870935) (lf 7896161312436369653788) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 10805583892) (lf 2105521) (lf 2105521)) (node (lf 15906676901) (lf 74772293828616) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 891802890870751258) (lf 3359035) (lf 3359035))) (node (node (lf 101716168319113) (lf 7527046293573482151976) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625469003) (lf 1062938032275816462) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091565) (lf 7305658327697637818380) (lf 139104396091565) (lf 139104396091565)) (node (lf 3441009) (lf 9224254832549881741348) (lf 3441009) (lf 3441009))) (node (node (lf 8781505959783715651726) (lf 9298122878036193493036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1157536165915082788) (lf 48933972369477) (lf 48933972369477)) (node (lf 136354744402100) (lf 8781532962685419290638) (lf 136354744402100) (lf 136354744402100)) (node (lf 9298077826646756917264) (lf 7453376426261984362564) (lf 9298077826646756917264) (lf 9298077826646756917264))))) (node (node (node (node (lf 110512261177481) (lf 7822122132363240767512) (lf 1044943973120802886) (lf 110512261177481)) (node (lf 12550856885) (lf 9372026952319524274228) (lf 12550856885) (lf 12550856885)) (node (lf 14899937495) (lf 1044926383820439590) (lf 14899937495) (lf 14899937495)) (node (lf 2056315) (lf 107756703105044) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132481045) (lf 9150296715071022415900) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 8855419052257054507084) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 141303216980050) (lf 6376054815) (lf 6376054815)) (node (lf 3358987) (lf 111055640674326) (lf 3358987) (lf 3358987))) (node (node (lf 1319069) (lf 6862963501421172195358) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 1062938031873163272) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 7453376393276635529224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260743) (lf 1125993373518610458) (lf 3260743) (lf 3260743))) (node (node (lf 59926403964965) (lf 9298077839840896450600) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 137449758998548) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1071933684510769164) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506557) (lf 9224443983734231646244) (lf 3506557) (lf 3506557)))) (node (node (node (lf 614443) (lf 7895963151853741735960) (lf 1126010965705277514) (lf 614443)) (node (lf 65424633159703) (lf 9298140897932261146678) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 1044928582843695146) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663447770) (lf 7919058964) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 118759605141657) (lf 7379481341585722294300) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325179) (lf 9298140911126400680014) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 130852689199214) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 909820588183601174) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 9297978755151535980574) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 882794047046451212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 6272532573176966791180) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 1126010965704917018) (lf 3227987) (lf 3227987))) (node (node (lf 130304007577741) (lf 9298239969427482083368) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 137449758998550) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 78070828679182) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 9297843639466133225488) (lf 1071947978161930278) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 918828892453732493) (lf 7600959361861928157208) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051466) (lf 1157555959272161348) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69827243729007) (lf 891806189405683732) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 51129237069845) (lf 9297996768450533867548) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 9372026971011221946454) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1044909887320129544) (lf 1712289) (lf 1712289)) (node (lf 3326247) (lf 1126010965704917014) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 7896161313535881281566) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486237360290627659) (lf 88520215707662) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868428) (lf 76973732970508) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3309929) (lf 7231889378995314442276) (lf 3309929) (lf 3309929))) (node (node (lf 97318524510351) (lf 7600977387255553949740) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965201) (lf 141303216979994) (lf 7583965201) (lf 7583965201)) (node (lf 974931) (lf 7231871352502177021966) (lf 974931) (lf 974931)) (node (lf 7822176171160722800656) (lf 909820588720734250) (lf 7822176171160722800656) (lf 7822176171160722800656)))) (node (node (node (lf 113261375897743) (lf 9298239960631389061144) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004373065261226) (lf 9298113886230101524552) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 1126008766681628705) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 111056177938452) (lf 1056889) (lf 1056889))) (node (node (lf 52231030431771) (lf 8043744272225569259548) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 137449759055994) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16040927463) (lf 7231862342004387381256) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 90167872618522) (lf 3375425) (lf 3375425))) (node (node (lf 6789194545579406164104) (lf 8855220874082240544808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551661581) (lf 88520216461326) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 7453250294686092181516) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539313) (lf 8707755005684329529380) (lf 3539313) (lf 3539313))) (node (node (lf 3288719377) (lf 9372026947921477763116) (lf 3288719377) (lf 3288719377)) (node (lf 12544200349672429617172) (lf 1157552658589745188) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147447) (lf 891790799464349710) (lf 8121147447) (lf 8121147447)) (node (lf 9298113855443775946768) (lf 8560199085085080240196) (lf 9298113855443775946768) (lf 9298113855443775946768))))) (node (node (node (node (lf 109962438246537) (lf 9297861658262689251352) (lf 1071965570885075014) (lf 109962438246537)) (node (lf 12483739828) (lf 9298059833138968330294) (lf 12483739828) (lf 12483739828)) (node (lf 1777753) (lf 1157555957258895398) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 127550328324116) (lf 8389615707) (lf 8389615707))) (node (node (lf 47832447000599) (lf 6862945485923151052828) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 9298239989218691383372) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 141304022384722) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 130849265893398) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 7379481342685233922078) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200178887) (lf 1125988426656464904) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835899561) (lf 909801897023062024) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490121) (lf 1044942872669356058) (lf 3490121) (lf 3490121))) (node (node (lf 90673421238059478307651596) (lf 9150512894450206359592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104534031) (lf 93469293232150) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735727) (lf 1071933685047869452) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408255) (lf 765703204037279782) (lf 3408255) (lf 3408255)))) (node (node (node (lf 24740957921293) (lf 7600842268271616311320) (lf 129750291808338) (lf 24740957921293)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1071950180607967274) (lf 16711885001) (lf 16711885001)) (node (lf 1144052309766652090) (lf 882795691481792532) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 9298276019115222040654) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 141304022384758) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 107757643005974) (lf 3359007) (lf 3359007))) (node (node (lf 161631833538599) (lf 8043618172535514284062) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 1157536164304470028) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 639588120819515404) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 7919517722) (lf 3424597) (lf 3424597))) (node (node (lf 8707709976289488486564) (lf 9372080988917983051816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 93469293232154) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 891790796242763790) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 7379400270195359711248) (lf 1062940779444273190) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 43432789811215) (lf 9298059816646293913624) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576050203) (lf 9298140900131284402234) (lf 34638576050203) (lf 34638576050203)) (node (lf 137453719216330) (lf 909835987185123398) (lf 137453719216330) (lf 137453719216330)) (node (lf 115457138711704186634747998) (lf 1062942977795899412) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280076) (lf 7896107269240841109532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9298239996915272777818) (lf 1548473) (lf 1548473)) (node (lf 1925351) (lf 909801896485765128) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 7919517718) (lf 3195179) (lf 3195179))) (node (node (lf 97318121824421) (lf 8855401012569777553438) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593524939) (lf 882794047180668942) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507057873101) (lf 76971317084172) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162479) (lf 765702104525652004) (lf 3162479) (lf 3162479))) (node (node (lf 96218744414351) (lf 9150503889449974857772) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 141304022384666) (lf 14027448465) (lf 14027448465)) (node (lf 16711852213) (lf 9224119712466432475150) (lf 16711852213) (lf 16711852213)) (node (lf 7379481334988652527632) (lf 1062942977796227114) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 82209907429036952849072140) (lf 6346391615862070296604) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 9298122893429356281928) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 111061479604298) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 127550328815636) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798350) (lf 8855419025868775440412) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 747672307484598280) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 91264968343578) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 9371765736944066543656) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 10804740116) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368015970476) (lf 882782500697964556) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424633) (lf 8560199067492894195748) (lf 3424633) (lf 3424633))) (node (node (lf 7583703081) (lf 7600959373956556062766) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 141298250989604) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 9224281842053018107918) (lf 8523800663) (lf 8523800663)) (node (lf 9150666003643397701648) (lf 107760059039812) (lf 9150666003643397701648) (lf 9150666003643397701648)))))) (node (node (node (node (node (lf 22541666230281) (lf 5829873772398985314328) (lf 1126007667170394180) (lf 22541666230281)) (node (lf 16174686383) (lf 7896134300734210031662) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 1157532867514368038) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 1125977980356149262) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 97316511015049) (lf 7379409283991684235292) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107381) (lf 9372062992111659581512) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 1157555959674814538) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 129750291808276) (lf 3482023) (lf 3482023))) (node (node (lf 999903581619609742) (lf 9372026939125384740892) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 1157533965012746248) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 7231889363602151653384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 891806189405683738) (lf 3227973) (lf 3227973))) (node (node (lf 129205167055019) (lf 7600959370658021179432) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 141300532297748) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 891789699952721932) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 1071946878650302500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352269) (lf 7379409281792660979736) (lf 1071967769371230282) (lf 352269)) (node (lf 1515701) (lf 9371873831031705026614) (lf 1515701) (lf 1515701)) (node (lf 5973385241) (lf 1157532867782803498) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 107756703137812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 8043537106642709839900) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 8043744299713359953998) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 141302814392424) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 90167872618518) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 8043591150937750011934) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 141296639590412) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835670185) (lf 1062924286098554888) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293515) (lf 909835981346619418) (lf 3293515) (lf 3293515))) (node (node (lf 103915460059301) (lf 9371900844932887904296) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 17247649814) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 909805195020632078) (lf 131407143362735) (lf 131407143362735)) (node (lf 5829855753602429288464) (lf 891803991187963942) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 112711552868493) (lf 7896026202248525037592) (lf 1062977063327989864) (lf 112711552868493)) (node (lf 8120639513) (lf 9298077849736501100602) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 891820489163980868) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 1071946878649925652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959676955) (lf 8043600157037493141532) (lf 3959676955) (lf 3959676955)) (node (lf 516145) (lf 9372026969911710318676) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 8559919828922833928200) (lf 1810641) (lf 1810641)) (node (lf 3309861) (lf 1071965570347876374) (lf 3309861) (lf 3309861))) (node (node (lf 126455515512999) (lf 7600959365160463040542) (lf 126455515512999) (lf 126455515512999)) (node (lf 7969930299079227113608) (lf 1157555955514064908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 747674506507747340) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 129750291808282) (lf 3440993) (lf 3440993))) (node (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 111061479538714) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 7231862345302922264590) (lf 132507057856689) (lf 132507057856689)) (node (lf 7379409277394614468624) (lf 8560172049193664806954) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 113810124972175) (lf 8855392002071987912728) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107371) (lf 9298077857433082495048) (lf 12685107371) (lf 12685107371)) (node (lf 8389369947) (lf 1157552660871446598) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824383) (lf 107760058925076) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 990895282853224588) (lf 8043699236229295472668) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 9372081028500401651824) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 765686706262458376) (lf 15638241445) (lf 15638241445)) (node (lf 3522861) (lf 137447141720086) (lf 3522861) (lf 3522861))) (node (node (lf 101716168335497) (lf 9371927861033094037534) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 141296774299662) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823949) (lf 7305649320498383061004) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342703) (lf 8560172045895129923620) (lf 3342703) (lf 3342703))) (node (node (lf 7010555477762724118670) (lf 9371873825534146887724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1157532867380150308) (lf 5839167571) (lf 5839167571)) (node (lf 138555109966036) (lf 7305793436785970806798) (lf 138555109966036) (lf 138555109966036)) (node (lf 7600959357463881646096) (lf 1062942978467528746) (lf 7600959357463881646096) (lf 7600959357463881646096))))) (node (node (node (node (lf 1188972293469110281) (lf 6862891440528599253016) (lf 1044943972181098566) (lf 1188972293469110281)) (node (lf 11879653521) (lf 8855355988668131672116) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 91270270304294) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712016057) (lf 1125977980356444174) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 7895918118056491204636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 8855392030659290234956) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 141302814277714) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 93461307146262) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 6862945487022662680606) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 1044909887320236040) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621361844068098088) (lf 882780299258789896) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162439) (lf 1062942977795899418) (lf 3162439) (lf 3162439))) (node (node (lf 128655344124075) (lf 9371846801737359360040) (lf 128655344124075) (lf 128655344124075)) (node (lf 8117504253868195217548) (lf 141302814277652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740367253550) (lf 9224281840953506480140) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3416479) (lf 9224416962136467374116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614415) (lf 9297870665461944008728) (lf 1044946172144058442) (lf 614415)) (node (lf 12416622757) (lf 8855401025763917086774) (lf 12416622757) (lf 12416622757)) (node (lf 14564384981) (lf 1157536166317735978) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 127550328356884) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107194376) (lf 8043555121041219354652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 9371909873022863589454) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 141303082827884) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1125991174495322134) (lf 3424537) (lf 3424537))) (node (node (lf 125356406538405) (lf 8043600158137004769310) (lf 125356406538405) (lf 125356406538405)) (node (lf 99135754527527676485861384) (lf 1157516373094875148) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 1125974681821560840) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539277) (lf 111056177938458) (lf 3539277) (lf 3539277))) (node (node (lf 130303739125901) (lf 9371909852132142661672) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 141303216979990) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 78067070582798) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 7600743184681767469072) (lf 909818392113397798) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 112161729937549) (lf 9371765728147973521432) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622761) (lf 8043735281518988918842) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 107762944720964) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598973) (lf 1044926379994693652) (lf 16980598973) (lf 16980598973))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 9371927891819419615318) (lf 1056825) (lf 1056825)) (node (lf 2105561) (lf 747672307484491784) (lf 2105561) (lf 2105561)) (node (lf 3227943) (lf 1044946171204288534) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 9371864810638310735902) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1157562552583929868) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 909804095509020684) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539297) (lf 7305658340891777351716) (lf 3539297) (lf 3539297))) (node (node (lf 61026049777679) (lf 9371783753541599313964) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 141302814277658) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 8560027918612425900046) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 9371657637358869921808) (lf 9224254835848416624682) (lf 9371657637358869921808) (lf 9371657637358869921808)))) (node (node (node (lf 113260302041231) (lf 9298122867041077215256) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845889723) (lf 9371873840927309676616) (lf 16845889723) (lf 16845889723)) (node (lf 8389369933) (lf 1157555959406379078) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 1071965570347876372) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 141300800765985) (lf 2105505) (lf 2105505)) (node (lf 1876165) (lf 1044909887320178696) (lf 1876165) (lf 1876165)) (node (lf 3391803) (lf 909817289648668698) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160357) (lf 8855211866882985787432) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 1157554856136638478) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 747674509460684812) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457393) (lf 7453376408669798318116) (lf 3457393) (lf 3457393))) (node (node (lf 8781505959783715618958) (lf 9371909854331165917228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 90170758676516) (lf 51132995625029) (lf 51132995625029)) (node (lf 138553767657652) (lf 882783600209592334) (lf 138553767657652) (lf 138553767657652)) (node (lf 9371864802941729341456) (lf 891820483862380612) (lf 9371864802941729341456) (lf 9371864802941729341456))))) (node (node (node (node (lf 110512261243017) (lf 7895909108658213191704) (lf 9224416980828165046342) (lf 110512261243017)) (node (lf 1499317) (lf 9372080995515052818484) (lf 1499317) (lf 1499317)) (node (lf 14497276102) (lf 1157552658723962918) (lf 14497276102) (lf 14497276102)) (node (lf 8523849851) (lf 108856348950548) (lf 8523849851) (lf 8523849851))) (node (node (lf 1243039680132513813) (lf 9297870667660967264284) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091053) (lf 9298140910026889052236) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 10805493842) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 5503139862) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 8043555122140730982430) (lf 1319065) (lf 1319065)) (node (lf 117661570236615) (lf 1157554855733985288) (lf 117661570236615) (lf 117661570236615)) (node (lf 132506789404873) (lf 891787498513547272) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 891820483057057818) (lf 3293511) (lf 3293511))) (node (node (lf 59926403964941) (lf 9371864816135868874792) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 10804740118) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 76973733462028) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539325) (lf 1125990074984349732) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9814001136677396004876) (lf 8855193843688383250456) (lf 1062977062656868434) (lf 9814001136677396004876)) (node (lf 12416639143) (lf 9371927874227233570870) (lf 12416639143) (lf 12416639143)) (node (lf 14564368585) (lf 1157552658992398378) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663447738) (lf 137447140966420) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 972878685320454280) (lf 7895990175650529263644) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 9371927887421373104206) (lf 12819292335) (lf 12819292335)) (node (lf 761937) (lf 141303217045614) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 93463991631894) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348211239) (lf 9371765731446508404766) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 110514274869385) (lf 1157532865769537548) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 7305550241306580729868) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 127550328815642) (lf 3277139) (lf 3277139))) (node (node (lf 103915460010125) (lf 9372026945722454507560) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 141298250317850) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 78073244598286) (lf 62129856946281) (lf 62129856946281)) (node (lf 5829873768000938803216) (lf 91267384623142) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1171471) (lf 7822320290746845429784) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 9371909862027747311674) (lf 16711622809) (lf 16711622809)) (node (lf 122060556427466) (lf 141300398473284) (lf 122060556427466) (lf 122060556427466)) (node (lf 69827243663455) (lf 909820588183601172) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 33537051025421) (lf 9371783744745506291740) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 9298276023513268551766) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 74774709698568) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457321) (lf 127550328815638) (lf 3457321) (lf 3457321))) (node (node (lf 57727112224777) (lf 8043735266125826129950) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868396) (lf 765688905285713932) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3342697) (lf 7453250307880231714852) (lf 3342697) (lf 3342697))) (node (node (lf 131403519221931) (lf 7896125292435443646508) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448525) (lf 10805493786) (lf 14027448525) (lf 14027448525)) (node (lf 1007699) (lf 7453232281387094294542) (lf 1007699) (lf 1007699)) (node (lf 7895963147455695224848) (lf 909820591136653354) (lf 7895963147455695224848) (lf 7895963147455695224848)))) (node (node (node (lf 1187857) (lf 9372026936926361485336) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 8043744296414825070664) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 1126008769299300422) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 1044946171204288532) (lf 1056881) (lf 1056881))) (node (node (lf 34636696838159) (lf 8855401011470265925660) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 725157614459142152) (lf 178125984563269) (lf 178125984563269)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 1125990074983677978) (lf 3408193) (lf 3408193))) (node (node (lf 8560118009301034123428) (lf 9371729708147047514152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 141296774594574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 765688907970199564) (lf 139104127393965) (lf 139104127393965)) (node (lf 3252619) (lf 8781541981979301953572) (lf 3252619) (lf 3252619))) (node (node (lf 3288702993) (lf 9372080991117006307372) (lf 3288702993) (lf 3288702993)) (node (lf 14564368581) (lf 1157554857613033508) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511255) (lf 909805195557945358) (lf 69827109511255) (lf 69827109511255)) (node (lf 9371900831738748370960) (lf 8707773037675025088580) (lf 9371900831738748370960) (lf 9371900831738748370960))))) (node (node (node (node (lf 109962438312073) (lf 9371648634557661675544) (lf 9224444002425929318470) (lf 109962438312073)) (node (lf 1482805) (lf 9371846809433940754486) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 91270270599206) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 7919026196) (lf 8389615675) (lf 8389615675))) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 1157554862176436328) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 7919058966) (lf 3490065) (lf 3490065))) (node (node (lf 160531650773029) (lf 7822203200455068467230) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 1157562552315494408) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 8560199052099731406856) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539273) (lf 1062957271447273498) (lf 3539273) (lf 3539273))) (node (node (lf 90673421238059478307602444) (lf 9298086847040151207976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556239) (lf 107762944606230) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 1125976880844816396) (lf 132507191861423) (lf 132507191861423)) (node (lf 3441023) (lf 882796791933206566) (lf 3441023) (lf 3441023)))) (node (node (node (lf 42333143965709) (lf 7895990173451506008088) (lf 1126029657402867794) (lf 42333143965709)) (node (lf 3825639449) (lf 9372080996614564446262) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1157555957527330858) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 909817289648668692) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 9372062995410194464846) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 6051162634893771505672) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 107760058925078) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 8855274911780210950174) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 88520081948684) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 9224011624975863758860) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 137447141425178) (lf 3539285) (lf 3539285))) (node (node (lf 8707655931444491223180) (lf 7527055302971760164908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 141298653020186) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 78070828711950) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7895909104260166680592) (lf 1071947978699030566) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 43433863553039) (lf 9371864807339775852568) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450011) (lf 9371927876426256826426) (lf 67624193450011) (lf 67624193450011)) (node (lf 137453853434058) (lf 1157536168196784198) (lf 137453853434058) (lf 137453853434058)) (node (lf 115457138711704186634616894) (lf 1071950177184858132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736230924) (lf 8043681221830785957916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9298276025712291807322) (lf 1548465) (lf 1548465)) (node (lf 15705358564) (lf 74772293795848) (lf 15705358564) (lf 15705358564)) (node (lf 3244331) (lf 137447141425174) (lf 3244331) (lf 3244331))) (node (node (lf 101716168335525) (lf 9371909846634584522782) (lf 101716168335525) (lf 101716168335525)) (node (lf 128656686547147) (lf 1157532865903755278) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507057873069) (lf 1044912086343434252) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211631) (lf 9224137738959569895460) (lf 3211631) (lf 3211631))) (node (node (lf 131403384971431) (lf 9298077842039919706156) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 747687708901818404) (lf 14027432137) (lf 14027432137)) (node (lf 16980418773) (lf 7231889366900686536718) (lf 16980418773) (lf 16980418773)) (node (lf 7822203192758487072784) (lf 1071950177185185834) (lf 7822203192758487072784) (lf 7822203192758487072784)))) (node (node (node (lf 82209907429036952849072136) (lf 6420178592157042720796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 9371909869724328706120) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 141300800831562) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 129749620506644) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550765582) (lf 9150566931048665137180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 747686057956655112) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1062940778772611098) (lf 3522881) (lf 3522881))) (node (node (lf 3154485291) (lf 7822257249148155150376) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 91270269943828) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 7453376395475658784780) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3449251) (lf 909817292601770020) (lf 3449251) (lf 3449251))) (node (node (lf 7583703057) (lf 8855337970971087274030) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587207) (lf 1125990077601628196) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800631) (lf 1044913185855520782) (lf 8523800631) (lf 8523800631)) (node (lf 9372026932528314974224) (lf 1126007667170099268) (lf 9372026932528314974224) (lf 9372026932528314974224)))))) (node (node (node (node (node (lf 40133852274697) (lf 6198808653873847435288) (lf 909835981883523142) (lf 40133852274697)) (node (lf 11879686313) (lf 9298239972726016966702) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1157533967026012198) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259286072) (lf 1044913186795225102) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7674638256168252850312) (lf 7526983236581629083676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 9372081006510169096264) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 141300801126474) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 137447141720084) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 9372062967922403770396) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 909815644542287880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 765686708946944008) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260741) (lf 909820588183601178) (lf 3260741) (lf 3260741))) (node (node (lf 102266259734699) (lf 7896107275837910876200) (lf 102266259734699) (lf 102266259734699)) (node (lf 130305886871693) (lf 111061479538708) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 9224263826554996965388) (lf 62129856700463) (lf 62129856700463)) (node (lf 3219847) (lf 90167872995364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614413) (lf 7600770210677578252312) (lf 111058593923146) (lf 614413)) (node (lf 12685058213) (lf 7896161326730020814902) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 891806195512819754) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 108856348983316) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 13745439023113) (lf 9297915703657241051164) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 8855401038958056620110) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1157562558757945448) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 909818389160312854) (lf 3293463) (lf 3293463))) (node (node (lf 125906229502117) (lf 7379517371482252951582) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 88520081489932) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 1071931485487513608) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391821) (lf 108857154650138) (lf 3391821) (lf 3391821))) (node (node (lf 95119232770189) (lf 8855401018067335692328) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 141302814277654) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 1062927584632930318) (lf 140203773255855) (lf 140203773255855)) (node (lf 6198790635077291409424) (lf 8781541983078813581350) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 112711552966797) (lf 8855256894083166552088) (lf 1126027458379694184) (lf 112711552966797)) (node (lf 12416639157) (lf 9371864826031473524794) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 1157533969039278148) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498287898684) (lf 90167872618516) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 6107160603) (lf 9371765730346996776988) (lf 6107160603) (lf 6107160603)) (node (lf 499769) (lf 9372081013107238862932) (lf 499769) (lf 499769)) (node (lf 2105565) (lf 74768267247624) (lf 2105565) (lf 2105565)) (node (lf 3326245) (lf 108859570569238) (lf 3326245) (lf 3326245))) (node (node (lf 126456052383911) (lf 8043681222930297585694) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560262142083443769480) (lf 88520082243596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 765688905285664780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473761) (lf 130849803452442) (lf 3473761) (lf 3473761))) (node (node (lf 25841409253391) (lf 9371765739143089799212) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 141300800765978) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014928) (lf 7305649321597894688782) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 7822131135164449013776) (lf 8707746001783609655338) (lf 7822131135164449013776) (lf 7822131135164449013776)))) (node (node (node (lf 113811198713999) (lf 9371900836136794882072) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845873339) (lf 9371864833728054919240) (lf 16845873339) (lf 16845873339)) (node (lf 6241869853) (lf 1062958374515998790) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118423230) (lf 1126007667169984532) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 990895282853224588) (lf 9371864809538799108124) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 9372081032898448162936) (lf 2105529) (lf 2105529)) (node (lf 1941733) (lf 882780298318921736) (lf 1941733) (lf 1941733)) (node (lf 3359023) (lf 765702099425329178) (lf 3359023) (lf 3359023))) (node (node (lf 128104447402121) (lf 9150666011339979096094) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1044923633766301710) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 738667310205927436) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375473) (lf 8781532974780047196196) (lf 3375473) (lf 3375473))) (node (node (lf 8781505959783715651750) (lf 8043744281021662281772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1522266157846528083) (lf 1157533966891794468) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 138555109966004) (lf 882783597793673230) (lf 138555109966004) (lf 138555109966004)) (node (lf 7822320286348798918672) (lf 1071950177722286122) (lf 7822320286348798918672) (lf 7822320286348798918672))))) (node (node (node (node (lf 1188989886728962057) (lf 7379400274593406222360) (lf 108859570667590) (lf 1188989886728962057)) (node (lf 16174686377) (lf 8043744285419708792884) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959238) (lf 141298384912422) (lf 122060287959238) (lf 122060287959238)) (node (lf 16711884985) (lf 1745010708) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801155093) (lf 8043492070646436053020) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 9298122895628379537484) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 141303082745938) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 107756703137814) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 7895963155152276619294) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 1044923633363648520) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621357445551554600) (lf 8560172030501967134728) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211591) (lf 1071950177184858138) (lf 3211591) (lf 3211591))) (node (node (lf 1417261) (lf 8855355982071061905448) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 141303082745876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648379043718479918) (lf 1044912086343893004) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3441021) (lf 1062939679932645412) (lf 3441021) (lf 3441021)))) (node (node (node (lf 352283) (lf 9371657641756916432920) (lf 1062960570653573194) (lf 352283)) (node (lf 12685058213) (lf 9150548930943806783542) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 93469293559850) (lf 14564384969) (lf 14564384969)) (node (lf 140204578791611) (lf 129749620047892) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 119309428007049) (lf 8855211860285916020764) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325103) (lf 8855419053356566134862) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 1126029660020228204) (lf 778333) (lf 778333)) (node (lf 3473689) (lf 882798990016725014) (lf 3473689) (lf 3473689))) (node (node (lf 125356406571173) (lf 8855256897381701435422) (lf 125356406571173) (lf 125356406571173)) (node (lf 114912455614661) (lf 765700456734605324) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579047833768) (lf 639588114242846732) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162451) (lf 1044946171204288538) (lf 3162451) (lf 3162451))) (node (node (lf 97318390243469) (lf 9298140890235679752232) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 10805493782) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 738668406630432782) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 7822104113566684741648) (lf 1044926379995054118) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 918828892453732493) (lf 7379535382582227583000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 8855392020763685584954) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 1157552660737228868) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 91267384262676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 8855274910680699322396) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 9150666042126304673878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 909801896485748744) (lf 1777825) (lf 1777825)) (node (lf 3260711) (lf 1062960569982205974) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241189) (lf 7822347315643144585246) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107537483) (lf 88520215658510) (lf 6107537483) (lf 6107537483)) (node (lf 62129722466349) (lf 76971317051404) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178857) (lf 747687703600218148) (lf 3178857) (lf 3178857))) (node (node (lf 91277957943850287122137102) (lf 8855337969871575646252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 141303082745882) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 738668412133474318) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 7379454313390888255504) (lf 891806190211219498) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 113261375783055) (lf 9371909843336049639448) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001528610987) (lf 7896161336625625464904) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 108862456643654) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 108859570569236) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870927) (lf 8855392004271011168284) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 141303082745889) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876133) (lf 1062924286098096136) (lf 1876133) (lf 1876133)) (node (lf 3506491) (lf 90165456699418) (lf 3506491) (lf 3506491))) (node (node (lf 128104447385737) (lf 6715398561528040243240) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 1071945231530573838) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 747674511876603916) (lf 139104127590605) (lf 139104127590605)) (node (lf 3482023) (lf 891802891676336164) (lf 3482023) (lf 3482023))) (node (node (lf 8781505959233624260750) (lf 9371927868729675431980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 141298250694692) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043460841767092) (lf 7453376396575170412558) (lf 1135043460841767092) (lf 1135043460841767092)) (node (lf 7822347307946563190800) (lf 891820486278299716) (lf 7822347307946563190800) (lf 7822347307946563190800))))) (node (node (node (node (lf 92369178460297) (lf 8043483061248158040088) (lf 1062958371630317638) (lf 92369178460297)) (node (lf 1532085) (lf 8043618185729653817398) (lf 1532085) (lf 1532085)) (node (lf 122060287959238) (lf 1157554857747251238) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827377979483) (lf 111055640641556) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650343447) (lf 9371657643955939688476) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 9371927886321861476428) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 17247944786) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 127550328356886) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 9371720695450234617886) (lf 1319057) (lf 1319057)) (node (lf 126457663258823) (lf 1071945231127920648) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904835915945) (lf 891787500929466376) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 909834881834975258) (lf 3342663) (lf 3342663))) (node (node (lf 33538124849165) (lf 7896134297435675148328) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 17247191062) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 1125976880844521484) (lf 132507192058031) (lf 132507192058031)) (node (lf 3359103) (lf 7231889380094826070054) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 9371720692151699734552) (lf 127551268520018) (lf 1155085)) (node (lf 12819292327) (lf 9298239977124063477814) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 1062942981353209898) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 747687700647411732) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972878685320454280) (lf 8043564128240474112028) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 9150666037728258162766) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 1157562559160598638) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 93466407550998) (lf 3473693) (lf 3473693))) (node (node (lf 161631296618535) (lf 7379535385880762466334) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 891801246301208588) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 7453124193896525578252) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 129749620506650) (lf 3293523) (lf 3293523))) (node (node (lf 130303739076749) (lf 9298275998224501112872) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 91270269943834) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 765690004797341710) (lf 62129856946257) (lf 62129856946257)) (node (lf 6198808649475800924176) (lf 1125991174495682598) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 5301739535) (lf 7896107267041817853976) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 137453853442267) (lf 1126007669787672644) (lf 137453853442267) (lf 137453853442267)) (node (lf 69827243663423) (lf 93463991631892) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 51129237069837) (lf 7600959364060951412764) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 9372062999808240975958) (lf 1564833) (lf 1564833)) (node (lf 1892581) (lf 74768535699464) (lf 1892581) (lf 1892581)) (node (lf 3522857) (lf 129749620506646) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826477860678582280) (lf 8855392005370522796062) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314784459) (lf 765700456868823054) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639371844329504812) (lf 882782497342177292) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3178861) (lf 765702102109732900) (lf 3178861) (lf 3178861))) (node (node (lf 131403519221903) (lf 8043699245025388494892) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 17247944730) (lf 14027448521) (lf 14027448521)) (node (lf 16980582613) (lf 747675608972312590) (lf 16980582613) (lf 16980582613)) (node (lf 9297915697060171284496) (lf 9224281857446180896810) (lf 9297915697060171284496) (lf 9297915697060171284496)))) (node (node (node (lf 44531361882121) (lf 9372080980121890029592) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124077) (lf 8855401035659521736776) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 1126008767151816774) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 1062960569982205972) (lf 2105599) (lf 2105599))) (node (node (lf 52228882882575) (lf 9298122869240100470812) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 88519813054472) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638257831) (lf 7453223270889304653832) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 765703198936973338) (lf 3440961) (lf 3440961))) (node (node (lf 8560118009301034123400) (lf 7822239234749645635624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114897932) (lf 1125988427059118094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 765688910386118668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375481) (lf 891802894092255268) (lf 3375481) (lf 3375481))) (node (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 14832804037) (lf 1157555957124677668) (lf 14832804037) (lf 14832804037)) (node (lf 69827109511223) (lf 8560199055398266290190) (lf 69827109511223) (lf 69827109511223)) (node (lf 8043744265628499492880) (lf 909834884787814468) (lf 8043744265628499492880) (lf 8043744265628499492880))))) (node (node (node (node (lf 900812294652559497) (lf 6198817661073102192664) (lf 1126008766682021958) (lf 900812294652559497)) (node (lf 1387141674337476628) (lf 9371864823832450269238) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5973401673) (lf 141298385207334) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 90162369609748) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047977422454807) (lf 7600815248872875294748) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 1071984265468428392) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 882795691481792534) (lf 3522833) (lf 3522833))) (node (node (lf 160532187643941) (lf 7895990176750040891422) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259987013) (lf 725157614727577612) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 909801899438981128) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162443) (lf 1071964470836232218) (lf 3162443) (lf 3162443))) (node (node (lf 97318390292645) (lf 9371873823335123632168) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197523471) (lf 141300532297750) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485263) (lf 78067070566414) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506559) (lf 8560172046994641551398) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42334217707533) (lf 7379517368183718068248) (lf 130849803452498) (lf 42334217707533)) (node (lf 8120639541) (lf 8043681238323460374586) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 93469293854762) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227553884) (lf 90165456699412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959660571) (lf 7379517370382741323804) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 8855401042256591503444) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 6124949611188743929864) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 909835981346619414) (lf 3178789) (lf 3178789))) (node (node (lf 127005338443943) (lf 9150422816960100646942) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 141296640081932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 76967290503180) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 1062977062656868378) (lf 3318163) (lf 3318163))) (node (node (lf 8707709976289488486540) (lf 7600842279266732589100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 107762944606234) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 1044913185855062030) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 8043483056850111528976) (lf 1125991174495977510) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 5301985295) (lf 7896134288639582126104) (lf 5301985295) (lf 5301985295)) (node (lf 67623924883483) (lf 9298239979323086733370) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810525) (lf 108862456348742) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 93466407550996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103364831715468) (lf 8855337961075482624028) (lf 103364831715468) (lf 103364831715468)) (node (lf 1548449) (lf 9372063002007264231514) (lf 1548449) (lf 1548449)) (node (lf 15906709733) (lf 1044909887320145928) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 127551268519958) (lf 3391789) (lf 3391789))) (node (node (lf 92919941079177) (lf 8855419026968287068190) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491853515) (lf 909815644944941070) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104127639757) (lf 1062926485121351692) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244399) (lf 7305793448880598712356) (lf 3244399) (lf 3244399))) (node (node (lf 105015105904783) (lf 9371864818334892130348) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 765702107411333156) (lf 16174948557) (lf 16174948557)) (node (lf 16980418741) (lf 765690007481827342) (lf 16980418741) (lf 16980418741)) (node (lf 7822239221555506102288) (lf 93466407878698) (lf 7822239221555506102288) (lf 7822239221555506102288)))) (node (node (node (lf 82209907429036952849055752) (lf 6641539521041959993372) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 9298239987019668127816) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1044946175029739594) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 130849266352148) (lf 3350935) (lf 3350935))) (node (node (lf 104464343359630) (lf 9298140883638609985564) (lf 104464343359630) (lf 104464343359630)) (node (lf 125358017413317) (lf 765700456466169864) (lf 125358017413317) (lf 125358017413317)) (node (lf 1071984270166769830) (lf 738665113598590984) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3547567) (lf 91267384262682) (lf 3547567) (lf 3547567))) (node (node (lf 1342104577880981547) (lf 8043618178033072422952) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849541) (lf 141298384551956) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007367613317292) (lf 891789697536802828) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473785) (lf 9224281854147646013476) (lf 3473785) (lf 3473785))) (node (node (lf 11879702701) (lf 8855355985369596788782) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587159) (lf 1157562554194542628) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 1062927584633438222) (lf 7986667575) (lf 7986667575)) (node (lf 9298275985030361579536) (lf 1044942873609175108) (lf 9298275985030361579536) (lf 9298275985030361579536)))))) (node (node (node (node (node (lf 40134926016521) (lf 6420169582758764707864) (lf 8560199086184591867974) (lf 40134926016521)) (node (lf 11879686289) (lf 9298276001523035996206) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 909818394999078950) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070709319761976) (lf 1062927585304739854) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7674638256168252833928) (lf 7600770212876601507868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 8855365009061525962828) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 1157562556744679498) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 90162369609750) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 9372080982320913285148) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1157536164036034568) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 765686711362863112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 93463991631898) (lf 3293509) (lf 3293509))) (node (node (lf 128654538801323) (lf 8855337967672552390696) (lf 128654538801323) (lf 128654538801323)) (node (lf 130305886822541) (lf 10805198868) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 909804096046317580) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375485) (lf 1125990074984054820) (lf 3375485) (lf 3375485)))) (node (node (node (lf 221199) (lf 8043492068447412797464) (lf 1126010965704982602) (lf 221199)) (node (lf 1548469) (lf 9371900852629469298742) (lf 1548469) (lf 1548469)) (node (lf 5973286937) (lf 1157533967294447658) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140411) (lf 111055640674324) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210772) (lf 9371702679952213475356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 9150548944137946316878) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 1071986464491683948) (lf 17114587343) (lf 17114587343)) (node (lf 3375385) (lf 91264968343574) (lf 3375385) (lf 3375385))) (node (node (lf 1026919682631073957) (lf 7600878300367170224158) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877828) (lf 141296639623180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 74774710206472) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457357) (lf 1044943972181000218) (lf 3457357) (lf 3457357))) (node (node (lf 130303739125925) (lf 9150548923247225389096) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 141303082745878) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 78073244581902) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 6420151563962208682000) (lf 891803993603883046) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 94568470151309) (lf 9150404799263056248856) (lf 1126029657402949740) (lf 94568470151309)) (node (lf 12416639145) (lf 8043708259921224646714) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 909834887673495620) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599021) (lf 1125990074983677972) (lf 16980599021) (lf 16980599021))) (node (node (lf 50031738740763) (lf 7379535384781250838556) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 8855419057754612645974) (lf 499761) (lf 499761)) (node (lf 1810593) (lf 74768535683080) (lf 1810593) (lf 1810593)) (node (lf 3162407) (lf 1126008766681628694) (lf 3162407) (lf 3162407))) (node (node (lf 126456052433063) (lf 8043699237328807100446) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443753096) (lf 141296640376844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1044912086343385100) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 137447141720090) (lf 3490145) (lf 3490145))) (node (node (lf 61026049810471) (lf 7527109346167288709164) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 10805198874) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014896) (lf 7453223274187839537166) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 7895918111459421437968) (lf 8781532978078582079530) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 113811198828687) (lf 8043744270026546003992) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393259) (lf 8855365006862502707272) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 1157554859894734918) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 909835981346619412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 17044242358287) (lf 8855364982673246896156) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 88520082333708) (lf 1450145) (lf 1450145)) (node (lf 15906676933) (lf 891787497707880456) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 882795691481792538) (lf 3424565) (lf 3424565))) (node (node (lf 128104984289445) (lf 9372026940224896368670) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 1157552657113350158) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 738667312621846540) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408241) (lf 882795694837497892) (lf 3408241) (lf 3408241))) (node (node (lf 8781442908838841073806) (lf 8855401020266358947884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 909817295487451172) (lf 1744981) (lf 1744981)) (node (lf 138555109834932) (lf 8560172033800502018062) (lf 138555109834932) (lf 138555109834932)) (node (lf 8043681215233716191248) (lf 1125993373519233066) (lf 8043681215233716191248) (lf 8043681215233716191248))))) (node (node (node (node (lf 110511187435657) (lf 7600761203478323494936) (lf 1126008766681727046) (lf 110511187435657)) (node (lf 16174686353) (lf 9298239976024551850036) (lf 16174686353) (lf 16174686353)) (node (lf 122060287959238) (lf 1044926379994693665) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153058409375531192) (lf 90162369576980) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1243039678521868309) (lf 8855148809891132719132) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091061) (lf 9371909871923351961676) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 130852689133650) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 108856348983318) (lf 3326217) (lf 3326217))) (node (node (lf 1319071) (lf 8043537107742221467678) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1157552656710696968) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 882780301674709000) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227975) (lf 93466407551002) (lf 3227975) (lf 3227975))) (node (node (lf 24741897609229) (lf 9150503887250951602216) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 10805493780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648386740299874350) (lf 1062926485121810444) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473789) (lf 1071946879187402788) (lf 3473789) (lf 3473789)))) (node (node (node (lf 614427) (lf 6715371531134182948888) (lf 9224444004624952574026) (lf 614427)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 141298653347882) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 130849265893396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101165808427144) (lf 9371720694350722990108) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325087) (lf 9150566958536455831630) (lf 12819325087) (lf 12819325087)) (node (lf 778321) (lf 1157562559026380908) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 891806189405683734) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 9150404802561591132190) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1157518572118163468) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052578913616040) (lf 639588114645499916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195219) (lf 111058593857562) (lf 3195219) (lf 3195219))) (node (node (lf 130304007577765) (lf 9371927866530652176424) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491851) (lf 17247944726) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 909805195020648462) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 7895891089861657165840) (lf 1062940778772971558) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 112161730035853) (lf 8043618169236979400728) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416524441) (lf 8043744288718243676218) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 1157554859760517188) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 882798990016725012) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 9150422815860589019164) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 9298239994716249522262) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 74772293779464) (lf 2105553) (lf 2105553)) (node (lf 3309863) (lf 111058593857558) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 8043708244528061857822) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107553867) (lf 88520215674894) (lf 6107553867) (lf 6107553867)) (node (lf 68726792233005) (lf 1044912086343401484) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211625) (lf 747687706016137252) (lf 3211625) (lf 3211625))) (node (node (lf 97318524510375) (lf 9371846803936382615596) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 130852689133594) (lf 5436416017) (lf 5436416017)) (node (lf 1007735) (lf 9224110705267177717774) (lf 1007735) (lf 1007735)) (node (lf 7600815242275805528080) (lf 891806192627138602) (lf 7600815242275805528080) (lf 7600815242275805528080)))) (node (node (node (lf 927837191354318991) (lf 9371927857734559154200) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845856939) (lf 8855392028460266979400) (lf 16845856939) (lf 16845856939)) (node (lf 8389369885) (lf 141300532691014) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 1126008766681628692) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915343) (lf 9371900838335818137628) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 17247944737) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 74774709747720) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1044925280483049498) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160329) (lf 7822203205952626606120) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468997) (lf 1157555955648282638) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590573) (lf 7305676342096147333132) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506545) (lf 8560181053094384680996) (lf 3506545) (lf 3506545))) (node (node (lf 1450033) (lf 9150666019036560490540) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 1044925284308811812) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523817079) (lf 891790797048430606) (lf 8523817079) (lf 8523817079)) (node (lf 7896161305839299887120) (lf 909834882371895364) (lf 7896161305839299887120) (lf 7896161305839299887120))))) (node (node (node (node (lf 109961364504713) (lf 8855139800492854706200) (lf 9224434995226674561094) (lf 109961364504713)) (node (lf 1532087) (lf 9297996782744185028662) (lf 1532087) (lf 1532087)) (node (lf 14899929286) (lf 1071947981584711718) (lf 14899929286) (lf 14899929286)) (node (lf 69827377979451) (lf 5503107092) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836387863) (lf 6715371533333206204444) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 9150666036628746534988) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 137449758998610) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 129749620047894) (lf 3440913) (lf 3440913))) (node (node (lf 1351717) (lf 6715398556030482104350) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 88519813808136) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608430249) (lf 9224263824355973709832) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457353) (lf 107757643005978) (lf 3457353) (lf 3457353))) (node (node (lf 59926403915789) (lf 8855364989270316662824) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330891) (lf 141298250317846) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735759) (lf 1044912087283597324) (lf 140203907735759) (lf 140203907735759)) (node (lf 3383707) (lf 765703201621360678) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1946296333) (lf 7379481339386699038744) (lf 1126027458379579474) (lf 1946296333)) (node (lf 104465954168998) (lf 9372026953419035902006) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368537) (lf 1157554858015686698) (lf 14564368537) (lf 14564368537)) (node (lf 1135045110511911098) (lf 765702099425329172) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 2080612379) (lf 9371729701549977747484) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 9298239990318203011150) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 137449758998646) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 909834881834975254) (lf 3490077) (lf 3490077))) (node (node (lf 161631833489447) (lf 7822257243650597011486) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 909815644810723340) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 639588118403596300) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 130849266352154) (lf 3391829) (lf 3391829))) (node (node (lf 6936768500368374268044) (lf 9372062974519473537064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 141298384551962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184944) (lf 882783596853805070) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 6862891436130552741904) (lf 1044926380934758438) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 25840603766799) (lf 8855337958876459368472) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064422427) (lf 9150566947541339553850) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967399051466) (lf 1157562556342026308) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69826975227999) (lf 1044928579017981972) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85837127663781805736280084) (lf 7822320292945868685340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 9372081014206750490710) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 891787497707847688) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 130849266352150) (lf 3162411) (lf 3162411))) (node (node (lf 89464347826477860678565896) (lf 8043744273325080887326) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 1157518572252381198) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399271468) (lf 891789696731136012) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3244397) (lf 8781415881189735350308) (lf 3244397) (lf 3244397))) (node (node (lf 105015105904807) (lf 8855355984270085161004) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 137449758998554) (lf 16174948559) (lf 16174948559)) (node (lf 16980582581) (lf 747675611388231694) (lf 16980582581) (lf 16980582581)) (node (lf 9371720687753653223440) (lf 1044928579018309674) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 82208726765350394861289480) (lf 6198817663272125448220) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 9150548940839411433544) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 1157562556476244038) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 111058593857556) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431767) (lf 9371909845535072895004) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521466949) (lf 738678858701897736) (lf 178126521466949) (lf 178126521466949)) (node (lf 16040911047) (lf 738665111182671880) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 882796790993436698) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034107016) (lf 7896026211044618059816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 1157562552718147598) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167084) (lf 882782498282045452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408249) (lf 909817290185850916) (lf 3408249) (lf 3408249))) (node (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 120960776315076) (lf 90170758971428) (lf 120960776315076) (lf 120960776315076)) (node (lf 66528440148023) (lf 909805197973864462) (lf 66528440148023) (lf 66528440148023)) (node (lf 9371909838938003128336) (lf 1044942872669470788) (lf 9371909838938003128336) (lf 9371909838938003128336))))) (node (node (node (node (lf 122893) (lf 6420178589958019465240) (lf 1044946171204354122) (lf 122893)) (node (lf 11363464596172608667668) (lf 7896134305132256542774) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901719) (lf 1157562554328760358) (lf 8120901719) (lf 8120901719)) (node (lf 8523833435) (lf 91262015455252) (lf 8523833435) (lf 8523833435))) (node (node (lf 1252047979033067543) (lf 7822176177757792567324) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 9372062994310682837068) (lf 4228309039) (lf 4228309039)) (node (lf 14967070879) (lf 1157555961688080488) (lf 14967070879) (lf 14967070879)) (node (lf 3293461) (lf 909817289648668694) (lf 3293461) (lf 3293461))) (node (node (lf 160532187676709) (lf 8043564129339985739806) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 88520081440780) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 9224281838754483224584) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195211) (lf 107760058925082) (lf 3195211) (lf 3195211))) (node (node (lf 97318390292621) (lf 7896161319033439420456) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271330831) (lf 111061479538710) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773452495) (lf 738668406630416398) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539327) (lf 8781532975879558823974) (lf 3539327) (lf 3539327)))) (node (node (node (lf 95118293082253) (lf 7600878297068635340824) (lf 1126030756914511954) (lf 95118293082253)) (node (lf 3825541145) (lf 8855337977568157040698) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 141298653642794) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 1044925280483049492) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107144219) (lf 7822239228152575868956) (lf 6107144219) (lf 6107144219)) (node (lf 516157) (lf 8855419056655101018196) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 7231754255613330292744) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 108857154650134) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 9297996769550045495326) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 1157552656979132428) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250187) (lf 76967558938636) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 127551268519962) (lf 3375457) (lf 3375457))) (node (node (lf 8707709974640019669132) (lf 8855220876281263800364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 108862456250394) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 78073244631054) (lf 132507192107241) (lf 132507192107241)) (node (lf 9371648630159615164432) (lf 7453367404769078444074) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 43433863667727) (lf 8855364980474223640600) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091610) (lf 9298276008120105762874) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869909) (lf 141300532396102) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711701987074490430) (lf 909834881834975252) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120957017759884) (lf 9298059818845317169180) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105533) (lf 9298276037806919712880) (lf 2105533) (lf 2105533)) (node (lf 1908965) (lf 74774709714952) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 129750291808278) (lf 3457325) (lf 3457325))) (node (node (lf 128104447402149) (lf 9150566932148176764958) (lf 128104447402149) (lf 128104447402149)) (node (lf 128657491869899) (lf 1157536164438687758) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104127639725) (lf 76973733003276) (lf 139104127639725) (lf 139104127639725)) (node (lf 3285391) (lf 7453367401470543560740) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 8855364991469339918380) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 1157518573728776228) (lf 14027432081) (lf 14027432081)) (node (lf 16980287669) (lf 8560054940210190172174) (lf 16980287669) (lf 16980287669)) (node (lf 9371765723749927010320) (lf 1125993373518938154) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 79724190736521) (lf 6715326497336932417564) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1157552661139882058) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 7919517716) (lf 3416479) (lf 3416479))) (node (node (lf 122056529404046) (lf 9371927859933582409756) (lf 122056529404046) (lf 122056529404046)) (node (lf 125358554284229) (lf 1157532865501102088) (lf 125358554284229) (lf 125358554284229)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1125991174495322138) (lf 3178821) (lf 3178821))) (node (node (lf 102816082665643) (lf 9297996775047603634216) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 93469293232148) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 1044925280483426340) (lf 3506553) (lf 3506553))) (node (node (lf 11879702697) (lf 9298077843139431333934) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 765703206922960934) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975031351) (lf 1071934784022396942) (lf 69826975031351) (lf 69826975031351)) (node (lf 9372062961325334003728) (lf 1062957272118689860) (lf 9372062961325334003728) (lf 9372062961325334003728)))))))
set_option maxRecDepth 524288 in
private def p26147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc3b486810ef219e451c866b0c0d16de16486750cf628dc33584cf098a12f42de85b707920f0c1e8857f143a288c3ef838f00fe0ef2884c1f903f625e400887dea20f0b2433a867b146e19dc51d82f9143a1524589833d193528ce1e8807c8593139451986750cf228e433d8677099613142ba82c9084210945138a1b05f20fda882c44b18f543ce0fd83d10b790b2633d8677146615d42bb8675098a0bac16f82c9215f42bc46242c9a1e6151c33a8679147219ec51b8677147619ac26582eb05ca11bc140864522061e241648241048619fc4bc884b0ece02d42de8013079a286a881c28108de181c32291018eee43fe3c58788a1fb133c17582e90086021a87dc21b0bc90bc617890f98e121b1408f50f7a0ce04da87ac6c30e0f1cf438350f3946619d433c8a390cf628dc33b84cf099613fc281850112f2286c27285770aea178c87382f9068143c62dc80530afe07a2875c77b0f191ac634386b0a1cf19e433b82e905ca136c2f284fb024205ca519ca3309ae19e433b85e30cea151c26584c507ee0e1c8758a1c9467135c33c86770a6e14cc86f85e30a6a19d451c867b146e133c26284bd05d20b7c0db90e70afa430450d84510a0228cc6528c7f088a322a877ca23092a24ca875c6750cf628dc1e48677147600d433c84c505d60b7c2f190eb21db038446250eb88d619ac26584c5050219143c786830e4e0dd4874c2ef07ed439e33c86770cf6133c26282e905be06dc2bb857d09b214d4292838b21cb0be42f145af986e2d040c78bf28b5b16bc26c85aca1c7131417582df01c9438663b83931969437e2768a04a1bb323486dc5d11955436627b831892d3140c4b450d78d8e1a263c1868892e31b444b8830aa1ab174c64850d389ca434633d86770a6e15d285dc205024242ea867c205024205c2866d0b50de9432e16b84bd020515b62b684daa19312d432d87950e7d0a3614690c782220382862c4ef0255430e02d8059103d42f60fe81bc87730f5424d90bd0772134c1a984330601173633d83e10b992cce5988b3305d9430617c84790715145e28b851b09b542fe33d85cca17b11c423983009073209402b88388de71bcc16649438b6616321dcc3d50772134a48cc94300b6016448c49439286015c4fc50bb82e205dc27a8146a15342a416650b9824205da1dcc32f077142de343874aa16b1a043bc496d92f20a9c4b646dd8f161b72859c53b09b542c60888481215f011407150ad8f161cda3a3c6850e8e12d2855c46b0a9e066c1ba86e10e531d2439450a98de21e563cb879497c70d4c2294be197c62f8417650a789c20bfa852c1d70315428e13582350431428627d84daa13f14cc2bd509d840a0a2c09081b697f72fec5fe82ec8167044c05984cb05d91b9e3bd86e6a137150426d509989ba136a5bec4e909de0e22057c113015d2dee5bd8b7d05d93006087811310392ffe5ff8c0105d9425e1148218a12b0bec26d50938a72424627c84da8167044c05940fd821e0abc07e508f8a7a136a846c1c3210d422e2a1835ea11310041fe84b4a10f150484346e98f2e1ba2843c26f0315421629c84daa10713dc7f2465f8cda197a840c78b0d6541fe33985bb20fb0b343b5876d0ded41ee0da812ca0f319bc3398552a0ef0694023475f89da136a3aac7830ea91b3636686a38ebe1a8a839c4c5097a115282ac73d0e251b5e36b905517a9419e35e86c6938331fc0188c328daf1b5c29c86770cea18cc13789c10ba24172397c67b0cf21cba82ec02d187d413e10a85e493831b5c29c86770cea18cc13790728cfb19f436849bb8da20c344b8c67d0e2925ae33d86790a4a149c18d8149061204d4389873d0d9d1cbe282850715991c3638687850e5d1c863b987208daf19dc33a905d0c62417433b86750dae18cc137896b20cd1b1633e86c492d725ac2728c2f025e413c16b82e903ca19ec1728c8d09be13b4645817317da16cc0a6897092d7131425e845309be139427685d105be0ba40dc812f05ae0794655867b0cea25ac5f88c330322071c4e189c1137e16044dd8353137925ae17282e9025e05cc2d9896b029a2fe24b5c67b0cee19d44b889b1136625ac2c3854f132e0d4c4c646d78dae417426d507589d6136a36bd05d0cee19d4319826f0dae2f24839c02d185d415e1c083008daf417433b86750c6609bc12a84d5098a12f4229867b0cf2132c17582e905be178c2f28a05043603841fb9075036e15dc8398b271776415c5e68bb303261b5c0be5073805a41ca83ac67b0cee0ba416f83810aea06e4027507384de41c62e88c3e8daf047c35e86d68e5b1bfc396506f8cf619dc83747358e7a1cd2399c75f0e6541be0d38576a0db0c74184506b89aa19ec33c84cf099613cc1a1852e8d7b1e0c35e5067a0ce30ea834c07f00d9419e0168bd0a0cb1b2409a4abb8bee2aea502c6790cee08a42f249c18cf619dc50289c08e471cf43915061805a00c45e246ff8f061bfa502c67b0cee15342a78a04938327042a489bea0bb150429f905d20c200b46155063846204da830c02f20b9417e1b282f6a0bb2f140188bbaa0b719e433b85e4a0b31e14386505797a2071c5dd50558ba22f2236dc7730db51b6636c86c98f0a1b22829c3930619414633d867503b616a2827cc91038e3032826c2e905ca04ec0b9504b899e132c824c30f0681) (q (ReplayFast.packedGroup 6 0x7044ee854b0ed72d045c680cd17991c96343869c8e2f000c58740518cf219d454f867b15361c5c4c9850321be15f402882df05d2070426284bd05d60b5c2db8b8b01c22f2c5d2810110b60124052894b0e4a2c3a38bd0df0afa014416f82e9038219d433c8a9f0cf62a6c25e82eb05ca0b5c0bb871714ca14045e585b7174a040400b894b0e4b01fc0738b668e2f15f416f82e921be070426282eb002203840244051a1be15f433a8679153e19dc550867b15360ba417289dd0a96326c280850314ca264c0bb80110fd60144472804b21c51b56276812a8da714f482846b3899e0bac1748011010d1a56271867b0cf213d40af85268afb19ec33b82e905be14bc2be84e521a2437c0db468585e61a0687a811a8afb00d433b867b0a5e06ac2a38675098a0bac16f84e50aea14cc29a857d01c223922f6c6b30f161aa22bec6750cee2a8433584c5097a0b7c16b810908de0a0432287910d0a1adc06c827108ae29140608a948af31a0c3b5452f8afa135c2bc40cba1a606da028c0cb031a152c01c8051168114b629784d50a590e5e25e82eb05ae0402164cb0315fe0c7458741258c0e0cac3be876d0e2d03de33d8679024a048429740618d0e1b5201fc6750cf628dc33c8a3900c2286c28083cd0cee28ec33584c501ee137c2f2803f138a07d42a5827f0b7a1d9c33f87890c8a11bc14688c4807f03dc26f86790cee19ec03085250bca13d429782c90cea0ba417282df219e048400081c1007e16dc425403f806a19d433d8a370cf228e40308a1b0a0210941e6866b0486181c3bc8681072e042c34b88c5007e1f7c0fd807c872f00d433a867b146e19e451c8061143614042128677147619ac88183970a921f7c0218a1c8b6f132c17582e5016103de33a867b146e19dc51d82c90cf228e40308a1b0a02326c2a48a1d0a96271421284cb05d60b942db8035008601143ef88c501ee0e5a2dbc6750cf628dc33c8a3900c2286c2808b8b098a0bac16f8b3f01ca23140668bca82af13ac17f40f7848602c442540618cf219dc26784cb01ee000403081570b6e0d1a0abc6790cee13ac2f14061899e03dc00084cb00c20d1427f86d305de19d433d8a3702ae28741e4867714761524235866b144e00d41ba87250e4e19fc34187670f1e16f4163864480c31b4c17782c90cea19ec51b86771476055c50e854915da0f2423580f7000219e451c866b05d20b9416b83311936140c4bc817702ea13ec0a38a27006a0dd42f687250cfe1a543a08767096a01843ef804b03f601e40d290f080c319d426782eb05d20214032806121dd289e33a8157143a03dc00084cf05d60ba404390ed0fbd1b4e26584c507ed055e07b80010cf619e426784cb02ae1b4c17c834720d6137c29346d38cea19ec51b815712f203dc00086771476132c17582e5144e152c4e290fd0fbe000c3694a278cea19e451c867b146e055c4bc85030592326c511c4df0e6d055e07b8001059219d426582eb05ca055c5c680b5109602945d347378cf219dc2f1415781ee000416486750cf628dc33b8a3b099e132c262854b1466271487e87df02ae0e3c1a38035008a13fc46283970bdb03dc00086750cf228e426582eb05ca10a436943978cee19d451d828108de19ec51b83d103f6043433c8a390cd60bac30387770ef219fc34086b30d2e1d0c06c8079096a03bc02990cb1265055e33a867b146e19dc51d854b138a28cc07b80010cf228e433584cb098a0bac17282df05de0be4513842108ce055c27f86070eee19fc39b83f1016a212c04590ae82af19dc33a8a3b05f219e417d867b146e03dc000854b138a0ba4172910702ed03de16486750cf228e433d8a370cee28ec26784cb05d20b940ab84ff0a0625e407b8b13068e05dc2a5854909de271450e812105f217b207bc6750cf628dc33c8a3902ae140c4bc84ff059219dc51d866b22124434009801110961f7c085842907a203dc50e846b0a9243b401a807d0d2a1a5c34c869b0cfe1a0434186850e4a1aac3a2876f06ea0dcc05484b50b720bbc1cb8a23209628bc2048caaa1db19d433d8a370cee28ec2a482c9168200ec88a40f78cea19ec51b86791472055c281897900221f7c009884b221a442416484cf098a03dc1c782f905f643b488589c50072445687188c4a21719d433d8a370cf228e42818979059219dc17482df0382441e09085eca1db19dc33a8a3b0cf20b2433d8a3705d20b7c5a0854b0bda271409081c081ef19d433d8a3707a219e451c84290216131417582df006a01f434b86990d021a0c35586f70e8a02a487686770cea28ec33584bd05d60b5c2378281096a0b3407b81011265055e26584c51466055c88383f6946719d433c8a3909960bac1728243221a1b4e05a884a82af19e433b8157161e16de26f85e282af19d433c8a39144e108433b8a3b0cd6181c3be86830da61de434086970cf628dc2db8549143a152c4e282c9099e131417482df221228cc1c781c105f6045c0ab85ed024225e2519c03500861f7c0868a328b6f0b2433a8679147219ec51b866b1626326c19b833d221216dc3b486810ef244348858a270842181a885c6750cf228e41648b13221a326c19b833d189e319c18d83e72216107c889c30b22230bd4887c6ff0e154436120824312f2004c425510b85922c4c64d8337067a19d433d8a372212) (ReplayFast.packedGroup 6 0x2fc20cac46f0afa065432241f586660bf2071c6770cea23940718ad681af11bc140864501ae06563c880f78e921ada071c099175d032e2a184da816719e433b82df05ae17b4065827121be234c26282df05d6038c11e867b0cf219dc33a866b0e2e1fec2978051079202cc3b58b4117e6241448388af0ffe065423581f50f7e19fc32240cb847a133c26286d70d66032c07b87890a7e14cc1c64789899e131451b84db09d60e3a07bc67b0cee135426c84fb09e613dc2bb8788819717b435986d7047a03dc299887309f613cc0658c1290e7298426d40cb89fe08f42f686d70d6603dc299867914c2032c26282df05d6038c33a82e905ca0b5c27d90e716562dec066898081ef19e433b8a610bc6179426784c505d20b7c1c781bd03820be438b80f709f613dc3c4cc19182616cc60a46b38c221acc86f88728d6708f402883c9098a0b7c17580e30cf619e433b86750cd614bc059876b1682241448388af0ffe11ac31e81f50f7e19fe3c4867f0ece16f42818501114e1acc47040cb899e131406586d7176e13ec4e584db09d61394530838f1205272e26784c505d20b7c2a0853f0a660e340de89038bee2f32065d0df1206014443980cb01662f32481c2d705be17b413886790cee1fec469c4d5209d1fee26784c50e2e28441c6838f0a8641d238bca610302136a35dc6bb11fe234c06388948d77240c4a080bb14b517b64e589f320e6131416f82eb01c619d426785ed0a6e150c1c680510d7602cc5e6876b195e320422588fe8d77272c2f6853705be0ba43fd45ed939627cc83986790cee0ba416b8189031629842f184db09f613cc27b81eb21ce1aec86f84c505be0bac07184cf05d221cc86085b70036021c2f68717131627b2530c2e905be13b427281c093e719dc33a85410c6527b659f8bcb019a2e2a4e5c9cb098a19dc33a84bd20e618cc29f84529397131416f82eb01c619d425e82d714c2437c4e589ed14b6234c05d8101128127b616f90df098a0bac071867513da23fc1cb890293db0b7c17481b70cee19d417282d70182241c457861d18822d2c0c78bfa93970b7c17481b70cee19d45938bbb17b22ecc0c789f313da18744e54a618cee19d431a46bb8cf219dc26784c5075a0d641af84d709b214d418a85e305f20e3a343c6870d75284633d867709ca14dc2bb49f1a0fa16f24c0c9050a06229a4b3c23d0cf219d453085031301240e06080b912c521ce17482df019607023ffc03b007a22ba38bc23d0cf219d454187ff129626da2f6c23d0cf219d448288a70f7e1c5c40d423d8cf619d426282eb05be17b411e80e512051fee86f81c0847b19d433d84cb05d60b9411e80b110e508f633a867b05ae12f411e82eb0202259c265809708222b423bbc28108de19048808604847b19dc33a867b15c60a04237866b047a19fc3c48a950bda2c8c3bb86750cf617b416f82e921be07044f88197172d1dde33a867b047a19fc3c4867715c60a04237866b0c891aa627782fe8bef02cc028423d8cee19d433d8ae3050204242f6867915c219ac26784cb05d60ba43548777047a28442db88730852090c05480a70002022c0438ac30ff6000c00289b314fe17dc08b812113e200e45d38b03068d2e9e0f982ef05f201441e590aa8bef19ac17482e5160605da11ec6750cf219ec57086a9047a16dc439423d847a04242148089014d17b633b86750cf62b8c33c8ae1006a16dc439810b0852090c2fb8a11174e2e342f64ba78cf619d42db8873072e259c04b8ad116cf132c25e84108bef19d433d85b710e6084c5b3803f0cea19e433d8ae1099612f45d784110bed1aae3bd86aa8bdb240c23780890afa17b405346f58dea0b325c6c4c505d60b7c0704b678cf619d425e82eb05ae084c01f8101012a259a589c4e10a492c0e27f860695ff181c86682cc95db042c055807d153f1aac3bd8696953713ac1c44a958a8e1912547c2430c0a02ac3bf8a658e921aba4a5c5051295291633d867509f207842d449dd98c631fc1c98c9e8afb0a0406d42c98afa0b2462283211899262e33d8675131614044ee498b8cf619d44c58a7e94730ba417290b88e2f140c38b4a378cf619dc519c4e50aed289e355877b0e851a0e34186988d731e5c35c4739a1d61ce250ec15d0da9286e17482df009207022bec2c9064a15f242dcc67191a100c65540b38cf619dc33a80b310b62b8a4eec50713652716655899398a60d94642498b8a06262a4a5c007161d17de2fb8ad091cb19e433b867515ca17dc56b485b8a9a27ca3efc4ed0bc9032e33d867705d20b7c065852e816719ec33a80b28afb0c7c63140b38a92153c4f8405180a2137c33a867b0cee19e454f84cb097a0bac16b80b30a4e13cc2f282130b6e00fc42d8101081e252c54780950bee2eba059d0df0afa19d433d8a9b0cee2a84059854b13ba014426f82df05d206e43ef8679099e132c26282eb05ca17942f180e104260fdc02482fd067a02140b881d921751fae46282f2816715f486f8bf300a219e433b80b309be17942f1821b07ce1fac0a488e5189e25e619e82fc91cb0bdc462d0f502391fae02880b309be19e433b85e30cf6132c262852d067a0fda0b2c67b0cf213d40b28526816715f4589867505d20b9416f82d7174e02cc42d80a517191f7e33a90e311ca15f433d8a9b0cee2a8416f82e921be))) (q (q (ReplayFast.packedGroup 6 0x2b262e98cb495532b245548c6a95a3131425e845514e529de60284031819269e33c89a714ed2b261cd839d18b51efe33b86750f7d2b1611885d117452b0e602823117392ac62018c98872b12f42678053077a32d46358c83136e0e5453949b798d6100c64849a78cf226dc39789a695530e546414a77936e29dc281898495472a8c8828bc8954711242228bc4935f19e433a823d15ba140c4d74a4f992232cc60c84cb097a0b9416b82370822293c5d54a31898a12f422b49d593aa188433b803f13aa185c5184aa18cf619dc11e8ad90c2e295254ac6790cee413a4dec9bd147219d426c86770f7d2a1664d8365189929ee186858d14a71d7438748f791ee02e45294a798c3e184c5584a738cee19d45548aab0c2a2a8a528c6770cea29ec539861514f127e633b867513f21884529861514a1163e2c7870e8ebb1dcc3ae4a83888e2a8a527c231080e28a2509c6c90e0121ce2a480508bef321464086510bed1de626284bd08ae19ec33b8ca919061f8c43987788ec71d8c63b49f98cee19d44fc8a4e8b1f1dcc3ae858e9397272c5428c6e93972a0c4e54a038cf619d45098a02952330fc2e88c2e937b19d426c8677137a18cc26a8679209d2a1e33c8675047a2b542808a7a943f287c2fa8aa6950b317c2038b9c9507100c2058ba2936f19ec4db4a758ba2322a535c03118fd29860188c8494872dcc2e88b629477174460649f38cf619e433b89f2939732542028bae936f26943978a74931719e433a823d131626dc2828a828ec7174c62f47138cf219d411e8ad50a0626aa368c1390d9e1b4439e86ef0e261d8c18685f90b1d26f64de89ca9473288c513c5cf0ba63252511ccb90ba232624deca23005a26f2511c02d17b126664cb89990a02260a4dbc6790cea262c4db4a178ca2163a509caab0b062a923adc7850eb528164dd8138934f14044d349f99592185c56549f395be26c42838a7c93db173c65549d58cee00fc50a8615142d1886311861d001d186e310861b001d27462e78ca293971dec62049c789aa0bf24dfc61314b126f62e78bd4930319dc0288a430c2a29024bccc91120f17446594905937e16044de4903990a23962e88c7a91a708f42f789ee90eb0c74179487396860dac6544801938e188c4ea47ff96960dac65747fb8b660e4c55a45858b0e161411e47e397a2112c65a47bf84de18ca3c4c05900b6247a3bdc5d3185d1de65498a910a96275238dc71b18811dae028867b0cee2a1c2c089d10a962a223a1c9f914d6160c533471b8ca230fa38bc9190fc51b66084808b047e02aa2edc5db09b507e633981f90a0a16f235bc49d0cd11ace36c817c8d5f0f6c23984d28b7719cc2dd40e582220392356c17f21791a7614086428d3712ac15e86688d3313844bc467f89ce0bf2301c4e70601036e084827d0072036a2f6c243085212d451380a68afb25c409b440983b2062a1e4c67b0cf213cc1988b12868b1a0417a42138a6e0596274906e824b0e0402440e388520f440fd810d0a02001403e832b0d3a1bf438d40b58e921a6a009c1fb07a201e2007c00f0cfe19dc33a84cb097a0b9416b801302ca02d419b85b710ea105411b857c816b19dc33a8345001e004c33c8677144619d4542800115ca08f433584cb098a090c87481248027003c05a8013066219dc265867f0cf2038626283f70bc502d633b86750cf20bac17284cb016a21d433f84bd081e179407182131475004e33c82e5001e19fc33d82e90a5a149427a8a0502e1003e17584c505be038433a86770cf22b9411e84cf0996003c1e48347150a140400943c9801e19d433b89070cf22b9411e84cf0996131400083c9048610a420485010a062a144dc8341002202cc400803503f60f44576808b07ee2b12204c00f00250f2633b8675068b0bac26582e50689004e33b8675099613141fb85ed1589003e33a86770cf22b9411e866b05d6132c17282ef001e2a140098001024a090c1a2c0b110e9004e11e86770cea19e4572850117160bac26582e5016a2c3c1e48874801f19d433b86b31426241c33c8ae5047a0bac26784cb05ca003c05a834510ea02cc009804f147226e42818b8b161e0f260528ba4802719fc33c867721c9003e33b86750cf22b940078241048626e40098874801f0ccc00086770cea19e4572823d0cd6132c25e800f10ea10a41e485031372004440081fb07a2180c302840d15ae102455082f9158a022c5c4871717051026084846d007601f434e86990dfa1db43a586ad096a10240544603847a0f440fd86770cea19e4572842902121de43bf877b0e921a5c357807d015600ec0458aa105f22b121e4c6770cea19e4572800f10ea10a41998001021208f433584cb097a2e2c645860701161de43bf8ac50ef61d2417c87430d5e2a8405483c908da422435b400f86660004084867f0cee19d433c8ae5047a19ac0078013100226e40fd83d10a06322c63187170c061de42f1877b05f21a5c550803b00f91c5e33b8675099612f420186b7881a2b5a092c3cd0a02109409246b38cfe19e433b90fa8cff137c27586770cea19e4572823d099e132c26283f7158a17b42808503150a26e41a08347002600440008875100207ec11e83d10cee19d433c8ae50486108417584c505be02cc01a8aed0116038448345ed971631341f68c8a8afb038c51d446b8322) (ReplayFast.packedGroup 6 0x2e5e17482e502ee01fc5c68048971714d41ad4b898f2219125c1c5a50cd12dee10185c896b72d645ad84d296df08040434b5f89e2136a541c18d15052cf610281bc965704040384b27851607f41764b2389ee0c52589cb3d16760bb2587cbc9178e0bb2581c2090b912b9610d812a95af13d456b4ae3a16a181a570c31f19d52b761eb831495af057c0a14839a1521972115c325107105ae0b5822b0da92b5619e90a695a318dc31982b70d6d2b2e02481fd052206e2563c63b0c9e18c2562c24f02e52b0e27582fc95771af45554ab58b661432559c23102712ac619982fe955b0cb418a4aab8296046a554c4f306620c5a552c4e109b52a5631d8550951f0c841854a83829204a253cc32519cd29de31d855694eb08ac0ad86d494d313bc0964a1fa1fe190241cc36505e51e5e0c887828f17086c2f4478586ca0fb417b478382a6046a3bbc3f907220c623b9c1e102851db60e181428eaf14e427b875e8e9f0a140de472d8e5a0bda3a6c333002d1d2e2dc85790df11d2633787768bdb042c2f641958212065239ec66f22051c663388a8e8d3719d434d40d78212035a37ed0c310711b6621186d88d3b19bc34e46078ce2181a06cc10901b1196e336865a8cbb19b432e46598cda196203bc10d00ed181633886048c7f19bc31f407d821a01f203cc10d00f116f633985bc8157042c05540a78216029a054c10b0151190633786408c8b19bc322463d8cde18f2321c66f0c8516e633985b88dc71bf437146ef8e921c62350c6ef0d411a3e377868e8d4b1cf4352469f8e7a1a7a346c73d0d191c9e3b687268dbf1db436f46eb8f161baa019c79700651d163b987568e831e143a7468b8f0a1a2a39fc7830e9912d63a584b48df31d1425a46f78e8212d2348c73f09690b3637c82cc879b1bdc16640338d2200ca07cc10701f101ee086807a81f7041c07d41f9879a07e235bc6750d6d1ab614286ac802704340094a038ce643ca4dbc24b219d021e08a8086810b045404240df8222037a06ec11101b9040608781008b9719ec2e545c98cf617222e3c67b0b8d171633d85c48163044c05846698cea19a2307c6790c1d03fe08780fe8207043c08146678cea199a332c6750cc9193633b864c851b11dc146496b852242c23b1c03f184d1b4e27c86d28df70b3425a90b70df51cbe24083888de31bc41664713859a1bf437d46e589ee0ed418c439780fe012a0f6c07f00d5079e0f382d303d90bae3cb86e4807f0bac2a0803e872b416435f42eb8ec60bac01f854307290bae26782eb097a00fc2a183b7072e132c25e840d007e150c26782eb076e135c3898a690e5e26dc4ca839312d50e561758a03098a12f422884cb081a32cc1ca8b6e807f00fc4de8a3a872f0e5c0b24a0394d2131425e8451099e0bac1db84cb081a19dc33a872f132a0e4c5518a78932b32142018c7a92d7133c17584bd076e00fc4de8aad12d51c4e1758a95196900fe3df803f0ec505960ec8070807f059438987bf183e0bac65a8a1f099e12f44ca83bd16ee0e7401f49958a8626f40ec8a4f042e062a01fc4cb097a103433d867919723294558803f154e280c552850302762652534c4cf097a0edc64390e11505287e38987bf14ea059450f84cf05d612f41db8a7714d22a0e25e84c508a6132c2068c8719322ac45418bd894ef132c25e840d099e0bac1db81d9210e321c55890e115a129d638982eb0f7e32d250fcc1f0f7f15043df403f807e19e433a8a1e94e714dc0d5818894d32aa41c98b5e94cf443c18549b7898a12f430884510996103453b8c09072629ca389c9cb152a1c4c4db84cb097a10343088a6720e627e2533c61105d626f426784c5097a115484583bd03b2294610b8146949f07640a349b7899612f420682eb099e0edc4e5872f898a12f430884510cea29cc1c98c85154619445654713899612f4206816505d20b946098c1d14ee1944534871282cb05944db84d70f7e288a0b2c72f02c928862758340934f4444184472f899612f42068a4f0c2226dc26b84c508aa422c1ae8391144229d44e5872e9317443c179472f861a294438a867d09ae04bc17482e50e5e269c09a81730386048c0c3416598c60bac6358611136e135c09784cf09960ba41728c6f14ce19440b284e702e60d044c54a4f85d604bc5274a7994f22aca527c4bd09961054262861108ae133c1db867b0cea2a8c4e58a4f14e62b2c2c08ac6952b0bac86a4a6798d631bc6318c7714ce194411e49b7898a12f452185430a82114429b84cb081a0bac5118aa3152a27e455089b715aa16cc42d4a43937a136a51dc4df09b524a6205830c85d719d44de867b0a7a169c2d481df0f7e0bac86581c307221b4c52184cb097a10342628455139624a464a8cb9175e2f540738aaa9253272c17282d7046e132c25e840f12522ad451d492997822e7456180e712512ad65628a0494d3437c0b94a21899e132c17d8340807f19e433a8a21157600fa510c5f30bfe2882533cc6b0b66319a4ccc67b133229a4283850314cd29a633d8679156a14145344aaf829e04da53aca7519452aae2248956943f287c55549b7936e32ca556c4bd098a1154265840d0cf619e433a81c315a22ac45518aaf155a2acc2f9858319652b465018ad11969266633d867913312ac663b8ab1197129de53b8c1c95ab318c65184031915)) (q (ReplayFast.packedGroup 6 0x17bc3024873859213841998c7f02a62c1a30fc4eb0bea103416480e1099e13141c4861f0ec71604439461f847a0b2426784c501c20e242fa867b0cf21d8c2a7861f152d1d8e11e82c909da038417482df0ec606e430987bf190d1d8e11e867b0cf227bc30fc2c90bde3212235c5f509da0384164840d0cf6133c26582e905be00fc0dc846b11a61d8c0c8861f059200c43b1c03f18560e4c3b148d397d20e4c5f2446b89da0b7c17480e1007e06e416484cf097a0edc2fa840d0cf619dc26288d313c22adc2d9854d15120e24270846a91a713b416f82e901c200fc0dc82c9099e12f41db85f5081a1314469854f0ed60e2417d84e1133211ae2358c3291a713b416f82e901c200fc0dc82c9099e12f41db85f5081a19ec26289df0b6615243b5838909c2270230fc4eb09be0d044ee861f0b6627322fac0e1195603841648c810b9e32bc3df8aa08b4f19ec33c8677153226442818a9c881b038465482c9190619ec33c8677099e131417482df09d613b4628838906ca014465985cf0bde32d454e8a970f7e152c0dc89d88593135c4698a6b059200fc5a38ac90f7e0b2616480e105d20b7c50842c994d6135c164840d168e00fc838440d94d6234c56488d305921efc61d42c994d6135c1648b4711a6241a164ca6b168629ac07090db0592064420684ed17f110362e88a6a8593234c4bc84bd0996135c20682c914d626f433d86750b4e0ecc2fa840300522dca2fac67509ae26f433d85a7076629ac33b89e713d617d42a489d306a618c44f28615135917d6070802916d50b2633b82c9099612f420689cb13d10b2616484ed09be11ae070846b19350b260bc84d701c226f433d8675098a0b7c1648a350b52303427685af0bea0e04863804e8beb13fc07084cf09960d042fa831d176e064462745f5801e038433c86771502140c4c4813b0bea286251ac8d301c232a40c884ed17e90b2646984d7137a19ec33a82c90b5225e2164c4ff02f2135c26784cb181a0b2451a813b144227ca51ac6770cf219ec56f800f01c228d42fac5f5195606445fc42c989fe19ec33b84cf099613bc1a08a7d059227ca535c8d309ae26f433d867519222d1c2d3803f076630bc0148b62944f1d142aa48d3944e234a511c23d0a92003a469c8d309ae19d433b86311445234e53584c5097a11543df88d30ba241745ea48d381c219ec33c82e905be30bc64a84df09da322c0dc8bed0b6606444694a8789be32924a0c6151281284627681b893f30e041ad49e38372011a39bc2f905f61cda4cad061007e2a4242dc0e1137a0ba416f81c313c606e40de8bcb20d22d4a3fdc9f915ca284418d867b0cf2133c26584bd081a2e7429c83b70ff62b345438aa70b02216c64147fb899e12f41db87fb13292e7633b8675098a12f43f1485b897a2b94265840d13f2284418d89bd0cf619e426784db0a720edc3fd8a87154e2b342c089788ff7038442d87fb18be2d0e2e88c6e8ff719ec33c87fb12f127e65728a27007e27e2597c1a502512ca6208831695cb0c6c4de8c1295b726f48424a5f9902297c550c031186d29ae07090dc94bf26f484d4a5d8bde196a50fca1f0ded16be2d78a5d17be064c5944a5d8322065c5974a5b899e12f436981d9077528de2f78cb88eeb181415387750f2a196a508c501047a17bc6428501047a17bc5138031137a32e484d8c3e93db321c1b28c5693ab1a1c25a497f937a0c52496c0e113d91b6e09081b88427053409a40e1925a084c4bf80e118662eac53540e189ba19dc33c84cb01c105f638186db02f925fe29b8bab0cf619dc26784c509ca28442ba896783560e2a38dc3911409084e38d86770cea259c4bf82130a6600c451b863302fe41c24d7c67d0ea5084e4bf8213135b174465c497f84262e7464c49679756240a3f1c4530c61186e0a48ae48427084c0bc8611175628c460c87e30cee186430d89be8fc71844109817918322eac51886750c32186c52d462192fe259c31089ae84271dec38d821302fe2842109cbab0c2228c43bd8213007e13fc38d82e905ca29cc0598b4312fe05cc82686d313aa32cc64185f50fc62b6a4bfc67b0cf219dc4d686210c2a297452f850312fd26b633b8aa115b6140c4d6861712f92b6e33c867715b6185c52b4b438ef629cc5d5857f0ca22d0c0128c8498330b7c16b8270982b063408d4c1396ce0c5a4cac99518b530364de867b0cea0ba416b81e503c60ecc2d342c982ba0b22604d0f905e530161d68bb2968f26f433d86750756169a5a1cb430ca22d1a5d3c17f0c651c6e2728ba7137a1c6c5f9c53714c129460c589bd14a12f2629b81ab030d1c6e38d8b9d8a6626f4530c4e509b51c6e38d89f9978a321a38dc71b173a435238dc9f90ca21844530871a93f3184416f82d704e227e25cad0ff0ded27e63bd84c50c2212f422884cb082227e433a8aa314b609745ea8bc9080e2e52496c4e7137a136c2998a38908b211404b892c97832f046524bd9846e08625a9c1c9038e2d4a5e8c309179b1a3c38a49c38cf619d44e14bcb82ba050a5e2c03118812f063288ca28c3f31fc62d831d1891186630c861f001d270e4f1890513852ede17482e505be0b5c5f88be1063a2f924f1c5850cf619d44ef858313c52ece29a838506b52eae2728ba78a6a290a5d2c31d05e6443c1844b9d937a19ec33a85310b51) (ReplayFast.packedGroup 6 0x25dc04b882e82331c1c17a40b394b202e447e403f8bc2135c33d8675137a00fc2d4824103be02cc08c802b16ed04660bc8118816702cc12082c909ae133c262832716fa06942068188864f13ac1cd8611048200fc36982c901c20ba4172840d06522a8c26f832702e61884542440d8166090426b867b0cea26f401f85a902fe2e34027439b8592038426784c515350906018824086530b2451842418482038416484cf098a12f416f82d702322eec620845704e2112c54d83278cee01445498617130109060708c3706ca13ac61140b3816600c408cc4d7007e0ba417282df05ae1b5c3df8bbb17fe29140138b568167046427580b282330b2407084cf098a0e3402882df05d213b40e0867702322a1c26f8c9b17e22cfc0cb861313b5046607082df05d213b40e082c9099e13141c6803f0cf619e417282d709fe090408c8caf17f62d2c5e281970da6275c4ec817312d1090627f80e105be0ba40e0867705ca169c4ed81730da616ba08cc2c901c2133c262838d0c260142059c2e905ca0b7c16b80b306d62ccc1b280b2807f13b401f40b381c2313c1b38b40807f090408c851b099e132c51082c909ae19dc33a84c5097a1f8c26282c9007e0b7c08c82410a36038417282e902ee0ccc0dc8011064e0c6c0a480b3218e0132059c4c5097a115c16b82df04e20ba407081b905ca16bc059877906520e6c62b87ff0d0a2fea1cdc0e10ca22714400432981c217dc643403f84820b9408c82e90a3600fc19481730592135c4de818714b62d9c18c43298232090428d80e105ca0ba40bb8011064e131416f90c71435090608c82c901c2133c2628329024609041c484df0849090608c832902460b7c17480e1037213841204329873600fc164811909ae26f4276840d06520c52206c2e905ca137c0b9439b89da0b241cd8c2b01c2320464184cf098a2fa40c8850715360384164839b1902320c08c82e905ca137c63f81770b660e5c235840d1671141e26784bd05d20b5c1dd81e91385103607082c919020dc42758c488737137c164811901c2133c26282e905ca13ac276838902e610941cd8aa109da13ac2838bf5081a3142283c54f0b66141a2a7c4ed09d62fc42068c4c8a0f046417482e509da05cc26782c9098a03842758389084a0e6c0bb867b097a0b7c16b823d08d60d941b58be118462ccc0c88397077607a442d8904884b046416480e1099e12f417482df0372109401f83bb12fd109607082df05d22e5c0e0440d89da133c16484c501c213ac1c483650cf219dc21285e70436103402881190292135c33a811d0d861b0439187450a0e16cc2c08351087e18643188ca48a0f11ac0c68554884b046417482e509da05cc0a483e70a0e0e6c2128bf518760644340905e884b13ac276850707ce0d9426782c9098a03841c4842508d5141e17480e105be09040dc446b82320ba4172817302ee0b24070867b099e12f416b839b13ae16bc1cb83bb03d21dac2c289fc884b046417482e509da05cc0a485b317e2417c38486c50062046c619818d0735108633c8677153a152c4ec439b8592135c01f897f0653296c0c3424182320ba417281730592135c01f897f14b6294208cc5f50842046420685b30bc20d9426f84eb189904662068119001e10842fa85b3073611ac33c867704820c9c5448a9d061e2a342f984df19450c9e16480e1099e131417d838884830464007840d0842160c1cd82c90cf619e433b84cf097a14b41208ab9136a281c54083bb00ca00644a587fc8483046416480e10cee133c26282411536298a120c40d0bea10842d98119001e160c2da839b08d60c0c1648425064e1bbc3bf84eb0592038433b84cf098a0e244c882410c0d0c9e0708677099e131425e832706520bbc1c48a8913fe26441dd8065000e1fa2210c4cf059219dc33d811907362adc33c8adf001e17d407084c509d6137c1c48a99132617cc567842120960d944f98c4c8233178426782c9098a038427583890bea103426f81190b661524028803118661efc5e0411989be046433a867709ae18c421f823d0bc2133c16484c501c213ac1c4839b0bea13b433d867905d20b7c283854f132617bc4f787bf0371141e11e867b0cf22a5c4c683510e3a1bfc2f78ca30a0e314a08cc23d09be133c16484c501c213ac1c485f509da103433d86791782184c62b89ed17fa2a5c4c681190a0f141c17945e185923214210c2c911c90e6e275840d0592038433d8677099e13141c4839b00a210842c08a988737137c26784c5081a187c1cd839108d617d426584bd05d20b9416f82d706ca0dac5ad8b3312fe0d1c03f810100d5108620685f5099e0b2426280e107121d8c11e84ed09be187c1cd8585072211ac4de867b0cf2263454b89fd062a0c6c43984210bde2fe2210c4cf0592131407083890cf619e454b823d099612f417482df029a04641798b5b180607640dc8c230322275a08cc2410e061d142aa86130bde09fc08c8a0b0bc22a2c23384210c8244043024873899e0b2426280e1071219ec33c8a97047a17bc651461f881a0e4423585f509da0b244de867b0cee2bac5f4861f001e160424989b1062a0c6c4398c490cf619dc26782c9098a03841c48a9906da0dbc33c8adf0482234c1f385e105ea283c38181190e8a154a469c6770cf219ec56f800f0cd62b0421087470efe)))) (q (q (ReplayFast.packedGroup 6 0x22bc614802d178522be0178031177121ce11485ea90df309418f8afc90b71aac37a483585021902404c6ff0d7a0bd4046811c847b022c044823c90030c9418e8b008fff0e14297862b06b91ff613286328f8f0c7c164467b89b213540b482ed034619ec0c441bf8f8e02543d741bb83760b6c0df47fb89ba2d7a3fcc39d20d91fde0fd83d10b751fa62cc8668882f090c21480a9153e01ea209c4170972104a302c24703fe04ec0ba44ab84861812081c4ab02051f8e1c089c68faf10cc2158316835b06b40d982ec8f970eb41ad42b7863216ac2d68539056d17362e68add217d1dce27c87728f7f13d4294477b8a760ecc1ad46a18d421c223bcc483218d09160a282b3048a003a369c4750c9911fe0d2818703120f24369442188fe10823b5c1a5034e0e3a3b1c4b7071d1d2624e862f0cc91cde2a182bb0562062a354c439086a1aa22d7c543056616ba210c4210c9a0a240c447238a860d6c845871d862a0c641b5c49906d51b4e0d28b2f0d2e1b4c09646d78386061a35ac189030e04a409686b505061b5a369c2830da51b5e15686d383fe0bb235ac12d049604a2357c16902551a5e0d28b2f049604b21f0c3e10b951a5627c81e1028d1a0623c83628cf70a0c0964679801a0bcc33bc68f0e1119d618f82f28a33094428c8176894f129c5c1466b82c6050232cc4fb028d1956052800c8ca7148c0bb462183b214f427c85f58bea102230fc29305d918660c58285030d10b60e78209030d0dae216836a84cf099c0c4437d8356012a197c37d065e0d8a2fcc5430bef13ec0c585f58286061c15582470b6d17862a181888b6f081414282ec8b6b050c0a084d90b5f0aac0c545a9822a044c0ae80148b4f0454087858583b201a22bec36105ed153e0a5813515761b1a101c3d70b36080c2e5451b863a143418490550ea1141e27d831489a712ec2618452899f136426a857b0aee0f742e544cb87c21712262c2af097b127c08044a380fe0e5c024846b8522431a228c0870402061a223c42f0c1d097629c84f11475036623790ff21021b7432180d904ba066215bc4a3056e1992220c5430316061c1428207038110961bf8b8a88430a4c2b9864c883f089c10c440d887a02c21e4c187055a06221dcc04f0092081c042439b8a664262007c00f164d0dae00786ae86d3003c1dc4363801e134a176c00f05d900fe2e585c5040606840c3400f801e28e429f803f14850ca621f839106bd0ba61b0839106b50b96059896085bf02ec468423d918a0bd2070c50d15061552031c3ad06bd003e0078ba30ba22eba007c6790cee003c03180e116ce2b4a070c679001e018c33d80e1065215245b38acc81f3125c15490c880c70ca40708a230bf2018c1fe8c9480c703e41fc8aef132a26f418c832901c2288c247890306d20dac1b1800f0cf219dc33584cf097a1d1c37c879d0d06196432d857f05860aa415383bb00a601e40318549140e01943fe40638cf619e44b280630ff1038686f8995137a132c25e8b29099e1314070823d0e6e0e2211ec00f065203e44ca803f01c226f433d86790cee0ba416f8a97153a10842a581b90f7e2ff411e85270a4a0f240a4831b0d0a315a11ec0f905be0ba40708329001e19ec33c8a97084206e43df8bfd0cee2a742a58995007e08f40fa8c57194a1fec2d98685196a05343698c1e847b0b7c17480e10652003c33d8679152e10840dc80f9007e26f41728177131e426c6528b1b02a62ff2007c00f047a00fc33c86770cea131425e8453209e18d21c6c88b012a204a16bc87f012e202211ec0f9146d03de471894701722902071c87912260304488405180fe005a007c4bd05ae16dc08080e1099e13141948051071a00d400780f90cea0e6c071823d01ee206a11ec23d0056240a11ec0e30736038426784c5065201441c68035047a003c2a58675081a245444a8043050211bc3e580d900261a0c35a440d8852090c26784c501c20ca4028838d006a08f404b841f008610940098697216a103430244258cea2d9c3fb441f899e1314070832900a20e3401a823d001e152c07c8675115e03de140846f01b203dc3c8864081c7133c26280e1065201441c482ef071a00d411e800f0a9600fc33c86770cea011402088350fae038c87289ce8737131416f90c7098a003c07c89030cea12f420684530736111c47f886f048610a43a4440d8ba20e6e4ca84cf098a0384194805107120f2411e80f9007e32646458adb0b663242194c0e1007e03e452f8cae81f324b41cd84cf098a03844ca832907920e240288651132610341cd84cf098a03844ca832907920e240288651007e19ec4de86790a4a0c6c2938149120603e46298c1d05e61c0438186c90e4204d42c2835081f310341cd84cf098a03844ca832907920e2402886550ca615fc01f867b137a19e429289030cee19ac17482d70882112c30a8a99153a160c2da858113fe2a240f58067061e014c4a48a8d020e03e420f89d4881b0e6c26784c501c2265419483c9071201443288695081a2fe2028ca2300a110364ca8329079200fc33d89bd0cf2149418d85270292264c62982f30e121b1408e821b007e416a194c9d106520e6e830877b0ba600fc4de908f19210ca630c84c50c2212f422880e10cf619dc2e98c8d0b6608f43098ad8864f09e437d42c9881608c42be42419212) (q (ReplayFast.packedGroup 6 0x43c49c81110552073236dc111017a232c087893904f60a0450485d70165109e089884f0222232c0878939020a0b343798a6521fe190452584690846022c37d80eb014d095e53280b5084e095a320c5d5016611bc32041f7822a1f840fb81fb12fa278c52a4657821e08ec2ec892284e7043c3c985d504e5194e0878111053a073625586ba827b08fc0fb8003059a073405a813c8a4f043c08880b909561aec08a87c907a209dc26682e3020a175c30789e512c218d427f8cb70c821e3c3c885790e8e195c3fb44ab899a12fc17182d513a2183a175c5410c6d0a6e26882e70b321722139c64112c1095e00283cf015604f6066807c817b02f409e421f8a7e136a09ec81505c60454087810502220b9c44687bd05361e6c47e813d0bae175445d88eb04e608ec046842315d2073445189e311f207ec37a86ab0dce02ac10f8001000a045c32988da839b000c0fb885b015504f626382dd02221e6c47e864d021e223414d81150f7a205426882e711f6090c2148527217e23e40fd83d104ae18940e6827504e622ac45d85dd09b604f445180030a06181c3be82290d06070401a807c827b0b8c16e82e7024206e40b9813d0315073608881150f7a07ec21482430ce2041438986f10f020bac30384ab0a0612fc16a86690afe044445181150f7a07ec087888d05c617c446186db116a015c0e6812f046d1b6e17182e70b4204ec3af817284af044408a87bd05ce13443cd88fd102a23ec12184290a4e42fc47c81fb0ce2131c16e864d021e223414d89bf020a18e435d85410a72125c36d82570e261e7c52e46db987230c42d98c348a4f044447d8671098e0b74326810f111a0a6c08a87bd020a134417384ff04ba137c30385c90f0223e40fd871304ea09cc45588bb107218e426c85410db6149a41cc4bf05aa27423cdc10f0222223414d81150f7a2054268863b04f227b447d824308521e6c31a883909fe27cc0f981f103f622ac45a88f90b322c0a4f9c429048619bc0828afe907318ec12184290f3618d43378111022a1ef425f810509a20b9c16a90bf11f207ec1e88713107241fc4f7c57f0cd120e63c9863b0c6a26fc31f811105ce134485f88f90a02236c3c9810f137e152407b8641099a12fc08884d1098e0b5423388eb05f219a41c48341075625fa3cdc66f022204543de810f111a26fc25f810509a20b9c16a8cad0cca1aec24b879b09fe42fc47c81fb0b6620e23cdc1110cde04543de81050f3623e40fd8afe8f37043c088888d092e134417385c90afe1974571879a93db18ec40a84cd05c627b431a860f137e044408a87bd13de2c64002800311b6148c45149ef822a044c4f78523002927be08a8113002d27b631d84bf05aa19a433285390c6d26fe25f82d50c2219944df49eb822a043c3e081fb1275233e0878111127a02ec46742df821e044416f480b821e0444089880b017620824f4c013019a029a4afc8fb0172257a4f2c0b908de258240ac10f0222044c41380b91029278e26882e70a3e42fa4dfc10f02221aec26382dd0c2219344f0893f137d278608781110c46185c172493f821e044430a82df85be24fa4efc38113f20d743e5836905f9277617382dd022204544f149db83fa07024ecc47708d5275e131818893ab2754585814d15f127560a58153181d274e0ec814293a3199412e8668894b129408049cf8a860d6a4e6c207010d272e1f983f506c5271e1bf835c938b14f40ef818a938743641b58b229383444418349bd86ba0f4c1af49b58a66191c31b49ad864a054c3c1850d0b271d0435f43d78b260f5c2e5499986660c5a4cac3ed134d264e0ee81d105d926462f1824d0bd5263e1c08358869b0d3417b498d8a82062c31c81dd03be19a24bfc53b06bd168e26c835b0b46062a4b4c42509360d72253c5410c8e139431b863321360aec2d086b684db421c1378543211609b4253863892cb088c10c426d8a8609b439b8638837f131c25f81bf08a5252e279833109c214a2462c4d1098e0e2446841bf918a0454088843f12ca0d4c4c6894b009225a400f897f087e23144b28353131a252c0888115009206fc4b4c3e7072225a4386494b92ca0d4c4a584eb0601252e4c6896506a6231421f894b037e263a4a5c96506a6045408880491295263e1c881150222263c202804916411c36186870d07c9263e08a811100922cc418687110e660f941f68b1e92d3100c5a241bf931a2594011802106060e4446284cd097e0454087840f17722e4c2c28405037e2ed450281c312d126364c6896506a60d5c3e588d1130126364b2835311a22cd40108bbe930325fc00f802716491b5611486d492ff2c740108b5092f3174c5a4494992922cb40148b1c92cb23142e8896492b3043c0898a2b12b20254434495b821e044c517895b012a21b24b4c4bf098e2ee4843845492cb24b45b8802717a5252e462894b003e17445a2494b918a17445b849498046007c5aa41bf822a043c0888113071a00dc0df492d822a043c03548c5918a0b8c16e82e705aa2f1c0108b12922b04540878913875a01aa462c8c512232d840138bc6920f2f5c2e78bd2918b23944624905a0ce046a481c14b0d09239608a810f0222239402448ff822a044402348e586a601aa469c8d311c700c40158b5491a730a40148b5c91a304540888048918b31e40178bc6915f) (ReplayFast.packedGroup 6 0x43c30e80a701721f2413b88150166151c2668105022213441e687130de60b3436f87270af21e4c8408a6504ae2514067813d01a6035437d89e508da034423480f70156254c2b3800105f21e741a384ff07dd035630e80a70172043c4878945022a1f2413b80b30a8e134417384ad01aa16e43ce85210b960364172864301de165c2cc8789129d036608a810f0c3a029c05c87c904ee20540598547022215a42b380e3128e00e40cd80db047a0dd206ac4ad00a6043c30e80a7017204543e480b30a8e12fc08884d105aa15fc1cf894f07760ef41a48535061e0c444ab848f0d76199c31b856d128e00ec1b940d3820a029c13b86f3019e1c4c3c983cd0af21a0c08a810f0c3a02e43e480b30a8e12fc08882d501aa01e425680390076038c07b85730ad60b943ce8643082e1844077857f0ccd033e08a810f0c3a029c05c87c904ee02cc2a3811107960f4407b879d0ace15ac17280e300720362053c61d0166045408781050222134417381131272213c3f080cf01a606543788671085213944da81f70d760aa40538a55039a13fc2e5853104fa291c1eb84da84fb041430e810f127204543f08113109e065437886710852034c0678111016626d40fb86bb0552029c52a84970a8e0f1402c80d503e627242b482e508de1d1c5c440d5879a1bec34180d500f109ee2378644839b19c42a3873d0c0e29643c085690e2607cc4e441958c3a073406980cf022a1f84089884f021e24e40598547020a04444da81f70d7619b40ca8a5503f6029c38984b108461e4c52586450baa29620cac10f0222187405989b503ee1e6c35d40d3819e04543f08113109e043c49c861d0166151c08281110596090c11d86f1141212ac35d84970bae17641728a4b08de108c0458645032a1e4401c803b0e8e272407b83d10ad62952067c61d01660b14163827d01a609ec06782811392282452c856914aa112408a87e107a2044c4278aed084610a452585d90de111264e480b30abe282408a87e10226213c17182e70002000c002897d147a048428b817687df07ec1e889f08537118c31e4075821e044430e80b3136a1ef404680bb03ee1aec244866d022a1f04232880b020a17542eb89371242108c045823b00e9023630e87bd101602cc4da8547022a043c08281110f6e22040fb848b0d7619b43be85d50bae232445c845f084608ec04680759722112c2248b8507de14d414d873b215a2c7c35886f700ea02aa3bec10f02222204154848b022a1edc40584cd05c6044c16f893f08c618f43c3878f0f2a15e432e857f0c1e13fc50188cd0a3e14743be88988f7b02cc4da861d0a8e13341718115021e044408980c1018e1ecc40181f70d76188c244829d0f7a224c13c863f0f0e1e3c3ca85790cba15fc30784ff1406223c28f851d0efa21da3dec10f0226044440185d50bae222443e808d17211e76087811111f202e44ae474b821e044430e84bf05aa199435d84cd05c6183c40a80b3022a044c2df851f0a3a00743ce874b000600243f3479d821e044445180b9121d1e6e26682e30c1e04543f08113109e02cc2df851f0a3a25f43bec01d00061d2e58c8b170ca22c5237ac53114c11bc630e86f114ad0b9630e810f02220b92378c10f0222257a36dc341002d190627c86688adb14cc2b6462589e22a9230ec0b3136a241a30bc5cf17ad17b629887fa8b370ecc4bf459585ce0b540f184f903d1109e26882e705aa16542e584f503c9105e0fd85b8854b07ec1e8874a854314d414dc38506b907de25f82d50cc902ce05982e705c60b7416a8b0f0ba22f4a078c4cd022a0444268812506be0eac1a040ef81de187430b896281df250449c40e98222043c0898803085203262558890816703a406480b281db42fc27f860681d7134417385970b9103a6059810f022203a405f888081d3031405940bd897e0b5433440b3821e044405e893901d2295405982a9054a1aec14d89f68167044405e88cb021e24e426882e701d229542e490bf01d602cc140846f0afe044c42781f714ae10a41218427022a1f844df810501da1aec24b865d0f3a1e7c3a38713078a07c4523859b13ed03b626882e70b9204543f0810f1272041414d859713ee291c0f88495078a1bea075c2dd098e097432640e9822602f442781f714ae10a412184270222232c08a87e1021e24e4171810505ba131c17381fb07a203bc059864d01d2029c13d827d019e034c50489c915da1774000800312fa04844db8177037213d484d40e98226213c08a87e1021e24e408882a901da03a415282a10d76105c4fb8a1510720004001860512f9029e07583d103f61bec16680d101aa02d4532801301ce029a075c1fb01d503be0fd842904860a042f680eb81e203bc07582cd016a29944f445ed850211bc1e881fb0852090c37d84b501da03a43928013019a17b20fbc427017a044c4278111022a1f840878939137e1b6c0fb823f047625f450489e30956295435d83d1092e044c42781111196043c49c81050bb2175c52580b308d2108c50f4427817a043c49c89bf0222134417386730cda19bc5788a550d7602cc31285c9217e164451d41f7817a073436d81f70226213c08888cb022a1f840878939137e041416686f314ca43fc213897d00061b643208a4a884f02f40e686db03ee04543f089bf13c6109c1e88a54839b))) (q (q (ReplayFast.packedGroup 6 0x221444788871106158c2ac80750a26136a01dc10f022201344498547097e0b5401d803d016a1d9c87f86650c220a6a01ec03b0afe043c088804d1126118c337854701d204543d98105110e121c01e82a5111d013631381f6807b044408788870a6204543d985990b2221ec037805b09b6044408a810f0f6615942b18879009a221401e8b1c8077151c074810f022212fc08282d50cce184431388930cde118c01d8887090e01da01dc10f022212fc16a86670c4e224c308854700761d9c87f829a8077043c08884bf05aa199c313889308c619bc308854701d2041401d888b090a01de3a38791053500ee2998547021e044408a87b3099a134425580ab1122136c1cd84e700ea223c50185012092220a01cc4bf021e044416a80b30a8e187401c80790182031c05386bb011a01dc25684af090e221c01d889304f2190c3c78579016a199c2998636816b044408a810f0f6615fc2cb8417111d00ee08781110c3a029c35d803900f2031c06080b3011a01dc24388870156110c25784ad0076044c4018243022a1ecc3388547020a07dc299856d09b622142b780e3009a00f459b83730bc21cac5968259016902ae25f82d50b3e19a2046c61103ed01de08781110c3a029c35d803b007201e40608113018e200c21481150f6619c40598547097e041416a80ab057e0a6443d80cf00ee224c32187910e8e0f2c1e88885111e156406a4077816600ec338861d007201e406080c7021e044c0888803085202ac15f80a70d760a5c43f829910f6033c06986e304b20b0c08a87b30a8e12fc08282d5011a1be42bc8077110a036405d80e281b300f40cc4077811a151c08781110ace15742b98077111d033e087811108c6118422f8893110a22242ae80bd0b42176a03bc111022a043c3d982e705aa01dc2dc88770afe04ec0c481e48157043c088861d014e1aec01d803900f2030408980c7100610a408a87b30ce202cc2a384bf05aa02ac3b880cf01c609d40f980d30966118c2308893110a159c44789ef0b71034e3c98547021e041408884b50c86023444940cf8222045408787b3020a033c25a83cb07a222142b5888e819f043c08880ce815700ec30e803900f2030408781130222031c4018243022a1ecc33880b3020a02d407180ab019f118c23088930ae62212055c61d0222043c01c8079018e041401d8671018204543d981131006090c05a80e3014e1aec21480b30a8e12fc16a80ab112602ee2b4888f13de0a9205ac27503e61c4a055c03b0c3a00e403c80c1021e044c08880c71006090c21481150f6619c40598547020a09e432187130f2207ec0f98747111e038c1e5856b1109029e01d861d007201e4060810f022604440638803048610a408a87b30ce202cc2a381050c46122414e80a71126118c13c86430f221e4c3a3871307960f440f98885111e15ac07140a780f20a7401c84890c4600ec30e80c1021e044c08880c71006090c08a87b30ce202cc2a384cd020a1344053846108be221444485670ae6223c07181fb04ea0fbc38984ff0a021e7c441865d0cb60be42c085f30682221c187888a814f02cc30e803900f20304063808d053a1224311803b021e044c0888803085219c408286910f2a2972046c111022a043c3d983cb07a222142b3888e80f300e430e80bf0c3a00e40878111018a220203bc503140501d626882e70b2e172a01dc0790072187401d80bb021e030449e84650166151c08884d105ce26d40fb80750d760b7c244893f050219143c3879500ee0b0c4f5865d0a3e15fc2e540778076187401c80c10176043c49e807505be0a0423280b30a8e19143c7857900f204543e084cd05c6183c27f851f00ee16f449d40798072187401d80bb021e030449e8113104204543e084650166151c485823f000601d416f82810c8a1e3435586e70db224dc2ec89210112087203bc3d1079e24ec28e8934807700e430e808d021e044446780c7112100e608880391196187408780c3111900e630e80b30a8e045408780a7102a02e43e480d301b2033c160825b0ca61bc4214803905ca279434e878d0f1e1aac341803b0156033401380768077187405380b9021e04543e4881501a6036406782c10166151c12d803913ca0b9434e879104ae25143c785790532247c14b892b0002000c487860509fe1484501879c8073187405388150172034c06c80cf0ca61bc4214810f02220a7435d8299123e0a5c4958259022a1f2413b80b30a8e12fc08284d101b61e741e8803901c615cc4a3803b08da03bc3b780b50e521d1c03c83730732014c1a4894f0b4a0eea077c115021e1f241e884bf05aa27bc20b403987a200e40cc86e10dba02d43b3807d0b7a000400184ff0c0a243a06dc4bf05aa1fa206cc115021e187405380b90f9202cc08886730cde1e744b085670ad2251c026803b15cd034e08a810f0c3a029c05c87c9016612fc08882d503e607c40fd80e3123e1e742ad856901a603562cc86370ccd034e08a810f0c3a029c05c87c903f61e74059811103e6038c2b58947007615a417285650ab607c448f863501de2d24539842709b5033e087861d014e02e413b8815020a044406784b1084610a44a986f10956195c35d871304e617544f040cf821e187405380b9102a0444067824304761bc449184ab0d76175c31a89e10e96149c3ce40cf822a) (ReplayFast.packedGroup 6 0x73678c802d1f8503e627284eb09be3ff48008fff01f21d8482a8ebb02a3101418640f989d6250c0e19087200502762e8815107da386c0a883e307d60fb41f483b30722174c2e884e509be0c343858485090e122404e8e2d005a396204ec30d0e161bfc43a831d0e221a8c387875d0e7e10a41b681530b6614242c48671039a03e404e44899c5e00b472d44879c5600b472b448589ca137c26a8e81090a10a47414485829205344e98e4c82a30ecc1c885d30ba2139426b847b1dbe137c7708edd063a16cc17a870120b21d043ad8305156a14244a1858907f60ffc0a8877488f71014127446d89ca137c26b84d503be074c85f85aa88c7113c231424f861a1c34385843f0dfe093a228c4d708a23db475084df09d613947bf8f611f020c74236835b06c20bcc380905900ea3e12236c39107660c247c1870b0e1e16cc39f875d0a1216242f78f8488cb42347aa446384de421c0ee81890202010c035445188a211862e88f7488bf0d4c22684a288b7135c1ae836105ee1c04381875b0e8a116a228c4eb0ba2174c2288f6688b71624563855088a3139426f8ea309ae101422d870b0e1e114437f873f0eba0fb471f8e411c8e0c7422f835f06b6113c1b086751992116603f845920d1117e26a83910766390c4a18ab50386052484381431c6e071c71a445b880a1034186831f063a0e4467c8f8b06be41a403f844f08b30ae4035445189ae1c2c38886ff0e660f9421f824e85730ae408043ef8e5a0f92160c2c107de13ac6f243ef858213ac21d42c185820fbc20bcdbb005e37ca1f7c2c10ba2137c2728db307de36e40178dec87df0fbc18e840d0e161bfc17a887507da36941b28da287df37d40178dbc858313ac1f7844309ca137c1608def1bfa37ec1658b6109aa0aac6ff83cb0292050c0a28199039e08cc1e282ec879716cc18e84d7156a146c3a883910e0e0f2c1ad42c189be17442e98df11c0a0c741608db3081a1c2c37f82f507da36740168da085830c7426b84170e0221d417a836107da0d741ad8b4d1b52126c22682ab05820ef2224c2f50847443c20643ef89d6137c1f784230887379421dc5d11bd5108e26f84231baa37bc6d88dfb029a0c741648e0088530c7435e86ff0e7e046c43a84278a9a143212cc31d029a135c12c82670689108e2e884231be102c61c880b088471744702842307da369a211c31d05ea1c0420bd0591b661036202830a87df37246e28d9f1b5a372c6e183d787da10141e6c31d22250aae26a81db055608cc0a343cb86c221d2058c35f087e0f92022d0c7008a02c2020d0c7008202c623b835c815f02bc058843b00310f1626b81a913ad0e8e25b84c1081d0e7e023804b0902431a0cfc19f03110e66121836307420d6a1bac3d307110dce1af835b093211cc22a432f8752090a187c28b03710b961ad849b08a90b7e26183bc853b09a414e42cd8e8a1b02146c28d009d0b2e6dd82c7805a3772162c189058a0afc1c4804e858b062415f804f07be011a155c4d709aa0a940ed81d3028e062c15582ec84870dec12142c3863e0c2a160c37b06b60f64024846b00950afe14390c6857b14bc02782890ef10ade24f80fe8553080404242a583b6186214ec263053a073c176429d84c6061c0cf82ec85372dec296429787560d7c4e1835a84af1b2412b428588e211e41ae427f863a0c2a13ec68f0ea509d61d1837b06b509ce385830a84cf063436b425b866e0c5a12cc31d0426284c17a42578386084a127c57d06b9029e0d480a684870e0c1b1423d86d60d7a11dc4b908a9074e0cf81d3030d01ee123807a843b043415240f9820e03e2060c4e9018102ce23c80b283f713dc15b41f78a661ffa0f9c32d065d07c62fb8658839b042c38c408d87a602320cdc37f12d106660eb85b4832b2734228413d8bf2196206bc66f01ad04ee1e88416820b11bc41a41038a6a271a07bc4ed10e503c6310869481df11bc34e40ed8a860d72075c2b5094903a627d831881c713a483d40db857a040a06cc4fb062d0356129840c81a70ac43a440cf8a86062a064c4ef05f903060d3812c817b0c9417a40bb849e02c205ac365174902ce1fb84c9071d02ae149847b0c99029e2a08266811b0f54561407d873a072c502407b856608da03cc45b096e116203bc28505a609a40db407588160c2a026c75d0d9500f626c84d506ee0bf41ea835a807712fc16a84f10cd1000601c810f02222234026810f0226044440180e9007600f4449866f08c604543d98887078a041424384ab1122090c3a3877f09a20b9c000807501da223a03ac10f022203a401e88930cde04543d98887078a041425a87250e8e1e440fd807d00f600d402d887b0d5a21e413f854b0c89000608781130222200c08a87b30002000c00288771106133425f82e309a20b9c16a86650cd218b428b817702ea0d1c2779090809b043c088888d007200ec01e889308c603240878111017a044c40182430afe04543d98039111a00ec075888f07a207ec074804d0b762b8c3b4404d821e04444468039007600f444980bd0b3a167c26d857f01d6223c33980e9022a1ecc08282dd09a2131c17384ff0a02140c4418877009a222c24282a50a96152443c88850246070417d80f10711013626684bf061e105201ec2dd098e189c326403b821e044408a87b300760f2c1e883c5079e)) (q (ReplayFast.packedGroup 6 0x13ac272834508a21224115802f1c4508ae18f802f1c5608ac716448989d6137c224802f09123c62228c4eb09be1144245802f198d122e20284e509d6122c2e88d0e89170fb40178ced06ca0d3c1f7434589ae122c66c8e151d963adc766815306420fb41a2818d0322174c75884871da1122e24584af1ce6397c73a8153064210a4385840c895f11242448ff08917333468d83d71a11075624581d5084700bc74341d583aa332471f8e391c820c84115c42304550756257844903a912be0178ce0891738ec74f8cf508923d7a244c32107d62f342064449863e0d061f6844885f7116425b84bb0972128c05d82fb068213741c440bb80fe02ea04ec00b09ae0e4404e84df09d61394033846d095e122c258832106121c2c05a86ff1cc208ac73d40b589123ae405a8ed4896300bc799448b9ce2122c76444af9a32348468580b51a4512b618f830889570634243448ba03e12261908bd107d5121e137818888db3ddc1f4c02f1dd90276272809d0722002c26b84df09d6019c23683e9060e3a340178eb687d30fa4243802f1c56388c05a8e2c890f39d47398e5f02a60544214870a87d310141f484871fe200bc78c4487863e0fb44e0446d88a2336422fc02f19a911462288cc7005e3332228c40508a200bc6728ceb07da0c744e044519a36342418e899487d30fac5e68150860f0c7c4ca8e15039b00bc706409d8722002c26b84df09d61394033809d039a3a7470783ed00e5073620281cd1ebe07560178ee6839b01cc18f83ed060e390471d870b06ca1bfc33a409d99e233e467a80b519f5019e03f8067013a01a42548101059e0b4c0dc839e813b01fc1f483d30712130404e834103c207540288ac50031019e0e684a902020abc033818a8177014405d801887d301fc565839686eb06ac5398bc904c601941cf41cd80fe01a40ef809d06ea128a04ec4b709860eda005c4d708a202740058e691d7e07344fc835f06b63fac1fe83611a26029426f900b064a054c33c41cd813a002c79281cd057b00b47e640af815e00520e6c00b013a135c0e68081a01e173c806400b813a114426b800b010227e41af835b06c20ff426f83e9057a117c231831f05e600b43808f331d261a2c1f54463805a33a222fceb31fae341443a867707d50206005809d08a2020427583e99e2e03e60168fc08103137c27280f901020af672a802d1c5103e61c883b301f2135c15e83e908be0d741b08ba508b90fa622e831d06121c2c35e802d1e6a1e5c67442bd8722135c7ec8fd707962e940a983611a0a117c1ae40818722137c26b808106ba0d8415e430f944e1c0a15ecba508ba3f5a040c4e507220ecc26f80f90762135c26a835308aa0af4142847708ea01fc0328081009e0c3c2f3851902860fa42318ed31daa336c0a983ca88c7117418e83090e161a2401683eb19d111760168f3287d33f647cb8d051fae052c1e540f99e6e00b47ed4073863e269a005c09d08a2135c07c845d13f20d7c1ad83e91cc23ae41c18455093e0594038806b1f36070c039807f1a16052c052813521ae002a22ec0f9013a135c27581cd08b73fec2e78ff8809b1634026821281f3027422884d705de03e45d9835f06b60fa41b083830842115425c849f07ee0594035807f0086062410a84df0bce1804200831d10ea1c043a0850f029a054c68040f9813a114426b84d507220e941d980f9039a116c22e85cf063a0ec41c884d706121c2c35e86ff10ea0d841ae8455057a11dc03f804f031a1e0c693445da07640fc2d9851b029205344e98fb488b7137c26b81cd080340dc2e79034857b0d4c22a8477009103e626b84dd070a06ac539803f05790276275809d01f20e8a1fec07f08b2127c03543a38ba23fb207cc09d08a203e42e984d706b60e0c1af83a307fa113c22c85d11d8a39b41f18d1487fb11541fe849f03d90ff67638e6f07c6345a1f4c35b08c60d7a1d1c4df074503e62e9809d08a2174426f84e5076603e41d18391203a0fa47098ec11d863abc1f685b303220ff44d6845f19ad0fa626f83a307d2139480a43e987660e441f48d1508be10041f68e6c880340641fec5b308b50fa61f18e6b1ca216cc0c889ac87c70fb40a983c7814a0c9405e867700190e8e2e8901081f30ecc1d883a509ca13ac26f84d7039a03e480941cd814e09bc843818900ca0114024835304d903e62e2839109ae405c6388c751d8e39bc80d83ed0b6603e41ae836105ee1c04381875b0e8a250c082c2670aa903e61a9845508ba130414283a308ee11d41a08a8b157a23b45608a6f078e10041fe8b9502090276228809d0ba2174c07c81cd09d63f241bdc02d1e3d0c362aa85050235073626b835b06be118c275900281f3135c1ad837b06c20d7c21f85d30ba2073407c831d10ea1c0482c840d1d3600b475a40f989be3b7426f80f8839b139426f84d709aa11b40e6831d10ea1c0438190590e821d142068ee11dbe16cc55a8555029205340c689d3031209bc75541cd9dba03e6740840507da0fba04ec5d30ba2139427584df07220ecc04e80f9039a393c0168e22839b17440e68ebb07660e442e981510e161c3c34487550eba0c341f183eb090a117c1f48f1b005a3f121f4c5b30b12193c1f4448599ca00b468143eb8642054c32a43e989ae0d74318836115290f8e7e5802d1e410c3678e802d1f8d) (ReplayFast.packedGroup 6 0x4c2a5809d8026027417d84231d3d0bee17d802f013a3bb470e855b07ae0efa17dc09d00260bec7bb8e3b07ae13ac7af42fb813a004c293409d89d6027206dc07f20d201a40c584a9055e0402058c4d701b5027604e80b108da174475d40b185f600bc17d83650a3202c40188e8a816305e443a802b0e0e0fac05842fb80260c0c7648e151d220fb426f8ecb063a0bd42a480271d62002c0118d4a813b0d3c17d809d005e147e0188f00869f0bec009855e85f702741a782fb005e10b60188f06869f0274009834f07f73f440168f2a869f0274009842d0aba0c741a0802d1ca5027604e834f07f612d60178f1687f70d3c04e802f0ba20fea1f7c5b300990d3e04e817906ca0bec017851310ea00ac38384b485f70d94202802f060e0c7428f83ed0f0a0fbc380834f05f50276009809d0abf3fbc07ec5d11fe902762168013060603f40108d87004e027207ec42d0026157418e840d0682415401383eb01f915762e884df002640aa216c0131e2a3cac71383d70a350ade2728f1a81fb39241668da281b70adc07e80db0c710aae26b842d0b8d0a9615582a48ab713b426f8eee8a4f13b4293455989ca40822a4c70120b2103438380130a920fac74f454d89ca39d22a5c4df09ca40a22a4c0130e024164013840d1b5e0b34752452789be3de228fc4df1c55147626f901e8a37137c79643bf89da13ac773405d804e3562009c3bf0026017428d802109da3bb228dc4ed1ac90ffe0a480a307fd0efe1df8023077e004c02e802d1ab1146626f8e9488db13ac75c43bf877e11b4275801300423c5a236c3bf00260174236450f89520402236c4eb1aed0ffe18d801a877f0ffc009846d077e008400f84b4877f004c02e8d591ae6009c1df43ff802601741ff850e8a2f137c2728f3c8a27137c799450f89be363225acf071b760fac1668ef887ff004c26f80211e650efe1f58d37059a35aa009c3bf0ba2004c01083fb89d63c7a1dfc4eb00260174182c5d11af1093e0a68033920a084a009c0330046004a02ac5d11c3500ce26f84d700ba00cc69e83ed1a9e0c7417a870120b21c14399805508063542019c24f09be00ca127c4df00ba004c01680d19ab60f5c69f401389be004a058ce8b1b560b34744405581620c12009c013006601541f6805d01a20c7417784d7134e0e441af835b08e6037c27280b3071e0f6c1ef88d7006e1f92068c0211d2901560108e0c806700cc1f68341063a008426b84e51e7a0dc4127403380660c74206870b0dfe21d4010837109ca38b2019c0211c55004e02e84b51a7a353c18e84e507da0bd4380905905de01741a484d7134e0c2c1c883fb07fe0d7c1ad80b308e60e3c1df83db07be0f743f28a6f021a015433980130d261a0c01986f901a2037c46b44b589da135c25a850987da11ee23d82e9049d12d602e8d471a8a350469f846d004e0fac25a42a589ae13541524155841242fa030c15500c21dc2280c37110e912d669682cd1a850a960ed82a5030e050c10281c080bb13ac02e44b1886610dc02844af87fa0d7a236c31d09ae117e82a870708bd07de26b84dd17660a840d58a731792126c101804f03ee1152033c04f08a90176033830309da027402e848a879700b47eb405d89da0c0c04e806700ba08ae0138f1680bb13b4181809d00ce12c42768303013a139426f806709aa017425a80271e6e3cd41ce87f907961c3c0a4814d045501762768303013a019c26b8275095e140418e846d004e19f402e8ef88a03137c25ac0271e65041626b86bf0d821b243a28105042508ae77c875d045512ce2768f66839b0d840e644b1804e3bb2257c4d703a6137c27684d50556076c0898115099a1b6c0a3405d87d6084c82a805d0611122e013848980523c1a236c31d0e2a1c2422fc30905d221d2033c4eb09da17440338303001611460138f1e809f0e0c1ae8477009d109e1d989c503be0d7c31785b087d7053426b86c30d9e0d2e08d82670425096612c835e868b082c0a3406789da019a17dd05902a1019e26b82fb06b60e4426f8067068a265418e85d11db90d1603383030016009c706406789ae0bec1ad83910606002c033802706531744718424f880a093a17dc36109be0c0c17d800a860f262c20642fb89ae0bec1798701004e4164206830b08063a6a17dc31d05f6009c74a42fb863a101412783ed004e38aa127c24f06520fba166c5a70583135c26a81d90bea293a148c31d19f109664e281df098a01c20a3c143028e091c0bb422b8eda250a0eac017002b005418d81490d090216166855480830d6c05a83d9010a0ee416d8040839b0e445d240b580960124148804480cf0fb423d400b8582002c04e806709be13ac05a900501e300bc79240b5816a03c40e681d5005e38920eac02f1e263a3c1f18f26839b00bc67340f19cce344475e8fe907c6401a05acf6b005e3ba2033c00b09ae0bec26f84eb09ca019a04ec2c10016027417d80f109be13ac272846d039a075425880b5005e38a205ac0b504561a2c1f5802f1d2508ae380802f069619d478b41d5805e33a20e6ce711a323b2480f8fef2042054c19083eb0d161a3435f87010ea21e0c21382f281e30b04005809d05f6137c27584e503aa0d14115845f04b203c40e64259805e3a32078c3ed060e0e4c017803117263a5474c8e8b04b203c4744422b89be))))) (q (q (q (ReplayFast.packedGroup 6 0x11b41634067811e151c08b80eb00ce37cc63c82c11f51019e17784d708da0bec6ea8b61018e04f41b585b303860e442c687590d7a1d540338d3706e2065c186406789ae0dac1d4813d039e075c1cc836106ba019c0c681a902fe047c176821b04660862033c48700cd002e019804100a6045c009800b02c700846be405380263c941b78dba8083009c1d3803300563cac2448bc709ae1354391829707223cdc0208ef90396007c6ac81f71e6a0fbc289404185de0bec5e384d703e2073c0eb81c3052e3cdc26a87230722014c28980b10b6616343ac86bd0eaa007c6ac839906c201041df81450292058c08e829d043608621dfc233078a2c3a1ccc4d50e460ea426b85550aa2063431d8189009e085414e83bf07310e9e0198013004e3c921b7c46d1e550db66168fd1052e3f6a1a2c3250ca90c8e2c98ab485eb01fc1cf42eb852e0eac152c1bf06bd036e0c3861901b607041708205040e02ba109c0f508da3f44157902281eb37cc2118dfe81d703ac16682af1f6103ae6ea8b61054a37fa063c4df1bf502c62728f34811f1394810846d1bf900ce2728033005e02c2019c08f018e03ac01985d109ca40b2075c0330ba213942368e06818f139401380b1806617447a1408f8066174427280132029011e0108d34806713b407a8031006501162e88efc806703ac07a80330f0a00bc38486c50e021b2404780b1008a151c17780131e06031c77a8db509be3c241f1814d04260094671811b0386354c0c6906900fe0e5c1d3872f008d03ae07a803101d503fe2e88ef081d703d41b280330f0a1c0c390802f0e0a1ccc3a2808f016201141f6801309ae135478180c71b6a024c075843f088a3c3478884df1e120f8c2d98ce30aaa15440c681970c76354c31b807f04ca0e7a07ac045011e028e2e88f2f005a3f4a047c4ed0162023c1b280330f0a1c0c390802f0e0a1ccc3a287070ba617441f6801309aa3ca4049843f1b7e0b3407a8eff09be028a07ac4d705d5028e77983eb1e81024e1a8877707c9023e276804501ea174c2e880ff06460d141b6804509be40ac7bd8021008a00cc1f684d507d60f8c34f86a50e0e1cd417a831b062e0fe41f280bf018a024c04780a10436028c117821904de362c0288d1e86db135c7758f310a360aae24382ab210d0d1607f8faa8647135c6e38dd31bf2137c24390871bea0aae0c682618386093a07fc2cd1bed03d627680131e46002c079c0211af5031e7a9802f1dc902c62e8802b008a009c797404589da02c406385d1008a00b42368dbe808b01142368de0818f011401380290173174478740b1808a02c400585d1002602e478180211add02e600980231b0502c62e88045002600a47e7404589da00cc1f680f3004e129423682ef05f6151c26b84d509be108c2e885d3018e382407a85b301fe121c1379087016207f42e681eb149a255416780b9008a276a07fc46d09ae13546e78b751bb21c8c1c883a1075201342e280ff038600844aa81870c3234ec05b8045808a23b2063c5d10846137c019846d05de0bec1f6854709ae0aac70480f50b660984243826f016229344aa80c701722afc476844d08d509862e985d108da382a07ac4df1c0903ce252846d01e617446df40f3894a108c23684d709aa03cc2e885d30a323d142d980f5090e09bc84381fd03d616bc39b82190bba18ca07acef317ae0d1477f40f380660fb4252842309be11b417782fb02f2151c26b82ab0ba2174c28c8f450b663d1c243826f210e02c40c68a4d0386255408380f501e6098437686eb0f32196c2c587610eb21c1c3aa82f705ea41e41b7836d06461d1a28cc4df1e7d129627684a500660fb400985d10ba63ca4013800b0026137c28c85490a9a149c0108d628a4f004c26b83eb0e0e0bdc01083611b0236141ad85b3210e0e44293454d9f4a3d2c6b485b306e2065c2a5c30f05ed15260108d7e8a33004c1668df0894b13b42e8801309ae096425280270016008469944a580263ca2236c4d709aa0d3a019c4ed00650d9e111800e806700cc0178328861b1bfc17987550d7a0c32068c0d101750d1639181cb07220132197c5d11c890ade197844f089a0e62019c519094a0d1401982b70ba239da15bc4d709aa009c0168b7f06ce3682019c54705de135c713846d1c3a38847178191056e00cc70f42b796f2135c01482b71b3900ce0a681c70065129628c83290ba239dc2e884d5094a009c6d345278386013228cc0130a2f1744736434589be174474042eb890e09bc175818d14ed00461da81e10ee600441a2806c80230ed40f0877300da004418a432f86be0cbc1ae44a9875a12ba1a7c7cb075a24541a744a5875a245439140eb8dca078434a83b501d601c21b5c35f06d60d6a157c3b5138a1b940ef8071055e1292236c3ab052e0d6c26384d113ba0e3a12cc3b304b1108e26b84d507560a5c18c84bf099a10421dfc60d0bcd0dae1a9850706d603a21b3c7cb075a0d3e38e835e85f7135c26a82850fae0fda15bc7cb075a141c11e80e881a313042648389094502760a78134802713b4272809d01a2004c766802f1d2d034606882fb09ca02740178f3481a30bec04e80d1005e13ac15b40d1869e13fc17d8303063a00ac017830706ce002c068434f85f60274017851685f702740098559013a004c17d854d07ae13ac2728ff285f7) (q (ReplayFast.packedGroup 6 0xf1604880330ba20f1426c84f31c623cbc3c280310e021c2478786c90d8a024c79f43c5877e002c2e885d3078a0cba048c091008b011477c4091801613ec0488f2b072f00c4783909b0279024627d80330016174c1a58179078e426c1cb878500561c2436280911b810d2e2e88f2f065f17440fbc0311e1d05fe2438137031a2412049c14d0695024652789d303b2085c0a48c15030900ce019809309b213dc27d84f3012207dc19783ed005e17442e98f8f17ee3e247a78f7b1f2616cc75183a7005a33f40108f591ace121c15b818d066a09b421f817f07ca0fe418983ad004e37320bfc7310e8a009c2aa817f1b990cbe19781f78122024c27984fb09ee1364019800b05de17442e981f707da0084016844508d6111c23e8489098e13444688c3d0ed623fa244c00b08fe3f847f382290daa16cc1d3812d02920814683818d03661abc176826b212e08bc56881370c761b1c240c7550aa511f66ba820f1b35111e60d844688d73ad45d6847f1aa107de01985d10122024c26c800b08d600840fb446b805a0242223cf9908fe35b2222c4f709b232c46cc847f210507de72e8b8f08fe3522048c03301fe00cc22283ed012613cc27d84d90ba2174c74d84471e5e3cfc7a380910daa33bc2358f0f210e09bc0fb446b89b2008c0148d5f095236fa223c00b006200947878bd308fe357a222c32900650ee623e83b8884714fc1af409181221a8405e4091801602421e3c5d3213638ca048c0a5078e186c048432f865e00ca1f7c02f07d717447bd43e98cbe03ec343879e8127024c1f48032847b24541d6823d0f950fa600583e90ba6174426d853f1e8d0fa600580cb0ba6174410f80dd805a3f9a049c03301ba0efc049800b0ba638cc84d80311c41024e1df87850e061c841b283ed0e0a1ccc04984450062002c2e88f0f078b426c7a343bf8ba23cba1d3c325029e02f433b8654872f3cc484d8f0481bb037401983970016136c2e983a7005e40bc29e802d1fa90e5e2e8802f005a0e5a1d3c57f0a8e002c017802d0042174c2e884db072e15146c5822907330694096439780160dbe26d836b8a823f4a1a3c541031503761a380dd0066002c2e9821f1de50d1e06e803300163bac01885d31dca426c77940dd81ba002c019821f0ba600b40658f5a81bb00cc017800b0ba63df484d802d1ea500ce01980dd09b213cc7bf8f3307963224005847f0042363217dc02d1ca90bae0168eb28083010429d8fb0852f14ec17540dd852e037400582fb043e04f2055c5e90156179217dc29701ba0bec016800b043e03aa17dc00b0195037606e800b1e5600c401580251ab236ec7838bc700cd0b162f485e50c920fda06ec00b005e0372160c4db1fa21504157d0270b9e409214bc2971dd90a762a08a3a852f002c14384db0a7e03d2143c02f1eed095e0168f54848b009c6e4415f95ae057c0958245025107ee31882b10cd107861da81e103f61a520f8c1d903e108ce0138dd4842717ac2f181a9849a111a0b0c53f056d019e0d28697025a08541128993030900ce005816109b213dc0198f83191e3cdc01680211fb611fc6c8403382c2136401980f5027a019c01680ea811f3b642e78eda80cf04f400580670b9e325c23f80211b29019e09e800b192611fc0108d92806716cc0b084d90066019c0708029004600b46dd8d59075a1f2c257836119d20c9404740e1805a3bb2033c5b302c213ec26c8033001606a41098fdd1f2e3acc78380e1046208a436a835b025a05241b08066842713ec107c26f210e1b540fbc07b212d06a67508f551f0a3d34843848704623bb40e1818d02721b1c3aa80270aaa37240bfc3610f950586019800b09b614fc06580eb005a04f679c81058b9e3cea07acf8501e3173c7c340eb9fba173c7ef40e1875a009c6ee4067831a155403381368067002c01980e101d613640178031004a35645e3847f1e0d03ae1b2800b09b600bc0188025005635646dd80f1011e16cc07540f186360c9418a831709421044218805119d103ae783853d1e6d03861f480338a8e0bbc7958f7701c2136427b84fb20463ea48128ec904621b540a481370d8e1cfc0168021004e2ad47e8832500650386795800b01bb136c81285cf204e150409e408f80160bcc38087030e821d14070400b8026023c0058ebf0ba23b12047c08f0016036e74980c78ba23a6a047c08f0016031c23680270ba236ca063c08f005e002c2e88ece811f002c047846d0163009c6d8408f801600bc764404198160a5c7d840339b0e37cc68c81a5072e01fc162848120ed002e27680130082002c0198f6c80cf1d543634041801600cc2768eed005e009c0204053850e0372026c5c70996083c0b0801880833ddc2368dc88017002c01780330016144c05884e5085a002c1b284ff006601046dd8bc7009a0d2417782c1055e3be479b814d0b660414012811b1ab20634063404d802603c2005c00b00660104029806701d6023c2a38053022e0bbc26b8179009a37cc28e84df042605342d980211b0e031c0c689ad0236346435f825701b5031e26b84d50312061c16282630982130c1cf807f00ca0d1c18a404d811e135c26a846d16c2031c07a8723029a16cc1c8804d0386421c0c38e03031a046c35f86c10eb61d142c486130aa5019e019800b0082014c03380eb81d604f60168fd081d7) (ReplayFast.packedGroup 6 0x136c05a8405017a1744056832907da3cbc79f84f11e8a414c1c9870b0e1a1bfc1a640d187ae0ca205ec0b5018614fc2e880ad0a1238c205ac5d1015a04cc79440ad815a1744017802d018614fc1b540ad8ba203441f680ad005e39da056c5d101a20fb405e80270186369c0568307005a00841b08e5d1a920d6c05a8065210d02b60138da7171e0c6c18f8cd3005a008472e8d49210e029c0288993015a02ea068c02d017a11ec2e8802f01860bbc7e9826f03f639dc22483410042347418d8d89004e03446fb40bd8266174405e802d1f9d02f600584db0ba2030c09980bd18da121c137908703ae04fc1b38218817b174405e81331f4d02f609980bd07da145a05ec0c3026600bc2e8900905de002c097802d005e009c01082bf09b63f3c2439087031a070c0fe824f017a08ec38081a520c902f600582f7017a0d841ae8375037e358c6608d3306e6077433d41a5890e06340058149029e0dcc1308375034a3dc41b08f730b66152a1bac35d037e11fc05a8dc500fe33ca1b9c6d51ac50afe7e7900909b640446368df11b0613c4243826f210e098405389930446182c10c82c50bd201ec2648433160614b212cc12b025a05240c686b30269083e095812d02b606b20afc52b041a172208cc31d0232024a0a8c54304b1037627a815e8187174c18680c30ba2174c06e40c38ba60c342e885d31d0a05fc1078405057e151c2e982ef07da11241a0802f00420c6c013837301860e440a8870d0e1610fc37f857d01d90dce68f8d8b01a237e215fc20f0ba2174c82385d10ba63a140bf84050ba2174c17783ed005e40c401380210186382c1ba8d9a841f17442e981332039024e36186cf012505fe2e9817e8187150c84589cf06e6083c2398455093e254406180b714920afc474423b8a8609646f8420f88e208ec1fb413387c613641e380330ba617440998e851d0609bc0fd4133878e0f8c26c84fb09e61744019820f078e0f8c26c84fb09e6174c2e883ed02660b06186802f206104ce019820f1f7a4114160830d074e04ca107c48704de421c0c681c3041e111c0fd8fb888fb07ec76f444783f6410c1278f8c87c70f1c019800b0ba6174484d84db0a6e411a1e3c5d1078e0f8c26c84fb09e63e647878fe11d6a39741f683a7005e00840138d071fa635d42548de087c70f1c2e880330016136c07585331fc50f1e2e88033078e00b4018802900463cbc6df8c051abd0f1e0168f42851b0a841c281b5051a038a1b7c647136a18cc267836d85a61ada1b2c22901c50ade26c818703a2133a0e0c647038109860d58a7305420e14315857a83f7129c0c541c18bd617941428260802300442df81e0834f191c0fd89b48123191c2f54085814a027a027c02f004e37ca020c537034e1ad2019c36f09e613ec27b84d9012200cc2a3800b05de01040e085cf0ba63ecc81e90351e7216cc01680eb010a06340cb85e11b260854131804f0c9a17ac2f28261886a0fda042c14d010a0d8401387cb1c0107061b7804109e613ec27b84d900660b040e0903f206e41047da814d0b660d94118813702361b1c365818d0e7e1d742238186838301041b7830d058213cc26c8091006617448228e8507c604ce0108d2b1b3612a40138e0a80830dbc27984fb09ee136404883490066151c1e3813304c20adc0208231038204dc08d86c7031a065c39f84871e0e3f5c6b9836d004e2ad46ee832509523412223c50b038617bc2c541c1822e05340a58fd71a4207047998233804e37ea08dd0f702350106019836f09b213ec27983c704c213dc04881170a8e3e5c77c8fad0082121c2d9818d135a340411981c1890e421c0fe83ad0952077484581c10d6e192c3fe42b79f6640d41558fdc84c304cc1e3836f09e6136404880330ba209840c68197056e121c7f08d751cba0f8c68384a9004e378215bc4871e1d098622385d106de13cc26c80910066098423e8fe11942121c84380211b2e0adc25c8489004e3812244c7cb03ba010c080891288fb00cc1b784d909e6174422382610122093c01380210386421c6ba8e5d1bc20f8c1d684af1a0d0986787908704c23cfa223c5d106de13cc27d84f709b2024477e8f991c9a3edc7dd83ed090e16cc0c6854b06c21f2c0138dd682670f1c1b784f309f613dc26c8033078a111c7698eb31db212ac0a6811b0d7e1d043648ed7210e16cc0e1850b0be204ca223c36f09b20f1c2e88447031a121c75a444786de00cc27983c709f60f142e88eb51dba098484343c786de13cc27d84f7006606441e38447005a3cdc0e3824f1e65111e019836f09ee13ec27983c7088b00b477c43c7832217441e3802d1e8a071c1278f3e878f00b477e43c59d521744753436f8122002c26d853f01960dbc075436586ca03ae07585d30ba23f9a1b7c36f0b9e174c1cbc02d1e710dbe048800b09b614fc1b2c02d061b3d1c2e8813c8583023c0bfc5d11dc50246019809106ca0b0426c84fb09e600bc7d49025203e173c0a68ec9204e00b4118817f1fa10216042811a85830d941b7800b061a0b021b7c02f01210d9604880330ba617441b284d909f613cc0178fab206240ac01682ab1fa50d96048802f0ba2174c005830d06de40c2186c02d012300cc04883c51e563a4c1b2839709b213cc09e8f391e6608c40a681370d8e0c34018818d090e3c1a1cbc00b072d))) (q (q (ReplayFast.packedGroup 6 0x22541c284ab0c9a315430a8892806f146462340359896131c268850f01ce00d41c5838f0a6a133425f81bd122a310c20782a506a2101408a811106a623c401b87f4837b039c00f8b5881cf143c59880e711fe06f445740e7837e039c088810f111a044c41384cd098e2e041fb808b12a5039e28e8b5906a2039c5de451d837e00e41a884cd097e043c08989151886103c202886712ae025410b8a288a37247404a883a8a3300bc5de450f8a32143c29f81bf06b914662878517895622ba056c4e50159144e27a839a8a1f143c289851709d2122428c444b96ba112c5ba4519805e2cda28bc5130a1e1224592451389d200940108bc289d312fc16e84c705aa0d5422a84e88a1f23445988021177905f60df817c86ab0d5401c4509845204b2274c0ed04e10d461a88361022a044402484e886a30d44274cb2100422e4a1a8c351173e045408881251736122627488d086a312240158b4f09562ec42848115021e01ac03483910386077c1a88ba90e3e1d6c50b8bac8a13112c5c944e9807623fa271c847012e28b2267cb9308162f4a265c1bf007112ae0df826f007112a60108b44894f31cc2e78c6c894b25c409c449f89e24212091c49f0246304224fc14b029e2fba243cb450b9e2d2222fc37f0cfd0ede202840b19250eae42388430be6212a1cec4bf098e114c01c438982ea1b520eac0990136207a05bc4bf05ba131c16a827108ae00e201dc36109a2131c177803b0ed606340ea838905ce0b8c0b880550222044c5848beb170e302c5d08bc7014a052c60080b710090e2602a8115021e161448841d580aa07545f541bd89a2131c4b3838883732bcc0138af4828708c408d412382a6053c5ed403b85de0b7426884c705ce048c0de81b7071615842b8857302860e741a9803905c60b7417382d504e2085410f8631025600ec0dc8174873b0b74173812305c6045408782d500aa01ac5b0801f16250d5625f84c708a90d0e00487ac837312fc16a86408287131c26882ef02460e2c16e82e7036e16a408a810f05ce0b544a4892d00d20ecc0f241238372048c17781b5118a0d540a1417d80720b7416a82708287050c02a8b61005230b20a1c2ef118a050c1d982a48287045408782e705aa0794034412385de06e40da88c5031a0d8408a810f0b52048c48a806911ca01540e1803904aa31746168b0902fa19d2091c123037206d417788c506aa165400584da824706e417781b5118a0d541a184fb0286048c850434383720bbc0da88c506aa13b41a1435585ba0b541aa853f04e200e21a1c4d1037206d41a1909107550d0e26882ef099a16a41a184bf05aa42441de848709b613d433483b7093e2d945868c61073a0c7c22f449f89a20bbc2668343100216cc3a189fb0b0e29fa243c4d1097e0ef417784cd068604540878c69162a2db418f891908be1f6402f87c288bf04540878716876f134425f83bd05de13341a18b6916223194653831f073a1d0a0dcc3b706c20b7417381b9070a15842b8856b08bd0ede17784d1098e0d241c4838b035615842b8848721420d2425f84d109b613e41db892d11a512260188b98890f131c26882ef06920e2c1c481ab11c60454087806b06c2134426382ef06920e241c581b50356127c0c683b500622f742438488893f045408782e705aa079403488e289130b8c16e82e705aa2bf45ff886f1205121e0c681d488bf06345f3845f03ab045408981d488bf2f9c22f90a1160a0bbc26684d10686316418f86850292054c3df8c7c88bf2c145f382e305ce05c4603890306360c9418f8c7d08be3162061c4e30185120e102817488fb18a42f2447ba18a04b40ac861e88e31284208446b8d52183a22fc4f30a51112686285b70259082e1058086888f081c0db442b8c8e14cc4da8633093a11c422943e3955e053c86b834487af13ec20943c78a8609a485243a7846a05020c3c543030d049e114812680f30e9c03c43ab8ad62c0a093c4ed024d0e9e22a8473139d08960d182250312135c096437382b20dca1bac0690a1e01b2072c48301c90dce0ce837309ae04a21b9c19d039e061a006c68902962024006436b8bd6178c21c824d0c1d0d9e238842b09320d8a17fc2ff05fa10ac340434d87020bf20e5cfc703963e521a5c5d11ae90d062e88d5e865313cc51d426782962aac1338134817b139405e430789e63e22008c4f7002107ee2a081fa80f704fc03d421d8ce60872130c53504c10106274804085ef1504243419b8a6a066a13ac53b04e9096e279825a858b01fc00c42bf805a009c6ef429b841a17320f8c53309ca42820e0c205052606f20b6c5a703e104ce323863082330eac86c40dd89c60372068c53f1475030e0b6812a815b191c84f405580aa02b4063405580aa1744056802f1d9d015601680c30a7e1744056800b00aa00842354055815a174475a80c3015a1744005853f09b601541379087175a073c0eb813f083e086411182ec80ab04cc06180ad01a2174402a83ed1d8a002c29f84db0a8e0bbc1379087078a3a8c5d6811900423b746a884f1014e009c6d989930446182c10c85e9058a01ec21984c9053506964a18a5306110156056805481a300b405680d10ba23ad2068c0ad0186150413785d108f902f629f81c0816b0c74049c45f012502b605680bd018602d42a0834a816b02d405680d10016) (ReplayFast.packedGroup 6 0x24c416ec48d078219bc16a41098212022c42a886d10d62174336863d05ba1e421cec46908ce23d21b7c53309ca191c2bb80d30b220dba1cdc009029b0d44686814d19fd0e36111822701890cc62e98eaa80fb102c118807c83070cc40c142b98c8e28ca035c06b057201b21c4c14b02a6392a1bbc84b013620b21b4c3cf0ded0d9e43288610bfe21021b1c8bf11d217fc47743558ba63da2170c6610c1e0b842e541db86a2076c192831f1edd0d466788f63029e3d220f1ccd103c633221a1ccbb198632fc0a6831d197a428466042a3891a123c4ce4253887a094c307429f92da0a8c14f897286730cac1a187e48657001c0018852854f1fcc3e287ad0fba0a9c04a82e685f318ac369427f90ea443c13f419b8a7e27e41a6905707aa0be2048c4e5012104ce2998132817f0e8405f404b833604541d28424809301244ec804a864713542f44317874a0d6a0c1c4e1062e0c540c184e100010c6618b847106290aa61ec82a8823b052408e40a1846202820b0c319155a0582188c49b07a60362000c4a100010be629f811505f2113c1ae42a980ca0aa2186c30d063a2b82186ca791e4d0b0e161910f0ce9047687b811c86130c940a987ea85d34154383830905d20bca17fc31d14ce1402139c32502a610a413942a5891e0a92176c2470189075629f81d480c307e4003850500c10b9e24b805f0b0e0fa2171c251018909ee140827a85bb124c1e0874685ab04242378b9501dd0836106852107c108e6282832a8153025411c80a881130f7c04442a58bfe196a148c291054a20c404d882e854b025404b89768523243440e8099121109c614182ad0189040e21284e70206039c22f4161a0ae05844c7424382a60c8c3cb424181ce0d72107c2310816027a0f9c3d9041507960f2807083d338d40a78e3e83c7053466541db99e60a4467841d5889a0d720dec1bd032e063c78541bd9aba06446a941b98982183a0d6c01309b5028609c86cd0141060e1e9833905f904f618685d3027906062e88de082fb14fc1a7417784ea113406c400180020bfa0b8c00108f505860008366828f000422441458002083a06ec00101b901060008040824b000423f40678002019a091c00102c104660008242822b00044e541138002277a088c0010359043e000899281d300040f9400f8002003a073c00106d103660008362818b000417640bf86ee0d6a05bc00106260d9c1af40898086273201dc4d506220bf201bc4ef0251000606c803b094e00ec4838351076e009c01b800101b212fc01d84cd082a0b540138351076e02dc1718115021e0444089844b0b0a08dc05f8039871a230201bc2d5007612fc263800108ae00e405b84cd01b210541a882e3022a043c088811310ce255c4788095145208dc1088585141a02245a64001800204540888125006e12a45e94037818a00040888115024a00ec01080371675031630b803b800204540888517024a00ec06240d98996000406c84ef01ce136c074850881cf039c0898001022a1d3426684bf05c6134417382d509f613cc27b823702ea172c091839d122a10440f581188247000406c84ef05c6044c08a874d09f60b9c2798175042a04aa08cc1e9028903a626c82dd05aa060408c827081cf12fc2668411045e000406c84ef05ba0b5407384fb0cb203a409182710306136a091c00109de09bc08cc21f115d03a625f84c70072114c10f835481cf000406c82e3022604543a682e707122aa400040d98226000408a874d099a12fc17182e7082203640b88123023206f41a840d981ce12fc26684110226000408a874d021e1344173858509f603640748aa9028e076c1dd8543095642542744123897e13342088113000204543a682e305ce0b5411b817103aa04665548123161a2bdc0a68afa81cf12fc26684110226000408a874d05c60b9c16a817d01ce08dc0b881770a721b9431281e30232075409181b883ab0d4408781130481046617382e302e20d4408c81d5037b06f404d809918010756098812315f506f61a8810f022620c404a890c82ef0b8c16a8237000212fc173866903ca07544a5814503d206f40bb8583023107a626682e30c1e0b5425f866906a207a44ad89f5145a25dc2c18503193907a626682e30c1e0b5425f8669021e07a448b8933125e160c2f98cb083d31334171860f06a2044c04b84e3075620bc2818ca0828b0d440878113028a21144ac41d589a20b9c2e485cb037f13cc1cd411986a2043c08981190a3505de1a88177182d06f61a8810f0226256c04d8099105905de1188cb0828b0d44087811312b2026c04c882882330d44087811303a9039e25f84cd0822044c00081150e9a131c17382d509f62aa40a380e70072114c48a811903d1039e25f84cd0822044c00081150e9a13ec1738aa905c605dc0a2817d042241d400082e3097e13342088aa90c1e135c23e40c5964a008c2558bb8807700b401084ab165900de0008115022204944bc403586fe14d42ba4001806e143c1a884cd097e0b8c08a810f09a2131c16a81bf000200d41c78b25130214d4011891506be2ee45df83b3095616145e78bd70cce10545e98237099e19444ad40018a1e000401d88ff005a008459684ab090d00de26884c70a1e0e2c01ac48900032ef401b8035087e143c087811105ba131c010802d018a02fc5988c210002)) (q (ReplayFast.packedGroup 6 0x174418380551ec603441aa41398a7e41d2005c4eb0015043601680231aad042e345865480270334456400b80260434005822b0216002c098410b8026009c086410781de3d82009c0130016041c7cd81098ba23e82009c1070016004c26b82cd02160424099c5d11f9104c62e88f1e821f174c2e8900282133fac7e0816d1f35041e0848107001612d2085c0310211041e084802f02160424083800b09ae174c79082ab0a3d0426084846d0016157a084c1090016004c1d1410d8016110a085c00b0ba212ca084c00b00263faa083c4df00163ff400585d11fed03be2e88f6681c7057c292400781c6001c6e840e3839607140e48f9e81af0f9c00140c983fa08041cf409f813e1b3409c408d868e029c087400189f62664199808d00020c52046c08d155902de215800281530eb405b409b89de05c204cc44f02ed025e2778146800b092c002409584c60892048c3b51645022e14482f880df11cc188405f8a7a074a01bc387036a038c01b84ef0c0603242ef852f0af614c4106405b89e6060a02bc54313f100e62e98e64806b079c10083c903d5001e6f481c71bb5000e323809109ca178c12682830516000c10480c504d614cc27286470c66198c003851109b5007615d82ad0c65001e2e584c90c1d000e27286470bc614cc2ba80030c12001c00e8637001203641bc84d2803b085404840098c6e127431940078bda14cc04c4005840a42e2001c091042a191c29984e50aea0a0c048896b09b603dc2f181a90072093400280610c1e106425c84c106d6094c1b0828b031a086c2a386110c6e114c1c28035019e06dc84e844705a607bc00e86b70afe13e427b805700b6078c00181db00de03341a18009000e017a037c9d500de017c407881310220f3c24682d7103101be00480210685000e001880d0f72237446a88d911be235c45888c7021608fc33983d1091a119c14c8326800701bc337827b000602543d4406f90b2022c53840038f1a1e3c35585790276215c53780030db1016e06b805b0f9a26244c28987130611bc037405b80b6026c1e7866f04f60b543c7857902762694246899680b71f4c3e782dd0fa9015e00e805700b602a43e6830d012d016e0f180ef0116017c02d830d07da302477640ef86723394670830d05e1015e00e80d700ae03bc31f82a704f22322077c81901de237a02bc7870f1e1ba42bc8057027607e43dc4057902e015c077c30d0735035e44e889b0f6a227c45088a5091a0f0408681308153026c06b828104f61e1c3c786e90af202a409d808b106502a64bd896f0532097a04dc9a11352266c4d8846900dd025e3da87a50fa21f54045836e812b022c3f787ed0fe21f9424683aa80af28fc4fd805711b9016e02d832b000e216442a885710a2119c037c48d0439017e3d787a10f561ea416e87b080b7016c4348871102e218c42f88570cde119c077848d21fe026a02dc3d10b721d943b786e90dde08e44268837101a015e14c827704bd00e627286470122178c12685330aea00e431b8353034d00e600284e50c8e178c048824d0c1e12e415886690b3e1bd2002c4e50c8e14cc2ba813301f6024427286470bc6093414185330aea06a430784c1097218cc099836b12d6106412983610436151c308805706ee0b4c0f781af034207f41028207003a084425e845300de00d401c830900b6025400280970152022c02f85d11b6102a619c85d119b5025e04b89750bfe268a04bc2a3011607a42ff882e800b0d8c0838097053e22743da889710ee201400280a8820f22f42ff88e0812f141444788e71202041c24a83c105ad025615f8e9480b702541738813114222cc3dd88c111e6236411f805a812b00744cf833914da2af42828cdc8073106404b8039052202541ce81090361025604a83668363174471e8e7902a6333a02bc09109ca191c2f1824d050614cc2ba860f098212e4319813306d625ac12983610516015c1b4821b035e0814103801d08a600d417040578c8e14cc3198133098a13942f18091049a183c25c84c106d606a4129857506c20a0c1bb81b1035e07f410282070422007401c806f04361394229803500ae0db21bbc6470a6618cc0488283051613942f1824d06d309ac062405780ae34e40668dbe83d326ac4dc899d1366229c20d866f07860b5204ac951012a289202bc05f0116015a0f1c1e3071207a216bc41b02610a9e233863c826319bc233813083731304264838a834f14cc31b8633093a06e422941318dee43fc31e409b821a10741b44099896e11cc0d340618576003a02dc13100c10166239849901b1015e04c8059129a015c500405980b2016c48d40998fda0a9c3ed405f8dfa1eac3d1805f0f4d00e601c82d701360264401436f88ce0fc439c863c85070a0c04886470a66085431943099c1e3864708830919890db66698e631d020c2472242e7873a0422141c0ad0a661394323857707ba178c048828308e6127406c860906de136a170ccdf1d463b741848eba850702b429984e50c8e15dc1ee824d136a0ac414180c50b8617040d384b905c10a961b685ca812f106421c809681f711cc24d8be2815303ec35380a91036201c2ff82e681f712443ca86b9054a03ec02f88b6812f025c04d8099104a208c40182dd1055025e16b83a10922025c1bb883d107e212433683ab87820b521d0c927124a) (ReplayFast.packedGroup 6 0xbdc8438087031a070c12780271bcd01b619a84c909e6038c12d40598226043402c812f0a7e02a40fc834f0f960eb403180bf09aa13cc21f81df029a06541ed83df062601b40e180d907f204d410986cf07ce1cd41f241958a7e0d3c27980bf00c6056c1d687cb052e06541c7891300da1a6c06c8ba7056d036607f862b0bc102a60868113028614fc0fc87cb075a056c05480d907be01aa054c53f017e056c3e584c9066a02a41c741f9821a044c14b812f0039044e016811281a3043427980d082270164086811302fa07ea089c1f9021a016429f84d50226080e02a813283fb0eb425c845883f7009c0c041f980b203a60168021069502fe29f8063089e0eb43e580bf01d20c4a0bbc021005a009c698417387020c5c0bb41718a7e0a841c28bb314e62f240d5862b03f1043608681f682c714fc213410d82c601640b885d1021a05cc013823a82e700846c0417182c60164097857f02e2077c0b984fd0ba2135429f8fed00120c5c0f2c0ed03aa0bf4227833b01b1012e025800283bf015402c417382c60436010810d1add05c62bf816300b204bc0b8801d8a7e09bc17b908703fa07ac167801d0c8e079a0b8c5d11b06008c7e7416380b214fc02a83a3023b020c04340d38ba23f3a043c4d50fc60e0412089f8810713543f1905713f200f40b8405f84ea017c1d9859b138a077c85f80d30b5901660fb811d025e058c0e2802d004235ca00dc06b07be021c06c8083066a0c4c02c801b02e60b4408081e4838b13dc29f826f05ee421c00481fd0f9607ac16781fb03cd058e26a84f302c6080c29f81130422018c126802d1fba39547598fc1038a3412126c3ad07f9084601382c6840713cc1e541638a7e044c13082ab1fee00cc81940a98152000a0a1c3a9089e422a08ec11d02c5002613782f7210e03fc004411d83ee14fc108853f04060d6c0ea84d5201a04740a18d128423402c15582bc84074034101844f01f6050c1088d128287052c0168fcd05ee3afc0c681428423009c22c8dee840700b41368fcc823b3afc01382311bde01fc0a38609067e005c162878b023907de29f820283a701140e940db827a011602282390456084406d85d11de207dc7a2824b89f23bf20fbc4d90ba207dc79f40db89b23bb4799824b01b508460228239045608441c9824d0ba2097c79f832f04de0bdc84380b7038607f409f8e891df610142d98a7a827f04fc0eb838d0431097e11c8045042215fc181812f09f9093626c8eed049a3be40158dbb00623c1c1378408849b092c7994211808a08e426c822b042217447788f3f049a17440fbc2ab03ed093679484fb1df90846022823909b208ac7768f330422092e155842c84233be427d8f2481b73be427c8f36808b08e427a80450472084409e84f309e208ac137824b01b63d1479c83931d36421c20281c3005628140128dbf045e357c4b2808c81b713c412684f3049608ac1c980db210e08c420581c31409003618f84ad001a1c2a129c0251aa90846108823880fb01f479c421189e208447a2824d8ba23cda108c4f5008a08ac0fb824d0726174478381c704221b42126c4f304973ca42e88f24842317f42fd821083c300940188d5283a7074c7794009803a18cc004866883a7174c776416182c21e0a048c09103c2074c3b9423f881609fa11ecbcd0ca908e611c813c826301540984239845608e42e8822d03ed08e6115842d045b002c84d418b880e08c404286cd20c5003e007818a84570efc7954225814a083a071c42f01c50876192809c8423414c1c9858e841b16242f7850a802f10dc2198016841326ec09b42038016136a072c29501c9080627583f320ad07e62bd852f09ba080a0a3c3a5028d07d6076808b019d07be4e780e701d9064e19181930bc502762d9809c83270a3c326418f8326363c0c78f808327064c0e58d64829f08143a7409d813a26bc0a740bf8a7e02fc03183ad069e08f4054849913f21354558808683d340e481e85b32069079e0dd89db068d066e275819a810f01ac0438b6f05a62caa0adc7cb08e6018a0a6c14d06a2056c0a98f9c83c7052483141db804e3c1a0e9c521053507461b881c88397065c0c88d7283930c3c17941c584620f8a0dbcf17004e37920dac029005a36da0d8c029005a36ea0adc14b06a1053e0a7850c82b305640ad80c4828b05640ad84ed028a08b406241af86fe012c18041a98c9617920c4c20505c5003e0e881dd001e09c40c441a7805e00ac69741a18b9e364a0b0c395151d04ee36186cf04cd0166218805881ff0a4c2b989da80af150c02b83a502ed00ee005838120ae0d3407f835903ea00ec3eb832d075a0ea41dc80d881ff002c08984d906ae0582078c0f1027603bc26c800b007a03fc1a6838113f205dc12041838ba23d3a07fc13b01fe17440108d6682773a8407f80f109b204ec7b68f611efe00f427884f51f063e147a6807d1b92057c0bbc00b20ae0d344fc8171850a10cc0a3c3b101b103fe07f8eec81e3015477680550276051c27884f51f0a01547b68f831e9a015426c80f102bf00846b240f180aa3a8403e8dc901e20154205815f07220d7c1ad844f06c211641618cf682bf08c42058a05005a11920a3c0551efd04ee09d81471efe13cc0058f6100663e0429a84da828f016c7bf813b80161744183813b00b6087c2e98f8a8277)))) (q (q (ReplayFast.packedGroup 6 0x73c09f40c983de0bf205fc4d5032502ee0bc818e81530b6c06440a589ce06ba047c17f011d019e0058066812313ec04840a1805e078204fc025034d02760059084811b11dc06f401b822e006a042c5b31159011e00d8047001a01b61f58f7680bf3a842e88ea280370034022802d001a0114036801b00be01f60178fd080370034022806d003600bc80f406d808e01f402f806c80fb003404e807c80db006c00685d12055006e00d8047801a01ba00dc00d00360fec2a08329200a011c73890871a32409476481c3081608c4052809e808f003400d83fb0a820ca4802908705ee409476481c3031a102c118811b013e0ffc252401b801a0284036801b008a02a402385410276008435285d11d9e39dc6c48405010a09bc0f2808c815302840068047029600b47298fd303163ac2050c0a115aa0fcc19e869904ba006c00680a90a8202ec00440a98ba23f4c01180bb1b11028602a800d01f901b600d800d00da028402d8ebd1a22052c733818b2011028600680551fd2036c279829d014101b6036805b15aa0cf479183f3017603ca036c05504ba002c7f484f3037e0cdc0368318814f11e41fb40a1805a3efa028c02d0141005603f801500a102860108d70813b00b40224087847a103203ec00d003901be017804480d714cc32389b5015a0ae431983dd0549006e006801b0089017e2a082aa803700340178027003637ca023c5d11a3900762e88fd2803717446fb4019805e009c023400d801a021c00d8eec801b007400680870a7e04bc00c8f1700be3c1c01181731ab1017e05f8057014100660068087003a14fc02f8f070046356405a84c1097201bc792807d19d2006403f84a31e660734035407d8a7e027200cc4b91ab233a403f833f1d26006403581490722047c79c406f852e02a41d68063049a3cdc7998bb319d2071c10e8f3480bf007400680870a7e421c17b8e9302a2070c0c6824f1e6602a47928f3901c6102c1188ce900de058a00ec01d001a021c6dd80290a7e017c0fb811d1e2d017e29f8f0702e20aac79a8e9300163ccc019849f1e4a01f479b401d801a017c00e40838046356200ec00d025e020c00e801f1b69021e043819b014d0366073834c813b0c7c04e40a7803604c204ec2e902960434367817b0269021e00d8341004604bc04e80a7017e028404340a780360d0401180a7013a006c02a8f011e3e054474684030462058a053c023013a006c29f812f014e0d3c0e280b8814f0154789409d80360d040978023003a021e00d80b8810700746a9405f8052008c697401b810e003429f805f013a3d8400d808303ed028629f81f702a2002c01e814309f90276043805f003602d4100800d01dd006e016808700360274181812f0a7e06b4050815109f9028600680a6813b0034050405f8036021c006805501b203a40168f7f063a02d425c8f5502e2421c02f8f81038607747c1809d034a040467b839103d903a6006801b014314fc27f80a081b30154006815e81630c7c17440a78042358200dc087001a006c0538f6d017e3d82053c0870036003429f80a7016a12e407487cb075a02fc06c80b081d302d41008f5c814f006c006812f0a7e029c1a780bf038a02c60168f50814f0034230401b801a006c02a80a680370034097853f016201547b68297069e1f2c1d6815b00c60714227801a8163003429f80a91eda003429f8461015313cc1a74087801a14fc07f80271b9201540438dc2814f3db412b81711f0200ec0198f60810f021c09c40a181e206b202cc5d11eb1003607480b10226016400680a70a7e05cc08582ab01423ae47fb813b014a05bc352820e814f14fc07180a182e20c0c09780a100be07ea050c0b50982029c863817109720c0c29f814d00de348c692826f05ee421c66d898d031a070c0ee8d2708261adc118840b156618cc50280a111ee1b1c31d85810901003607480b10226016429f80f9015202d425c84c10a7e00340168d051fae128c0e68458821705cc73040a9815214fc07cc17301f102a629f80a9001b052c18f82eb001a0e441ad836105e600b4380810b1ca9003600682fa81530bac05480b50a7e12bc19f8391058a052408f802d1fb9047e118840b041102d629f80b506b60d7c2278118816b0ec40a3811903a902c60fc811301d2016429f80b1016a0aac29f8ff7023a07da05ac53f016a08ca058c00b03f2044c074812f0a7e02c413782f7210e127c0cf818d038607ac2d782190436047c35f80270d922acc70041f9822608420efc1d50945044e02c80e90226077c0b881f900be0c0c09781fb89fa07da0fcc0550a7e05cc2e8816f85ee421c0c681c300de153c687406f84de023429f807f095e05bc1d882c5131a0cfc037804883cb08bc4b241df81d214fc0ca80550ba2009c6f5411381d2066c0894195823a41d2089c0550ba200b47e440e98042044c6c980ff01d200840898d4d02a20164118840b02c714fc843800903861c6c4e7414d89e2058a089c0ff01d20084089853f03ee0aac26a8151007a17446cb814380120792089c055060903a601080e9005a35ca086c31f15560ba436140ff825e05dc00ec53f03ee09bc17b9087003a168c07f85a10c65038e18f82e9027502a60168d0480b314fc08681130286016405487cb075a036617b80d1808601aa054c1df01a20164089853f03ee) (q (ReplayFast.packedGroup 6 0x4041b286d5025a02ac0d98251013e027430784f30a460c6204ec365045213b409680ab0366027c04e86d504a208a4050c0c30c1d027e26084350c9a03da04ec6d5045213b40968365015609440a4812f01ce148c1a68099805a3c5c7928ce91d261f1c79c4083805a020a048c2210d5d023607880ea811300bc09e40858ba604fa03eca69029e431203bc19d02ce049a02dc05b1d5901be0dc80a680d7067409481ff0309006600c809f0455014e0298fcc80c30444094405b80aa3aca028c051014208aa029c2971fb500167a6800180020012022c005008a3d34025c04701e901160028183008a045c1a4806e808b045c00683ea802312ec1c74005808a00140088416808b012c002801100ee0044022404b800a01f4008c00500220b2c030804a802300140088053004e3ce2029c0270209004600281b100c2076a002c055000a06dc002843b000a1744228400580a60014165848b000b00440258011000a052a008c0610021013e81c85cf2075004602780da800b0044002405380a601ac02d808480d7016c2e8806a80b7016c2e880ee810b06042e880311bed01ae014802b1fa5016e035819b00b5014e02980db0ba2009c0178df680a701842e885d300a6007c705407d8056409203bc5cf0056409a035c02901d50116013804480c307dc13780df210d017629f809906ba0d7c1d7811880b705dc0794053a00600446cd404b9c06173c700403d89f242ca009c4d9023900462a1800b13f20e0406c835c801337bc02a8de2800b007c02e400180ee00140f88077000a13ec0be8091001200040098fd8800300240008077000a13ec0be809100663f040188fee80130014000807701220154099803100ee001427d817d0002015407e4001801200140008077012204e40188001807a002403b8005002213ec0be9021204602447e88001204a346402d901f0b66090c0a9879706361afc28387410eb60e44106403d80120014008811e8013001403b809109f605f411c802f0145001603b800503b2421a002c0770112002404e8077000a3f347838eb30a263f5c7ee840b007a029403e403d9f82035c1e6400581e201dc0048513009600f428985330006191c05e828507ee085411184b900d618cc002866900c20e9a01ec533000602f414283f7002e085411384b1088e01aa004c07701120022009c0312041002604e800900263c1c7e6807d1d663f640058077043e13d41eb8fdd1fae102c01e8fc104e609fc17f8d0506c2077c6b9403d8a7e05cc01e81cb0b8a0332009c09d018e0274004801301e1013656882188027002c03b821f09ea0f5c009839700ee021429f840b011a013405a80bb0376014c06680d3115102d629f80b5095e13041c884a312520d84385802d0dfe3c5c43a8f32819b06ec02989e7115203842d98f371cfa03346c840e19cf23ccc0668d8c811b05040c8845d02c2118a042ced51dae3b4c0708eb9032216cc18e81d1039235341b081de802714fc0b9803d017606ec2e28053010a39fc79c81e90026364a042c53f02e61714042840b11520234069ce7b1e6a03346c7408d801603a40ab830106360dac1b0830b0c761c2c3aa814c810b385c7498ed51dae3b4c6a680cd0109014e0728053011a18da063c02d1e49027604e80d3013a17440168f28813b01dc005909300aa031c04e85d11e1e3f2405280e2813b031c04e807702b6057c071804482bf015400580770a7e087c1eb85d11fc23f247f28eb51fc616cc0b9803d080a06ec6ba85c5032e279a0adc0c7001601dc27a821f0472038e2e8802f1fa5031e06385d101e20154081837a818f02740ad80f10ba201540058077043e0f5c1bd853f02e600f40dd85c5005a17447a280c701c606f420289e682b701dc00584f5043e03c20a6c1910aad02762308077001213e429c81ac811313e404e404b809601de04480770297036c01782ae828300b479a4139805e3c1a08fc0c91f05046e0648f64822b03247c840898ba601dc08a811e80ef002c08d81d90a860f1c067818706ea186410b8215040e03140a0866b027201dc0448bc903ea179203bc1d906ea07cc105807702c9014601780508287008c09fc5d11b3504e61288249028104d62e99030823f1744818411b81d600b409e41018236173c080411b80463652083cd290b9e349a080c0231b25038676a8ed31d66336c1908242819315fc004407789760402004c00901c201547768287023e150c02a8eed04de00347a68409048900d62a181ab070a2f2401a837c80af03b484589bd0ec60ef2004c1070012036c143800907de036a004c0e100123bb41228eed00ae057a004c0770016038406483810a86002408b407781c2040c02b811b03b201da098c49b05be115208fc05501e9046e2e88117001a3d3a08ac02f01b503a61f983f5022a051c227842281c303840744103814a040a070c5d101c23d52089c1130b9e17447c341139f26174c7c2406d80da046c0c181128237044c00681178ba2174c7c941139e9a003407a4077830e033c220807706e904362e98f5a8217173c7da40ff83423652048c54102d9004600880908003002c00040f99f32008c6b64071805e094a034c07103e601a2078c03101e103ce00f80291aa503c6016822a81df37840168dbe81d33bc40168f5881cf04ac241812c81c73cfc2d98f4281bf) (ReplayFast.packedGroup 6 0x6200ec01d000d00660018055000e006408d80311ed1006602a8018803b14f40254001800e00041b98a75012a0314134823503ae066410c81210309001e01e801d000e00040148f0f1d3638c411480dd1e7e015478f800b00e204ac677814900e63ca407880230076357a00ec02d005201540998029005e007c081801c803f001c0008229003d001e003806f000e00b40284013802613f2028cefd007b1744014c00700a2111400080dd00a200b479980010daa05241148a1d0052002c078802d01060a3401e8e291e2e33a479a8e931e6e0c940428344805300a40004051800e3e5c0008f07004235cc1148051214603aa003c077000e000c00580c91eaa3d5c02c810c8023150c02b8131139e01e4239801080fb00bc0354065939e033c076802700fa01940248091804235aa01bc357006e0ef2037c06f1f2d00ae015807c811b150c0c385e1079202a413182f503d501ae0358fa88113009c03e4087805e01aa00fc0dd09da29d4235801f0bca428c04d407d80fa3752042c27d156901ce190808680e30574095406187ce01ca02cc013210901462768a75028a0182025c00b006f004c26d4031802608b2014ca7509de08a436a80dd0052428c0ac846b035100a611480dd14ea11ac00f803702060304028401f89de012a009c06d000600c4009801f000e016200fc06d0006004c02289c504de044a009c01300da006c01885d30ba20b02009c06d003601c40148013006205442e880850042007c6df40859a72009c6af406d80621744036808502a200a400984f901f10216018802900da004c27c85d11bae007c6b6406d89f200c40358031005e01b203ec5d11bad012e0558a68806313e4025803109f2012c014801300d335ac0108ef88097012c0148013000600340348d95004204f2034c0290096004c2e78d9300423ce2025c0030073012c00d8089055d00a60148003007201a400c8f6080d300e401480030ba200647b34039805213c402a80390036100401480390036015427b800701d602040348055005200e400d82af005200e400d80888073015401c802880ef006c038c00701d501be2e88f98805300a427c810900aa00a2036c5d1049501ae2e88faa805301b427c8f9b09f201ac7cb84f71f4613c47d6831d1f6600a443a870120b201d4753402989f20d843bd80291ba901ae03584f909e23eb47d984f71f46168c7538361047d01ae27c806a80db13e4018cfa900623e5c27c802b1baa2714035cfb304de042a018c4f900623ea2034c31d09b2024a031c2e506b900d65e4838517660df401a807f055101762e88fbc80b7000c08a4053810a03fa003c007005a013600d813c800f001c00181d3007201342e9802f1ef900e601c804d8006011a01cc00301e9006600d810f0036116a003c349000604bc03640038032001c1148003020602f2001c2290c8e1f7c0018365016e09ac132803900de02b40c486d4807343141288096800f0064034853f000e09bc038800b00d6425c36a85af05d9001e00c8069000e00e4026805304063f640198fc080a704bc00c806900720134003853f0ebe08a427e80c300a61b5402d805502920232029c01900d200e40268007045204bc29f875f09fa030c7ee8fcd1f82341405886cf0daa078c02d4039800e0064034812f0afe097403b805b0daa05241018fdd00a63f5c7e0831d0591001e00c8069045213b4097805d0eae013436a812d00fa01540148007012200e409181fd0875001e36a80190eae14fc194822909da04bc073824704a2425c3ef82550c560964031800680fb0064034805d0eae013404e405d80d2017400c804d045214fc3af812f09fa030c03e84ed0daa04b40b58055029200e4088826b043208bc09b86cf005a12143528e231e263c7c1128e8c80fb08a402e801900d214fc3af812f09fa030c02686d502920262026c2290a7e066c53490c500fa0704026405d803201a411484ed025e097403b86d5025a017402a809f012200e413a811102aa09ac3318219056616b41d981b4813f04bc00c806900ee0174276825d00aa1b5411480e7048e094484b87df0c56166c0da405d803201a411484ed010606c402e83b30ef604b425c80d080ef0974114819b14d2431403b8169007102760168f3500663c5a03bc4ef14d2431407382d9167901a600c80690a8209bc03884ed212e421c159806b05da1b52038c1a313ad01a603480f1003a03c4034802f017101a607881391fa100e659e814f059e2f6200cc12f007213b4114801901960304012c22909da009436a812d0a2a02aa012c09f045213b436a80a1025900661148025018600e403b84ed0732025436a816b018a09a484b82b5056601a400c40258072027c0388055007213b41148399004a08ac0108d86804b08a401c84ed0732009404e409f845203042768091025a068c055809f0c1d01c61148039018213b41cc812f014601c4097822900720304051810e80e301c47f740a389da29a486280a181ce0944055409d805e3562046cfc11c9e340c0c58fc8807303ac04684ed0452028c1b2812d01561b541288205013a015409780a102ea0294291834d00710286051836509da08a409680ab0daa09440d9809f0141029612884ed025a08140a48055025e05d4291834d005a3a34672818b1e3d028e04e81430ba6027604684ed0452))) (q (q (ReplayFast.packedGroup 4 0xc012800d000e150c2108001147600740088383011a010c014801707ed00a600585e3132214540574011803a00140018025001a001c2a18421001602cc01480108027004c0654005800e00942a1802300320004005802b000a00b40ca8f9b005e3ebc0198fa300620d8400e80cb0072340400a808880730c7c33a870120b201d47d9401587060d842a1808d095e063407d8147002a09b425880d5017d00c601280070a860d6c016835d00920f6424d8391000200640ca8f9b005e3ebc0198fa30046002c01b806500fe08540458d0100c217aa017c03500da2fca016c001003201a2015c007004a150c01180190002002c0928090804b008c00c8001000e0094001802b00ce0242015c001004a000c015806a804b008c000807d003200e2011c01900023be4001804d1dd9006600080550032008c012802d1dee00bc06d402d804a008c00c8055000200b4084802f800e09bc17b80010206066c0f382cf05b208dc20f402d8032000404340258ba60092014c5eb1322003e10a800e804b0064000805c8047174c003800b0002010400f8025019600640438efe803f1b54003822d210e09bc03d90968033007400185d30032011c02d4019803e00bc2e8801b026a0064001800d000e150c0ca80530042007e00180db0006003409e40198ba6) (ReplayFast.packedGroup 3 0x14001800d004600640ca802101fd00260048005000600940068019020e006401280050016000c00680070a8604ec0588080801700940008007052e004c01a8016801300140018025001a001c2a18019001600241ad835d00c6126c26084c308ea003c14b80330822096c01f8575009d003e01280070a860014001800d0012018c142835d08ea130c1ad849b001617ac4c8800f006d00260128009070a0014001801080270014001802500230034011802100a50026177802500460004003800b002600740658017002200540138008802f00140018025001a0064019804e80270bbc01280070002002c1818013000a)) (q (ReplayFast.packedGroup 1 0x7c1984009800a017a003c00500023a9c0018ea0800b001c00c8025000a000c004811f02a20112004c02500120014001800d0032116c00380250a86) (ReplayFast.packedGroup 0 0x18001003600140474001800a00041e240038012000c0028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26147 : (runProg 6 (evenMask 217) (s26147,get4 s26147 0) p26147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h122 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s26147 := ⟨⟨⟨⟨⟨⟨Z141,Z4903,(R Z7764 u123 123),Z141⟩,⟨(R u96 Z1235 96),Z5559,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2202,Z6404,Z2202,Z2202⟩,⟨Z3052,(R (R Z7156 u105 105) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z382,Z5062,Z382,Z382⟩,⟨(R u32 Z1535 32),Z5786,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z6612,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R (R Z7281 u74 74) u123 123),Z3333,Z3333⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5188,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5994,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2645,(R Z6811 u105 105),Z2645,Z2645⟩,⟨Z3633,(R Z7424 u77 77),Z3633,Z3633⟩⟩,⟨⟨Z1077,Z5372,Z1077,Z1077⟩,⟨Z1957,(R Z6194 u74 74),Z1957,Z1957⟩,⟨Z2795,Z7005,Z2795,Z2795⟩,⟨Z3864,(R Z7547 u105 105),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4926,(R Z7798 u105 105),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u89 Z1335 89),Z5684,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2254 48),Z6454,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3118 57),(R (R Z7190 u74 74) u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5082,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5816,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2432 112),(R Z6666 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3420,(R (R Z7313 u75 75) u105 105),Z3420,Z3420⟩⟩,⟨⟨Z920,Z5236,Z920,Z920⟩,⟨Z1828,(R Z6038 u75 75),Z1828,Z1828⟩,⟨Z2673,(R Z6863 u105 105),Z2673,Z2673⟩,⟨Z3665,(R Z7452 u77 77),Z3665,Z3665⟩⟩,⟨⟨Z1125,Z5401,Z1125,Z1125⟩,⟨Z2004,(R (R Z6266 u75 75) u105 105),Z2004,Z2004⟩,⟨Z2831,(R Z7041 u74 74),Z2831,Z2831⟩,⟨Z4733,(R Z7595 u123 123),Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z288,Z4995,(R (R Z7832 u105 105) u123 123),Z288⟩,⟨(R u32 Z1431 32),Z5720,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2303,Z6492,Z2303,Z2303⟩,⟨(R Z3181 u58 58),(R Z7210 u74 74),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z628,Z5132,Z628,Z628⟩,⟨(R u32 Z1628 32),Z5848,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),Z6722,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,(R Z7365 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5267,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1865,Z6084,Z1865,Z1865⟩,⟨(R u113 Z2725 113),(R Z6903 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3759,(R Z7478 u77 77),Z3759,Z3759⟩⟩,⟨⟨Z1147,Z5429,Z1147,Z1147⟩,⟨(R u48 Z2035 48),(R Z6316 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R Z7081 u77 77),Z2870,Z2870⟩,⟨Z4773,(R Z7645 u105 105),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z334,Z5036,Z334,Z334⟩,⟨(R Z1492 u25 25),Z5751,(R Z1492 u25 25),(R Z1492 u25 25)⟩,⟨(R u48 Z2350 48),Z6578,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3251,(R (R Z7250 u74 74) u105 105),Z3251,Z3251⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5156,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1652 96),Z5870,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2551 113),(R Z6779 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3533,(R (R Z7393 u75 75) u123 123),Z3533,Z3533⟩⟩,⟨⟨Z1021,Z5305,Z1021,Z1021⟩,⟨Z1924,(R Z6142 u105 105),Z1924,Z1924⟩,⟨Z2770,Z6947,Z2770,Z2770⟩,⟨Z3824,(R Z7524 u105 105),Z3824,Z3824⟩⟩,⟨⟨Z1193,Z5486,Z1193,Z1193⟩,⟨(R u112 Z2073 112),Z6362,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2992 122),(R Z7116 u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z4854,(R Z7676 u123 123),Z4854,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4909,(R Z7774 u123 123),Z161⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2208,Z6420,Z2208,Z2208⟩,⟨(R u122 Z3092 122),(R Z7168 u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z471,Z5066,Z471,Z471⟩,⟨(R u96 Z1549 96),Z5794,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R Z6630 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R (R Z7294 u75 75) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5196,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6002 u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6840,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3641,(R Z7428 u77 77),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5380,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1971,(R (R Z6208 u74 74) u105 105),Z1971,Z1971⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7014 u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3874,(R Z7555 u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4933,Z7803,(R u5 (R u1 Z206 1) 5)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5693,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2261 48),Z6462,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3140,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3140,Z3140⟩⟩,⟨⟨Z590,Z5096,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5826,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),Z6676,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,(R (R Z7330 u75 75) u123 123),Z3433,Z3433⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5252,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1843,Z6048,Z1843,Z1843⟩,⟨Z2677,(R Z6868 u105 105),Z2677,Z2677⟩,⟨Z3677,(R (R Z7459 u77 77) u123 123),Z3677,Z3677⟩⟩,⟨⟨Z1129,Z5406,Z1129,Z1129⟩,⟨Z2014,(R Z6278 u75 75),Z2014,Z2014⟩,⟨Z2835,(R Z7052 u74 74),Z2835,Z2835⟩,⟨Z4741,(R Z7605 u105 105),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5000,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5732,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,Z6540,Z2314,Z2314⟩,⟨(R u122 Z3190 122),(R Z7219 u74 74),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R u5 Z638 5),Z5141,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1636 32),Z5855,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),(R Z6750 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3500,(R (R Z7370 u75 75) u105 105),Z3500,Z3500⟩⟩,⟨⟨Z989,Z5283,Z989,Z989⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨Z2748,(R (R Z6915 u74 74) u123 123),Z2748,Z2748⟩,⟨Z3763,Z7491,Z3763,Z3763⟩⟩,⟨⟨Z1164,Z5459,Z1164,Z1164⟩,⟨(R u48 Z2044 48),(R (R Z6324 u77 77) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,(R Z7088 u105 105),Z2890,Z2890⟩,⟨Z4779,(R Z7650 u123 123),Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5043,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1503 89),Z5765,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2361 48),Z6586,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3262 u123 123),(R (R Z7258 u74 74) u105 105),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z736,Z5172,Z736,Z736⟩,⟨(R u96 Z1656 96),(R Z5887 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2555 113),(R (R Z6786 u77 77) u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,(R Z7402 u77 77),Z3589,Z3589⟩⟩,⟨⟨Z1029,Z5318,Z1029,Z1029⟩,⟨Z1932,Z6150,Z1932,Z1932⟩,⟨Z2775,Z6962,Z2775,Z2775⟩,⟨Z3828,Z7530,Z3828,Z3828⟩⟩,⟨⟨Z1198,Z5497,Z1198,Z1198⟩,⟨Z2138,Z6372,Z2138,Z2138⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7133,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩,⟨Z4874,Z7733,Z4874,Z4874⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4914,(R Z7785 u123 123),Z186⟩,⟨(R u89 Z1281 89),Z5649,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),Z6426,(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨Z3105,(R (R Z7178 u74 74) u75 75),Z3105,Z3105⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5070,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z5807,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),(R Z6640 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3361,(R (R Z7299 u75 75) u77 77),Z3361,Z3361⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5211,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z6010,Z1797,Z1797⟩,⟨Z2659,Z6848,Z2659,Z2659⟩,⟨Z3647,(R Z7433 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z1102,Z5388,Z1102,Z1102⟩,⟨Z1977,(R Z6230 u74 74),Z1977,Z1977⟩,⟨Z2818,(R Z7018 u105 105),Z2818,Z2818⟩,⟨Z3878,Z7563,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4946,(R Z7817 u123 123),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1380,Z5700,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z6470,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u121 121),(R (R (R Z7200 u74 74) u77 77) u123 123),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5105,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1602 96),Z5830,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),(R Z6694 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,(R Z7335 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z941,Z5256,Z941,Z941⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6889,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3701,(R Z7467 u77 77),Z3701,Z3701⟩⟩,⟨⟨Z1137,Z5413,Z1137,Z1137⟩,⟨Z2018,(R Z6290 u75 75),Z2018,Z2018⟩,⟨Z2839,(R (R Z7061 u75 75) u105 105),Z2839,Z2839⟩,⟨Z4749,(R Z7614 u105 105),Z4749,Z4749⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5013,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1457 96),Z5741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2342 u105 105),Z6556,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3222,(R Z7229 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z678,Z5146,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5859,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z6758 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3506,(R Z7376 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z1004,Z5292,Z1004,Z1004⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6110 u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6930 u75 75) u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3799,Z7502,Z3799,Z3799⟩⟩,⟨⟨Z1177,Z5473,Z1177,Z1177⟩,⟨(R u48 Z2050 48),(R Z6336 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7097,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,⟨Z4792,(R Z7660 u105 105),Z4792,Z4792⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5052,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1516 u77 77),Z5772,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2375 112),Z6597,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7265 u74 74) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z740,Z5178,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5951,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2602 113),Z6796,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,(R (R Z7409 u77 77) u123 123),Z3614,Z3614⟩⟩,⟨⟨Z1036,Z5336,Z1036,Z1036⟩,⟨Z1943,(R Z6162 u123 123),Z1943,Z1943⟩,⟨Z2779,Z6974,Z2779,Z2779⟩,⟨Z3832,Z7534,Z3832,Z3832⟩⟩,⟨⟨(R u32 Z1209 32),Z5505,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u58 58),Z6380,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3003 57),(R Z7143 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨Z4887,Z7742,Z4887,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4919,(R Z7792 u123 123),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5670,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨(R u57 Z3111 57),(R (R Z7182 u74 74) u75 75),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z522,Z5077,Z522,Z522⟩,⟨(R u32 Z1574 32),Z5812,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R Z6652 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,(R (R Z7303 u75 75) u77 77),Z3395,Z3395⟩⟩,⟨⟨Z894,Z5225,Z894,Z894⟩,⟨(R (R Z1817 u67 67) u97 97),Z6026,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2669,(R Z6856 u105 105),Z2669,Z2669⟩,⟨Z3658,(R Z7447 u77 77),Z3658,Z3658⟩⟩,⟨⟨Z1119,Z5394,Z1119,Z1119⟩,⟨Z1992,(R Z6246 u75 75),Z1992,Z1992⟩,⟨Z2822,(R Z7032 u123 123),Z2822,Z2822⟩,⟨Z3882,(R Z7576 u123 123),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z261,Z4971,(R (R Z7825 u105 105) u123 123),Z261⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),Z6478,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u121 121),(R Z7205 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R u96 Z1606 96),Z5835,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),(R Z6712 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3460,(R (R Z7355 u75 75) u105 105),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5263,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z6072,Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R Z6899 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3710,(R (R (R Z7472 u77 77) u105 105) u123 123),Z3710,Z3710⟩⟩,⟨⟨Z1143,Z5417,Z1143,Z1143⟩,⟨Z2025,(R Z6302 u77 77),Z2025,Z2025⟩,⟨Z2864,(R Z7073 u77 77),Z2864,Z2864⟩,⟨Z4758,(R Z7625 u123 123),Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z309,Z5019,Z309,Z309⟩,⟨Z1480,Z5745,Z1480,Z1480⟩,⟨(R (R Z2346 u77 77) u105 105),Z6570,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3232,(R Z7233 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z695,Z5151,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5864,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2511 113),(R Z6771 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,(R (R (R Z7381 u75 75) u105 105) u123 123),Z3519,Z3519⟩⟩,⟨⟨Z1016,Z5299,Z1016,Z1016⟩,⟨(R (R Z1919 u69 69) u97 97),Z6130,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2763,(R (R Z6939 u77 77) u105 105),Z2763,Z2763⟩,⟨Z3818,(R Z7510 u123 123),Z3818,Z3818⟩⟩,⟨⟨Z1186,Z5478,Z1186,Z1186⟩,⟨(R u112 Z2065 112),(R Z6348 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2988 122),Z7106,(R u122 Z2988 122),(R u122 Z2988 122)⟩,⟨Z4816,(R Z7668 u105 105),Z4816,Z4816⟩⟩⟩,⟨⟨⟨Z377,Z5058,Z377,Z377⟩,⟨(R u32 Z1523 32),Z5777,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R Z6602 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7272 u74 74) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z748,Z5183,Z748,Z748⟩,⟨Z1749,Z5977,Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,(R (R Z7416 u77 77) u105 105),Z3618,Z3618⟩⟩,⟨⟨Z1042,Z5362,Z1042,Z1042⟩,⟨Z1953,(R (R Z6174 u74 74) u77 77),Z1953,Z1953⟩,⟨Z2784,(R Z6999 u123 123),Z2784,Z2784⟩,⟨Z3860,Z7540,Z3860,Z3860⟩⟩,⟨⟨(R u32 Z1219 32),Z5543,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R Z6396 u123 123),Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z7151,(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨Z4898,(R (R Z7752 u105 105) u123 123),Z4898,Z4898⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4904,(R Z7768 u123 123),Z158⟩,⟨(R u96 Z1236 96),Z5560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,Z6412,Z2203,Z2203⟩,⟨(R Z3074 u58 58),(R Z7157 u105 105),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z385,Z5063,Z385,Z385⟩,⟨(R u96 Z1546 96),Z5787,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),Z6616,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R (R Z7285 u74 74) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u77 77),Z5189,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨Z2646,Z6819,Z2646,Z2646⟩,⟨Z3635,(R Z7425 u77 77),Z3635,Z3635⟩⟩,⟨⟨Z1083,Z5374,Z1083,Z1083⟩,⟨Z1959,(R Z6200 u74 74),Z1959,Z1959⟩,⟨Z2796,(R Z7007 u123 123),Z2796,Z2796⟩,⟨Z3866,(R Z7548 u105 105),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4927,(R Z7799 u105 105),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5686,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2255 48),Z6456,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,(R (R Z7192 u74 74) u77 77),Z3121,Z3121⟩⟩,⟨⟨Z565,Z5083,Z565,Z565⟩,⟨(R u32 Z1579 32),Z5823,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2433 112),(R Z6668 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,(R (R Z7318 u75 75) u123 123),Z3427,Z3427⟩⟩,⟨⟨Z922,Z5242,Z922,Z922⟩,⟨Z1832,(R Z6040 u75 75),Z1832,Z1832⟩,⟨Z2674,(R Z6864 u105 105),Z2674,Z2674⟩,⟨Z3668,(R Z7453 u77 77),Z3668,Z3668⟩⟩,⟨⟨Z1126,Z5402,Z1126,Z1126⟩,⟨Z2006,(R (R Z6268 u75 75) u105 105),Z2006,Z2006⟩,⟨Z2832,(R Z7045 u74 74),Z2832,Z2832⟩,⟨Z4734,(R Z7598 u105 105),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z289,Z4996,(R Z7835 u123 123),Z289⟩,⟨(R u32 Z1432 32),Z5723,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,Z6534,Z2310,Z2310⟩,⟨Z3182,(R Z7211 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u5 Z632 5),Z5133,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1629 32),Z5849,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),Z6725,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3495,(R Z7366 u75 75),Z3495,Z3495⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5269,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨(R u113 Z2726 113),(R Z6904 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3760,(R (R Z7481 u77 77) u123 123),Z3760,Z3760⟩⟩,⟨⟨Z1148,Z5430,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R Z6318 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2879,Z7085,Z2879,Z2879⟩,⟨Z4774,Z7646,Z4774,Z4774⟩⟩⟩,⟨⟨⟨Z335,Z5038,Z335,Z335⟩,⟨(R u89 Z1497 89),Z5759,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2351 48),Z6580,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3252,(R (R Z7255 u74 74) u123 123),Z3252,Z3252⟩⟩,⟨⟨(R Z721 u77 77),Z5160,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1653 96),Z5871,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),(R Z6781 u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3534,(R (R Z7397 u75 75) u123 123),Z3534,Z3534⟩⟩,⟨⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z1927,(R Z6144 u105 105),Z1927,Z1927⟩,⟨Z2772,Z6950,Z2772,Z2772⟩,⟨Z3825,Z7525,Z3825,Z3825⟩⟩,⟨⟨Z1195,Z5487,Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z6364,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7128,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩,⟨Z4860,(R Z7680 u123 123),Z4860,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4910,(R Z7776 u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z5621,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,(R Z6422 u105 105),Z2209,Z2209⟩,⟨(R u122 Z3093 122),(R Z7172 u123 123),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z472,Z5067,Z472,Z472⟩,⟨(R u96 Z1556 96),Z5798,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R Z6632 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,(R (R Z7295 u75 75) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5197,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6005,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6841 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3642,(R Z7429 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5381,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1972,(R Z6212 u74 74),Z1972,Z1972⟩,⟨(R (R Z2809 u51 51) u53 53),Z7015,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3875,Z7556,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4935,(R Z7806 u123 123),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u122 Z1348 122),Z5694,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2269 112),Z6464,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,(R (R Z7196 u74 74) u77 77),Z3141,Z3141⟩⟩,⟨⟨Z591,Z5097,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5827,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2437 112),(R Z6684 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,(R Z7331 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5253,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1844,Z6052,Z1844,Z1844⟩,⟨Z2678,(R Z6883 u123 123),Z2678,Z2678⟩,⟨Z3679,(R (R Z7461 u77 77) u105 105),Z3679,Z3679⟩⟩,⟨⟨Z1131,Z5407,Z1131,Z1131⟩,⟨Z2015,(R Z6280 u75 75),Z2015,Z2015⟩,⟨Z2836,(R (R Z7053 u75 75) u77 77),Z2836,Z2836⟩,⟨Z4743,(R Z7610 u123 123),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5001,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5733,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R Z6542 u105 105),Z2315,Z2315⟩,⟨(R u122 Z3191 122),(R Z7221 u74 74),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R u32 Z1638 32),Z5856,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2482 112),(R Z6751 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3501,(R Z7371 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z992,Z5284,Z992,Z992⟩,⟨(R u5 Z1875 5),Z6100,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2749,(R Z6924 u75 75),Z2749,Z2749⟩,⟨Z3764,Z7492,Z3764,Z3764⟩⟩,⟨⟨Z1167,Z5463,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R Z6328 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,Z7089,Z2891,Z2891⟩,⟨Z4783,Z7651,Z4783,Z4783⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5045,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1505 89),Z5767,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2362 48),Z6588,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R Z7261 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨(R u96 Z1657 96),Z5922,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6787 u77 77),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3591,(R Z7403 u77 77),Z3591,Z3591⟩⟩,⟨⟨Z1030,Z5323,Z1030,Z1030⟩,⟨Z1934,Z6152,Z1934,Z1934⟩,⟨Z2776,(R Z6964 u105 105),Z2776,Z2776⟩,⟨Z3829,Z7531,Z3829,Z3829⟩⟩,⟨⟨Z1199,Z5498,Z1199,Z1199⟩,⟨Z2141,(R Z6374 u105 105),Z2141,Z2141⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7135 u123 123),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩,⟨Z4875,(R Z7734 u105 105),Z4875,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4915,Z7786,Z187⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5652,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),Z6428,(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨(R u57 Z3106 57),(R (R Z7179 u74 74) u75 75),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5071,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z5809,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R (R Z6646 u105 105) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5217,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6012,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2660,(R Z6849 u105 105),Z2660,Z2660⟩,⟨Z3649,(R Z7444 u77 77),Z3649,Z3649⟩⟩,⟨⟨Z1105,Z5389,Z1105,Z1105⟩,⟨Z1989,(R (R Z6234 u75 75) u77 77),Z1989,Z1989⟩,⟨Z2819,(R (R Z7020 u105 105) u123 123),Z2819,Z2819⟩,⟨Z3879,(R Z7566 u123 123),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u5 Z218 5),Z4948,(R Z7818 u105 105),(R u5 Z218 5)⟩,⟨(R u89 Z1388 89),Z5701,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2279 112),Z6472,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u121 121),(R (R Z7201 u74 74) u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5109,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1603 96),Z5831,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2462 48),(R Z6696 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,(R (R Z7336 u75 75) u105 105),Z3452,Z3452⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5257,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1848,Z6064,Z1848,Z1848⟩,⟨(R u113 Z2712 113),Z6892,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3703,(R (R Z7468 u77 77) u105 105),Z3703,Z3703⟩⟩,⟨⟨Z1138,Z5414,Z1138,Z1138⟩,⟨Z2019,(R Z6296 u77 77),Z2019,Z2019⟩,⟨Z2841,(R (R Z7066 u75 75) u123 123),Z2841,Z2841⟩,⟨Z4751,(R (R Z7616 u105 105) u123 123),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z300,Z5014,Z300,Z300⟩,⟨(R u96 Z1458 96),Z5742,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6564 u123 123),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3225,(R Z7230 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z679,Z5147,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5860,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3512,(R (R Z7377 u75 75) u105 105),Z3512,Z3512⟩⟩,⟨⟨Z1005,Z5293,Z1005,Z1005⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6934 u77 77),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3800,Z7504,Z3800,Z3800⟩⟩,⟨⟨Z1178,Z5475,Z1178,Z1178⟩,⟨(R u112 Z2058 112),(R (R Z6342 u77 77) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7099,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,⟨Z4793,(R Z7665 u123 123),Z4793,Z4793⟩⟩⟩,⟨⟨⟨Z353,Z5053,Z353,Z353⟩,⟨(R u32 Z1520 32),Z5774,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2376 112),Z6598,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7266 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z741,Z5179,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5958,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3615,(R Z7410 u77 77),Z3615,Z3615⟩⟩,⟨⟨Z1037,Z5339,Z1037,Z1037⟩,⟨Z1948,(R Z6164 u123 123),Z1948,Z1948⟩,⟨Z2780,(R Z6975 u105 105),Z2780,Z2780⟩,⟨Z3854,Z7535,Z3854,Z3854⟩⟩,⟨⟨(R u32 Z1215 32),Z5508,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 Z2176 122),Z6384,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3005,(R Z7145 u105 105),Z3005,Z3005⟩,⟨Z4888,Z7743,Z4888,Z4888⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4920,Z7793,(R (R Z191 u66 66) u67 67)⟩,⟨Z1307,Z5671,Z1307,Z1307⟩,⟨(R u48 Z2243 48),(R Z6442 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3112 57),(R (R (R Z7186 u74 74) u75 75) u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),Z6656,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R (R (R Z7305 u75 75) u77 77) u123 123),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5228,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨Z2670,Z6857,Z2670,Z2670⟩,⟨Z3660,(R Z7448 u77 77),Z3660,Z3660⟩⟩,⟨⟨Z1121,Z5395,Z1121,Z1121⟩,⟨Z1993,(R Z6254 u75 75),Z1993,Z1993⟩,⟨Z2823,(R Z7036 u123 123),Z2823,Z2823⟩,⟨Z3883,(R Z7590 u105 105),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z262,Z4973,(R Z7826 u105 105),Z262⟩,⟨(R u32 Z1425 32),Z5707,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),Z6480,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R Z7207 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u96 Z1607 96),Z5836,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z6717,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R (R Z7360 u75 75) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z967,Z5264,Z967,Z967⟩,⟨Z1858,(R Z6074 u105 105),Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6900,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,(R (R Z7473 u77 77) u105 105),Z3715,Z3715⟩⟩,⟨⟨Z1144,Z5422,Z1144,Z1144⟩,⟨Z2027,(R Z6304 u77 77),Z2027,Z2027⟩,⟨Z2865,(R (R Z7075 u77 77) u105 105),Z2865,Z2865⟩,⟨Z4762,(R Z7628 u123 123),Z4762,Z4762⟩⟩⟩,⟨⟨⟨Z310,Z5028,Z310,Z310⟩,⟨Z1482,Z5746,Z1482,Z1482⟩,⟨(R (R Z2347 u77 77) u105 105),Z6572,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3234,(R Z7234 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z697,Z5152,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5866,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6772 u75 75) u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3521,(R (R Z7382 u75 75) u105 105),Z3521,Z3521⟩⟩,⟨⟨Z1017,Z5302,Z1017,Z1017⟩,⟨(R (R Z1920 u69 69) u97 97),Z6132,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2764,(R Z6940 u77 77),Z2764,Z2764⟩,⟨Z3820,Z7511,Z3820,Z3820⟩⟩,⟨⟨Z1187,Z5479,Z1187,Z1187⟩,⟨(R u112 Z2067 112),Z6350,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2989 122),Z7108,(R u122 Z2989 122),(R u122 Z2989 122)⟩,⟨Z4819,(R Z7669 u105 105),Z4819,Z4819⟩⟩⟩,⟨⟨⟨Z378,Z5059,Z378,Z378⟩,⟨(R u32 Z1531 32),Z5778,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2386 112),(R Z6604 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7273 u74 74) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z749,Z5184,Z749,Z749⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z7418 u77 77),Z3619,Z3619⟩⟩,⟨⟨(R u5 Z1045 5),Z5366,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1954,(R Z6182 u74 74),Z1954,Z1954⟩,⟨Z2785,Z7001,Z2785,Z2785⟩,⟨Z3861,(R Z7544 u123 123),Z3861,Z3861⟩⟩,⟨⟨(R u32 Z1221 32),Z5547,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2191,Z6398,Z2191,Z2191⟩,⟨(R u57 Z3012 57),(R Z7152 u105 105),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨Z4900,(R Z7753 u105 105),Z4900,Z4900⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4905,(R Z7769 u105 105),Z159⟩,⟨(R u96 Z1238 96),Z5582,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,⟨(R Z3075 u58 58),(R Z7161 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z404,Z5064,Z404,Z404⟩,⟨(R u96 Z1547 96),Z5788,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),(R Z6624 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R Z7292 u74 74) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z777,Z5191,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5998,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,(R Z6822 u105 105),Z2647,Z2647⟩,⟨Z3637,(R Z7426 u77 77),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5376,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1960,(R Z6202 u74 74),Z1960,Z1960⟩,⟨Z2797,Z7008,Z2797,Z2797⟩,⟨Z3868,(R (R Z7550 u105 105) u123 123),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4929,(R (R Z7801 u105 105) u123 123),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u89 Z1338 89),Z5687,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2259 48),Z6458,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R (R Z7193 u74 74) u77 77),Z3133,Z3133⟩⟩,⟨⟨Z567,Z5086,Z567,Z567⟩,⟨(R u32 Z1580 32),Z5824,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),Z6672,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,(R Z7324 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z927,Z5248,Z927,Z927⟩,⟨Z1834,(R Z6042 u77 77),Z1834,Z1834⟩,⟨Z2675,(R Z6865 u105 105),Z2675,Z2675⟩,⟨Z3672,(R (R Z7454 u77 77) u105 105),Z3672,Z3672⟩⟩,⟨⟨Z1127,Z5404,Z1127,Z1127⟩,⟨Z2007,(R Z6272 u75 75),Z2007,Z2007⟩,⟨Z2833,(R Z7048 u74 74),Z2833,Z2833⟩,⟨Z4735,Z7601,Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z293,Z4998,(R Z7842 u123 123),Z293⟩,⟨(R u96 Z1440 96),Z5724,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,Z6536,Z2312,Z2312⟩,⟨(R Z3184 u58 58),(R (R Z7213 u74 74) u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u5 Z633 5),Z5137,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1632 32),Z5852,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2479 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3496,(R (R Z7368 u75 75) u123 123),Z3496,Z3496⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5272,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1869,(R Z6094 u123 123),Z1869,Z1869⟩,⟨Z2731,(R Z6905 u74 74),Z2731,Z2731⟩,⟨Z3761,(R (R Z7484 u77 77) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z1160,Z5453,Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R Z6320 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2887,Z7086,Z2887,Z2887⟩,⟨Z4777,Z7647,Z4777,Z4777⟩⟩⟩,⟨⟨⟨Z336,Z5041,Z336,Z336⟩,⟨(R u89 Z1499 89),Z5760,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2352 48),Z6582,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3260 u123 123),(R Z7256 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z723 u74 74),Z5164,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z5872,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6783 u77 77),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3536,(R Z7399 u77 77),Z3536,Z3536⟩⟩,⟨⟨Z1025,Z5307,Z1025,Z1025⟩,⟨Z1930,Z6146,Z1930,Z1930⟩,⟨Z2773,(R Z6952 u105 105),Z2773,Z2773⟩,⟨Z3826,Z7527,Z3826,Z3826⟩⟩,⟨⟨Z1196,Z5494,Z1196,Z1196⟩,⟨(R (R Z2105 u9 9) u33 33),Z6368,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7130 u105 105),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩,⟨Z4861,(R Z7683 u123 123),Z4861,Z4861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4911,(R (R Z7780 u105 105) u123 123),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z5638,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6424 u105 105),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R u122 Z3094 122),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z475,Z5068,Z475,Z475⟩,⟨(R u96 Z1557 96),Z5805,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2406 48),(R Z6636 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,(R (R Z7297 u75 75) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5202,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6006,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6842,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3644,(R Z7430 u77 77),Z3644,Z3644⟩⟩,⟨⟨Z1095,Z5386,Z1095,Z1095⟩,⟨Z1974,(R Z6216 u74 74),Z1974,Z1974⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7016 u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3876,(R Z7559 u123 123),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4936,(R Z7810 u123 123),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u122 Z1351 122),Z5695,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2273 112),(R Z6466 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3146,(R (R Z7197 u74 74) u77 77),Z3146,Z3146⟩⟩,⟨⟨Z611,Z5098,Z611,Z611⟩,⟨(R u96 Z1600 96),Z5828,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),Z6686,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3436,(R Z7333 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5254,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1845,Z6054,Z1845,Z1845⟩,⟨Z2679,(R Z6884 u74 74),Z2679,Z2679⟩,⟨Z3697,(R Z7462 u77 77),Z3697,Z3697⟩⟩,⟨⟨Z1133,Z5410,Z1133,Z1133⟩,⟨Z2016,(R (R Z6286 u75 75) u123 123),Z2016,Z2016⟩,⟨Z2837,(R Z7054 u75 75),Z2837,Z2837⟩,⟨Z4744,(R Z7612 u105 105),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5002,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1452 96),Z5734,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2329,Z6548,Z2329,Z2329⟩,⟨Z3208,(R (R Z7225 u74 74) u123 123),Z3208,Z3208⟩⟩,⟨⟨Z676,Z5144,Z676,Z676⟩,⟨(R u32 Z1642 32),Z5857,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z6756 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3503,(R Z7372 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z993,Z5285,Z993,Z993⟩,⟨(R u5 Z1880 5),(R Z6102 u74 74),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2750,(R (R Z6925 u75 75) u105 105),Z2750,Z2750⟩,⟨Z3793,(R Z7494 u105 105),Z3793,Z3793⟩⟩,⟨⟨Z1173,Z5469,Z1173,Z1173⟩,⟨(R u48 Z2047 48),(R Z6332 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,(R Z7093 u123 123),Z2892,Z2892⟩,⟨Z4789,(R Z7653 u105 105),Z4789,Z4789⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5046,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1507,Z5768,Z1507,Z1507⟩,⟨(R u48 Z2363 48),(R Z6594 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7263 u74 74) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z738,Z5174,Z738,Z738⟩,⟨(R u96 Z1658 96),Z5934,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6788 u77 77),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3595,(R (R Z7404 u77 77) u105 105),Z3595,Z3595⟩⟩,⟨⟨Z1031,Z5328,Z1031,Z1031⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨Z2777,(R Z6969 u123 123),Z2777,Z2777⟩,⟨Z3830,(R Z7532 u105 105),Z3830,Z3830⟩⟩,⟨⟨Z1200,Z5502,Z1200,Z1200⟩,⟨Z2145,(R Z6376 u105 105),Z2145,Z2145⟩,⟨(R u122 Z2998 122),Z7137,(R u122 Z2998 122),(R u122 Z2998 122)⟩,⟨Z4876,(R Z7739 u123 123),Z4876,Z4876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4916,(R Z7789 u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5658,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6432,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3108,(R (R Z7180 u74 74) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z518,Z5072,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5810,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R (R Z6648 u105 105) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R (R Z7301 u75 75) u77 77),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5221,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6014,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2663,(R Z6854 u123 123),Z2663,Z2663⟩,⟨Z3651,(R Z7445 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z1112,Z5391,Z1112,Z1112⟩,⟨Z1990,(R (R Z6236 u75 75) u77 77),Z1990,Z1990⟩,⟨Z2820,(R Z7021 u105 105),Z2820,Z2820⟩,⟨Z3880,Z7568,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,Z4965,(R (R Z7821 u105 105) u123 123),Z247⟩,⟨(R u89 Z1397 89),Z5703,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2280 112),Z6474,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3154 u121 121),(R Z7202 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z5110,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),Z5832,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z6700,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R (R Z7341 u75 75) u123 123),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5258,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z6066,Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z6893,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3704,(R (R Z7469 u77 77) u105 105),Z3704,Z3704⟩⟩,⟨⟨Z1140,Z5415,Z1140,Z1140⟩,⟨Z2022,(R Z6298 u77 77),Z2022,Z2022⟩,⟨Z2843,(R Z7070 u77 77),Z2843,Z2843⟩,⟨Z4752,(R Z7617 u105 105),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5015,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1466,Z5743,Z1466,Z1466⟩,⟨(R (R Z2344 u77 77) u105 105),Z6566,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3226,(R (R Z7231 u74 74) u105 105),Z3226,Z3226⟩⟩,⟨⟨Z680,Z5149,Z680,Z680⟩,⟨(R u96 Z1646 96),Z5861,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2506 113),(R (R Z6764 u75 75) u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3515,(R (R Z7378 u75 75) u105 105),Z3515,Z3515⟩⟩,⟨⟨Z1014,Z5294,Z1014,Z1014⟩,⟨Z1905,Z6122,Z1905,Z1905⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6936 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3810,(R Z7505 u105 105),Z3810,Z3810⟩⟩,⟨⟨Z1184,Z5476,Z1184,Z1184⟩,⟨(R u112 Z2061 112),(R (R Z6344 u77 77) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2984 122),(R Z7100 u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩,⟨Z4797,Z7666,Z4797,Z4797⟩⟩⟩,⟨⟨⟨Z366,Z5056,Z366,Z366⟩,⟨(R u32 Z1521 32),Z5775,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2377 112),Z6599,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7267 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z742,Z5181,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5970 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3616,(R Z7411 u77 77),Z3616,Z3616⟩⟩,⟨⟨Z1040,Z5356,Z1040,Z1040⟩,⟨Z1950,Z6166,Z1950,Z1950⟩,⟨Z2781,(R Z6980 u123 123),Z2781,Z2781⟩,⟨Z3858,(R Z7537 u123 123),Z3858,Z3858⟩⟩,⟨⟨(R u32 Z1216 32),Z5526,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u122 Z2179 122),Z6388,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3006,Z7146,Z3006,Z3006⟩,⟨Z4889,(R Z7746 u123 123),Z4889,Z4889⟩⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4921,(R Z7796 u123 123),(R Z193 u66 66)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5679,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2247 48),(R Z6444 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R (R Z7188 u74 74) u77 77),Z3115,Z3115⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5080,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),Z6658,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R Z7310 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5229,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2671,(R Z6861 u123 123),Z2671,Z2671⟩,⟨Z3661,(R Z7449 u77 77),Z3661,Z3661⟩⟩,⟨⟨Z1122,Z5396,Z1122,Z1122⟩,⟨Z1996,(R Z6260 u75 75),Z1996,Z1996⟩,⟨Z2827,(R (R Z7038 u74 74) u77 77),Z2827,Z2827⟩,⟨Z3885,Z7591,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z263,Z4992,(R (R Z7828 u105 105) u123 123),Z263⟩,⟨(R u32 Z1426 32),Z5712,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R Z6486 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3179 u58 58),(R (R Z7208 u74 74) u105 105),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u5 Z626 5),Z5128,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1608 96),Z5839,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),Z6718,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R Z7362 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z969,Z5265,Z969,Z969⟩,⟨Z1860,(R Z6076 u105 105),Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R (R Z6901 u74 74) u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3756,(R Z7474 u77 77),Z3756,Z3756⟩⟩,⟨⟨Z1145,Z5423,Z1145,Z1145⟩,⟨Z2028,(R Z6310 u77 77),Z2028,Z2028⟩,⟨Z2866,(R Z7076 u77 77),Z2866,Z2866⟩,⟨Z4763,(R Z7632 u123 123),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5030,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1486,Z5748,Z1486,Z1486⟩,⟨Z2348,(R Z6574 u105 105),Z2348,Z2348⟩,⟨Z3235,(R (R Z7236 u74 74) u123 123),Z3235,Z3235⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5153,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1650 96),Z5867,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2549 113),(R Z6773 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R (R Z7386 u75 75) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z1018,Z5303,Z1018,Z1018⟩,⟨(R (R Z1922 u69 69) u97 97),Z6138,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2768,(R Z6941 u77 77),Z2768,Z2768⟩,⟨Z3821,Z7522,Z3821,Z3821⟩⟩,⟨⟨Z1188,Z5480,Z1188,Z1188⟩,⟨(R u112 Z2070 112),Z6354,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2990 122),(R Z7111 u105 105),(R u122 Z2990 122),(R u122 Z2990 122)⟩,⟨Z4842,(R (R Z7671 u105 105) u123 123),Z4842,Z4842⟩⟩⟩,⟨⟨⟨Z379,Z5060,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5784,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),Z6606,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,(R (R Z7274 u74 74) u105 105),Z3328,Z3328⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5185,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5982,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2626 u123 123),(R Z6804 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3620,(R (R Z7421 u77 77) u123 123),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5368,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1955,(R Z6184 u74 74),Z1955,Z1955⟩,⟨Z2786,(R Z7002 u105 105),Z2786,Z2786⟩,⟨Z3862,Z7545,Z3862,Z3862⟩⟩,⟨⟨(R u96 Z1229 96),Z5555,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2193,Z6400,Z2193,Z2193⟩,⟨(R u57 Z3015 57),(R Z7153 u105 105),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨Z4901,(R Z7757 u123 123),Z4901,Z4901⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4907,Z7770,Z160⟩,⟨(R u96 Z1241 96),Z5584,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,Z6418,Z2205,Z2205⟩,⟨(R Z3078 u58 58),(R Z7165 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z405,Z5065,Z405,Z405⟩,⟨(R u96 Z1548 96),Z5792,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),Z6628,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R (R Z7293 u75 75) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5192,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6000,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2648,(R Z6827 u123 123),Z2648,Z2648⟩,⟨Z3639,(R (R Z7427 u77 77) u105 105),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5378,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1969,(R (R Z6206 u74 74) u105 105),Z1969,Z1969⟩,⟨Z2807,(R Z7009 u105 105),Z2807,Z2807⟩,⟨Z3873,(R Z7551 u105 105),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4932,(R Z7802 u105 105),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5692,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u48 Z2260 48),Z6460,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3135,(R (R Z7194 u74 74) u77 77),Z3135,Z3135⟩⟩,⟨⟨Z588,Z5087,Z588,Z588⟩,⟨(R u32 Z1581 32),Z5825,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2435 112),Z6674,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3432,(R (R Z7325 u75 75) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R Z931 u81 81),Z5250,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1839,(R Z6044 u77 77),Z1839,Z1839⟩,⟨Z2676,(R (R Z6867 u105 105) u123 123),Z2676,Z2676⟩,⟨Z3675,(R Z7455 u77 77),Z3675,Z3675⟩⟩,⟨⟨Z1128,Z5405,Z1128,Z1128⟩,⟨Z2010,(R Z6276 u75 75),Z2010,Z2010⟩,⟨Z2834,(R (R Z7051 u74 74) u123 123),Z2834,Z2834⟩,⟨Z4737,(R Z7603 u123 123),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4999,(R Z7848 u123 123),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z5727,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,Z6538,Z2313,Z2313⟩,⟨(R u122 Z3189 122),(R Z7214 u74 74),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z634,Z5138,Z634,Z634⟩,⟨(R u32 Z1633 32),Z5853,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2480 112),(R (R Z6749 u74 74) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3498,(R Z7369 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5280,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1870,(R Z6096 u123 123),Z1870,Z1870⟩,⟨Z2734,(R Z6911 u74 74),Z2734,Z2734⟩,⟨Z3762,(R (R Z7488 u77 77) u123 123),Z3762,Z3762⟩⟩,⟨⟨Z1161,Z5455,Z1161,Z1161⟩,⟨(R u48 Z2041 48),(R (R Z6322 u77 77) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2888,Z7087,Z2888,Z2888⟩,⟨Z4778,Z7648,Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z346,Z5042,Z346,Z346⟩,⟨Z1501,Z5764,Z1501,Z1501⟩,⟨(R u48 Z2360 48),Z6584,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,(R Z7257 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z735,Z5168,Z735,Z735⟩,⟨(R u96 Z1655 96),Z5879,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2554 113),(R Z6784 u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,(R Z7401 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z1028,Z5309,Z1028,Z1028⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨Z2774,(R Z6957 u123 123),Z2774,Z2774⟩,⟨Z3827,(R Z7529 u123 123),Z3827,Z3827⟩⟩,⟨⟨Z1197,Z5495,Z1197,Z1197⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7131,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,⟨Z4863,(R Z7687 u123 123),Z4863,Z4863⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4913,(R Z7781 u105 105),Z185⟩,⟨(R u96 Z1247 96),Z5648,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6425,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3103 u123 123),(R (R Z7174 u74 74) u75 75),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5069,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z5806,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),(R Z6638 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,(R (R Z7298 u75 75) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5203,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z6008,Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6846 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3645,(R (R Z7432 u77 77) u123 123),Z3645,Z3645⟩⟩,⟨⟨Z1101,Z5387,Z1101,Z1101⟩,⟨Z1976,(R (R Z6226 u74 74) u123 123),Z1976,Z1976⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7017 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3877,(R Z7562 u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4940,Z7814,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1360,Z5697,Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z6468 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R (R Z7198 u74 74) u77 77),Z3147,Z3147⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5101,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1601 96),Z5829,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2458 48),Z6688,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7334 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z936,Z5255,Z936,Z936⟩,⟨Z1846,Z6056,Z1846,Z1846⟩,⟨Z2680,(R Z6886 u77 77),Z2680,Z2680⟩,⟨Z3699,(R (R Z7466 u77 77) u123 123),Z3699,Z3699⟩⟩,⟨⟨Z1134,Z5411,Z1134,Z1134⟩,⟨Z2017,(R (R Z6288 u75 75) u123 123),Z2017,Z2017⟩,⟨Z2838,(R Z7060 u75 75),Z2838,Z2838⟩,⟨Z4745,(R Z7613 u105 105),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5007,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1456 96),Z5738,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,Z6552,Z2335,Z2335⟩,⟨Z3211,(R Z7228 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z677,Z5145,Z677,Z677⟩,⟨(R u96 Z1643 96),Z5858,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R Z6757 u74 74) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3505,(R (R Z7375 u75 75) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z999,Z5287,Z999,Z999⟩,⟨(R u5 Z1886 5),(R Z6106 u75 75),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2754,(R Z6926 u75 75),Z2754,Z2754⟩,⟨Z3794,(R Z7499 u123 123),Z3794,Z3794⟩⟩,⟨⟨Z1175,Z5472,Z1175,Z1175⟩,⟨(R u48 Z2048 48),(R Z6334 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7094,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,⟨Z4791,(R Z7658 u123 123),Z4791,Z4791⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5050,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1510 89),Z5770,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2364 48),(R Z6596 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7264 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z739,Z5177,Z739,Z739⟩,⟨Z1712,(R Z5946 u123 123),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R (R Z6791 u77 77) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,(R Z7405 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z1035,Z5333,Z1035,Z1035⟩,⟨Z1941,Z6156,Z1941,Z1941⟩,⟨Z2778,Z6973,Z2778,Z2778⟩,⟨Z3831,Z7533,Z3831,Z3831⟩⟩,⟨⟨Z1201,Z5503,Z1201,Z1201⟩,⟨(R Z2159 u58 58),Z6378,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3000 57),(R Z7138 u105 105),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨Z4883,(R Z7741 u105 105),Z4883,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4917,Z7790,(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5661,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),Z6434,(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨Z3109,(R (R (R Z7181 u74 74) u75 75) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z519,Z5076,Z519,Z519⟩,⟨(R u32 Z1573 32),Z5811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),(R Z6650 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R (R Z7302 u75 75) u77 77),Z3394,Z3394⟩⟩,⟨⟨Z883,Z5223,Z883,Z883⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6022 u123 123),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2664,Z6855,Z2664,Z2664⟩,⟨Z3656,(R (R Z7446 u77 77) u105 105),Z3656,Z3656⟩⟩,⟨⟨Z1114,Z5393,Z1114,Z1114⟩,⟨Z1991,(R Z6240 u75 75),Z1991,Z1991⟩,⟨Z2821,(R Z7025 u123 123),Z2821,Z2821⟩,⟨Z3881,(R Z7571 u105 105),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4969,(R Z7822 u105 105),(R u5 Z249 5)⟩,⟨(R (R Z1411 u75 75) u123 123),Z5704,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2281 112),Z6476,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u121 121),(R Z7203 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u5 Z620 5),Z5114,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1605 96),Z5833,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z6710 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R Z7354 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5261,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z6070,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6894 u105 105),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R (R Z7470 u77 77) u105 105),Z3708,Z3708⟩⟩,⟨⟨Z1142,Z5416,Z1142,Z1142⟩,⟨Z2024,(R Z6300 u77 77),Z2024,Z2024⟩,⟨Z2862,(R Z7072 u77 77),Z2862,Z2862⟩,⟨Z4757,(R Z7621 u123 123),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z308,Z5017,Z308,Z308⟩,⟨Z1474,Z5744,Z1474,Z1474⟩,⟨(R Z2345 u77 77),Z6568,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3228,(R Z7232 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z694,Z5150,Z694,Z694⟩,⟨(R u96 Z1647 96),Z5862,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),(R Z6770 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,(R (R Z7379 u75 75) u105 105),Z3517,Z3517⟩⟩,⟨⟨Z1015,Z5298,Z1015,Z1015⟩,⟨Z1911,Z6124,Z1911,Z1911⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6937 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3813,Z7508,Z3813,Z3813⟩⟩,⟨⟨Z1185,Z5477,Z1185,Z1185⟩,⟨(R u112 Z2064 112),(R Z6346 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2985 122),(R Z7105 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩,⟨Z4812,(R Z7667 u105 105),Z4812,Z4812⟩⟩⟩,⟨⟨⟨Z374,Z5057,Z374,Z374⟩,⟨(R u32 Z1522 32),Z5776,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),Z6600,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7270 u74 74) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z743,Z5182,Z743,Z743⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5974,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2613 113),(R Z6799 u105 105),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3617,(R Z7413 u77 77),Z3617,Z3617⟩⟩,⟨⟨Z1041,Z5357,Z1041,Z1041⟩,⟨Z1951,Z6168,Z1951,Z1951⟩,⟨Z2782,(R Z6994 u105 105),Z2782,Z2782⟩,⟨Z3859,(R Z7539 u105 105),Z3859,Z3859⟩⟩,⟨⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6394 u123 123),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3009,(R Z7150 u123 123),Z3009,Z3009⟩,⟨Z4893,(R Z7748 u105 105),Z4893,Z4893⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4923,(R Z7797 u105 105),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1333 u58 58),Z5681,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2248 48),Z6448,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3117 57),(R (R Z7189 u74 74) u77 77),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5081,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5815,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2431 112),Z6660,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3418,(R Z7312 u75 75),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5230,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z6034 u74 74),Z1822,Z1822⟩,⟨Z2672,Z6862,Z2672,Z2672⟩,⟨Z3663,(R (R Z7451 u77 77) u123 123),Z3663,Z3663⟩⟩,⟨⟨Z1124,Z5397,Z1124,Z1124⟩,⟨Z1997,(R Z6262 u75 75),Z1997,Z1997⟩,⟨Z2830,(R Z7039 u74 74),Z2830,Z2830⟩,⟨Z3886,Z7593,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z287,Z4994,(R Z7829 u105 105),Z287⟩,⟨(R u32 Z1430 32),Z5713,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z6488 u123 123),Z2295,Z2295⟩,⟨(R Z3180 u58 58),(R Z7209 u74 74),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u5 Z627 5),Z5131,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1627 32),Z5843,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),Z6721,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,(R (R Z7363 u75 75) u105 105),Z3489,Z3489⟩⟩,⟨⟨Z980,Z5266,Z980,Z980⟩,⟨Z1864,Z6080,Z1864,Z1864⟩,⟨(R u113 Z2724 113),(R (R Z6902 u74 74) u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3758,(R (R Z7477 u77 77) u123 123),Z3758,Z3758⟩⟩,⟨⟨Z1146,Z5427,Z1146,Z1146⟩,⟨Z2030,(R Z6314 u77 77),Z2030,Z2030⟩,⟨Z2867,(R (R Z7080 u77 77) u123 123),Z2867,Z2867⟩,⟨Z4767,Z7644,Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z320,Z5032,Z320,Z320⟩,⟨(R Z1489 u25 25),Z5750,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2349 48),(R Z6576 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3236,(R Z7249 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5155,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1651 96),Z5869,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z6777 u75 75) u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3531,(R (R Z7390 u75 75) u123 123),Z3531,Z3531⟩⟩,⟨⟨Z1019,Z5304,Z1019,Z1019⟩,⟨(R (R Z1923 u69 69) u97 97),Z6140,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2769,(R (R Z6944 u77 77) u123 123),Z2769,Z2769⟩,⟨Z3823,Z7523,Z3823,Z3823⟩⟩,⟨⟨Z1190,Z5484,Z1190,Z1190⟩,⟨(R u112 Z2071 112),Z6356,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2991 122),Z7112,(R u122 Z2991 122),(R u122 Z2991 122)⟩,⟨Z4848,(R Z7672 u105 105),Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z380,Z5061,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),Z6608,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R (R (R Z7276 u74 74) u105 105) u123 123),Z3331,Z3331⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5186,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5992,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2628,Z6808,Z2628,Z2628⟩,⟨Z3632,(R Z7422 u77 77),Z3632,Z3632⟩⟩,⟨⟨Z1070,Z5371,Z1070,Z1070⟩,⟨Z1956,(R Z6186 u74 74),Z1956,Z1956⟩,⟨Z2787,Z7003,Z2787,Z2787⟩,⟨Z3863,(R Z7546 u105 105),Z3863,Z3863⟩⟩,⟨⟨(R u96 Z1232 96),Z5557,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2200,Z6402,Z2200,Z2200⟩,⟨Z3018,(R Z7154 u105 105),Z3018,Z3018⟩,⟨Z4902,(R Z7761 u123 123),Z4902,Z4902⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26147 ok26147)
