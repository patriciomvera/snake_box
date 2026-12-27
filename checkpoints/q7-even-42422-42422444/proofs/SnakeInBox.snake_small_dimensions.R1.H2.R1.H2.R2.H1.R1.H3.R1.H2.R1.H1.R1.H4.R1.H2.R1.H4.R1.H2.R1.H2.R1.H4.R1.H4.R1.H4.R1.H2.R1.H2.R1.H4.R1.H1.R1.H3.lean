import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37856 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3350935) (lf 7305712370893166362636) (lf 1155209)) (node (lf 59926403964941) (lf 6198808653873847435288) (lf 891802893152731172) (lf 59926403964941)) (node (lf 14362935495) (lf 8043618181331607306286) (lf 14362935495) (lf 14362935495)) (node (lf 6376054815) (lf 882795697723179044) (lf 6376054815) (lf 6376054815))) (node (node (lf 113261375897743) (lf 3162419) (lf 9002776797980024717326) (lf 113261375897743)) (node (lf 11879702673) (lf 6641602571436743295004) (lf 1098969576463302694) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 9371873840927309676616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047028777) (lf 909824992068845618) (lf 7047028777) (lf 7047028777))) (node (node (lf 14563877001) (lf 3490145) (lf 7305676346494193844244) (lf 14563877001)) (node (lf 8120639529) (lf 8043618172535514284062) (lf 8707755023276515573828) (lf 8120639529)) (node (lf 1089990970954121427) (lf 666607520298729480) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 111225898279995991730552880) (lf 141303216980072) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1351717) (lf 7600761199080276983824) (lf 747682208457998362) (lf 1351717)) (node (lf 4228341791) (lf 9298275998224501112872) (lf 115456640614482) (lf 4228341791)) (node (lf 16711885013) (lf 88520216346638) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 9002902895471056437256) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 1188989886728896521) (lf 3162383) (lf 8781541968785162420236) (lf 1188989886728896521)) (node (lf 130304812884133) (lf 6862963498122637312024) (lf 90167873175588) (lf 130304812884133)) (node (lf 119310502125765) (lf 8855392017465150701620) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056863) (lf 801731996492808225) (lf 1056863) (lf 1056863))) (node (node (lf 7674638256168252850316) (lf 3522881) (lf 7748542316153569624078) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 7527109337371195686940) (lf 9002902914162754109482) (lf 133603213631667)) (node (lf 114912858267791) (lf 8855365009061525962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 1157562555134066738) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 102265185861787) (lf 3277173) (lf 7748515297854340235284) (lf 102265185861787)) (node (lf 32439015923739) (lf 8043735266125826129950) (lf 1126007667170279492) (lf 32439015923739)) (node (lf 134704738771155) (lf 141296371826696) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 137447611514998) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369412773) (lf 7379454313390888255504) (lf 882790197279359002) (lf 15369412773)) (node (lf 17114325167) (lf 9150395803058917769260) (lf 1071986461606002796) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 891801246838079508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 8781713103371979554824) (lf 2072701) (lf 2072701)))) (node (node (node (lf 42334217707533) (lf 3391773) (lf 76973733642252) (lf 42334217707533)) (node (lf 34637770711055) (lf 7822320290746845429784) (lf 801732000116785190) (lf 34637770711055)) (node (lf 120410416455883) (lf 9371927874227233570870) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 1071947981584711718) (lf 1777873) (lf 1777873))) (node (node (lf 46731190542357) (lf 3490121) (lf 9224443971639603740686) (lf 46731190542357)) (node (lf 103915996995749) (lf 9372026939125384740892) (lf 9003074050948594499626) (lf 103915996995749)) (node (lf 8781650092016033906830) (lf 9372081008709192351820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 1157536168196784198) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86322065875085) (lf 3309947) (lf 8707809040083765051412) (lf 86322065875085)) (node (lf 138001528610987) (lf 8043555127638289121320) (lf 8781596043866528170054) (lf 138001528610987)) (node (lf 65426915254355) (lf 1157518572118163468) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618513076) (lf 6567707497755597504520) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112224777) (lf 6862972500923845558288) (lf 1062934181703385114) (lf 57727112224777)) (node (lf 1548465) (lf 7896107278036934131756) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 1157515274522755098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 7305577262904345001996) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 25840603766799) (lf 3326245) (lf 7305649321597894688782) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 6862900449926877265948) (lf 9002902911963730853926) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 9150548933142830039098) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1099008066820014244) (lf 945849388893880362) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14429905049) (lf 3293523) (lf 7748371182666264117268) (lf 14429905049)) (node (lf 11437512784544570728486) (lf 6862972508620426952734) (lf 909824988243640370) (lf 11437512784544570728486)) (node (lf 14027432137) (lf 9298276037806919712880) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735787) (lf 1157559258209747018) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613844549646) (lf 5756068777307456864272) (lf 6125057707475405668378) (lf 10551960982613844549646)) (node (lf 8389107765) (lf 7600959370658021179432) (lf 8781596046065551425610) (lf 8389107765)) (node (lf 1777753) (lf 1157559254048997388) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 7305676339897124077576) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1342104577880981547) (lf 7822320286348798918672) (lf 747687706016137252) (lf 1342104577880981547)) (node (lf 117111747322053) (lf 9298113870836938735660) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 88521021653018) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118554334) (lf 7748371178268217606156) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1220749) (lf 3514795) (lf 801717707405148172) (lf 1220749)) (node (lf 90673421238059478307602444) (lf 6198817661073102192664) (lf 891802894092255268) (lf 90673421238059478307602444)) (node (lf 48933166964805) (lf 9371846805035894243374) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070935) (lf 945846092506480676) (lf 14967070935) (lf 14967070935))) (node (node (lf 44531361898509) (lf 3309875) (lf 8781451897892126474254) (lf 44531361898509)) (node (lf 16174686381) (lf 7822194192156302082076) (lf 801734199140040746) (lf 16174686381)) (node (lf 61028197556295) (lf 9298113886230101524552) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500509225) (lf 97863514603553) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 32437673631771) (lf 3244397) (lf 8707628896098669903892) (lf 32437673631771)) (node (lf 12416639129) (lf 7527172388865490616350) (lf 909834883848290372) (lf 12416639129)) (node (lf 133055538446547) (lf 738678858701897736) (lf 133055538446547) (lf 133055538446547)) (node (lf 1153054011731837136) (lf 141304022384744) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 160531650773029) (lf 6346391609265000529936) (lf 765696606027989018) (lf 160531650773029)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 1062964968700084306) (lf 8523341879)) (node (lf 16711884953) (lf 141296774594574) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163867) (lf 909801899438981128) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 13490069641) (lf 3408145) (lf 7748542315054057996300) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 9297933715856727310360) (lf 1071946879187402788) (lf 8707709976289488486564)) (node (lf 972891882211819716) (lf 9298239976024551850036) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 729169) (lf 891803990382395425) (lf 729169) (lf 729169))) (node (node (lf 417813) (lf 3227973) (lf 8707809036785230168078) (lf 417813)) (node (lf 133053390700723) (lf 9371846795140289593372) (lf 909820591136653354) (lf 133053390700723)) (node (lf 131406606491851) (lf 9298113888429124780108) (lf 131406606491851) (lf 131406606491851)) (node (lf 1639378441600868428) (lf 1157536168062566468) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 119859250970779) (lf 3228023) (lf 7453376399873705295892) (lf 119859250970779)) (node (lf 94905178124558541550665754) (lf 9298140884738121613342) (lf 1098986069137719364) (lf 94905178124558541550665754)) (node (lf 121510330785941) (lf 1157559253780561928) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407239156768852) (lf 7305541231908302716936) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1324087980348211239) (lf 6641602564839673528336) (lf 8707755000186771390490) (lf 1324087980348211239)) (node (lf 516145) (lf 9297978762848117375020) (lf 516145) (lf 516145)) (node (lf 121510733439131) (lf 945844442366623764) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 6051171644292049518604) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1207006484530167821) (lf 3522845) (lf 1098955282812141580) (lf 1207006484530167821)) (node (lf 97318524477583) (lf 9371846792941266337816) (lf 7305793449980110340134) (lf 97318524477583)) (node (lf 1053962173398221003) (lf 9372080996614564446262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1712289) (lf 141298385207334) (lf 1712289) (lf 1712289))) (node (node (lf 99516339658901) (lf 3244363) (lf 6567734525950431543316) (lf 99516339658901)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 1098971775486558250) (lf 134702322573477)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1157554859894734918) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 121506572230797) (lf 3416479) (lf 9224317874148572020756) (lf 121506572230797)) (node (lf 138001260109979) (lf 7379508369780556333096) (lf 1062958370959196230) (lf 138001260109979)) (node (lf 65427317907527) (lf 1157532865769537548) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523817079) (lf 8781316786604770230280) (lf 8523817079) (lf 8523817079))) (node (node (lf 101716168335525) (lf 8043564121643404345360) (lf 1125984577426096154) (lf 101716168335525)) (node (lf 1515681) (lf 9298059827641410191404) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 1157518573057687578) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 8707529812508821061644) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1215997190170869775) (lf 3424553) (lf 9002749776382260445198) (lf 1215997190170869775)) (node (lf 8781505959233624260750) (lf 8043492070646436053020) (lf 945847188192903206) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 9371927876426256826426) (lf 130306155323595) (lf 130306155323595)) (node (lf 860199) (lf 141298653528106) (lf 860199) (lf 860199))) (node (node (lf 14362787992) (lf 3539285) (lf 6567788569145960087572) (lf 14362787992)) (node (lf 105015642841255) (lf 8855220868584682405918) (lf 8781596032871411892274) (lf 105015642841255)) (node (lf 14027399313) (lf 88520082333708) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485231) (lf 115459526295634) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122606218076303) (lf 6420151563962208682000) (lf 7748371185964799000602) (lf 122606218076303)) (node (lf 12685107381) (lf 9150485872852442087464) (lf 1062960569982451786) (lf 12685107381)) (node (lf 5973401625) (lf 1157562552583929868) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 7305712368694143107080) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102816082665643) (lf 9371846788543219826704) (lf 9224137738959569895460) (lf 102816082665643)) (node (lf 15369576645) (lf 9298122878036193493036) (lf 15369576645) (lf 15369576645)) (node (lf 16980353237) (lf 1071945232335880218) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 7231871351402665394188) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1613973) (lf 3211529) (lf 8707745985290935238668) (lf 1613973)) (node (lf 103915460059301) (lf 8043492068447412797464) (lf 945846088681275428) (lf 103915460059301)) (node (lf 48933166964745) (lf 9371765743541136310324) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967038159) (lf 1157555957124677668) (lf 14967038159) (lf 14967038159))) (node (node (lf 82209907356971112272592904) (lf 3506491) (lf 882783599270068238) (lf 82209907356971112272592904)) (node (lf 8855234388183685070992) (lf 7379481341585722294300) (lf 7748515309948968140842) (lf 8855234388183685070992)) (node (lf 61028197523471) (lf 9298140907827865796680) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1157554858552557618) (lf 15906726059) (lf 15906726059))) (node (node (lf 50031738724379) (lf 3375473) (lf 7231925398996240449556) (lf 50031738724379)) (node (lf 12416524441) (lf 9150485867354883948574) (lf 8781596042767016542276) (lf 12416524441)) (node (lf 46734814781461) (lf 801729253485199368) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 1157562559026380908) (lf 16846332147) (lf 16846332147))) (node (node (lf 11611218085) (lf 7379409277394614468624) (lf 7748434236359582302234) (lf 11611218085)) (node (lf 12819325111) (lf 6862999537914772619308) (lf 9224444009022999085138) (lf 12819325111)) (node (lf 67626341195859) (lf 1157515274120101908) (lf 67626341195859) (lf 67626341195859)) (node (lf 138005018534075) (lf 9002956938666584981512) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 92919001391241) (lf 3522833) (lf 8707809035685718540300) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 7822230218754297856024) (lf 7305676356389798494246) (lf 8707709976289488437388)) (node (lf 972891882211819656) (lf 9371783759039157452854) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827033) (lf 909818394999078950) (lf 1827033) (lf 1827033))) (node (node (lf 679987) (lf 3162439) (lf 9224317870850037137422) (lf 679987)) (node (lf 64324987412517) (lf 9298077833243826683932) (lf 9002956957358282653738) (lf 64324987412517)) (node (lf 122609439662223) (lf 9150566957436944203852) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057873069) (lf 1062957275004371012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 51129237069845) (lf 3408249) (lf 8781541973183208931348) (lf 51129237069845)) (node (lf 138001394393267) (lf 9372026940224896368670) (lf 909835983359918150) (lf 138001394393267)) (node (lf 134704470204565) (lf 666609719321985036) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 630578722541502472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12215189671) (lf 7600833256674315042832) (lf 909811794104107034) (lf 12215189671)) (node (lf 1056817) (lf 7600896322462261133356) (lf 1056817) (lf 1056817)) (node (lf 138003676356819) (lf 1157554856539291668) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672121417788) (lf 639588119879991308) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 95118293082253) (lf 3473695) (lf 666610817155891214) (lf 95118293082253)) (node (lf 96218744414351) (lf 9371864807339775852568) (lf 8781532975879558823974) (lf 96218744414351)) (node (lf 128657491869899) (lf 9150485882748046737466) (lf 128657491869899) (lf 128657491869899)) (node (lf 1990891) (lf 1157522972178006058) (lf 1990891) (lf 1990891))) (node (node (lf 117110136316053) (lf 3391821) (lf 7748326146669990330388) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 6862963501421172195358) (lf 8781532982476628590642) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 9298276023513268551766) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 108862456643654) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3539325) (lf 81371780153364) (lf 1302559)) (node (lf 9224227824150620029082) (lf 7379535391378320605224) (lf 1126008766681907270) (lf 9224227824150620029082)) (node (lf 119311441748167) (lf 1157540562351046668) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440148023) (lf 693629117324804104) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6789194545579406164104) (lf 7379517363785671557136) (lf 9224470999834437779482) (lf 6789194545579406164104)) (node (lf 2105505) (lf 8043699245025388494892) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 1157532866709061658) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 7231817308207136849932) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 96217938927759) (lf 3195179) (lf 7231871352502177021966) (lf 96217938927759)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 945847189132427302) (lf 7583703087)) (node (lf 130306960629963) (lf 9372062984415078187066) (lf 130306960629963) (lf 130306960629963)) (node (lf 974919) (lf 1157559256062263338) (lf 974919) (lf 974919))) (node (node (lf 48932092846089) (lf 3391835) (lf 7748380189865518874644) (lf 48932092846089)) (node (lf 855785096552530086) (lf 7600869293167915466782) (lf 1071954575231877170) (lf 855785096552530086)) (node (lf 5839167571) (lf 93469293944874) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374702) (lf 1157555960211685458) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 270367) (lf 8043465042451602014224) (lf 738675009203240986) (lf 270367)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 1126010965705162826) (lf 12685058221)) (node (lf 8120901705) (lf 738678859104550926) (lf 8120901705) (lf 8120901705)) (node (lf 140754200232120) (lf 8781451894593591590920) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 128654538801323) (lf 8855355968876922372112) (lf 8781451909986754379812) (lf 128654538801323)) (node (lf 1026937276964864197) (lf 9371927868729675431980) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353181) (lf 88521021767706) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 8707610877302113878028) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 22541666230281) (lf 3195149) (lf 7453376395475658784780) (lf 22541666230281)) (node (lf 130304812884139) (lf 6641584554839210524696) (lf 945846089620799524) (lf 130304812884139)) (node (lf 99135164195684672269221896) (lf 7822320306140008218676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14966972575) (lf 1125990077601628196) (lf 14966972575) (lf 14966972575))) (node (node (lf 79724190736521) (lf 3408193) (lf 7748524301755060109326) (lf 79724190736521)) (node (lf 1378133375436881971) (lf 7379508363183486566428) (lf 7748524317148222898218) (lf 1378133375436881971)) (node (lf 114912858300615) (lf 9372026963314640552008) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 1157559256599134258) (lf 16846250187) (lf 16846250187))) (node (node (lf 6107389979) (lf 3482023) (lf 8781451901190661357588) (lf 6107389979)) (node (lf 67624059232299) (lf 9298077834343338311710) (lf 1062957271447568452) (lf 67624059232299)) (node (lf 64327135043605) (lf 1157533965012746248) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 141303217045614) (lf 16846315699) (lf 16846315699))) (node (node (lf 15369314469) (lf 8855148803294062952464) (lf 801725403986542618) (lf 15369314469)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 129750291808360) (lf 12819292335)) (node (lf 50033349713947) (lf 1157518572655034388) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 1071931485487693832) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 900812294652559497) (lf 3473689) (lf 9224317869750525509644) (lf 900812294652559497)) (node (lf 25841409253391) (lf 7527109335172172431384) (lf 7231925408891845099558) (lf 25841409253391)) (node (lf 1486237360290627659) (lf 9371864823832450269238) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810649) (lf 91270270484518) (lf 1810649) (lf 1810649))) (node (node (lf 3557007381) (lf 3342663) (lf 8781713106670514438158) (lf 3557007381)) (node (lf 93091568025198314593222676) (lf 9150566931048665137180) (lf 1071950177185366058) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 9298239989218691383372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 107762945015876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85837127537679366701088780) (lf 3506553) (lf 7748542319452104507412) (lf 85837127537679366701088780)) (node (lf 105015911276715) (lf 6862963506918730334248) (lf 909835984299442246) (lf 105015911276715)) (node (lf 9002984002601856041108) (lf 738678858970333196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 9224011622776840503304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112241189) (lf 8855211853688846254096) (lf 8781596019677272358938) (lf 57727112241189)) (node (lf 1564849) (lf 9150422824656682041388) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 1157559254585868308) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 6124985642184786214924) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13758734477) (lf 3195173) (lf 6051225688587089690638) (lf 13758734477)) (node (lf 105015105872015) (lf 9372080980121890029592) (lf 7748524314949199642662) (lf 105015105872015)) (node (lf 59928551710789) (lf 8855355991966666555450) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 891806195512819754) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295670933) (lf 3359055) (lf 693635714394570772) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 8043555122140730982430) (lf 8707755013380910923826) (lf 9002857884217955877012)) (node (lf 14027448525) (lf 9372026973210245202010) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 111061479784522) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551816850933027127310) (lf 3441023) (lf 9224434967738883866644) (lf 10551816850933027127310)) (node (lf 1548349) (lf 9150422822457658785832) (lf 1098987168649347142) (lf 1548349)) (node (lf 14967038163) (lf 1157554856002420748) (lf 14967038163) (lf 14967038163)) (node (lf 7986667575) (lf 6567788562548890320904) (lf 7986667575) (lf 7986667575))) (node (node (lf 828759099802173576) (lf 8043618164838932889616) (lf 7305658340891777351716) (lf 828759099802173576)) (node (lf 1459212463857270853) (lf 9371864818334892130348) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 909811795781828634) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 9002704739286475030540) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 95668115996815) (lf 3326251) (lf 6567806580245934718990) (lf 95668115996815)) (node (lf 7583703081) (lf 7379454319987958022172) (lf 91267384803366) (lf 7583703081)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161865) (lf 1157562554597195818) (lf 7584161865) (lf 7584161865))) (node (node (lf 84628054252200188107194376) (lf 3375457) (lf 9002758786880050085908) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 8043600158137004769310) (lf 1071954575768797234) (lf 3825639465)) (node (lf 120410953392339) (lf 630578723279699976) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1157562557281550418) (lf 1974385) (lf 1974385))) (node (node (lf 1319071) (lf 6346382602065745772560) (lf 7305658335394219212826) (lf 1319071)) (node (lf 16980091053) (lf 9371927866530652176424) (lf 1126010965705277514) (lf 16980091053)) (node (lf 14564384969) (lf 882794047180668942) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 9224254817156718952456) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 26941055131685) (lf 9150666003643397701648) (lf 8781532974780047196196) (lf 26941055131685)) (node (lf 1468220762757857351) (lf 9298276000423524368428) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604059) (lf 747687708901818404) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 7748398199865981878284) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 1220745) (lf 3416479) (lf 7748434228663000907788) (lf 1220745)) (node (lf 33538124849165) (lf 7379400274593406222360) (lf 8707755005684329529380) (lf 33538124849165)) (node (lf 14362984647) (lf 7600959373956556062766) (lf 14362984647) (lf 14362984647)) (node (lf 8523604047) (lf 1157532867380150308) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187857) (lf 3195187) (lf 765690009897746446) (lf 1187857)) (node (lf 16174686383) (lf 6862963500321660567580) (lf 1125991174495977510) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 7896161336625625464904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642313) (lf 1157536166854606898) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7453250299084138692628) (lf 7969822190145161560200)) (node (lf 8120639513) (lf 8855274911780210950174) (lf 8781541999571487998020) (lf 8120639513)) (node (lf 119861130461395) (lf 1157506477221642248) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279994892218925104) (lf 134151224066152) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29140078370853) (lf 7822122127965194256400) (lf 6567806586843004485658) (lf 29140078370853)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 1126015363751673938) (lf 8523341883)) (node (lf 14564368537) (lf 141296774479886) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 891787500929466376) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 1188989886728962057) (lf 3211535) (lf 9002902897670079692812) (lf 1188989886728962057)) (node (lf 130303739076749) (lf 7527046284777389129752) (lf 1125990074984235044) (lf 130303739076749)) (node (lf 110514274869385) (lf 9150539922645040398388) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 801732003941990438) (lf 761945) (lf 761945))) (node (node (lf 7674638256168252850312) (lf 3547567) (lf 909805197034340366) (lf 7674638256168252850312)) (node (lf 102266796671155) (lf 8043618171436002656284) (lf 891806192627138602) (lf 102266796671155)) (node (lf 122609439695047) (lf 8043735291414593568844) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 891820489163980868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119857371906203) (lf 3309941) (lf 882786897804951572) (lf 119857371906203)) (node (lf 67623924949035) (lf 8043744273325080887326) (lf 9003074065242245660740) (lf 67623924949035)) (node (lf 119311307530389) (lf 1157554855733985288) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867061) (lf 141304022384758) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026919682631073957) (lf 7527028265980833103888) (lf 7453376403172240179226) (lf 1026919682631073957)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 1126030756914577518) (lf 17114325151)) (node (lf 104576584825608357357895706) (lf 1157533965818052628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 1071931486024613896) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 42334217805837) (lf 3440925) (lf 1125976880844701708) (lf 42334217805837)) (node (lf 61026049777679) (lf 8043681219631762702360) (lf 8707664934791293583398) (lf 61026049777679)) (node (lf 129206509478091) (lf 9150666024534118629430) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105561) (lf 1157555957258895398) (lf 2105561) (lf 2105561))) (node (node (lf 46732801155093) (lf 3539273) (lf 1125977980356444174) (lf 46732801155093)) (node (lf 103915996995733) (lf 9372062967922403770396) (lf 1062942978467528746) (lf 103915996995733)) (node (lf 1712209) (lf 9298276019115222040654) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1157540566243360838) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386186389) (lf 3342715) (lf 8781596016378737475604) (lf 103914386186389)) (node (lf 138001528610971) (lf 7379481348182792060968) (lf 9002956972751445442630) (lf 138001528610971)) (node (lf 52232641470535) (lf 801729253753634828) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618382004) (lf 7305577260705321746440) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 89464347826477860678582280) (lf 7379481334988652527632) (lf 1071941381092343834) (lf 89464347826477860678582280)) (node (lf 1548449) (lf 8043681230626878980140) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 747686059164614682) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 7453151215494289850380) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 43432789811215) (lf 3162407) (lf 7453223274187839537166) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 7379409283991684235292) (lf 891803993603883046) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 8855419042361449857082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909417) (lf 1157540564364312618) (lf 909417) (lf 909417))) (node (node (lf 14429905055) (lf 3391829) (lf 738671709728833556) (lf 14429905055)) (node (lf 101717107957927) (lf 7379481342685233922078) (lf 8781560004074392862770) (lf 101717107957927)) (node (lf 16174948557) (lf 9372063014101892137072) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 141300801126474) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671579279) (lf 5829855753602429288464) (lf 6272631660065350516762) (lf 10671579279)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 9002956974950468698186) (lf 4094009373)) (node (lf 5973401685) (lf 88520082243596) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 7748398197666958622728) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 163830319906859) (lf 8043681215233716191248) (lf 7305676355290286866468) (lf 163830319906859)) (node (lf 125907840344261) (lf 9371900847131911159852) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 141297579786266) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118423230) (lf 738667311682322444) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1351821) (lf 3547567) (lf 7305793435686459179020) (lf 1351821)) (node (lf 97318390292645) (lf 6420178589958019465240) (lf 7748542328248197529636) (lf 97318390292645)) (node (lf 57729259987013) (lf 8043708253324154880046) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070927) (lf 90170758856740) (lf 14967070927) (lf 14967070927))) (node (node (lf 26939175854089) (lf 3391797) (lf 801718806916775950) (lf 26939175854089)) (node (lf 11879653521) (lf 8043555121041219354652) (lf 8781451913285289263146) (lf 11879653521)) (node (lf 43435743043599) (lf 9371900862525073948744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 97867340251186) (lf 16040960235) (lf 16040960235))) (node (node (lf 50029859676187) (lf 3309933) (lf 8781415872393642328084) (lf 50029859676187)) (node (lf 16711622839) (lf 7600959365160463040542) (lf 909834884787814468) (lf 16711622839)) (node (lf 1744981) (lf 747686057956655112) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 1157555961956515948) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 160532187643941) (lf 6420178585559972954128) (lf 8781415875692177211418) (lf 160532187643941)) (node (lf 4228243487) (lf 7600842279266732589100) (lf 9224435001823744327762) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 725164212334313492) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 945830695518486536) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11342651529) (lf 3440913) (lf 909804097522712588) (lf 11342651529)) (node (lf 8707655931444491223180) (lf 7379481339386699038744) (lf 1098968476951674916) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 9372026952319524274228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 663585) (lf 891803996489564198) (lf 663585) (lf 663585))) (node (node (lf 679957) (lf 3260741) (lf 8781596013080202592270) (lf 679957)) (node (lf 1482805) (lf 7822338307344378200092) (lf 945849387216158762) (lf 1482805)) (node (lf 122609439694991) (lf 9371900864724097204300) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868396) (lf 1157540566109143108) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1286173) (lf 3252619) (lf 7748524305053594992660) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9371927861033094037534) (lf 9224471022924181962820) (lf 94905178124558541550600218)) (node (lf 134704470319301) (lf 88519813808136) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675405039931916340) (lf 7748263089678137262088) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100617059377319) (lf 6862963493724590800912) (lf 8781541976481743814682) (lf 100617059377319)) (node (lf 499769) (lf 9371765739143089799212) (lf 499769) (lf 499769)) (node (lf 121510733373595) (lf 1157540562887917588) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 7231763265011608305676) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10537279629) (lf 3359007) (lf 1125976880844816396) (lf 10537279629)) (node (lf 131403519221927) (lf 8043699234030272217112) (lf 7748515307749944885286) (lf 131403519221927)) (node (lf 119860593524939) (lf 7527172404258653405242) (lf 119860593524939) (lf 119860593524939)) (node (lf 9445732885817342951584) (lf 1125991177113255974) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 117108525703317) (lf 3260747) (lf 7231817312605183361044) (lf 117108525703317)) (node (lf 134702322573461) (lf 8043537107742221467678) (lf 1125993373519233066) (lf 134702322573461)) (node (lf 5436465169) (lf 9298276022413756923988) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1071965573770756166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8117414157133615939732) (lf 3441021) (lf 1062930883168501780) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 7822230227550390878248) (lf 1071965570348154950) (lf 138001260044443)) (node (lf 12617996333166656897094) (lf 891801246301208588) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827109511255) (lf 9002677715489687502856) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 92919941079177) (lf 9371729694952907980816) (lf 1062934182374506522) (lf 92919941079177)) (node (lf 2105529) (lf 7600977387255553949740) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 801729254693158938) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 8781316788803793485836) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1216014782356914191) (lf 3457321) (lf 738668412133474318) (lf 1216014782356914191)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 8707809049979369701414) (lf 3288719405)) (node (lf 121509793849541) (lf 9150666026733141884986) (lf 121509793849541) (lf 121509793849541)) (node (lf 974959) (lf 1157554858015686698) (lf 974959) (lf 974959))) (node (node (lf 14362787998) (lf 3359063) (lf 7231871355800711905300) (lf 14362787998)) (node (lf 12819292339) (lf 9150368773764572102686) (lf 945853786202193970) (lf 12819292339)) (node (lf 16174948497) (lf 88520619204628) (lf 16174948497) (lf 16174948497)) (node (lf 131407411798191) (lf 141301337882706) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14966579343) (lf 6862873421732043227152) (lf 738675008263716890) (lf 14966579343)) (node (lf 12685107373) (lf 9298059825442386935848) (lf 1071967769371410506) (lf 12685107373)) (node (lf 5973385289) (lf 725160913396727822) (lf 5973385289) (lf 5973385289)) (node (lf 140754200461528) (lf 7453286321284087955464) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 129205167038635) (lf 7600977371862391160848) (lf 7305712384087305895972) (lf 129205167038635)) (node (lf 14295867589) (lf 9371909854331165917228) (lf 14295867589) (lf 14295867589)) (node (lf 14832803997) (lf 1157555956453589018) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 7305658327697637818380) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1613989) (lf 3293449) (lf 8781532961585907662860) (lf 1613989)) (node (lf 95119232770189) (lf 8855148807692109463576) (lf 8707809048879858073636) (lf 95119232770189)) (node (lf 57729259986953) (lf 7379535397975390371892) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587351) (lf 1157559255659610148) (lf 17114587351) (lf 17114587351))) (node (node (lf 82209907429036952849072140) (lf 3522875) (lf 8707745986390446866446) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 7527055294175667142684) (lf 882798992432857130) (lf 1466419)) (node (lf 61029271330831) (lf 9371927884122838220872) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846282987) (lf 1071954578654478386) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959676955) (lf 3408241) (lf 7305712375291212873748) (lf 3959676955)) (node (lf 16711622825) (lf 7600977379558972555294) (lf 9002956971651933814852) (lf 16711622825)) (node (lf 64327135158293) (lf 882794046778015752) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 1157559260625666158) (lf 16443662547) (lf 16443662547))) (node (node (lf 125905692598437) (lf 7526983229984559317008) (lf 801725403047018522) (lf 125905692598437)) (node (lf 12819325103) (lf 7379508371979579588652) (lf 1098993765719113810) (lf 12819325103)) (node (lf 52232909905947) (lf 747686058761961492) (lf 52232909905947) (lf 52232909905947)) (node (lf 138004481663163) (lf 945830696458010632) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110511187435657) (lf 3391763) (lf 8781596011980690964492) (lf 110511187435657)) (node (lf 1433647) (lf 7379517368183718068248) (lf 7748398214159633039398) (lf 1433647)) (node (lf 972891882211803272) (lf 9371846809433940754486) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1827025) (lf 945847186716147745) (lf 1827025) (lf 1827025))) (node (node (lf 1234031381231910932) (lf 3211591) (lf 1062927584633618446) (lf 1234031381231910932)) (node (lf 64324987412501) (lf 9371864809538799108124) (lf 945849388155682858) (lf 64324987412501)) (node (lf 131405532684431) (lf 9298140910026889052236) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 1157554859760517188) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 33537051025421) (lf 3424633) (lf 9002902902068126203924) (lf 33537051025421)) (node (lf 103916399583387) (lf 9372080983420424912926) (lf 8707773038774536716358) (lf 103916399583387)) (node (lf 9003002018649834406084) (lf 1157506477490077708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 7748272096877392019464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12215238823) (lf 7822194185559232315408) (lf 909811795043631130) (lf 12215238823)) (node (lf 96718788214909369626001440) (lf 7896044227642150830124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066907) (lf 1071945231933227028) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792886373586534460) (lf 639588120819515404) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 112711552868493) (lf 3490079) (lf 8707529813608332689422) (lf 112711552868493)) (node (lf 131403384971431) (lf 9150666008041444212760) (lf 9002893904764476096550) (lf 131403384971431)) (node (lf 1679437) (lf 9298059835337991585850) (lf 1679437) (lf 1679437)) (node (lf 16242262244) (lf 882798996258062378) (lf 16242262244) (lf 16242262244))) (node (node (lf 12147990677) (lf 3457357) (lf 693635713455046676) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 7379472335485979164702) (lf 882803391418892338) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 9372081014206750490710) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 141300532691014) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636696870927) (lf 3359103) (lf 1125981278891212820) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 7527109343968265453608) (lf 1062958371630317638) (lf 9224227824150619963546)) (node (lf 14564384979) (lf 88520082128908) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 7231862342004387381256) (lf 8523800663) (lf 8523800663))) (node (node (lf 828759099802173604) (lf 9371765723749927010320) (lf 1125984577426210842) (lf 828759099802173604)) (node (lf 9445588753034933305504) (lf 8855355984270085161004) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 891801247240732698) (lf 6241820749) (lf 6241820749)) (node (lf 69827243728991) (lf 7305604284502109274124) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 113810124972175) (lf 3244331) (lf 7748380186566983991310) (lf 113810124972175)) (node (lf 3288702993) (lf 6346436651858344083484) (lf 1062940778773151782) (lf 3288702993)) (node (lf 121509793849485) (lf 9372080998813587701818) (lf 121509793849485) (lf 121509793849485)) (node (lf 974887) (lf 93469293854762) (lf 974887) (lf 974887))) (node (node (lf 10330573015638421438472) (lf 3490139) (lf 747678908983590932) (lf 10330573015638421438472)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 1098976173398753330) (lf 3825655861)) (node (lf 6107603027) (lf 141303216980001) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913600174) (lf 1157559258746617938) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 270365) (lf 9371630615761105649680) (lf 9224110711864247484442) (lf 270365)) (node (lf 12685058205) (lf 9298113868637915480104) (lf 1062960570653573194) (lf 12685058205)) (node (lf 5973286937) (lf 747686058359308302) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 801715508381892616) (lf 2056315) (lf 2056315))) (node (node (lf 128655344107691) (lf 9298077826646756917264) (lf 801730901544681508) (lf 128655344107691)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 141297579900954) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 8781397853597086302220) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 40133852274697) (lf 3244301) (lf 7748524300655548481548) (lf 40133852274697)) (node (lf 130303739125901) (lf 7379454317788934766616) (lf 1062939679261524004) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 9150485879449511854132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587295) (lf 1157562554194542628) (lf 17114587295) (lf 17114587295))) (node (node (lf 97316511015053) (lf 3440961) (lf 891790798524825614) (lf 97316511015053)) (node (lf 102816619602099) (lf 8043591149838238384156) (lf 891806191687614506) (lf 102816619602099)) (node (lf 131405666967755) (lf 9298276015816687157320) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 97867340365874) (lf 16846250155) (lf 16846250155))) (node (node (lf 120407194837147) (lf 3506545) (lf 801722105451659284) (lf 120407194837147)) (node (lf 34638576050203) (lf 8043708244528061857822) (lf 1071964470836527172) (lf 34638576050203)) (node (lf 102762089264516544363790356) (lf 909815644542287880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 1157562559160598638) (lf 16309182643) (lf 16309182643))) (node (node (lf 12148121765) (lf 9150296708473952649232) (lf 7748515301152875118618) (lf 12148121765)) (node (lf 12819292319) (lf 7896017206044386557996) (lf 1099009158747635816) (lf 12819292319)) (node (lf 67626072694811) (lf 801729254290505748) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 1098953083654569992) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1155085) (lf 3490073) (lf 1062926485121990668) (lf 1155085)) (node (lf 61026049810471) (lf 8043618169236979400728) (lf 7305712385186817523750) (lf 61026049810471)) (node (lf 181424653697099) (lf 9371900852629469298742) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810641) (lf 141298385092646) (lf 1810641) (lf 1810641))) (node (node (lf 5704491029) (lf 3375433) (lf 1062927585304739854) (lf 5704491029)) (node (lf 101716973740197) (lf 9298140883638609985564) (lf 1098971775352242218) (lf 101716973740197)) (node (lf 8781587041621250719886) (lf 9372026965513663807564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057823917) (lf 141300398473284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85837127663781805736280084) (lf 3187075) (lf 909808495569223700) (lf 85837127663781805736280084)) (node (lf 105015911276699) (lf 7379472340983537303592) (lf 9224281872839343685702) (lf 105015911276699)) (node (lf 9003002017000365523092) (lf 1157515273583230988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 6051198663690790535176) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26940786663433) (lf 9150359758868735950864) (lf 9002956948562189631514) (lf 26940786663433)) (node (lf 1564833) (lf 9297996777246626889772) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 88520619114516) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180221) (lf 6272559594774731063308) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 112711552966797) (lf 3227941) (lf 693632415859687438) (lf 112711552966797)) (node (lf 131404458746023) (lf 6346391615862070296604) (lf 891803992664358950) (lf 131404458746023)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 1157533967294447658) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087519273109) (lf 3457359) (lf 6125057704176870785044) (lf 954862087519273109)) (node (lf 9002857885867424645268) (lf 9150359766565317345310) (lf 8781541989675883348018) (lf 9002857885867424645268)) (node (lf 14027448521) (lf 9298276025712291807322) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 141300801011786) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960966121102983182) (lf 3473791) (lf 1071938083094380564) (lf 10551960966121102983182)) (node (lf 4094124085) (lf 9297996775047603634216) (lf 1126008766682021958) (lf 4094124085)) (node (lf 14430134471) (lf 1071945231396356108) (lf 14430134471) (lf 14430134471)) (node (lf 13798732086666477617206) (lf 7231871349203642138632) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 828759099802157192) (lf 9371783738148436525072) (lf 7748380198661611896868) (lf 828759099802157192)) (node (lf 178125984563269) (lf 8043708252224643252268) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 1157536165243994138) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 693631316348059660) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 113260302041231) (lf 3391789) (lf 7305676343195658960910) (lf 113260302041231)) (node (lf 7583703057) (lf 7822176177757792567324) (lf 1125991174495862822) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 9298077857433082495048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161833) (lf 882803394304573490) (lf 7584161833) (lf 7584161833))) (node (node (lf 10268876937) (lf 3408225) (lf 747678909923115028) (lf 10268876937)) (node (lf 3825639449) (lf 8855256897381701435422) (lf 1098976173533069362) (lf 3825639449)) (node (lf 133605092925651) (lf 1157502079175065608) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 129753177489512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1319069) (lf 6420169578360718196752) (lf 7748380193164053757978) (lf 1319069)) (node (lf 16980091037) (lf 9150666016837537234984) (lf 1062964968028962898) (lf 16980091037)) (node (lf 16711885015) (lf 891801246435426318) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 7453376393276635529224) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 59926672416811) (lf 9372026932528314974224) (lf 882795694837497892) (lf 59926672416811)) (node (lf 118211393167559) (lf 9372062976718496792620) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 765702107411333156) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1351817) (lf 3449251) (lf 801717706465624076) (lf 1351817)) (node (lf 59926403915789) (lf 8043483061248158040088) (lf 8781541981979301953572) (lf 59926403915789)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 891802896977936420) (lf 6375989279) (lf 6375989279))) (node (node (lf 9346855575561) (lf 3227955) (lf 7305712371992677990414) (lf 9346855575561)) (node (lf 11879686313) (lf 7379472334386467536924) (lf 7305712387385840779306) (lf 11879686313)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 945853789087875122) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3539297) (lf 7748398204264028389396) (lf 1269787)) (node (lf 12416639157) (lf 9297996769550045495326) (lf 891820486278299716) (lf 12416639157)) (node (lf 133055269994707) (lf 725164211529007112) (lf 133055269994707) (lf 133055269994707)) (node (lf 132507192107217) (lf 141303619682408) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1315079681447624741) (lf 9371648630159615164432) (lf 7305676349792728727578) (lf 1315079681447624741)) (node (lf 4228309039) (lf 9372080988917983051816) (lf 8781713144053909782610) (lf 4228309039)) (node (lf 16711885001) (lf 1071945231530573838) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229403) (lf 9224263824355973709832) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 10268844169) (lf 3293455) (lf 891789699952721932) (lf 10268844169)) (node (lf 130304812884109) (lf 7822194189957278826520) (lf 8781713118765142343716) (lf 130304812884109)) (node (lf 114912455614601) (lf 9298113875234985246772) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 801732001794506790) (lf 761937) (lf 761937))) (node (node (lf 7674638256168252833928) (lf 3178821) (lf 909805197973864462) (lf 7674638256168252833928)) (node (lf 133053122248883) (lf 9371783744745506291740) (lf 7748542331546732412970) (lf 133053122248883)) (node (lf 131405532717255) (lf 8855392030659290234956) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 1157533969039278148) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 981886983952629915) (lf 3342709) (lf 9002893894868871446548) (lf 981886983952629915)) (node (lf 67623924949019) (lf 8855419026968287068190) (lf 1071964471373447236) (lf 67623924949019)) (node (lf 121510330785989) (lf 1157555955245629448) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 5239505895649074839560) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368103) (lf 8043537100045640073232) (lf 7748524308352129875994) (lf 1368103)) (node (lf 516157) (lf 9371756731943835041836) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 909815645347594260) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019293) (lf 1098953083788886024) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1206988891270283277) (lf 3473693) (lf 9224434963340837355532) (lf 1206988891270283277)) (node (lf 97318524510375) (lf 8855337958876459368472) (lf 8781451911086266007590) (lf 97318524510375)) (node (lf 129207314784459) (lf 9372026953419035902006) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 1157559255793827878) (lf 1777825) (lf 1777825))) (node (node (lf 46732801187861) (lf 3162443) (lf 6051225691885624573972) (lf 46732801187861)) (node (lf 134702859460787) (lf 9372080982320913285148) (lf 9224434979833511772202) (lf 134702859460787)) (node (lf 5436465229) (lf 9150666041026793046100) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 108862456528966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 121506572230805) (lf 3375485) (lf 9002956945263654748180) (lf 121506572230805)) (node (lf 102816351084699) (lf 7822203205952626606120) (lf 945864781318471750) (lf 102816351084699)) (node (lf 65427317907539) (lf 882794047046451212) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298262528114529304756) (lf 7748299118475156291592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 89464347826477860678565896) (lf 7527055287578597376016) (lf 1098962979259219994) (lf 89464347826477860678565896)) (node (lf 2105533) (lf 8855337969871575646252) (lf 2105533) (lf 2105533)) (node (lf 9224362949183415074970) (lf 1157516374034399258) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 7748299120674179547148) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 43433863553039) (lf 3211559) (lf 7748371179367729233934) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 7600770212876601507868) (lf 909818391173873702) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 9150566947541339553850) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974953) (lf 93465468026913) (lf 974953) (lf 974953))) (node (node (lf 12215107736) (lf 3424597) (lf 8707601874500905631764) (lf 12215107736)) (node (lf 12416639155) (lf 7600842271570151194654) (lf 909824989183164466) (lf 12416639155)) (node (lf 14027432081) (lf 9372081028500401651824) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 1157562556744679498) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095707) (lf 6198790635077291409424) (lf 6567779565245240213530) (lf 12819095707)) (node (lf 8389107757) (lf 8043681228427855724584) (lf 945866980341727306) (lf 8389107757)) (node (lf 5973401673) (lf 141296640376844) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 765686710423339016) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 163831125213227) (lf 9150485859658302554128) (lf 7748398213060121411620) (lf 163831125213227)) (node (lf 13758963909) (lf 8043744281021662281772) (lf 13758963909) (lf 13758963909)) (node (lf 14832853149) (lf 1062938033081122842) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099197104318) (lf 738667312621846540) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1613965) (lf 3383707) (lf 7748515293456293724172) (lf 1613965)) (node (lf 97318390292621) (lf 7379409281792660979736) (lf 909817291662245924) (lf 97318390292621)) (node (lf 40136939708425) (lf 9150666020136072118318) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587355) (lf 141298250874916) (lf 17114587355) (lf 17114587355))) (node (node (lf 44531361898505) (lf 3424567) (lf 7305793436785970806798) (lf 44531361898505)) (node (lf 16174686377) (lf 9297933718055750565916) (lf 801734200079564842) (lf 16174686377)) (node (lf 52232104534031) (lf 8855419050058031251528) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846266603) (lf 141299190399026) (lf 16846266603) (lf 16846266603))) (node (node (lf 3959660571) (lf 3342701) (lf 765693308432629780) (lf 3959660571)) (node (lf 12416622761) (lf 7822320294045380313118) (lf 945863680867319876) (lf 12416622761)) (node (lf 48933972369477) (lf 765700456466169864) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731607728) (lf 1157559260491448428) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 160532187676709) (lf 6641539514444890226704) (lf 765696606967513114) (lf 160532187676709)) (node (lf 8523341871) (lf 7822203208151649861676) (lf 9003083080138081812562) (lf 8523341871)) (node (lf 1794139) (lf 693635715132768276) (lf 1794139) (lf 1794139)) (node (lf 140204578857179) (lf 8707809033486695284744) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 13490135177) (lf 3457297) (lf 909804098462236684) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 7600842268271616311320) (lf 1125990074984349732) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 9372080995515052818484) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 106390194915959185433296928) (lf 891803994342080550) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 417819) (lf 3293509) (lf 9002956941965119864846) (lf 417819)) (node (lf 33538661834789) (lf 8043699236229295472668) (lf 8707809052178392956970) (lf 33538661834789)) (node (lf 131405532717199) (lf 8855401037858544992332) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329504812) (lf 107762944901188) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 15944730714125) (lf 3277175) (lf 891794097059708948) (lf 15944730714125)) (node (lf 103916399648939) (lf 9150666011339979096094) (lf 1126007667170394180) (lf 103916399648939)) (node (lf 117112149942421) (lf 725157614727577612) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407238955171892) (lf 8707493781512778776584) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100067236446375) (lf 7379472327789397770256) (lf 891797396534116378) (lf 100067236446375)) (node (lf 466993) (lf 7379535393577343860780) (lf 466993) (lf 466993)) (node (lf 138003542139035) (lf 88520618999828) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 7305550241306580729868) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11611021453) (lf 3408159) (lf 6051198666989325418510) (lf 11611021453)) (node (lf 131403519221903) (lf 8855355973274968883224) (lf 882796793409601574) (lf 131403519221903)) (node (lf 128656686547147) (lf 8043681238323460374586) (lf 128656686547147) (lf 128656686547147)) (node (lf 1925349) (lf 1157562554328760358) (lf 1925349) (lf 1925349))) (node (node (lf 12147957909) (lf 3293515) (lf 7305604288900155785236) (lf 12147957909)) (node (lf 134702859460773) (lf 6420241643651337650206) (lf 7748515314347014651954) (lf 134702859460773)) (node (lf 5436448841) (lf 9372081013107238862932) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 1157555959406379078) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414157133615939724) (lf 3473789) (lf 1071938082557460500) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 7379517376979811090472) (lf 1098987168515031110) (lf 7010609527555859234970)) (node (lf 12618104422856315822162) (lf 909815644810723340) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827109511223) (lf 666607519560531976) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97318121824393) (lf 6862999522521609830416) (lf 1071941381629263898) (lf 97318121824393)) (node (lf 1450145) (lf 7822338316140471222316) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 1157522971104264218) (lf 6241869901) (lf 6241869901)) (node (lf 9445872510601273245884) (lf 666609718583787532) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1216014783430656015) (lf 3522857) (lf 9224110705267177717774) (lf 1216014783430656015)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 8781596026274342125606) (lf 3288719401)) (node (lf 130305886871749) (lf 9298239979323086733370) (lf 130305886871749) (lf 130305886871749)) (node (lf 909383) (lf 1071950180607967274) (lf 909383) (lf 909383))) (node (node (lf 1253401) (lf 3424599) (lf 7305658332095684329492) (lf 1253401)) (node (lf 12282388647) (lf 6862999530218191224862) (lf 9224317890641246437426) (lf 12282388647)) (node (lf 1728595) (lf 88521021857818) (lf 1728595) (lf 1728595)) (node (lf 140203773255855) (lf 1157554860700041298) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191210140627843104910) (lf 7379382255796850196496) (lf 8781388854094412939290) (lf 8191210140627843104910)) (node (lf 12685107357) (lf 9371846801737359360040) (lf 1098989367538286666) (lf 12685107357)) (node (lf 8120901717) (lf 725164211931660302) (lf 8120901717) (lf 8120901717)) (node (lf 140754200461496) (lf 7748434226463977652232) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 129205167055019) (lf 7822338300747308433424) (lf 7748434241857140441124) (lf 129205167055019)) (node (lf 15369609413) (lf 8855419034664868462636) (lf 15369609413) (lf 15369609413)) (node (lf 16980353229) (lf 1098966830100152346) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 7748380185467472363532) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 882795696851353736) (lf 3326217) (lf 882782500697964556) (lf 882795696851353736)) (node (lf 130303739125925) (lf 6346436649659320827928) (lf 8781596025174830497828) (lf 130303739125925)) (node (lf 44535120437257) (lf 8043618184630142189620) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967038111) (lf 90170758971428) (lf 14967038111) (lf 14967038111))) (node (node (lf 82209907429036952849072136) (lf 3350935) (lf 9224254820455253835790) (lf 82209907429036952849072136)) (node (lf 3691421747) (lf 7600842270470639566876) (lf 882798993372381226) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 9150666034429723279432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1157555958064201778) (lf 16040943819) (lf 16040943819))) (node (node (lf 6107160603) (lf 3441009) (lf 7748434233061047418900) (lf 6107160603)) (node (lf 16711622809) (lf 8043699237328807100446) (lf 945863681806843972) (lf 16711622809)) (node (lf 64327403610181) (lf 1157532865501102088) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 130849803452449) (lf 16443662515) (lf 16443662515))) (node (node (lf 12148088997) (lf 7600770206279531741200) (lf 8707664928194223816730) (lf 12148088997)) (node (lf 12819325087) (lf 7527082324569524437036) (lf 9224471030620763357266) (lf 12819325087)) (node (lf 67626341195851) (lf 1157516373631746068) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372081034555501134042) (lf 9224317867551502254088) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 110512261177481) (lf 3408153) (lf 9002956940865608237068) (lf 110512261177481)) (node (lf 26941189349391) (lf 9371765728147973521432) (lf 765703203097755686) (lf 26941189349391)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 945847192018108454) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 3260743) (lf 1098956382189453326) (lf 1220629)) (node (lf 64325524299813) (lf 9371900838335818137628) (lf 9224317886243199926314) (lf 64325524299813)) (node (lf 131406606491791) (lf 9371927886321861476428) (lf 131406606491791) (lf 131406606491791)) (node (lf 130307900154029) (lf 1157555959272161348) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 51129237069837) (lf 3449251) (lf 891794097999233044) (lf 51129237069837)) (node (lf 138001394393259) (lf 6420241649148895789096) (lf 8781560015069509140550) (lf 138001394393259)) (node (lf 8117540287063797563540) (lf 725164211797442572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 8707502788712033533960) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1384489) (lf 7895981161854204739600) (lf 945840591123136538) (lf 1384489)) (node (lf 1564861) (lf 8043618180232095678508) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 1157555956050935828) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 5682263784414951669772) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11611119757) (lf 3522847) (lf 8781316789903305113614) (lf 11611119757)) (node (lf 131404458746027) (lf 9372026936926361485336) (lf 882796794349125670) (lf 131404458746027)) (node (lf 44535388921925) (lf 9371846811632964010042) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 1157532867782803498) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295474325) (lf 3490125) (lf 8707556838504631844884) (lf 14295474325)) (node (lf 9002857885867424759956) (lf 7527046288075924013086) (lf 7748524321546269409330) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 9150666044325327929434) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 1157562556476244038) (lf 1957999) (lf 1957999))) (node (node (lf 52228882915343) (lf 3383707) (lf 9003074038853966594068) (lf 52228882915343)) (node (lf 9224218816401005428890) (lf 8043618178033072422952) (lf 9003083073541012045894) (lf 9224218816401005428890)) (node (lf 14564384967) (lf 141296640262156) (lf 14564384967) (lf 14564384967)) (node (lf 8523800631) (lf 7305649318299359805448) (lf 8523800631) (lf 8523800631))) (node (node (lf 792726454291169416) (lf 7379535378184181071888) (lf 6567788577942053109796) (lf 792726454291169416)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 891797397272313882) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 7748326142271943819276) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 113811198713999) (lf 3260715) (lf 747675610448707598) (lf 113811198713999)) (node (lf 7583703085) (lf 6420223628153316507676) (lf 1071947978162110502) (lf 7583703085)) (node (lf 130305886871693) (lf 7600977402648716738632) (lf 130305886871693) (lf 130305886871693)) (node (lf 581671) (lf 141298653642794) (lf 581671) (lf 581671))) (node (node (lf 10330573028833030774804) (lf 3539291) (lf 8707610881700160389140) (lf 10330573028833030774804)) (node (lf 3825655833) (lf 8855247890182446678046) (lf 97864454570034) (lf 3825655833)) (node (lf 6107619411) (lf 141303619682337) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788145326) (lf 115459526410322) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 270361) (lf 5829873768000938803216) (lf 6567788572444494970906) (lf 270361)) (node (lf 16980091061) (lf 9150566937645734903848) (lf 1071967769908330570) (lf 16980091061)) (node (lf 8120901657) (lf 765700456868823054) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 7748515291257270468616) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 128655344124075) (lf 9371864802941729341456) (lf 7748515306650433257508) (lf 128655344124075)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 1125988427864424474) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 747674511876603916) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 40134926016521) (lf 3293453) (lf 891789699013197836) (lf 40134926016521)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 1071946878650482724) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 7822338320538517733428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778333) (lf 765703206922960934) (lf 778333) (lf 778333))) (node (node (lf 6493974569610265067656) (lf 3473729) (lf 9002902898769591320590) (lf 6493974569610265067656)) (node (lf 133602945179827) (lf 9371765730346996776988) (lf 8707755008982864412714) (lf 133602945179827)) (node (lf 114912858300559) (lf 9372062992111659581512) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 141299190513714) (lf 15772246187) (lf 15772246187))) (node (node (lf 120409073885339) (lf 3539313) (lf 9224173758960495902740) (lf 120409073885339)) (node (lf 67624193450027) (lf 8855364983772758523934) (lf 1098986069003403332) (lf 67624193450027)) (node (lf 102762974726248130400632852) (lf 945844441561317384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126034063570387122) (lf 141303619698804) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 125906229502117) (lf 6346436645261274316816) (lf 882790196339834906) (lf 125906229502117)) (node (lf 17114325175) (lf 8043591158634331406380) (lf 130849803452520) (lf 17114325175)) (node (lf 67626072629275) (lf 882794047583322132) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 74774710386696) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 24740957921293) (lf 3522841) (lf 1071933684510949388) (lf 24740957921293)) (node (lf 34637770743823) (lf 7527172385566955733016) (lf 7453286337776762372134) (lf 34637770743823)) (node (lf 181425459003467) (lf 9371909859828724056118) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105565) (lf 1062940782329954342) (lf 2105565) (lf 2105565))) (node (node (lf 5704687637) (lf 3424585) (lf 9003083042754686468110) (lf 5704687637)) (node (lf 101716973740181) (lf 9371927859933582409756) (lf 93466408058922) (lf 101716973740181)) (node (lf 8781650092566125297806) (lf 9298276018015710412876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 1157562556342026308) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85837127663781805736280076) (lf 3219847) (lf 909808496508747796) (lf 85837127663781805736280076)) (node (lf 138001528610995) (lf 7527046293573482151976) (lf 945864780378947654) (lf 138001528610995)) (node (lf 9003002018649834291348) (lf 747686058225090572) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 6124985639985762959368) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31338833174537) (lf 9297933711458680799248) (lf 945840592062660634) (lf 31338833174537)) (node (lf 2105535) (lf 9371783753541599313964) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 1125988427461771284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 6567707499954620760076) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 918828892453732493) (lf 3260709) (lf 6272631653468280750094) (lf 918828892453732493)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 8707755006783841157158) (lf 131403384938639)) (node (lf 59928551710733) (lf 9371864826031473524794) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547813) (lf 909820594022334506) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282224793) (lf 3162451) (lf 6567779561946705330196) (lf 12282224793)) (node (lf 1499191) (lf 9371720695450234617886) (lf 891810590673649714) (lf 1499191)) (node (lf 16174948559) (lf 9372063002007264231514) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 1157554860163170378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960982613844549658) (lf 3506559) (lf 1098959680858652692) (lf 10551960982613844549658)) (node (lf 4094124061) (lf 9371783751342576058408) (lf 945866979402203210) (lf 4094124061)) (node (lf 14967038151) (lf 1157555955514064908) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 1400875) (lf 7527172381168909221904) (lf 747687705076613156) (lf 1400875)) (node (lf 178126521434181) (lf 8855364991469339918380) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 945844442769276954) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 6125057699778824273932) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 113261375783055) (lf 3457325) (lf 7748398200965493506062) (lf 113261375783055)) (node (lf 11879702701) (lf 9371702679952213475356) (lf 1062940779444273190) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 9371864833728054919240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032777) (lf 1157532868319674418) (lf 8121032777) (lf 8121032777))) (node (node (lf 14563877013) (lf 3440993) (lf 6567806583544469602324) (lf 14563877013)) (node (lf 8120639541) (lf 9371765731446508404766) (lf 7748524331441874059332) (lf 8120639541)) (node (lf 133605361361107) (lf 725157614459142152) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 141303082745960) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1319065) (lf 7379400270195359711248) (lf 747682207518474266) (lf 1319065)) (node (lf 4228341815) (lf 9298239969427482083368) (lf 1071972167417921618) (lf 4228341815)) (node (lf 14564384921) (lf 909815644944941070) (lf 14564384921) (lf 14564384921)) (node (lf 1702428837122097210) (lf 7748524298456525225992) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 24741897609229) (lf 9372080975723843518480) (lf 7453376408669798318116) (lf 24741897609229)) (node (lf 117661570236615) (lf 9372080991117006307372) (lf 117661570236615) (lf 117661570236615)) (node (lf 6376054863) (lf 1157518573728776228) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 765688910386118668) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1613961) (lf 3482023) (lf 8781451896792614846476) (lf 1613961)) (node (lf 90673421238059478307651596) (lf 9371648634557661675544) (lf 9002902910864219226148) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 9150485876150976970798) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523603999) (lf 909817295487451172) (lf 8523603999) (lf 8523603999))) (node (node (lf 26939175854093) (lf 3277107) (lf 801718805977251854) (lf 26939175854093)) (node (lf 11879686289) (lf 7527046286976412385308) (lf 7748434245155675324458) (lf 11879686289)) (node (lf 52232104534087) (lf 9150539933640156676168) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129453998121) (lf 1157540564901183538) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080612379) (lf 3178861) (lf 765693307493105684) (lf 2080612379)) (node (lf 12416639145) (lf 9371783745845017919518) (lf 7748542345840383574084) (lf 12416639145)) (node (lf 133055538430163) (lf 1157509775756574728) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192107185) (lf 17247944808) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1315079681447624741) (lf 6198817656675055681552) (lf 7748398207562563272730) (lf 1315079681447624741)) (node (lf 4228309023) (lf 6641611587432091074604) (lf 9003074072938827055186) (lf 4228309023)) (node (lf 14564270233) (lf 1157559254183215118) (lf 14564270233) (lf 14564270233)) (node (lf 139105067229371) (lf 7748542312855034740744) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 11342585993) (lf 3375377) (lf 9224263826554996965388) (lf 11342585993)) (node (lf 6936768500368374268044) (lf 8043555118842196099096) (lf 1062939679932645412) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 9150666023434607001652) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056861) (lf 882796797234806822) (lf 1056861) (lf 1056861))) (node (node (lf 221205) (lf 3195205) (lf 945833994053369870) (lf 221205)) (node (lf 133053390684339) (lf 7527172387765978988572) (lf 909820590197129258) (lf 133053390684339)) (node (lf 113813078204559) (lf 9150539935839179931724) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 909834887673495620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119859250954395) (lf 3211639) (lf 882786898744475668) (lf 119859250954395)) (node (lf 67623924883483) (lf 9150566932148176764958) (lf 9224444001326417690692) (lf 67623924883483)) (node (lf 134705007206611) (lf 1098966828892192776) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 7231754255613330292744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154452519) (lf 6420241635954756255760) (lf 891797395594592282) (lf 3154452519)) (node (lf 516153) (lf 6863008545114027376684) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 1157536164841340948) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 1125974681821560840) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1207006484530069517) (lf 3490077) (lf 1071933685047869452) (lf 1207006484530069517)) (node (lf 131403519221931) (lf 9298059816646293913624) (lf 801732001056309286) (lf 131403519221931)) (node (lf 129207314800843) (lf 9372062982216054931510) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 91270270599206) (lf 2105553) (lf 2105553))) (node (node (lf 10537345173) (lf 3195211) (lf 6272586620770541846548) (lf 10537345173)) (node (lf 99517816152213) (lf 6346436652957855711262) (lf 1071950177722286122) (lf 99517816152213)) (node (lf 5436465225) (lf 9298239993616737894484) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 141300532576326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 103914386186381) (lf 3391869) (lf 945837293527777300) (lf 103914386186381)) (node (lf 138001260109995) (lf 9150368779262130241576) (lf 9224317901636362715206) (lf 138001260109995)) (node (lf 65426781003847) (lf 882782501436162060) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 666607518621007880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97318121824421) (lf 7600842263873569800208) (lf 84670315036698) (lf 97318121824421)) (node (lf 1515697) (lf 9150485875051465343020) (lf 1515697) (lf 1515697)) (node (lf 9224371956382669815962) (lf 765700457674129434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 666609717644263436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 43433863667727) (lf 3309863) (lf 8781388847497343172622) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 7822131141761518780444) (lf 909818392113397798) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 9298140900131284402234) (lf 114912724082885) (lf 114912724082885)) (node (lf 860231) (lf 93469293740074) (lf 860231) (lf 860231))) (node (node (lf 14362591384) (lf 3490133) (lf 738671710668357652) (lf 14362591384)) (node (lf 12416639143) (lf 8043564129339985739806) (lf 945853785262669874) (lf 12416639143)) (node (lf 16174948553) (lf 9372081032898448162936) (lf 16174948553) (lf 16174948553)) (node (lf 132507191861423) (lf 115455700910113) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14966579355) (lf 6346364587667236257808) (lf 7305649328194964455450) (lf 14966579355)) (node (lf 8389107741) (lf 8855337967672552390696) (lf 9224317903835385970762) (lf 8389107741)) (node (lf 8120901719) (lf 1125988426924900364) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 9002776794681489833992) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 163831125229611) (lf 9298059812248247402512) (lf 765702103586127908) (lf 163831125229611)) (node (lf 14295834821) (lf 8855401020266358947884) (lf 14295834821) (lf 14295834821)) (node (lf 14832804045) (lf 1157554856941944858) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708313116862) (lf 6567788564747913576460) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1351829) (lf 3178761) (lf 882782499758440460) (lf 1351829)) (node (lf 130304007577771) (lf 7600770210677578252312) (lf 909817292601770020) (lf 130304007577771)) (node (lf 44535120453641) (lf 7379517383576880857140) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070879) (lf 1157554857613033508) (lf 14967070879) (lf 14967070879))) (node (node (lf 44531361882121) (lf 3359035) (lf 7748515294555805351950) (lf 44531361882121)) (node (lf 16174686353) (lf 9371720694350722990108) (lf 7305793452179133595690) (lf 16174686353)) (node (lf 61028197556239) (lf 9150566955237920948296) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1062947379399721010) (lf 15906726091) (lf 15906726091))) (node (node (lf 6107144219) (lf 3285391) (lf 9224137730163476873236) (lf 6107144219)) (node (lf 16711622837) (lf 8043681222930297585694) (lf 8707809066472044118084) (lf 16711622837)) (node (lf 64327135158341) (lf 1157518571849728008) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597390000) (lf 141303082827884) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99517413531813) (lf 6862900443329807499280) (lf 7305712378589747757082) (lf 99517413531813)) (node (lf 8523341855) (lf 6715425585324827770924) (lf 1071972167954841682) (lf 8523341855)) (node (lf 52232909905995) (lf 738678859507204116) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578660539) (lf 8781596009781667708936) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13490266249) (lf 3490065) (lf 945832894541742092) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 7379508360984463310872) (lf 7231889380094826070054) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 8043618185729653817398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1827037) (lf 1157533967026012198) (lf 1827037) (lf 1827037))) (node (node (lf 679963) (lf 3342661) (lf 945833994992893966) (lf 679963)) (node (lf 29140480991253) (lf 8855355975473992138780) (lf 8781596028473365381162) (lf 29140480991253)) (node (lf 131406606491847) (lf 8855419052257054507084) (lf 131406606491847) (lf 131406606491847)) (node (lf 1639378441399271468) (lf 141300398358596) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 33537051025429) (lf 3375481) (lf 8707754996888236507156) (lf 33537051025429)) (node (lf 103916399648923) (lf 9298239963929923944478) (lf 7748542346939895201862) (lf 103916399648923)) (node (lf 134704470319253) (lf 725160913262510092) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 8781280757807751200776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11678318759) (lf 7527046280379342618640) (lf 9224263834251578359834) (lf 11678318759)) (node (lf 1056825) (lf 7527109346167288709164) (lf 1056825) (lf 1056825)) (node (lf 122610245066955) (lf 141297177133076) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658288700) (lf 7748272099076415275020) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13758505101) (lf 3440927) (lf 7748299121773691174926) (lf 13758505101)) (node (lf 105015105904807) (lf 9298077831044803428376) (lf 8707745999584586399782) (lf 105015105904807)) (node (lf 128657491853515) (lf 8855337977568157040698) (lf 128657491853515) (lf 128657491853515)) (node (lf 1990885) (lf 801734202965245994) (lf 1990885) (lf 1990885))) (node (node (lf 14295441557) (lf 3342667) (lf 7453178241490100633620) (lf 14295441557)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 882803390479368242) (lf 134702322458773)) (node (lf 7583965261) (lf 9372026971011221946454) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 1157559257941311558) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8117414157133615890572) (lf 3506557) (lf 1098959680724336660) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 9371765736944066543656) (lf 108859570847814) (lf 9224227824150620029098)) (node (lf 12618104422856315822150) (lf 945844441829752844) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8121147479) (lf 7748326140072920563720) (lf 8121147479) (lf 8121147479))) (node (node (lf 101716168335497) (lf 7379508356586416799760) (lf 1098962979393536026) (lf 101716168335497)) (node (lf 2105521) (lf 7896125292435443646508) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 882794047985975322) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 9224038646573628030988) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1216014783430770703) (lf 3162411) (lf 6567788565847425204238) (lf 1216014783430770703)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 9002956955159259398182) (lf 3288719377)) (node (lf 112713566560397) (lf 9298276008120105762874) (lf 112713566560397) (lf 112713566560397)) (node (lf 909351) (lf 1157555957527330858) (lf 909351) (lf 909351))) (node (node (lf 31337759285257) (lf 3359067) (lf 7453232284685629177876) (lf 31337759285257)) (node (lf 12819292327) (lf 7379508364282998194206) (lf 1062947375842918450) (lf 12819292327)) (node (lf 50033618231379) (lf 141298384551969) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788374734) (lf 1071972170840522834) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1318945) (lf 7526956208386795044880) (lf 9002749782979330211866) (lf 1318945)) (node (lf 16980091067) (lf 9298077839840896450600) (lf 111058594103370) (lf 16980091067)) (node (lf 5973385241) (lf 1157509776159227918) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410180837560) (lf 801715507442368520) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102266259734699) (lf 8043699229632225706000) (lf 801730900605157412) (lf 102266259734699)) (node (lf 15369674949) (lf 9298140892434703007788) (lf 15369674949) (lf 15369674949)) (node (lf 14832738461) (lf 1157559254988521498) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 747674510937079820) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1122313) (lf 3178765) (lf 9224254819355742208012) (lf 1122313)) (node (lf 103915460059277) (lf 6420223625954293252120) (lf 9002956954059747770404) (lf 103915460059277)) (node (lf 57729259970569) (lf 9150422829054728552500) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587343) (lf 141298250989604) (lf 17114587343) (lf 17114587343))) (node (node (lf 82209907429036952849055752) (lf 3375425) (lf 7453376396575170412558) (lf 82209907429036952849055752)) (node (lf 3959857203) (lf 6862999529118679597084) (lf 7453376411968333201450) (lf 3959857203)) (node (lf 100948774286038799349235726) (lf 9298239987019668127816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1098976176418750514) (lf 16040943787) (lf 16040943787))) (node (node (lf 50031738740763) (lf 3457393) (lf 801722104512135188) (lf 50031738740763)) (node (lf 1531963) (lf 8855355976573503766558) (lf 9224317900536851087428) (lf 1531963)) (node (lf 64327672045637) (lf 891801246032773128) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 130850541715566) (lf 16846315731) (lf 16846315731))) (node (node (lf 125906229469349) (lf 8043492064049366286352) (lf 8781451904489196240922) (lf 125906229469349)) (node (lf 17114325179) (lf 7600869300864496861228) (lf 1099008059235991656) (lf 17114325179)) (node (lf 67626072694859) (lf 765700457271476244) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 1062924286098735112) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 110512261243017) (lf 3424537) (lf 945832895481266188) (lf 110512261243017)) (node (lf 34637770743847) (lf 7379535382582227583000) (lf 765703204037279782) (lf 34637770743847)) (node (lf 50033081294923) (lf 9298077847537477845046) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 1157540564095877158) (lf 1826977) (lf 1826977))) (node (node (lf 1946361877) (lf 3293511) (lf 78073245270030) (lf 1946361877)) (node (lf 64324987297813) (lf 8855419025868775440412) (lf 1062942977796407338) (lf 64324987297813)) (node (lf 8781650092566125297862) (lf 9150666036628746534988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 1157559257807093828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85835946946058649289785356) (lf 3473785) (lf 9224263830953043476500) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 6641602578033813061672) (lf 9002920943954426413126) (lf 138001394393243)) (node (lf 9003002018649834406036) (lf 1157509776025010188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8781289765007005958152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 22542605918217) (lf 8043555114444149587984) (lf 8707809043382299934746) (lf 22542605918217)) (node (lf 1564857) (lf 8855274919476792344620) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 1098966829697499156) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 6051198665889813790732) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13758603405) (lf 3178789) (lf 666610818095415310) (lf 13758603405)) (node (lf 131403384971407) (lf 9372062965723380514840) (lf 9224254833649393369126) (lf 131403384971407)) (node (lf 51132458688581) (lf 8043699252721969889338) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676933) (lf 891806189405683745) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136348821) (lf 3539277) (lf 8781343814799604269076) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 7600833264370896437278) (lf 891810589734125618) (lf 9002839869819446395028)) (node (lf 7583965201) (lf 9298239996915272777818) (lf 7583965201) (lf 7583965201)) (node (lf 8523751535) (lf 1157540566511796298) (lf 8523751535) (lf 8523751535))) (node (node (lf 52231030431771) (lf 3408255) (lf 1062930883839623188) (lf 52231030431771)) (node (lf 9224227823600260169882) (lf 8855274917277769089064) (lf 1071965570885075014) (lf 9224227823600260169882)) (node (lf 122609976631495) (lf 1062938032141598732) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826975031351) (lf 7748371176069194350600) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828755251310133384) (lf 7527109330774125920272) (lf 7231871364596804927524) (lf 828755251310133384)) (node (lf 46734412161093) (lf 9298077842039919706156) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 909815645750247450) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 693631315408535564) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 113811198828687) (lf 3309867) (lf 747675611388231694) (lf 113811198828687)) (node (lf 3288670225) (lf 6641584557038233780252) (lf 1098969576328986662) (lf 3288670225)) (node (lf 130305886822541) (lf 8855355999663247949896) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121098345) (lf 1125993376136511530) (lf 8121098345) (lf 8121098345))) (node (node (lf 10330573028833030774792) (lf 3318163) (lf 8781397857995132813332) (lf 10330573028833030774792)) (node (lf 8120639543) (lf 7379517371482252951582) (lf 1125997771565629490) (lf 8120639543)) (node (lf 1522266157846528083) (lf 725156514947497992) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144045712696787118) (lf 141301337997394) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 270353) (lf 6198808649475800924176) (lf 7231871359099246788634) (lf 270353)) (node (lf 12684992669) (lf 9298140890235679752232) (lf 1098989367672602698) (lf 12684992669)) (node (lf 14564384981) (lf 801729253887852558) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 882780300735184904) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1417261) (lf 8043708236831480463376) (lf 882795693897973796) (lf 1417261)) (node (lf 5302198343) (lf 9372026947921477763116) (lf 5302198343) (lf 5302198343)) (node (lf 6376087631) (lf 1157562553523453978) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 7305676342096147333132) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 40134926082057) (lf 3326221) (lf 8707754992490189996044) (lf 40134926082057)) (node (lf 130304007577741) (lf 6641602569237720039448) (lf 1098968476817358884) (lf 130304007577741)) (node (lf 114912455614661) (lf 9371864822732938641460) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 1157518573862993958) (lf 778329) (lf 778329))) (node (node (lf 7674566190327676371080) (lf 3506497) (lf 891790799464349710) (lf 7674566190327676371080)) (node (lf 133603213615283) (lf 7379535384781250838556) (lf 8781541985277836836906) (lf 133603213615283)) (node (lf 131405666967751) (lf 9372081006510169096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1125997774183022642) (lf 1941613) (lf 1941613))) (node (node (lf 120409073901723) (lf 3178869) (lf 7305793440084505690132) (lf 120409073901723)) (node (lf 67624193450011) (lf 9150512888952648220702) (lf 107760059220036) (lf 67624193450011)) (node (lf 102762974726248130400518164) (lf 88519813693448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 1157562559563251828) (lf 2007157) (lf 2007157))) (node (node (lf 15369347237) (lf 6420223621556246741008) (lf 8781532969282489057306) (lf 15369347237)) (node (lf 12819226783) (lf 8855247897879028072492) (lf 134148338385000) (lf 12819226783)) (node (lf 104575551798932480008470554) (lf 1157532866306408468) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372076526007534436538) (lf 1125974681821446152) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 42333143965709) (lf 3375389) (lf 1098955282677825548) (lf 42333143965709)) (node (lf 61026049810447) (lf 7600959361861928157208) (lf 7748434242956652068902) (lf 61026049810447)) (node (lf 181425459019851) (lf 9150566945342316298294) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810593) (lf 1157554857747251238) (lf 1810593) (lf 1810593))) (node (node (lf 29139004497941) (lf 3457353) (lf 1071934784559497230) (lf 29139004497941)) (node (lf 134702591025331) (lf 9150666010240467468316) (lf 1125993373519118378) (lf 134702591025331)) (node (lf 8781650092566125265038) (lf 9372062994310682837068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 909835987185123398) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663781805736230924) (lf 3277179) (lf 945837292588253204) (lf 85837127663781805736230924)) (node (lf 105015911211163) (lf 7822194198753371848744) (lf 8707809067571555745862) (lf 105015911211163)) (node (lf 1761367) (lf 765700456734605324) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 6272559592575707807752) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727112241161) (lf 9371720687753653223440) (lf 9224317877447106904090) (lf 57727112241161)) (node (lf 1548473) (lf 7527172396562072010796) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 738678859909857306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 7231790286609372577804) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1171471) (lf 3309861) (lf 7231862345302922264590) (lf 1171471)) (node (lf 7010555477762724118670) (lf 6641539521041959993372) (lf 8781541983078813581350) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9371873833230728282170) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 945849391041364010) (lf 15369543845) (lf 15369543845))) (node (node (lf 14429708441) (lf 3277139) (lf 7305649324896429572116) (lf 14429708441)) (node (lf 65424633258023) (lf 6641611579735509680158) (lf 7748542335944778924082) (lf 65424633258023)) (node (lf 14027448465) (lf 9372081016405773746266) (lf 14027448465) (lf 14027448465)) (node (lf 69826438094895) (lf 1071967772794011722) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572614550798350) (lf 3539327) (lf 1125981278891327508) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 7527172394363048755240) (lf 8707809069770579001418) (lf 4094074909)) (node (lf 999917878962176198) (lf 1098966829160628236) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440393833) (lf 7748380183268449107976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1342104577880981547) (lf 7600959357463881646096) (lf 8781397866791225835556) (lf 1342104577880981547)) (node (lf 178126521466949) (lf 9298086849239174463532) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 1157540563290570778) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824383) (lf 7305649320498383061004) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 927837191354318991) (lf 3506477) (lf 765690008958222350) (lf 927837191354318991)) (node (lf 11879702697) (lf 6420241642551826022428) (lf 1071947978699030566) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 8855365006862502707272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121032745) (lf 891810593559330866) (lf 8121032745) (lf 8121032745))) (node (node (lf 12416393353) (lf 3473761) (lf 7231889370199221420052) (lf 12416393353)) (node (lf 3825541145) (lf 7600896314765679738910) (lf 891820485338775620) (lf 3825541145)) (node (lf 133605361377491) (lf 725160912994074632) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 130852689133672) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1319057) (lf 7526974222785304559632) (lf 8781397861293667696666) (lf 1319057)) (node (lf 4228341807) (lf 9372026945722454507560) (lf 1098993765584797778) (lf 4228341807)) (node (lf 14564368585) (lf 945844441963970574) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936633724986) (lf 8781541966586139164680) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 59926403964965) (lf 5829873772398985314328) (lf 7748524313849688014884) (lf 59926403964965)) (node (lf 13826064583) (lf 7379508373079091216430) (lf 13826064583) (lf 13826064583)) (node (lf 8523604055) (lf 801730904430362660) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 7231925394598193938444) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x521e3489491290d524e3bc8df6a9231fcc3fb8c470fea3124390872318760364608548f9866007c5a7548d80122532a44cf1f1ce20c8c74c494d8ca2193401d869f0fe61fdc62387f9188a1fd462487e90c8618f4a42818104462eac369827506ca082423b887d0a7a201c61d894d0e4217543d954858fe61fdc62387f518920f2c1e282db18221c8c7098db9055e0a9474c54839cd635640fe8e0e99eb1fcc1e2863d07a2053c54e8d611b7204b467a8deea88f1fcc31e83d107960f14a239485290636e40a78a9d2912384c16d948ca9073b3c3f986470c86520aa42d4471d9e35843f986470c8618f41e883c51bde053454e812d1b72520e00180111a523adc215840d1865511e67a8def1ac21fcc31e83c507a2053454e812d1b72191c1e780030022511c0529485146a274c066803f007a30e45d5847b094e01f412881e90546520a67ac7f30c7a0f441e583c519ea36e40a78a9d2912384c16d9487291b30441578e9929170d1415154898fe6190c1e883cb27b2001461d8103018228d2a43ce711ac21fcc1e783c5290e384a67ac1050fe61fe462287f5189233d43f483cf078a02d4a448a9d0bba0d9c09d88471012253c3d9869f0d462eac0078230a9131fcc0a080c7146a511e6b087f30c8e0f441e783cb078a000c0078d29014a521470989d300322d3c0e8944704a239c4a43c22703fa2eaaa42cd870fe6191c1e883cf1a52028c04289d2a9071fcc321863d07a20f2c1e29483000a003c9ec800b020636e40a78c3b146a030454e54839c8a3a643f983cf07960f1470982d318220abc6dc80031a5207440db8b4ea8d71c5ca3554818e320d24154547f8c9e0aa2a3ece6b1e1608ec71f53d58cba1c549ea547b8ff21fd434586c8a8f31fe43f986930ddd51de1a48120a8eb058c09153d188b64f42a39c685167951c63238643001a51be0008432a8db218c407c93b101d51ae3fa87f30f2a16e43ff54698ab6100aa33c2b7031951963fc87f50d221b22a31c7f30c2e192aa30c5d10bea50e21c2c5670fde0bdc1c2875128bf0ecc3b3943b1135514e2709452a87350e409f54418c6a1fcca20545d877a18d40b6488b8c5a503c4a988f88573222c15c545b82f60db41c883d2a8b351242df54578e22194aa2ac27d0459514e1f0842aa8a315fc29b470f8ff2139c3874d499a8a35241e9544f87c2179c23d544d8ff21c3a6c8cd911b1e0f4aa25c8990765510e26d94430c95512628185050e2e170a585cb0b00ca018c5714b0b96160184601544783660742a22c18f03b5510e21084b8a88312e425f86950de150fe2b39438a87b202c482543b900a24caa1cc62d1082252447d5421a84204daa1bc94910f550d64a488e292032024480862ca8671764353820908ca21fc46ac90311a9254e4aa8952a86314c4169433d867a0ba4a17c7190551386e34686cc9a7334ec69c83d29c33386470d83d2a85b1a6c329542b831e0dc4169542986e20a141e954278cb2197c23c542587c210caa11c68d0ca5508642383b31012227a6cacd931b2a0f4aa0fce511c9e0f4a70fce1d1c3e0f4a6cccd971b320f4a9e6c43b279a0792a0ec2e907a5506e38c8652a833122c97e4823904624f4463494191ee2502a0bc6970ca5505634e8450a8271a6ca09488f92aa223aa09c34703e9504634986528fbb1fac30187dca81f1fac3ee540d92922102a05c7f10e0250261d9891712322272355c7ed0fe21aaa9d8d3b11189501e4a48912a80b18b4477895511f1500e32e865291d72554475540192aa2362483c93b120d4ffe9e6843ca7fb21bc9d8c7fb120e1aba760c7fb120e1aa274ec6470c7a001c000848296b30f3c1e2801316af003411848b78ff21fdc5ac8b510d062d5a3ffc1a50ff21fd43f983cf077a4ec43498e9d0e321e543cb858d062e0d1c37786f1090a08cc12f84b3095a1ffa439c8f7116d1ffe3ff86751cb51ffe0f388770ffe233421f86751d811ff63fe8872a7f71fdc321863d0e3e14f428c8c869003200443c53f990f20f6c9fbc801115d4fce0028226a7d310fc9e681e69d3b4ec434981a50ff21fd43f9863d0c6a0f441e583c5077a0bc474e864f0dde1bc43ca8797069a095c0b693f31b9a4fa49f885bea7eb24f441153f38c6a0ef41e8816d27564fc632386350b6a12e49f6c55b01d53a7674e93b10d261fd43f993ed0f2a1c5c9d553ed9d3a4fb42da93aaa7df1c4439f53eda7621a4c31e86350b7e4fae38b86529d3b19cc74e53e98b6a02bc74348c992562322741ce830b3237329f3c80110c14f960ff93e3831a4f8642b886ea7bf02bc6f553dd8ff21fd49ee48e191ee238246fc90f11bd4f7610a86caa75702c49d553db9e3a143c75d53d98c8618f400780130a79215e49d8856a7af24ec40b4887921e221a04cc09900f94f563fb87f505921d029e9c45927a310f49e7d3c307b54f3643b93cb91ee23329e4ce1303723c125a3c7f90fee1fcc5c18b7b0db62d1a9e3c459278b10f41ef93c3918a229649d88a4a783190c1e883cb0ab6141420080e9005a4efe0678102a77b04b402453bb83fe38429dcc45907bd22ce49e88b290e721cc0f253b7925621ca9dac6512767156c28453b18ce619bc78c53af8d4a1a9c66b4865927a21929d6c7f90fe6094c37853ab815a377a9d4c4d304f21a1c38053a78c8e190c9d2c3fb0851) (ReplayFast.packedGroup 6 0x200c4028841105623f409e80930c5a04140aa805f28ba2bf21f1c4fb0fe61fdc62387f9188a1fd462486470c860f3c1e583e30d0a2d3c61e8d230866076c35186a10cbe2eac61c818f07c230443a387231a5130f63f987f9188a1fdc62383e30d0a00bc5a74c31812e21864158805106e03da1f1c4fb0fe61fdc62387f9188a1fd462486470c7a523c35186a1175630e462083e31862120c01d805300b6274c54e817704f617741b385d51052200c420813d027e21842ba8a351d3a30f2620c7f30fee311c32183d107960c0c17e93bf146a3044066810287c734843f987f7188e30ec2b687f518921c843f48769126e201c4358933100a20ac3fc8c45291e1a8461c86a3175613ec323863d079e0f1462085d5090608c41f181811e0a07143a3818f169d175601d805313a605dc2ea548f89f63bf2a1ac3dd114a22c29dfc30106062d3c01b8a34988309e413d8b4f006a274a61ec64307a20f2c9df4c3189f61fcc3fc8c450fea31241f0894d98721a8477e4861820a13ec3f987f7188e1fe462287f518921fa432386430c7a0f441e280b50a7a052c38f8a9d0ed218ac09689330d461a844028bab187220ac241805313a609ec2eac4d7012d13ee3f987f7188e1fd462486430c7a30c427d86570caa3c1439087231876304406c853c89f730c44a6869f0fe61fdc62387f9188a1fd462487e90c8618f436586c909f6175431186290ada15c42ba8c3b186628d41f085330a6a1c7c0658a9d06ce1ecc4a380fb1006524448989d304f61c0a2eac4fb0ff21fd44a686c90d3e1fcc3fb8c4718921fa4321863d0c6a218405a85d50e3e1c843918c3b182214cc06880d708da28d454e81750bba0d9c61e88031082251c09d87b1020a16fc620859b0b3a3b5a61ec7f30fee311c1818175106a03d22eac861016a30c434f87f30fee311c3fc8c450fea31243f4864707a20f3c2ea8a9d02e617741b3862b0f660eb41808303128e253c5a78a351006202448988470e0604fc26984d7007630cc4e980370149175643080b50ff21fd44a686c90d9630c434f87f30fee311c62287e9187a1da449889331272200c4028809128e245441d85d5146a05d407c80172922274ca15c27b09ae1c0a2eac7f50fe631243f480cb019230ec60885d519eb0d843d94c3d86060bf451a80c91821218627d87f90fea253436486cb0fe618f41e883c510c230f454e805b029d30f6618869f0fe61fdc62387f9188a1fd462487e90c860f441e585dd06ce1ecc3158947075a0c041818803169e28d448981030e0600dc2698c3290c31fcc3fb8c470fea3124321863d0e3e1c8429b8c3a8c570d9c2ee87690f6624c4312c949128d13ee3fc87f5129a1b243658c310d3e1fcc3fb8c47188a31243f4863d07a20f14a158b4f060209e427d80b50c5621843b489311266200c4028947122a1c0c31284d70f66274c1b3805319e921863fc87f5129a1b243f987f7188e191c32185670ada15c461e8c3b18660f842ad84288c5713ec05a894d0fea1fcc3fb8c4718920f2c1e2871f0e46304443082d489f71fcc3fb8c4728562d3c18084ed0ff21fd44a686c90d9630c462487e90c860f441e594351876523ca4b84fb0ed21c8c608862b1a4252444e98019146a034408154918c8e0f441e794908c571fcc3fc8c4504f21fdc623830118621a7c3f48017038a21a44358805100e245441c87030c56134c26b80f91866274c0198a3489f71fa43fa87f318921fdc6238c3109da50ac5a78301286a30ec4a68567187a13ec32954978fe61fe462282790fee311c18087f5129a1b243658c310d3e1fa432383d1079e24cc49b8805100e24544358703038a135c00b89d32923014c05254358e4215b42ea87690a3a50d4498548f8ff21fd44a686c908a61b2c0fb8c310fe61fdc6238c49187636bc297852d1e0a3abc391948d87be52264579447a7ce06329fbc85f115b23dc45648618e36194a0c3ce0d1d5e061c43093f707bd50ae3fc87f5129a1b2c3f987f7188e31241e583c5077a521c329871b0e2e50ac6088723288e5224a485447929a1fe43fa86cb0436511aa43c7130ca55216405883c99eb053c54e4c318fe61fdc62387f90cee31124a6c7f30fee311c3fc8c45079e0f2c4a68c3119ea1a145a7946f8002076a67acc31129a521c346868f079619343fb86510fea521439f87f30c8e190c1e883cf19ea14ac000810303b610cc690948f146933d676d8f090fe618f431a85bd1dd6165c6204c318c9a1fdc32887f50d221a34a43894d290a1cfc34787f3188e1fe462286470c7a18d41e783c5044e1b4c23d944f0a5630cc2de868318823c2476d85971dd525363f987f7188e1fd4624894d0e3e1c849ec8c3a929b33d4a43868d0d2219343fc87f50c8e190c4a6822327aa1b4c618847728dd33d6a4694870d1a1a3c34886510c9a1a7c3f987f7188e1fe462287f518921fa4323863d07a20f140a78a9d0bba0d9c3d989471006244c67a93d50e7e30c4a2786d31872063c2678b4f04f21a14381548da90e194432687f30fee311c3fa8c4918221d04391948d19e9521e007948698631fcc1de83c5069e30c43fb8c470ff2311461986831d1a39a41918f08a92b194432687f70fea0b3c3a05491869e30c2a43c0090d1e1a44328864d0ff21fdc3fa86470c7a0f3c1e282270da611eca4385310e7d)) (q (ReplayFast.packedGroup 6 0x2dfc64c86891757007c6904b718d421a9c5fb4b4f8a62525a57ec83107b52a761e583c528620b424fac3df10634fdc0c543e3901620c20cec19d07c61fdc3f98cbf0ff232ec1e783c5153a08c457e8b710d0a51c4000804d18fa348400e89f495fb06741f18a9d078a0f3c1188ab3879651ba54ec19d07c61fcc3fb8cbf0fea33043fc8cbb079e0f2c5ec86a31dfa1a0c3428c7d16e200bc0ed419d8016067251ac7f70fea190c31e874109f61c4c29a419d8fee1fcc65f87f9197606743428b71032228d2528c697275928d63f987f7197e1fe465d819d0d0631f43428b7113a627d41f187f5198218f41e883c517b21a8c6ac803d1566003c0a749d38c8e0f441e78035014906761f187f70fe632fc3fa8cc10ff232ec77e86a317b2274c32e819d1e0a1c8c60f49d3878a0f8c1e787f30ff232ec3fa8cc11dfa1a8c5ec822d13a63c143d18f09146a1c5c38c8eeb01623a3251ac69b0fea1fcc3cb834706963a340568de293a71fd43fb93d51d1a274c3a082cf015236ba4e9d3d51d1a1c4c0588eea929b159c3b4491787b622fe9fb818890f71fe43fb87f50caa1d0432886c890d721044a488348da7201c48b462b98ba1de465a43e38fea1fe4367869f0fee1fcc65f8cc10fd2190c1e883cb078a0f8c02a800915661b4c000810310d6294460f8575060618ac38f800b05b51b4e3fb87f3197e1fe465d868328e231f2367c6d30c9a1b3a435c7f70fe632fc17e87f519821c8c34f87e90c860f441e583e300aa002455981030c5615d452843e38d3e1fdc3f98cbf0fea33043fc8cbb0fd2190c31e83d107960f141f18005033606440078c1f16e2040c0a7872305fa1a145288ab30aea18aa1f1c69f0fee1fcc65f87f519821fe465d86470c860f3c1e2822728ca195432b83e3183e1c8c78286830d0a31f45b8802f08650f8e3fb87f3197e1fd466087f919761fa4323864307960f1416d80cd01b2000c0698a51195610cc559857506061c841f18c7c90c30f3c1e2819b000208c23a3cd191a2a102c69047438ed2107449b85d5923222fa27dc7470c9e1d0a1f1c6830c550ae611186ca838b004c0c3c00703b5014e1e783cb03a600140ec40518ff21fdc3fa87f30fd2190c31e8c49188a311c1f18c3309a615c43418c3b030e0ae451a8175060601445d582750d461c0c48a8805106e22f40e280f900a610720e2c1c500761fcc15c8a3507c630cc32383d1079e005c00d80a513a507163f987f9188a0f8c61984d30fee311c34187f5189201445d586a30fd209d43818915100a20dc489880310f6061c27d8f0d0e4630441b282b9146a0c0c0ba857107960f14104818105b602d407a40518fe61fe462287f7188e0f8c619868309f61fd462480511299014e1ea80b50a7901463f987f7188e0ae451a830302ea0f8c61985710ff23114435805100a6274c13d88610ba9014643587f30fee311c3fa8c4900a21c8c60882b9146a0c0c3fc8c4507c630cc341857109a613ec323863d079e0f14241823107aa06040c7841d169e230c13c81c510db202c43640518fe61fdc62382b9146a0c0c0c387f9188a0f8c61986830ae2134c27d87f518921fa4323863d1e1a1da435089371872201c45f886b083a01441ea848290d71fcc15c8a3507c630cc00b801b2922274a15ccc3b0fe61fe462287f7188e0f8c61986830ae213ec3fa8c490fd20f3c1e28afd291e4efc05a80d10196304454e836105fa1da443589310462200c0c082b8a77f061c27d8afd1876190c31e93bea91f2bf40c38c3b09f61fcc3fb8c470fea3124321863d0e46304406893bf96b214f257ec7f30ff231143fb8c4707c630cc34184fb0fea4efc624405180761fcc3fc8c450fee311c1f18c330d0615c426987e906061da4499880510d605d44158a9d00a2274c13d809690d700ec3f987f9188a1fdc62383e318661a0c2b887f518921fa43158afd0d42274c0298c38830f1c7c61d850b0fe61fe462287f7188e0f8c61986830ae213ec3fa8c490c8e18f477e86a30d422eac61c886b090600ec029805b13a62a7457e830105fa2d3c608818f030d21ae3f987f9188a1fd462484fb0fee311c1f18c330d063bf43508c390d462eac38f8c3b0ae2190c1e883cb0a6221ac01d805300b6274c54e8afd0606523a435c7f30ff231143fb8c4707c630cc3418daf0fea312427d8efd0d4230e43518bab0c8618f41e883cf07960f14118814f153a21aca47ca351d3a040a435c1810fe61fe462287f7188e0f8c61986830ae21fa418180bf0ed2304449b818f100e2d3c4358279003e071261dc7f30ff231143fb8c4707c630cc34184fb0fea312461d8b59277f2eac3518efc98771fcc61d863d0c8e13ec3f987f518921fe462283e318664efc61c84830fee311c3418efd0d4601645d553bf8d420f5c75943e389f61fcc3fb8c470ff231143fa8c490c8e190c1f18017277e30e4350948f18761c847868433292f1fdc3fa83cb078a196c3a3873f0e2a004400982d0a91f0f9c3f987f9188a1fd462493bf18721a841f1801709f6191c1e883cf291e525c0528d5913a600fc06a8a9ca92f0024a47c3e3002e190c323842b0c7a0f441e581030a6a156c07453bf87c6005c323864307ca10ca620ceed187b02c47484afd8fea1fcc62483670bba1fe462284d704f605dc3fb8c470fd20f443b489311266) (q (ReplayFast.packedGroup 6 0xf141e7808b04622fdc323875107a200f44fd8e9d01491d4604594ad0ff21fcc1e783c5033a1d441188bf716e2010c6ac47518116014440189470fea1fcc3fc8ce506ce1774a5687f719c61fa41e583c50d3e307c60887b318560bf639082db01b23322045c00500a2200c42087f50fe61fe467285dd02e652b43fb8ce30c8e0f441e780a513f6021c66482fd0e3e1c8c615875119ea00f45fb818f106a32645ec80d1011520d6a5687f30ff2191c1e783d1014a27ec3fa8ce50bba05cc028880310820bf438f87f719c61c8c615875119ea00fc0ce80871992190ca1247518ff21fcc0438cc90c8e0f3c1e894ad014a27ec46888410fea33942ee86430c7a0f2c05a8751020614f452a83d507c2067401f84d1106a119217ec7f90fe6014440180871992191c1e783d1295a02944fd894710821fd467283670bba1fa432183cb0f5e1ecc34f82fd016a040c52a80bf18561d4421983e1033a00fc41acb7119f6063c00c8b7e8ea31fcc3fc83d10796190c05a810314aa02fc6158647079e52b405289fb19322f64044818f007a2fda17ec7730fe61fe432383cf07a252b405289fb0fea33941b385dd02e618f431a8cf5027600fc082819d09060f8464c808b0a6214b42e08ef30b363362045c7f30ff2191c1e783d1295a02944fd86430796040c681801b14a9021e3f987f90c8e0f3c1e894ad014a27ec4a388e310821fd467283670bba05cc3fb8ce30fd218f4390856d0f661a7c0438cf50a3e00fc1ea84830339021e3fc87f30c860f441e580b50182021a044c7f30ff2191c1e783d1295a02944fd87f519ca0d9c2ee81730c860f2c09f8cfb016a006c043c10314a901463fa87f30ff233941b38173295a1fdc67186470c860f441e78835010e30ac0288a550aea0c0c07b80f5002e03040528cc913f6006400d8b7f193202240c0818f17ee00f4219827307aa0f840ce84d1286502261e783cb03b5014649894ad0fe61fdc3fc8ce30fd2191c1e883cf0116333c2b3805113f60294a6180fb00622dfc1808d551b5e1d9c096875080a31fcc3fb87f919c6022c667856711f621343fa8ce50bba05cca5687e911320e9c18082f716fe014417e80dd01f62cc4300862d02c202340448cfa91331fcc3fc80871856022c66780cd0fe61fe43f489310fee338c2b3864307a20f2c1e28103000a530416d871f0ed10bf61e883cb0c8600ac081408b8fe61fe40438c2b11321fd4672836702e652b43fb8ce30fd2191c1e883cf01be0384598805105ee0e1c1d9808b01f602944fd827704e62dfca228bf681171fcc3fc884d02e652b43fb8ce30c8e190c1e883cf0796040c04589fb0142530c02f8daf1aaa04b40ac408b8ff21fcc13b802b16fd021e44c884d106a1fd43f987f919ca0d9c0b994ad0fee338c3f4864707a20f3c17e94bd14aa32ac30f8567199e037c0708b3100a20e1c1d9816100be02844fd808b0ff21fcc1d4808702c2037c598408b8fe61fe43fb8ce3195615c464c8567199e187c41a94bd14aa0bf444c884d0fea33941b38173295a1fa406f80e1166201441c383b302c209dc0458b7f006e33eaa61c03100662db23a8c8fb109a1fd43f987f919ca17740b994ad0fee338c3f4864707a20f3c3a8805101ba2cc4300862d02b6017c04480a113f532ae3f987f70ff2338c17e87f519ca1c8c3f489310ed220d4a5e8a550c860f441e58cab02065306016802b16d932ae3f987f70ff2338c1e783cb01f653046558b6ca983191ca5fc643002210caa5ec2fd02e615d405f80f4a97705d42ee80bf19e9524e0859492a973378c3af8df2969f05d45a754b786ce5282a5ac7f70fea14ac389873ea9670ecc07b889b296324d441b54af8c8e0f441e78075014552b6a5183cf0796002c000947103b62f62709ce131b720abc74c54ab91360ecaa54c7f90fe6191ca2086f4a94f05d407c8097294b20dc49a882a91cf332406b8c2a9013202447354a38c860f441e580090002040aa50c7e90c8e18f4420894719ea1ecc01d869f0905527e181876501f224e4a4ec9031075526e2058ebb0a8e3aaaa4cc2710e0531163438c44a9231fe43f9825d0de1523e34586eea8df3b1c76d84891e0133d61b3813e98231c8c67a474798221d1c75284131d5d32d63fc87f70fea195439f86510d952db63fc87f316da1a0c65a4b6d8ff21fcc5b68c98a88b0f3c1e59444a8634eb447c53f78c5a20b641b893511f9201e403882ca77f202c47a53ad92aa212a40bc62d11f22034425815c8ff723143fd8817009134662ad8504969f03e4435813e924f24f4493487b969e000c43d42cf8fee1fd41678d158cba1d0265fc0fb01d130463a38417182130ce7648eed0a8e3c3a5b8c7f90fea1fcc5b88c3319c931f63fb87f50e2a0b2c3a0487b833a21ec63e8cbb819a1fdc3fa80cf09f532d63448b7e98fb0f3c1e58c7d1957003c0ed4c7d8c8e190c21987f70fea1fcc5ec8c7d0d42339c64f8a5917572e143418baa90f71fe43fa83cf078a1b3c32a887b28ca0b3c004822698fb191c32184330fee1fcc77e8eb31a46105c5b68c9c98bb3aec22c8ee296db1a145b64c45803a348261dc7f50fe61fdc67387f919ca191c3218433193e1a0c00d8d2098671a945fe4c1f8ff21fd41e783c50d9e1954a32822696e31fe43f98b70982310347634bd98ff21fdc3f98ce314aa) (ReplayFast.packedGroup 6 0x5d4406880519ce27f42ec8c9e901b01443fb87f30fd22b0c55489850bb30c0c34185d9285520162ee83670f6604ec401c94f0f5b240c42345d982ea1fdc3fa87f3122624544018805106e03d4311857519ce52dc56142fd80a21fd43f987e912e6281c52c817709ae09ec2ee83670e06501ca50414d93b605340cd8013146905361e289db079e2b0411886b5029a1c54329414d8fee1fd41e583c505a213ec1f58a3481130f141de80890f5a0d4c1a893d50e2a0532101c3eb0905053631e83c507a2053438f80510ff21fdc3fa87f30fd20bf440686cf033a21ec2678b71185635647078ac3158a2a3c47382030bb209d44c288410f651eb604486470c7a1c443d6894713a61a64346847e93a7191c31e8c710ca6196c241494781121c444a3868d15b9251e1e783c505fa08b23d6c7110ee61c7c1e283bd10f61eb456093d505fa0d323d6c051033a133c31e83c507a205343fc87f70fea1fcc3f486cf16e230ac6ac8ac3158a2a3c47385d90f5a09d44c28841928e200c48987030d0a1a0c53e89d315512036323863d05fa304423f84830d3a164e32d865285fb276c0f58652811318f41e283d1029a1fcc044859305fa317c327865103ea21044068b7f14e32a7455e8aa5022e29c2406c6470c7a0f44a2e8077101a0ffc1f2847a96ff37cc3328de2953b2dfc583810b18d1210631e83c507a2053402887f90fea1fcc0ce887b089e1b246398c2b0d422a744204c7380a21fd43f98ac5157a2a943bc86a11e21317e044859305fa18f41e283d1029a1fcc3238c5f0d221a7423f819d10f631cc5b88de718563c4476e859d157931ce0448c5f0d221fdc3fa864d0e820f141e7819b0461317e04481f315bb276c3294a9d99be044463949db879e0f1432e89458caa08c22c9c7f50fe61c4434d879685fb0224323863d0c6a170c2e0869d0e2607cc2c989450cb60bf24a2c0890c7a18d42e1869d290e170246ccd551bc604b46d74593a8062b02044c63d078a0f440a687f70fea191c31a83cf0b2602244ed85c30b82326438988d90cba1d04002819b128a02944fd49db8b2618f41e283d1029a1fdc3fa87f30c8e18d41e787110f2e193434c868d0e7e16fc23f822d13b502262c9863d078a0f440a687f70fea1fcc3238635079e4f5438a822701121e5c32686990d1a1cfc2df847f13b713e44fd840100520292044c3c5079e4f5411387150c7a0f440a687f90fea1fcc31a85c30b820a9c1658945033a1b3c0448b7118562a3a4a2c6470c7a1114638848307da52d246cc3c5079e089c02887f50fe631cc5de86a30112520c2228c708b2718f41e280510fea1fcc32183cf11b2164c9ea8227128a276c6398bbd0d460224a418655196a32ac63e83eb0a69276e1e283cf27aa089c31e83d1029a01443fa87f30c8e276c66f8abd17e22dfc351808928ba520c4068cb507d611ea4edc3c5079e089c3fa87f307960ef40888ac5151e1de473c8d6903fa38624a2c3c5079e089c3fa87f31a6e37246fb8dc103fa2ff45f88779177923663fa87f30e221e622c9c63d078a0f440a687f30c8e0f3c6648c9918d2164c050945d13b62c1c0858d371ade00f40428add27e6341a2c9c7f3193231a431e83c507a2053466485931bee20346ed85971956377a406c7f70fea191c31e84a70896114432686510d1e0ffc39f83e10905164e02f87f30fea31cc1b385dd18d21c7c1f980510fd232ac54e8ef90f5e16642c989451dca203425388d918be132424b4a9d8fee1fd4323863d0b3a166c76b8d51094e112c09684511b561934328868f292a1d0439f8a9d090532ae38993b2993332646558325064e3942664c7f50fe62b1455e8aa50ef23264655ce7906423a82405c80b10a932666e48df70646373256ec7f50fe62ff456e8bf129262ef2638c7f90fea195436549fb8ff21fd40ce86cf16e227ea615cde71ab204b46d84c118ff21fd432a86910d952fde342830117b350243814b5d80a21fdc3f98c710d0a2d725bfc11102122caa560c3cf078a307c1184a558ff21fcc37749fb8fe60f3c1e28d59045a26fe4738985008626fa473c03f00822a3a468ce3b1e0e0b7c74640518ff21fcc31e83d1078a52b40288ac1029e000c47394ad13f623446b049fba95a1fcc3fc805115820f1431e83d1029e238e3fb87f501a6035427d48d191a21fcc3fc8647079e0f44a5680a513f6239c31e83c500a22b040a6814f0c8634a40428d8711c6295400d8c99002211ec241842b0d1e129c228811b00f5238ea5687f30ff2014456083c50c7a0f44063814e91a30f14a56863d07a21fcc3fc80511582053c43d88e711a2238c64c48e7878a52b431e83d10fe61fe40288ac1029e1fd467287f719c61c8439188e691c71fcc3fc8647079e0f44a5680a513f618f41e280511582053c694801b018e2952468c7f30ff2191c1e894ad078a18f40288ac1297e053a44cc6cf16e23562420cddb08ba34da3a8c1730ea120d62b68173060603043a8c0f910d604ea17ec6550905022e27c853481130f141e782270ff21fd40ce86cf16e2520a043c3c5077a1a7434c835280a31fd43f987f919ca0d9c2ee87f719c61fa41e583c500a2200c4a3808b010e1a7c60887b318561c7c17e40878ea201444018841295a1fe43f986470c7a120c41a8e9d010e022466483e1193120d63f987f9295a)))) (q (q (ReplayFast.packedGroup 6 0x1e5a603cecd0a8e3bc2588cb11180e01844f24b798fee1fcc0288cdd0d0a2de2615c7f90fea014466b877718c527f63fc87f313f9080e323863d0405300e3e8877e97fb167421f4be39c6e02bc6e24bab8d0a31425c2c5350e7d2db617680ea95831fe43fb87f515812b763fb87f300a22db456e868719392e0e3428687180d2dfe0b180ea90f321e43bf889512852dc63bb877527d12b763fb87f316da2e0a562c16301012b0e78e8ef705fa3aea560cce116fa1a2464b4abd8ef61de40444ab58fea067462d877518ad2aa622c8dd0954b35741008f0a953b2ed43bb8bee951f35a422e8f1094fb4ffc0f24a598dbe1b7402849eb9bd60c9c78d4993938a27ac03389929393295c4cb80671391295e031806515cd281e6598caf0d462f424fecc0319021b6c63f49df9616277a41ec17301820bfc07c480d81f2106c406883c8e6f1cbc39b865293b703541bb814e93a718343f3442f89d60a3c051442d885a1904217498589c2178432547018fe21c024a6c4e90141053e0bd814e928f07a4a2a493387a60aec113491586ce1ec2473c62f0c6611fa471c5790c22136c32548bf87ae133423241618c5a50c40b048bb82e60d74088813a90ab05742d093bf10a922662b480f4908305dc01f85db027d20b60b98363007a04fa3a1c7130a5e141a381c3030aea18b441680f481130f141e5863d0c860f443f987f501121d0c44c88bb0a7a21043818ccd029e2b140628c2d000a0b6a45dc00311311c0e44c8743011236e400287029133191c321874308661fcc3fa83d101121fdc67380510c860f2c64f86831132296408180cd185a033c66687251e0922663f987f50c8e0f3c1e88841014a27f43a18c3a90831d0c000800b001221023a1c0070e8521ee12881f48e87004c3fa87f30fee339c02883cf0796076c5c2868500221d0a430c8bf07b9212e113847b0d9d210604487f50fe60f44321863d07960f1416d81030e0614f46168a591b72030c666483b856230b23a1c0891e0a38343fa87f307960f143a1482f9b0e360c3af8d8890571a4432c93dc901b228c46147658602070a3a1cdaf05b60adc616470381121fd43f987f719ce190c31e83cb078a0b6c29e8c2d0e4a33322ecc903105d151613d84d7012503de0ba80f6811320343fa87f30fee339c02883d10c8618f41e583c50112053c2a2810314b2176464f86831a42006c02589fc8bb30f4440683c50c7a0224a38814e8a8b0f14406863d07a20224000814e81131fcc3fa85d9185a20343fb8ce700a20f443238643079e0f2c2a28089020610cc52c8c9f0d06348400f8b85032a076a044c5450fe61fd456281730fee339c02886470c86005c38183030aea1d0c3418685193e2e142148035011227f401d827b09ae30c23a1c7f50fe61fdc67387030aea0c0c00b88e315891c0e00b85450fea1fcc5628173101a1c7c3fb8ce700a21fa4323864314b21c0c2148033006e02244fe8b85007609ec26b86850602025c3a1882f0ab6240c669893912991c0e3f987f50bb230b438f87f719ce01443f48c9f09a61a0c2b88765170a09e41808769126624d448a87030d3e21845b88e9d19811d963f987f5005629623a1c7f50fe6190c31e853510f633322a2c7f30fea2b140b9880d0e3e1fdc67380510fd20f5417e8765193e134c34185711b5e3bac41d80170e8610741d383ad05ee0c0418188bb118222f46248b8514b2255448189350062212c49c882b13fa038406e8763012e334c599812d0a8a057241dc0510fea1fcc3fb8ce70d060f443238643079e0f2c0818d2114b2006c4fe800d01491d963f987f5158a191c32187650862003404447658fea1fcc3fb8ce70eca0c041818b85006e29623b2c423002e0bf4406871f0fea1fcc3fb8ce700a21fa444c8a590aea239c3428b85006a27f413d84d710761d944a38cc107c233340608dab1082368a4a3c173007e30c241dc05109ae09ec3fa87f30fee339c2ba8173126624e449a8903105620ec04b80f9007e030466083e11999239e3fa87f30fee339c44c8a590aea005c471c1730e3e1fa43b48939120620ec07b489988460bf43fa87f30fee339c0288037170a1a147758ec71e0e21063fa87f30c8618d42a3855f19a517663fa87f3158a0aac42085d914b11d0e26986830ae21d0a2ecc5d9101a28d41e883cb0c86001c08148418fee1fd440687f319ce014405f86771b5d176632e88990cb620343fa87f307a218f41e289db0bb2053c5fe8cc11082010c56248998fea1fcc3fb8ce700a20f3c1e594712946000464f8a5903b62eaa43dcdaf1d5e1444775480d800620343fa87f30c8e190c2188c9f00221d1a41bc69d0ca5203600480888f6707fc706414d8bba33d440187b281130534044887b00221762044c14d01121fe43fa87f30c8e18f41e883cf078a053c41b819d0d9e21044df80a1014a058c3f989bf000e009440688478ab6039a41bc8370bb121063fc87f51132067241bc7f70fea0f2c1e2883707d6004c16884fa906f196c3fb87f50e2a0fac39f480d96e23bb46d887f30c8618f429a8eb30a222ad40218be28bb3191c31e847b09061a3c63842fd8cb652d20a6c089020a1c7c323864307a20f3c1e2814d016a21ec00788e30006004411880a50d3e32ec21980510fee1fcc2ec82fd14ae1a0c52445d980a21fdc3fa87f30fd2) (ReplayFast.packedGroup 6 0x21bc40e89070d5e1c841ec8ef90cbe108c329871929691aae3498773090a127ca26843b279a23144678317120e20049ee86ab0d5a1abc0f18e8904e21eac119837f0de20ca43e7888f0eb61d84690544f88ba1164a2754bd8496501e0e381ae89eb13d429f8403096612bca038201001635546a994b701624012a5bc6930e32520449e82e305d2194c160819707a6092c0d7544fa89e3be227ac53f080612cc25784f5280f02bc058940689eb14fc2018485296e4f2c27a54b78a7e100c25984850802101443b81e3046606cc0d781cb296e231427ac4f5087d52de176800b1b9a4f5ca5680b1296b513c7b794a1210d52b645293d7295a340c80794a1212152b67cd8f7708b2143c1ec54a188ba527e0428046a93307fca305495859624f2a49c4dd2925437605590dca9270a34a265487816247aa6b7c43b1ade1ab2a30c1c103110cf6332833d28ab02c49788ea1015e470a19ec0b1067a1994338945528bb02bc8d354559d424b5a9dfc1ff08ba50e442d818c867b199405893bf0cca0cf249dc18d062e24ea19ec0af2326378c6f082ed0e320cf40d982a503620aa41258369061a0f4a9dfd455277e07fc349943d1df151569df81ff0d26384ca27845d287210ec42d8485031206341ff81b50556108c0d7893d1ede08cc12e9087010a078c0239453903a21daa27c00d1d424012a22c25d035d50f622c8e5b2872121445483ff080a0f6aa1cd3b7119223fc0f1843b0d5a08cc6b75433836606c411981b5285550c6202848507fd50ae0f19429a7c20622496c6f30dde08cc3e781e30eb624b443a542190be21dc6f5540985da06caa03d193067a4fee176816d01d54f7638c82ed05514f3e709843ea77f3a848f753bb88b24ea69e7843a9df33a849674edda5e63a8617694809cb707fc22c8e519c2610ea71bc8a911fe1aba709c8c5119e215c6fbc8011bd706240f18dd1836a08cc0d745938e22164a6e6c69313b5371616382a4993724044ae4bf784021174357493d8e320d241534933926619948ee80b124821c6405590f3058e0a9c1a4893c93b71c44a0149558282049a4a4c45d087524ce499866524e524f6057917c926b1c64153493383fe02c43329275248224cc49a81e492671c640ff886f10ae02bc8be8349126524d638c86930ca607fc0c08317126a24f42c685990f3a45f4a4082a7060a0dd439c82db0022198249ec43d08ba11647f7800d249924ee15582a6926b1c64462885712670a9c155818c92571b4c47d480d8ae6203242ac17110a9248613c8bf6923f0dc4499491982e650e248ac1732841243e0b994608e0705d4381414d82e60532484c7ef293d240e05a93fa906b175c41a480582e6201245fc941193520f62b7883c913305d444c45d38ba622fa47bc7ed122923ce3f8949891470c34a1447698fde1da23b3c7ef0ecd1d8e3f78762827b05cc09e413b82e604ea09bc173026d04e60b98138827f05cc09f47d98fd61f623edc7eb0fb51f5e3f587d6812305dc048409782ee025a049c17701251bf63f886fc81f305d407c40f382ea03ca07ac17501e91ebe3f687ae8f631fb43d846ff8fe21bfa449c8a31125212645188489183240c479489592062302429c90310a5207e44a881e902b225440a481d91ee2072409c8f71025236e48c88da91a72464469487d923221f2476c93511d9239649a88e4917b24d445e488d926a2232059c949016523c64a488f091df25544774905921e248247fc92b1211206e495881a902324f440848fd9276247a316c9050c5923ee47f862c91f323f4316489f91f618b244ec8f90c590ece44f83b2906722741d940b3906602ca0adc17102b505760b8815c82bf05c40af415982e2056204ac1770129015602a89da93a71fcc4e9494d82fe25324a3c36b128d15160bb85449177174445d4dc18fe250aa6d8c57f28a5368e270944e814b05fc052409f82fe027a04ec17f0139028e0bf80a2829705ec0a540a182fe0282386c7f90e191c2e3fc870a8e131fe4384489b8fe24ea2081c17d02051f363fa87cc8fcf1fcc3f347718fee1dc23b7c7f70edd1db63fb876c8ed71fdc3b5416d82f205b23f2c7f30fc91f8e3f987e28fc31fcc3f047cb8fea1f2a3e4c7f50f911f1e3fa87c68f8b1fd43e2442f82fe10ba434c9411cb5070e0e183b3113624d44344d878f421e726b7c6f9090a1bca450c3b30c5a50f4450489787660ca444788969a43225c1d94d078766228c45044c182c601ea25dc4b3080509a626086330975098e13183b904d1340e22c83da996b19c478c4941928232d467acecd19cf198c7634ce58852333e0038430985b1a6c61649418cda333a466c43f0eff1dfc4a088cc99c71a4410d81f299bb0bb46694cd7804e01e2669c2510365333e65a8ccd9e02199478c4cc982c604a265dc50f07b9209647b8824996b294465a8e490cd23c1a65aca510ce619c47174c9f879e0f2c0cb81d2985b1fd43f98719185932769dd8e6e9937396c734840b1ca931ce3fb87f519361dd464743d187a2191c1e780a300020282634c68516d5317e2db845098a31fd43f985b50f2924b6487892c927f243c49f40cf819e039a624c7231c25301e6038f18975716ec3ca48b78fee2eac45b4c3b9d8e3c1c2a38eea96eb0f141de87ff06a52d965ba868316c92f8e3ff8be2986307fc0f24c2d868e)) (q (ReplayFast.packedGroup 6 0x1d8633994da8eb702ac876472b91524ee2390c12b00911aa646288a527711056332823304f21a7c20a872b035e071c0cb937d214e1a4c25986a8882b199411982790d3e08d411e93bf0e5606bc0d981c70392072c16e819726fa4c347748eeb1dce3e2c3498dcd08b24dfc20a843b090a1aa61ff870f0de5105622c86930cca1a7c46388c5124e22944838d032772101420a83ff0802127c29f944d0de21f3c3ef875b07a61c843b0835928161aa2a60c519277143a605880ab21d150f61008046a79f101429f8400a77f004c13c539b8402527a395c69f0e5538b617880e48e571994339893324d10cf6a6088ce84f319ac19e82790a4f199490e433d867a09e433885218cca480219ec665067a1c5c349865304f21a7c7068e0b1c5a47dc330939b0a4e1484395849f28d14e6e22c8e0b1c1a1c5c283939b0b1a127c21e83ff118a10144528d029c5b38b41f786651c1638349cdc7170a0e14142a894dc9c5b127c3cd472ba9ba192c2ab94b484f309e4395885d8ce22026332934a8e57202413c81ff067a1994395931b08b2539a395c6651dfe3c04716850b0a5a14ac8a6939b056e519ca19885b10ba4edc48281e30e5608cc3a78749035e0c1c00381db07720f0414282db174a2e6c77cc6130fcd396e3ce8797073a274a716c7170a0a141c2a8858d29ba107c1ff8485279d1406185876e84f31404404833d0e2e1a4c0ff86710cca38b497f8e1308b250e421e88a907be142c2e585050a7e09e2716c6650ce214043498593269a0034008901d225a0adc9df450190120cf438b86930ca607fc34f8665287a19847098e5b1c5a005ca348485093e0fec21f84330b1a15fc2804e5b8e2e07fc70983ff0802121424f84af0aa2396c21f8eaf1d5a1634a764e2d8e2e1a4c329869f287a19842028e2d14aa100c2a885571df23ab47bb842529ba53b632585270a0d3be60ff8ef89c5b07fc7098485093e12bc1fd8e5b087e3abc7568f770b1a109c7168500a87b1c5c349865303fe384c1f483ff090a10fc2c683ef0a0d0cf6404833d287a53b2a77c0ad05da47b2a76c33d29d7199490854e7a9c6396c0f1848504660ffc0d78405036a245aa1ed43d29cb19949be543d8ce25394349866503fe4cf4a1e930ca9cb539433294e68ffb1ff442d54e78d2607fca7392e729d30bb4a1954e785624efc006902ea9cb1a4c2c9866526fd53168f580a921bd50c621e858d286120263398808a863141c719c50b07bd38b6293864a90ab17ec42a492d8ab652d2404c809125938a62dc85069b0f156c2004cef8a52141a496c66523b9202619e81ff125a116433886730cca202492f8e2d1c521a4ca1c8ef910b622a40c6818907be15ac677887710de4f2c483843b087a1ab426385f70b9624ac44d4cef8ad60be422c81ff03ca078c1ad837f298a09b446281c3087610f420a85f70b962282404c77303fe1164404885f10b622b49e593b711fe0f6c1ef843b087a07940f186ad098e17dc2e582710e02244447781190b4120260ff8459031a0624677887710de22b49e5890707b60f7c21e86af0d5a15ac05e85cb0e4e226c28e8809123533be0ff81e5031a0c5c1558e330e2e33bc1538297248933be38b81ff03c6079422c86931df210141ff8401090a127c2a8843b118a241ca628d8702de33bca6e4e3383fe078c0f2845924da38cc34994c51df22314a1854e390ee538645693cb07b650c6a18843aa9bf1c5c283492d8ce624b4a6d54dd8b4e16c432554db8ce2199492d54d78ce6199493a492d925a156ca6b54d98ce6199492654d7867a5356339866524d124b619e84351259534e2958504a96b1c5c284492d8ce61994201840124ea49a471d8e39249a12bc25987172886169c2928500867b19ac19e491389e60f7a19ec33d2969051e0a3812086c32074024427983fe384c21d848528660b743b986932872216c0c4818d036a06bc11981e310de241c35686af0df209e42648361125a1c043918912a9a3048c0bd81490c95533e4128876a99b02c4a2e54cb8162463aa64c3db298f011c40f88aea98b0dfc42b88a5120e06340c483db0d5a0d6c17c826d09a6502aa61c4030802121420293a8a96b19cca5a54c19002078aa5fc30311411e6e20f83fe8f331e6c3288798a96f06dc0c4525f8ce2497aa5ac69f2969497e335925ea96b19ac49954ad90a60eca448c15d10a62242a2ec0ab1f79236e46d88faa8ab02c47f349138f5e1894489544f816248e29eec2b103193be622c83db287222a276ec23903c53a2664d87da9b0f079435783171b0d378e05591189b8b19940cb492985ba06d40d847ab8ebe1caa355c17d02f2039a0cbc19728a90f660b1807886870cc415342e9866e0d0a0cbc33d297a19c40cb8ec71d8a02c496b945d290224f417182e905820f4a1a1c34307a5065e19e8197040202c41ec80af232602ac38c82ed1b8a434a2f8c4d7281513d62f8837b029d065e19e94bd032e0b740d981b10466096c0e481e310ee21bc40e93cb015e02c427a91931bc637841e9833127b913d60d881cb036609746e6948109ea0ffc202800b296a52b227ac485087611741ecc00b1aaa354ca5b9004832f13d434980b107b202bc8c9871905da194c0d8819705490f666e694bd0d26041476e944f287222a449486ab07fe101438786f3125a08cc12e81e310ee) (q (ReplayFast.packedGroup 6 0xc5c2c68e489dab52440b682ed27e1392672493c90466240c9f4848514aa547a754c6550ca53926a9c8c928cff240c724867e9ca31a2c3294e498cae369ea9c93c904661fe43fa87f32a3e199434586ef28f63b8c36584851a53114c0fb833d867a10ea5aec71b055119fe4818d290cfd2d6e5ad8b5c9a5307745bc4c95a79610fc7708ea9279e3b5a626d3c90ff21fcc1e783bd04c2097c34584b30ddd2de6a9c951096ef195c1f2946496bb2d7455e8b7896b71fe43fb87f516ee2af43ba8c6d18de1a145ad4b778fea30ac626868516ee1ddc5aa4c4d8fee1fd466d877718c9307ea5c8dee8cff307c33f8903aa3e19943348e7514a2392233fcc4d1da61fe43fa81dd07fe121448186651d76304415c8e170cfe546c0fb86cf08a64ea233fc7f90fee19fc33d8c9499231fe43fa86cb0d9207dc2298e5085731fe43fa865905713046a9c87f90fea191c31e847b1daa212a481cc4d182254e47548ee30ebe240c6d38009001e212a626ced30ff21fd432b8c4d2a421a2c64886ca992719947714c9198aa11dc1e783c5191f004c1134c558ff21fd41e783c50d9e004c0068226989b195c9e487f90fea1a4462686cb03d23152626c6570ee654e49e487f90fea18f431a86910ca61b2c0f48c4d0b7a13fc2004c119822199478e4c8d8ff21fd41ed84531a5254cc3674c1198221c4c32a8653183f1a2ca8f4c11982219543b995390ff21fdc3fa86430c7a18d41e783cb078a0ef42de8c1f191e32346268685069e2d9438a93d518fa076c39f80070a69307e60886550ee61fdc3fa86430c7a0f141de8c55069e1c549ea8c7d0e7e14d400683eb183d315655e87f50fe63152608c6550ee654e49e487f50fe618f431a86911822194c0f487130b7a313455e8c54989b1fd43f98c4d19261ddc6484c5598aa1dd46294ecd9e02102c76655438ff21fcc1e783bd04c2097c25686eeaa7354e4aa0ced31d8e54fe3388f069da719943338ed290d3250443486671cd154f60e5874698a31c5c628553b8c7a0f142db81230a0e03540a75531aa623842a44d48907b554e63479537aa3e54d63fc87f3094a1bbaa99c1f7031121e643c81e690eb24fc43a55318cd6385a9e7c8e1115a4f3aa97c50f09ed4f3e28783dd279e13daa96c691043607c2a95c0ab1b5d54a632c8652a85350a40f2551b8312217ca8d885aaa4f066c1534b7583ee2dd2a88d4710c8e190ca88884aaa4b00a405255238162398aa90c6650cc63c629e4d3c92a3f5414666551d815636d2a82c6632a09546e9e593b7087e2af40f241c5879e0f2c0e25519869607d2a8bceeb0a1e3c126dccdab1de614446dc4dab8a1e14646d55515868a07d2a89c3cb078a0b4451a5511800a10caa87cf090fa23c1a488c91112a6503aa86c0e300fd390e33a8e1e9a4b199c7664b7588a61b3a45bcf011cde1fe40d78e431a4a1ffc5ba8b6713d622da4adc6d312b5542e0e581ae9dab19643644c099daa3af42058f0890971fe43fa86470c7a0f3c1e2884a980b089c3674a598d1e11d422649fd8ff21fcc4fe8a59180a1b646044ce78cda339aa83c6751d8d54163358f069a4b349478081bf1c854f263fc87f30d161bc274cc7231e252ace1e78ab29a533c140c087f90fea114c36783cf078a06d49e481c11c8a34a40d795071d32094400082269d3306bc0c087f90fea114c36783cf07960f141de95051dc21a3c25286c904ca193c0f480031b720b6c15380a91d315416a8280011ac1541e1ff84532a0e3b84a84c68f0899541e0c0950528e23582a82c7f90fea114c36783cf078a00ec22d82271d6e195ca3255038dda1f9a185c30b0ee1540614080a10002028a1d6c17711f623e440394b1012a0eb407c54f9a9ae01dc22643438e320d0a58ccb1902122ac2131c26304ca09fc0d854d7873e05b2a60c0370622040a714c7171c5150f6040807b283b0a0405253b5891210ea40fc81f119d3bfe072857d020535be335819690bb0804a7181e486870b1c15341978cca065c13c800b207a117410080132636003c8a68eff1e02535c42e94e303c608cc1a180a925e10d0e0d781b30392071c1a1472b8b724ed21a1c3432839065e0cb872b0cca09e4002800f001653e4349871713b6194c0d08d6f08b219c4a1e887729c622b49a694c1225950f60f181e704020c5c7e382a7015240126b7d00f1eee080422e81e31ade21dc40e943d29b2021412e9090a9ff16e4a5a54fd83920b8c0d8472b8cca1caaa1cc0a921d91cae339872a9b9b1164a18472b84661a4c0cb871704f2194c3958201001606640d78fee8e5709e40cb86930e2e194ca7c82331b9a002c0078199035e536493b8dc521e650e428c872a9adf21bc4838877279635ba496c5b9125953ee05490f2a9f309e434987170cbe194aa7bc37104fa0f4a9dfd14301524ba2499d12b01524b520cbd3bf1266065c13c86710cca4cf4986845929c6078c100800b205d53d610081e29aa335446a783d29bbf377c6ee83d2a9e702a489f54f18e221cec3ce54ed8a1e1cb2499c6731265539e271944ca9bb157c07354db816202ac88954058156444287cc50f21f1371622e84591fd10d0e38c82c1068524ce34f8dc512653b9ea0285a09a07029c8a14927815a400a3efc0ab22651f3e26e83fe882b105c68141978d3e19c433284150f9e065c99e47cf882a) (ReplayFast.packedGroup 6 0x191c3218635077a0e2427e84a7080205b4219802d01cd13f632785050a5e197439e871f0a1211042db864d18a20ae43fc83cf07960f141de8941192a0d4c11482a7193213f40e982f101d2528c5bb8ba7176e2eb459c868711a113f61e283cf057225041148c950c7a052c3fc86470c6a0ef427e944102da0f4433e44fd878a0f3c15c82290c7a052c32687f90c6a13f4a7c80750cfb03ac02e81ab16ee2ce45418bb7175a1a1c46c44fd878a0f3c15c82290fee0f2c0d781db1566009c00b802b16ee27ec5c88a83176628845dc8bad02e602fc2b2874b12110e26327850505724f6433041a189fa0e2427e855b12821934628864f0ff21fcc1e283bd03421cf428385b706a651fc17695430de2547a27ec55b12821934628864f078a0ef415382a506a6038c2db953b0246015c22741a183420ae433040d18c9a31443278635078a0ef462f946902da0d4c153947f01a20bb40708389079e0ef43268a5504ca191c3218429193e0f4401c874713fa22da1c4c3cb078a197c32d82f580220b6a068c64f0c8618f41e583c50a0a039c39e80d10a7a197c16d42f388b20b863fc87f518ee1a8c63d40c98ff21fcc323863500a6032417086930dde12e4a4886670cd238ba170c6631a4a014e02980c989fa2de2029c67d09fa1fe43fb87f300a6547c36a869328221bc452a87190e2212cc6068c710cca19e434080c916f606ac62140c985ba06c40d287f90fee1fd432383cb078a3c7433c805119c254041c487a913f21f5c4ab8959281a223417082f305ea309c52982d505a6063c05a80c917e620b455f4c0d83ba240a5c1c0ab1b29014e20280530802156c15c8eed168f02bc6f38ea11879014e33e84050572014ca168c2d0e2e3102029c2b90fee0f3c1de8c7104c23c2ca3e8c0d1706014c5a34c718ff21fcc3498c710ddd303615c87f90fee0f3c1de826128fa3032638c7f90fe60f3c1de84b30d26097c3784c4d85720f3c1e583c5077a3c4470c81ff1cf12ddea418b771bfa080469d4b7783fe08146a047a79e4650b473a47a59dca116475e44fd8ee619e40288b7516ee1ddc3ba87a50f4e13f433e8c4c98d70ae4323863d07e23156006847e989b014415c87f90fee191c31e863519aa31ac65b85c3023a047c23f8105157e2cb401d838f0c0e304609e8b81982220fa27ecb7516ee1e8c33c80510eea1ddc3b982b90ff21fdc353867d19aa31ac5f98b590c7a18d42de82b9079e0f141de84fd0ca607ac1a7822927aa2e0227ec7f90fee13f43898c4d19892aa65548dda989b0f5c75b4b778cf21fe43fb87f516ed30469d6815c97033b8422c8eb696ef19f46704b75857219947874ac1a7aa0d3a15cd5390572212e6498eda88ef0c8c0f342b9857211dc33fd4b91cd111de48182b988ee19fca8f868b090a54e43fc87f503ba2dd4626885b11522ddc32c86570caa212c15c8eaf1c1a3c1464083df08a61b3c0fb946715810ae623b867f090a2ddc9e482332a3e1a2c32788bf05721fe43fb87f50cca19f433c805119c22dc47914b79a91e3c225bbd51f0d1611dc33f8485279208cc3fc87f516f122fe3fa87f3117d2b060048dae917f1e543cb858d062e4fa2415c4050fee1fd456086870d062e0233fc2b9080a0ffa23bc2b9128211dc32686570e8e000460844778cfe20ac76b8cf505720fdc9e482330ff21fd44349533079e250415c83c508ee1ad462a874700024fca23bc8690cfe20aca9c93c904661fe43fa86470c7a1b3c229833d08ee11ec5bb81fd002622fa23bc2b908ee00043a34b778cce355245fced72a6120aea9c86470c6a12dc25c868b292119fe4a082b9279208cc3fc87f5079e0f141de82610d163b5ca3d86cb090a114c0fb833d117e11dc64745318ce23c8a15cc2b90cae19fc3fb87f510560bf47758b770ca21cfc298952a96ef54e433f8edb2a2239a415c882b05fa3bac32b93c904661fe43fa8c710d92164c0fb84531e12078c2cb93fe905719fc78295390cfe3b6c15c8657279208cc3fc87f510562504aa28e6916ee1a2c5bcd47b1a521b2a5bbcce71e0120ae15c8b7910562ddc1ff482b8cfe2de44158e0d0572195ca3287f90fea1a4436581f708a6121464688c510ae519c0088dae991b54e421d8eda96f319fca9c8edb057239a45bc848516ea216c63fc013001a00447068d551b5e30160fe946696f30ae43fc87f5079e0f141ff801328e20f9460242b9aa2231fc15c848516f20ffa15cd51f2a7219fc76d95111cd22dd4454885b18fe313475787f90fee1fd43458c11057238341ed83dd08a6142c36781f7031a0aac64084fb1919320628582b91c1a54e476d871f1922193c68c951696eb4f2411987f90fea4edc46481e316ea10ea63fc67f2a724f2432386351d8e31fc25b84b904ba19d471d4c7f8cfe5514321864708521fe43f98ed7190231fc36b8f00aa8b54e42428ed728dd54ce3658d290d91548648b8dfcaa37086c23d55118cfe52e6783951f0ce6294471d4e499b723adc6d5cdab1d56144c6cf4da78ff21fdc6438b6319cb1a146424c958c8e190c672467f9c9219fc481868d09da54e49e482330fea1fcca8f8ed31b4e3b5c32786570caa12143cb8795062e16340f38c9510ed19fe33f948e9c9319fc724948f8cca3c8a76bc7f90fe6523a724ce490cca3bda724c68d0fea1fcc38b87970f2a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1de8a5104ae30b40b682f127e122366588677195d21c6528888d1e1121b60858ad490d31fe43fa8a0683970ae443481cb151e20ac32d886d1e1a11746b0486d857221b45ba8efc90db20ac32d87a308ba00441de83c507960f3c69c82b904621fe43fa82db1a660adc5d186a51851072e15c88690c9a1fe43f9951f0de208cc377848503963bf47068d55040a0cf433f41cb85720f141e7886904620344323863d08fe547c3fc87f707960ef40e5886d1e2238646b488d1040a29445e98bd503a651ca0e5c2b9078a0f3c11887f50796072c5eb81d314a22dda436c0d10572191c31e847f033a19343fc87f32a3e1bc411986ef090a2dc4481486981a20ae4323863d08fe19343fc87f32a3e1bc411986ef090a197c32e882b033a06644368f051e3e072c5b88e7114a221a2436c65f10561fcc32687f92a3e1bbc24282b910e23bf4784886d0f4607dc9d8843a90e3066406882b90c8e18f423f865f1056067432687f90fe6547c37882330dde12140e5887111a21e8c5b88e6a91a319343fc87f32a3e1bc411986ef090a0ae47888e791ad222de100833c90e3066406882b90c8e18f423f865f1056072ca8f8a5110e222363348e4c90e30ae43d186691c7d21b632f882b01a20ae4323863d08fe1fd477e8d551e121e8c5eb82010cfd20ae1e783cb078a0ef4415845d1a92116441548698cd23912415c2b91d66116c6ac47a985da03923b2c1ab01c91cf621d93cb10bd151e3fb87f5197a1a8c5ea45439a76070467d4531801a35521f4d43b11f10e2666682b907d107ee45683dc83971fe43fb87f519722dbc3428cbc81a319340689537128103460e587a92a0a0344327864d05721fd43f986430c7a0f3c1e283bd0452197c32e81930a6607ec298879707120d349ef87f90fe6190c31a83bd2a6a1bbc37884ad0abe4fecaa141fb8c9a54143d481cb078a0f3c15c82290cbe19740c9863d0c86034429981fb0572191c3218f0b1d663c3477e95350a1e10a4764840b1b4d14c632386431e363af478f8f092a6a143c2148c091b4d07ee31e81cb078a0f3c15c82290cbe190c068865d0a66064c3d495050c9a1fe43f9864703f6101ca9a86f108523a947678ec72a86143c3d1882b1b4d101e3fc87f70fea3ad47898f010a1e1e8c6638ccb0d0a2dca0fdc6672a7d072e0e5864d2a3e54d443441cb8c9a54dc0e58ed31d8d072ea82864d0ff21fcc0e586f11969072e0e587a901a20ae43fc86470c8618f420381fb1866151c0ff86a31c2e197c32e84290a664f6c61d949b190907ee15c81fb080e18d432180d10abe072c3d487f90c8e18f410081ff0d461a9c65686711aca385c237865d08523aec29993db1e0e102c6414407aa0a32d431a864301a219342af823303961ea43fc87f30dde12b424284070a8e150c6c481e310e24fd4037873d0a62014239ec0d10fee1fcc2988bfb0cee30ea298c7a92a0a0e3ca07895d10a602bc0ae44078fe619343fc86ef0c9e1fd45f38beb080e1a845e784410f2a2f943ba8530880f0ae40fdc6711e1d072ea8280d10c9a1fe43f981cb080e07ec37844078fea190c31a855f180e2fa20fdc7f50ff2072c5fa87f717f20224a8280d10c9a1fcc32186350466157c5f48c070e961bbc2568d89090a1cf20e5c1dd2a0a034432682b90ff21fdc3fa87f30c8e190c31e86670f66197c32e8eaf085214cc7808efd2a2e322437881fb1996331c203840d0e8e550c38081cb034a24745b9886d0ec91ece15c87b31df920aea9e882a8faf3c3c0ff8e168f53034432695051de254d476186671dd51cf604487f70fea078c5fc887127ea01bc03686710cee0e3c303827b09ae244438043ef80a21a8404443e98cd63c3a1c4c64f0c9a1fd43f98baa86cb209442f42f5857218f41e783c50012002c1e8814b04520172101c5b7089d06860f394cf00dd05363ba8b0681a3193462883c5077a068462f946912820d4c10182f501a2326432682b90c8e18f41e583c5089a3a7424194a30016002402b803b05a2191c321842b05721fe43fa87e90cc21d1c38f8c4f18a6053460940d18406193462883bd0342317c1e2946912820d4c15c86470c7a0344a3f82ed089a550c1c4848285eb080c3268c51077a068462f83c528d225041a982f5089a0d94068947f05da550c1c4c04f00f90d96323864305723a7421583bd078a25041a98c9900b21d1c5d642f5840619340d082b90c8e18f4241844c8407193462883bd0342317c1e2946912820d4c52a864f05720f2c32f865b04062ddc1b282f5054d0d961e283cf057208a41de83530ff21fdc3fa87f3079632641698bb1177a2edc5dc8bbb17221b6474c420388de11320d0c3890ab625041e283bd0c9a31440d0834f05721fe43fa87e90c8618f41e583e907de13e422782031d3a36c402c80570076528c0058009024e14f41688c990e3e1d1c6278c5318262eb40a6ca9f146e1a8c1b280bf02990fbe4a083e90c9a314432785070b6e11041f7467d8d4a1a8c62d43ef85721fdc3fa83cb078a4e9c1f78747000a000c16884fd89f619821f7c94119320f141de834f05721fe43fa8c4f18a6312c3508de7015a3a421f4c3c5077a1934628834f0c9e0ae43fc8647079e197c1f7800d07d207145ac80070a0e02945bb85b719322eb45db89ab188a2ce21c4c64f0a0a0fbc32785090b6e) (ReplayFast.packedGroup 6 0xf2c1e282db05a21c443a38b848e571c8c60e467f8a8a201c42243ef85720bcc788809907de3bb433f82b91c7e1ffc395946a8cff0bcc15c8f1107de3bb438b867f01320bb49e047478fea1fcc2dc83490f3119fe06882f305723c441f78eed0e2e02643298e91015a1cac6f343ef85720bcc7888b47057238fc3398f0e833b0fbc0ce45f18ff21fd42f88bd117de1a845f645f183ee1fe43fa93af10d114c6369893687a31dd461b42f385e6240c179867e8633142ca4b80111ac2144c69942f385e619941e881dd05721fd4323863d079e0f142f8853108fe08b418c819d0eea2f5a298c3cf0796000400581db0a611ca615c8eed08b23aaa298c2f307a2163406880c90ff21fd4a38895918e61dd46348c9687a30bcc3b9863d0c6a0f442de85310be3212c15c86651e1e117462e800d1ac914c615c84ed01a20324425843d118a229448386651e1e0f6c5618ebb0f4600345fb8d6487a30bcc15c87f90fee191c31e83d108f222341e882f310962dd422c86651d750f46179884b0a6200341e8845d0cca3592298c1dd05720f3c1e283d10a6221a4006822c8a630ae4323863d18a90f465ba82f390960ae477e85f105e6117429842f38be20f4442587730c7a18d421e88c510ae0bcc2de82fd18fe3c12179c84b07a210f44678801119624fc04c85f105e612141ff872907ca23622f8c3d101320bcc24283ff080a0ae477e884b27a63aba1e8c09905e612141ff82b91dfa212c32386430b1a10dc2cb8abd1dd60f44757843310ba00046aa43d19e0e0ae477e87730ff21fdc3fa87f305fa3c143d180892a1e3c0437786510a0e0f843a48cbc85e70ae477e884b05e60f4421d42f390961dcc31e8635118a232c4678907127e200417985bd1dd6165c39485f105723bf442586470c7a11e4757845911b117c642582b91dfa17c43bb800d17ee3552394c2b91dfa07743b983c5077a1df40f287a30f661a8c7828ac1185517c615c8efd0c8e18f41f78c5503390bce4678801118a23f415c8efd0fee1fd478385f105fa0bcc78287a301121d2466145f185723bf442587f90fee1fd4323863d08f23abc22c819d0e9232f465b87770d460792179c0991e0e0ae477e80d10fee1fd417e8f050f4602243a4875319a21ca41fd850b18d5026676995070c8e18d404c84b9096e3b4c4a082b91c7639a477e825d0be21ecc100950b1aaa003417945f19da6191c31a84b7097252443498f0904ba06cc42589411cd212142f893cd06460bb474645f185723bf442583d188b211742988eae81333b4c71d83d10be21e9415c8ed31dfa2504734884b0ff2191c321863d079e0f1423c84291d5e11640ce8bcb067a328463a822d04661b6c7668747013252a23d2c5f107a20ae47698efd12821fe43fa86470c7a0f3c1e2801304522f7c5ee86a118aa2f2a2f8ced31d8e212c3fc87f328de122c37a825d1b0513f6119833c87a30ae47698efd128239a43d9820100163552179c6470c8610c415c8ed31dfa212c31e84791d5e1d1c179431d85721f5a18cc2b91e1e08046b242e19002079213ac69b2a31072e6338109157503460e580d11dc603440e586651db5072e13a81cb05c20c720e5c1cb0c9a1fcc32787f50f2e0c6218ec1cb0633547c438827485c307741a588d08397072c005831d2a3e09d4528894103960ae43fb87f50c8618f41e583c5077a0024a5182e105e20b44074855b0a6a13f2170c64d0ff21fcca8f86f104ea095c1e881cb00120b8432785f105520c6415345f18c7a0f140f483450296017218cc27512820f3ca8f8a510796072c00081d10ee6034431e8635053651c4200855b0b7a2d6c18c431d801a072a18cd4b904e90b8632380d10c7a0ae4170427581a20ae4323863d04ea0b861f6847884eb0b8432687f30ff2547c37784850c9e1bc411988bf03961b543fb87f512121e9419e843b033a31344678b71100232e465e81e704ea0c6418e8001294619dca578a4f13e605d418185f08f4b0b8432687f30ff2547c37784850c9e1bc411988bf0396034448e800d0f4924761e283cf0572242411482e1039619343fc87f32a3e1bc411986ef090a1fdc3fa891d0cb627c422c83ef1d5e380c5b881ff28e22fd45fc8683179127c632d87f30c9a1fe4a8f86ef090a1bc411982e103960ae43fa83cf07963acc77e8e0f000251c44ac8d2303b62dc40e0841716d525661e783cb000251c40ed8adc923b0ae448481cb001a1982484c00b03951e9615c87a51e21151e2a38cb691b30c5c55e890885c3072c00581cb001a395432380d10c7a0ae423c88d91cd619343fc87f32a3e1bc437786430002528ca578d0f123a25643518a4d05c227c24acc7f30c9a1fe4a8f86ef0de252bc32380d10c7a0ae423c87f50c86293c4f982e1803610cc170491d9a1e0f141e782b9045226bc511801b00325482488ce5507960f141e783bd1b320ae473587f90fea190c31e8e630a6a14445e68ca90d463292484c7f5033a32cc3bb8ab491b30ae473581cb08b2003472a41cb877a19343f987f92a3e1bbc242864f0de208cc0e588bf078a0f2c1e787f50f2e23441a58349283e1e542dc952291a31fcc3fa864d0c9e1e5c3ca87f92a3e1bbc068863d0c6a0f3c1e583c5077a1ffc2df88d1069a3b5470f48d18c7a1fcc3fa864f0c9a1e5406886350b7e1fe4a8f86f10dde)) (q (ReplayFast.packedGroup 6 0xf4e2c4876e879f28645a580c114ed0f2e39883750ca61a4c3e543c58b6a537a1dec2532a590e362f085e70a0d014602894f687130144a6842e980a20ba21abc05113090d5602888e285eb014448f42f380a2228a170c05128b50b66028944285af014432542cf80a20f4a15cc355076a0d5a0f0c2d9077e0b5a0cec70d0e120a0c068c20f03e1014e02881f1035e06cc107830707a50146a8f805300a21a64068405180a21944029951f01a354d4aa0408983962ca2028c05301a220dc02980d100a2021e34a865280a30e245bc805301a21fdc3fa9505059e194c34a8e6f00a2021c3d18f130e824f5415582f51c221ff40c6408780a2541402980d10ca61a5473782b9079e0f140ce822905ea021c229844303c1021e02987f51776021c5bc8089089616343be82e1128502263fa87f917ea2f5c26781050fee2fe404480530d2a33cc21a87e90c8618f417985f90b9a0e34006800929463ad46da8a290aea2274477859f09da144429a8be0871b1fd432383cf1aba117c75a87b3000e2a34052803f13790676028950500a6034432986951cde0ae41e783c5033a0c76005822c833b014c34a82b9033a114c221831d03c10c661ef82c7915a248a0f0c0890ff21fdc3fa8bf917ea1abc5ef890d099220040f087490cee0e3413883e70fb9067615c87f5001635745528bd708be004c75a4051aa0a014c06882cf0ca61a547378b790572190c31e83cf078a0c5c4f582a700a20674114822d031e4f541638f0116b616dc7788537001a101a0cec31700a60344329869513d62de455e82b9033a0c7417a419d81120a9c02980d10ca61a545bc87f50c8618f454e85b71de206749ea82c71e2614dc6da851317c10676155805301a2194c34a83cb078a38440ce8f1305b60c64396944712490c6628780111d690bf64708922833b014c06886530d2a31f4a8e4051957a014c34a82b90fe60f3c1e287a30eee3c4c028819d27aa0bf2167c0d10ca62de4a8283c5077a0d3c18c805305721fe41e786951d2a39bc19183ef0f463c4c21c82cf176d10e6a8280530d2a2de41f787a31e2639bc74a8323078a0ef41a783190fe61a8421c8bbd175e1dd42228bb488735414029869505720f3c1e282cf84520b3c0548db487df541402986951cde2de474a8323078a0ef41a787f90fee1fd46368c6f0cee014c34a8f0087cf256c380431980a60ae418c869505ea39bc18ec00b15490c66068865285fb08a4351844517e10bd6029869d0d2a3272179c0530886111c2f841c590620f7204cc71b0a11014e02982f316f1014e42583ef038a014c46882fd07ce002c49b8099038a014c46883c5079e0ae41f3800b0452002417e83ef033a034431e8543063228d4a898747063a052c17a805d00e651a218cc1c50132014c1f380090e2e0c621f3c64707ce001432181c50132014c17e84331b0d0f9e0e2805311a20ae45bb81c500a623441e783c5057208b442582fd10560fbc3fc8bd301a21c5ca08819d0dae1ffa17ec099038a014c38b801105fa0c662ad88d8838b0ae4323863d019311fc006847880a7212c06887f70fea190c31e863500a60034004800b0a6a03242df81c506324fbc321863d0a6a39247798def0b32328a18cc6430c7a14d43fb87f507960f1438f8dab05b632a43958ca6838b0324029800d07de212c55480af0e510326029800d0c8618f4004853500160fbc42580d10ff21fd43a3893d146a392406484591b3e3adc73e82b318421a8461240c98fee1fd46548ca718923072029c09901a20ae43fb87f50fe6191c321863d0c6a0f3c1e280c9038a08b41188b5903361a6c0078005146a053c29a843307fe121418c879903ea16342df8233024205440b183e7194e36e402943e7909610e446393f500de20ba18cc2b9078a0f3c1188191045a0d2c4a381af17c5071606483ef01a2071418c820109fa50b434d81f30f2217c41f385438ff21fdc2a343e781a250b4388869b03e60d2c42583e70b32307a27ec2b916ee004c007891086330c6443483e7985a1a6c0f98e8706964eaa18cc3ef01a20c64616942d0d3607cc1a587910be24eac741431987de1fdc5ea819d0f4e0fbc0ce884b0ff21fcc33e8d6f1e3251e434986f1090a13f20e2c3ef10960f3c1e583c5077a35440e28d411ade35920e2c3ef10960344a16869b03e60d2c3c889031a6d03261f7884b01a20ae43fc87f5079e0f2c1e283bd08ba20ac6a8800716b2004c0e283191aaa150c06483e70d4e1a945be43e796760f9c59f49038b3217c233ec67d17a51e9e3a48e748cfb1b6436d833c80a7026406887f718f2014c757431d8c8e18f415c847907de0bcc06883cf078a31f49ea8715146a194c4848c2d0e8e08a40a5891d128219f43c9829b0be221b4481874d063a1e9a481c7f90fea240a4a0c84b07de24de22c8c5d04f2395248ec84b07de372413c8df292130bcc3a48f22920730dc3518c3491b30264321863d080214141f3853c91a3034445fc717285922365568b150212315a438c5b9024519f63fc87f510e2223433e8c58911b1fe43fa8b190d462c5c0848aae90e32ebc543810915a921b64368a8690d3212c1f78ef71ade398a42eca5b15b2044456847ff90960fbc78c81971cdd1f5e031806106791ece31e83c5002200340a747a58d360d2c0f9474781a21fdc3fa86430c7a) (q (ReplayFast.packedGroup 6 0x36459c8d45079205fc1e183cd077605f43d38cf7000a00e469c8b4d167606ac59f47a781b22df45b940d991620f240bc83c3079a0eec0be8d2f000633dc0fd86a516ea069406c8b770f4e039c240cd430a7e0fe46a5855b0162354206ccd2f000633dc0fd8b71001e2dcc0bf89d113aa12044e780d913c2175c2b788830536350a441c3bb079a0f241e18d390532220c440881110ae00840c682ff06c622d61f3813e8903000c67b81fb0d4a2ce46a2800f02f605f415580db0a1622d424083dc916b0eec1e683c9078634e40bf81b5035e060c4d681e9044d22c65b98b391a8a05fc0bd817d116222d44528887170a06d45bc803912fa33dc5b88b751466275405b8d2f07ba142c06d82ab05360a646a14b85916622c45b98b391a8a0f241e183cd0776219c6978b7b1a72001467b8b7d816e07ea5bdc8a510ae0f74061818a90cf0f241e183cd0776003c4338d3896f305fc0be81b5003200e467b4b7782fe05e4242806300f634b25b9c17d02f6280c0bc8b731a86358c07380b11a9e156c3388d4a96eb05e40bd83170212048469a4b738e621a925acc38f14912d3606080bf0389219e0bd817d10b2229c5b946a5967235141e4817f02f20f0c1e683bb02fa34f4352803919ee2d34697800f1a7206dc4d08ac916b6219c5ac81a890cf05ec0be886710c622b442b8b7387ba062c28582ab01b52d6e0bf817916b52d365b98b750d4a05fc0be803919ee2ce405a801516e228cc6a283c902f20eec073808b148214640628d5f169a28ba045c6450c7e022a5bac17d02f228340bd81231486042c69a4b738d4a05fc0be803919ee34f459c80b5002a2dc4519864502f218fc06080bf01ce2dcc00c8b630cea14d42ad8d4a96e719141e4817f0c7e0eec4f089cf0a7a2d3616482f0946705fc0be8b4d146600644e84b7182f205f45ac46a59a7a05e40be8b471a5e1a945acc2dd01c91a960da817f02f205f4352896d141a2d645adc23300c201e46964b59967235141e483c3079a0eec5ac8cf7000a34e40d4886710c622b442b83dd018a062a5acc02328da06a2352c1b51672351432283c902f20f0c31f83cd077605f406080bf038a34e40ca8c190d4a039c2ad8b4b8cea352a5a3c3c9079a003c00181d083f7005c59c8d45079205fc0bd83cd02fa25f4501801914f22cec1198b3f05ba06ac0e88d3d001e06540d48d2f1532219c06181fa967f05f40bc80e4967705ec0bc8a6302fe2cec4be4b39879205fc0bc817b079a05f40098007001a33dc59c897d14c6280c00c8a7901ca07440d58b3b80f22cfc5484b39800e003467b83bb079a0f241e180131a722cec0da81b7167234f259dc00d002234bc05b8b3a967f01846964b3b800e0034008801307920f340be8a1b16761cc40e84b39801a0eec1e683c90786004c69c8011034a2ce40e08d52967734bc1dd83cd07920f0c69c817d05a2350c1578a2e967334bc1e483c302fa286c05f87a705a22d2258cc29b05a12c5e20b840b1a2d28d626f8a34861b0c3418281b095bb193c328837106ea1b4256ac25104b20d32568c163199208be09085e5029d08ae11583c1045d2b0e22d94c8958309ec26b8700957f0c0c2ba80f7294a025255ec30704fe06ac0ec4abb836606c415282a9072609fc18682c5059d2ad62bf857708012ace2e285c30c16155c2014aaf8c5e18ec25e4aa9844208741674aa5873a3be254fc4a708991bd620186f30dea1a4c22247cf923a1f3c386470f8e1e1f3ca26467787fe100c2bc843285070a0c33b891d07fd2a7634a84ad08992a3e17781b2950b0c240d84a838866100253bc4df014929560ca81ae94a707cc0fa82110416294612782ce949b137433b81f104160854a264a35850201d40504213842608542414a298c1a1e3c3f14a198d3a0e861d0839703e9281e34e8399072207d24fec3a111c51e7e3cc879f0e221f324fdc36f03e5110e30b844293f31a74226941513e30ffc201884b8c12212a4f5c6fb0d59261630a94d692b31a5c0f849478696049a4a0c5ef029d24de20b83da923f0214010491d89ce1c32488c25d0365120640a802088fb120431d847c9043185c3f24815902a22ba407c80f1041242620683da92070c4c0ed48e38c2e540a46cc31101c921ee12886970fef1fdc43d48d18b6a52d2451c1f506d607c2435c245051a06ba134c7b303e61a5c13448698d2e1bda425c57906ad20c6247843e905f1a443294335866a07ca10dc5e108f5052e10d8ce300ba0db408e8009029520ae235842105ad1ffe34e87f983ea1fde0d781f107220c1c3d447f583ea1ea40f847f38c3209a425e84db01c610023f4c69704a61fa41ca81f1036606bc17387a88fd31a5c12981f48f671a740f947a9850a0dac16747a78e6234f23a3cdc3025a364a398c17902fa1ea2395c17902f60d14090472982fe05e43534709868e1702353c25100f11a9600785348d470d3c09046a18bda1f2233ec67709ba1c3425b8269051e186403c467789ba1b9c141870c8c97138c386464784a606ca321c5770c7b184416b46358de21bdca4981ae8c4b16d422745f188b210ea2a3c699089d150e2bd877089fb1774312940d286e1ec409e8327040d11163098443873a1f8a21cc46d2a11101e203803f008626b2203ca85008225f21f7c5790b0e03a209bc3a7074a04dc1f3c86b01e9) (ReplayFast.packedGroup 6 0x2b8e1e183cd16ad1dfe6eb8d3508ba3792192c3250b3a2ff43e8877e95332ad416b4a91818a0f7a541c27d0461298e0fe81889493441c0539188948f19bc33a8669269529165068a82948709440d74a418d2e1bca51fc5650bfa18b251bc69d089928ce14380a4945f11b42274a2b8d2e095c0fa4a0d8802136c2014a03a86a0fe24f4c44f09b211424f3c4690405279634687110f6a1e724f1c20108ba29f24f0c3450f65275630d87e293a3317c2db89cf8ca21422321c2a7060a0aa21c6c4d90e2e0e3438b94b50c86141a291c5230aa6140a4bec69508a125b621c860b089d0d0634e83b5068228643cf48b182fe05ec1e186490c7e0f3423c886580ba21860058228908f08140c447af879205e41dd817d1c591d9633386751c711cd601c800503a518a612986f28a1b05fc0bc807a890319140bf864902fa00e40038428875705fc0bc83a9894e01ea1d2cd7f0b6e35b20d4c7a30a320adc3964195836e245a0accdd3081a341209bc40d011503c61e483c3079a0eec06cce431cb102ee0bc817d108d02365c0813a811719140bf817902f618fc0be8b3901b2002c0048001011a25f44b689910176030405f89e1139e14f439a873b0e3e27944f383030aea0d9c2ee86ab0116048c4f1810b027a373c6828dbf10862d34a1d81c10ed102ee0bf8179011a26440be896d02f625f406c800916720eec35580bb011627842eb856f01e204dc0ac815d1b16181c0908a2913d105660bf8179132205ec083897c827352c4a554137909a213ca0694b1027e0eac07a40f1874a0e9c45a40bb82fe05e44c8817b12fa048c4f1810b1b1502e6303838f02bd023606c80010012002c59c83c907860f341dd80b919fe33ac6ce8d91011a00640ac80f10c4617442eb81c510c20bec1af82730176041c09b8914817705e40be8b0f01762c32078c0d90016002400080b9011a33fc00c83c9079a05e407881db159103c606c800b0012000405c808d02b233fc00c8b391b3a0f0c1e483cd07763644675817902de05ec0be81390c5215bc07881c510c20d7c139882d01ce21143d688070766024c1c781531b16048c090808b1452322a09cc0d90016002400080b9011a056467f80190271056667f8019079205e40bd83cd02fa29e40e8876502f605e4531817f00f20654548413987860f241e683bb1b220f240bc83c3079a0eec0be8107027204dc41f884301ce03949d694b10a7e0b740ae815901ea181403082fb03162164459886507f206a46d08d950ab61cc46d480b11b3502360bc817b02fa280c5068107011906560308d6a811b05f40bd8a0301b2002405c8b3902f2362c09181950bae02320cac17d02f2290405dc08b01cd02360bc817b01b2002405c8d8b024602342dc800b07920f0c31f817d01761c7c16d87c9145e1c9c52340bb8a1602e40be817b140604e442288071086239441f93ad011a13b406c80091b1605e45068db70a3a1c4c30f86290a0a02ec0af83a9012502ee0bc817b024616dc0be8a0d0c6e192402f8063147e156c25c408d82f605e406c80090172362c090812302fa28345018b391b3a191431b817f0c7e36a429a8a410bae143c09c87ad129e06542de80bb011a01840318d97145628fc0f4844100b906563b9878b148e0d9c3d7408d817205f40bd8a031672036400486450c7e14d452085d7027250346d48d9d0a1a05e46c58121062e048c2c68a0d19d6000467f816f0b7636f405d8061011a21e4303889e817705e40bd80d9001202e46c581230b7604840be8a0d0c6e05fc1dd8d6b00f601e425680bb0fca2d6205cc0d91672065405c40bb82fa05e450683bb107e21149d6880702be15143038a4514921b9c3c78820817305f40bc8a0d02f6280c0008009001612044588121146e04246828dbf015202e405d8dcb038a1cc40db8dc29163002c004817d02f228340bd8a031162048c521810b015202e46e58a2f11070a6c07244818902220c458c17d02f6280c1e481790786039c072808b1482031458c8a2e910705f40bc8a0d02f6280c0908a370212373a240c17d02f228340bd8a030246290c0858dce832b0364000800900162ce40bc817d032a344c00c80e7090219141e4817b0c7e0f3471381d10cea29e475180c10ab614d45b144818e6207ee0548e7a832b02dc06c800b001200042408019032a07ec39888679a16218e3398d2a8f4f04840538d0483f70f240bd83c303f63442240c195079205e40bd83cd02fa2d3453c81d10eca1202352c715054912060bd817914c606541e4817f078601e454880610e6235dc0fdc2d1055e2a620cac3c902fe05e40bd83cd02fa342400c80e5032a298c53c81d1035601e40fd8a90832b05f40bc8d0901ca00641e4817f079a02fc0ca8b4915de07440d5807917fe07ee0308d70832b05f40bc80e5079205ec1e183cd05a21cc414d81d102422d4456481091b7d036659c83c902fe05e40bd83c3079a0eec6a28b7301b226445318b79159207ec05f8b4d15de065469c41fb82fe05e406c899102f6298c3528b7115ee2dcc5bc8ac903562b8c03c8d2d00ca2ce46a28d2f10ce22cc1dd83cd07920f0c0bc817d01ce1cc424040d981b22dcc0bf817b03f602dc4be41fb81b22dcc59c8d4507920f0c1e683bb16b62de43d38d3d0d4a2cfc0fd82dd19ee06a4002886316f634e23d3cb7316f2)))) (q (q (ReplayFast.packedGroup 6 0x164c39186af0c5718ac3ba877718ad1c8e0bc817b024a03d46f281331332063c1e585930d5a2cfc31b83bb0fca1c8c42f88ad07b619e46f04723831206d46f081b91b861b7e12981ae8b2705fc0be890b121a22b49f383db031210140da80391a0a105c6f043cb819205e40bd812501ea37940998dd7133205fc1e1863f02fa1e843e586af1216243445693e70796373c9dc83db031206342858405036a0aac01c80db1a0a362c00e8a9112fd0f2e34d85928193192431f81330191063e0bc817b024a03d41e483c3079a0eec0c781cb8e321c5c391418f82f205ec09280f51be204cc4cc8dd71bca191431b83c90786192431f83cd07761f2c6fa87e3031e37b43b787a30396337c660859708fe377c005871b1b7e372c169883a839705e40bd812501ea37943d181cb0ef61d2463741cb82f205ec09280f51bca1e8c3a48cda831f0eec07a817902f604941e183c9079a1c4c38a8722826704cc3cf415382b20652099c69d03ea50540bc817b024a03d425282531ba619d46e140c381ea05e40bd8125018604cc0e581530e721e040c783cb0dbe505437681f48dbf0f2c3c0863f07861f346f28dc70dbe263e0ff82011b7e002c69a46df8c8a0f243b889db1bc205fc0bc83c3079a36fc114898915b61a0c3428ad30dbe34d401f8593122e373a0c7c13302f205ec09280f51bca263c0c749999bae1bec6f2498f82f205ec09280f50396054c6f881330e72263c6e3878103ea094c3398dc2931f37946eb83cb0daa065c6f8473982a618dc1dd87390fcd2636247823f06791da6181857528bd1ce60e5817902f6049407a86930f3a1c6438b83bb07860f241e687239bbe02c46e546df8c8a19240068451094a10a20a9c17902f6049407a8de50266072c0a9818e8797063c6f2414d829a1de43bb8b2a829b053458041cb82f205ec09280f51bea072c31b83bb07961de43bb87e316550f2e0bc817b024a03d46fa81cb0c6e0eec58087750fc62c1a0e5c17902f6049407a8df50c7e0f0c3e5863707762ca4582877b0fc62cca0abc23302fe05e424281ca82670f3432481790c7e0f0c09987cb01ea05ec0928df5289a2c0c5928779165d04ce0bc817b024a03d41e586df02662cec58e86ed0ed104ce36f83cb02f204cc572815715d104ce36f83cb018603d40bc817b024a0f0c31f817d0f3e1a4c3918aef14262cbc09987cc8e471a4c0bc817b024a33b432283c902fe05bc1e1817d0f4217741b3879d0e321c443b78ded131a1b8c57f8a0f132a2c7c1bf826f06061c8c1d9873915e126361b385dd079205fc0bc816f078605f45098b0313322cb41bf826f06061c8c1d98af50e731eb439c479f81ea05e40bd81250ed337a43318de08dbf0f2c07a817902f604941e1863f0f3e1e6434c87a11bae379436f86fb88b21dfc0068dce8dbf10ec76088c48797030c07a817902f604941e186490c7e0f341dd848507961bec0a9879f0e1637a434d8b310dbe2ba428682648df719241e6944d02f22cbc3c086fb1bc1072e03f81ca8df718fc1e18179165e1f340be8a1302f6198c6f4813382661cdc57a80db017e362a1e5c63707761e843cc87e70f421e64242877301ea05e40bd81250c8a0f240bf86931be21e7438c87111b961dbc1e58d6d00fe2cec12e8dc316a20b7c57d43cb82f205ec09280f51bda030c676817f0df60f2c4c78b0300ca2cec57046fb82fe05e44cb8b251676295a1e5c3670bba0f240bc816f078605f42fb83cb0df6132c4c68b3b14162bac2ba8723113e1da456f498d86ce17741e4817902de0f0c0be8a13165a15d4391889f15ea1da6a06873985aa02d409d46fb82fe05e44c58b3b13310f2e1b383c902fe05e40b783c302fa0dfc032899b12c60c0c391898d05aa02d445d883f0f5a223c1d982350655030e0bc817b0c920f34061944d14d50e1e1198078818705e40bd812501ea3794061818f9bd21bec6f040c382f605e407a8125031e030c53741cb80ca35b2061c63f07861f2c34987cd02f605e40be89ff02661cdc52f8a6701b6030c6c5418f82f205ec5348a61024a03d432283c90f421de46fa86930f3a37c4388876f1bda29b43af8de082671ce41e540f58266046407a41578c920f34371870a826703d40bc817b0266043c530415592721da20a9c3c30c7e1a4c3cf4133822a03d658c8649079a2d640be8b1914762d5c632857506062d6c0bd8aa302fe27640bc8b0102de0f0c31f83cd04f6135c0ab81cb0f961f34388815301ea0d7c1b1812f026630545da94a70e7200645aa818f285a08a20a9c17d147605fc4ec81791602054c1c58387157e3004617801700322af45aa40f582aa135c13d88a1076604c4a4e80f482ab09ec0aa415784f615d4181836716c605560ab815507661764a4e8af696c70d9c2ee84d704f615d418188a10c5a054c1f18545025a1c0a5adcb190c920f343f88b59a89a318a59cd49d0bb215cc59c4b2785fe09dc00c83b3027217645934b578c8a0f243b84b518c6e0f241dd87e305e21c643ce4b3f8d361e7259dc649079a1b943854b398036135407c8b27825a025a58cc10d163104e600c8277027203e258cc17902f6044e0898a68961b23e4476854c95ef151409680f495732ae40848b26942304242ee8b28940b05e40bd817d1422042450243e98fde0c0c2ba83e90ecd2bbe32483cd2899) (ReplayFast.packedGroup 6 0x2b2a104c63707760822139c17f02f211fc3ba8109132e02f40bd87f10fda1bec59486bd0d7e2c5402e803f19d105360bf817908fe1dd408489970c6e0eec137827b15ce1bec0a682098dca1f9a0a6c17f02f211fc3ba8109132e09ec37d80bd02f609cc42e86c1162a00fc35f8a1101121aec358835d140a1a7c1e483c30f32053447b8d67129e338c11187ad1cee2104a5d83210ca602d45798e9f0e2a0b6a09ac47f0eea281409a8575041104d623f8775140a04d4181820996ae173a09ac17f02f211fc3ba8109132e0d74502864502de05ec32488331a0e512c1d9887d11a61b4c4a8940d293a2ce458784fd164e04d410488a10bb604c42eb888d01f22c8400b9424841311fc3ba810902f22c3c0bf899706ba02f434f8649079a18743bb86ff0df61c3410480890f62053437186e514ae2c6a104c17f02f211fc3ba8109132e0d7450280bd0d3e05ec35f86bd10ba2c5401e8209105a2d34232477780be05e423f8775021218dc0bd864907761b542498b1b097e0fec59185ff0fce29c209ac16f0eea0d74a2584fd1a0e254441986d3100e05fc0bc847f0212265c05e869f0c6e05ec1dd81350126187401e803f10ba223436386c101121bec3d881cb0ee6053436a87e489fb05fc0bc847f0eea04244cb835d017a1a7c0bd84d109ae223437d86bd0d82022442e803d09f904d641988a1100e04d4049477588fe05e40838b008e7309ec26b8bd88e47135c4958dc08df705e40bd8ab702122c922e7c47f0b9e3192044c47f02f205ec044462b82122a6a2e7c17902f62ae22c9c8e30f310cae1c088910655151e429815c88ff05e40bd81251be219946f043cb82fe05e458d89f700c2302a1d4c4ad12f90e1e3348de0839709ec37f418f8aea52fa0adc68f08ea113a09cc0a91b1504ce1af808c81eb14ac064c7130a0d02f60bd8133017a05e409280f51bca03246e381ff001636fa05ec13301920f0c1e688610179030e47a880b02b902f6099803b017a03d40bd80c302fe26ac4db8979070217ec2e8835d182104ce05e80f502f205ec09280c91b8e37940bf83c30c9218fc1e68d35045a0804099847f0efe26ba099c17902f6049407a80bd01920f341e1822d1bca371c69a820102fe26ac4db81330ee625e41ae85d1018617ec1c0817d12ce0f2421a86990b4623d44498849065204ec14980b5017e03044d489b329e20b52099c17f078618fc3e58df50ef226f205ec0f502f205ec09280c9017a04cc6eb845302fe05ec1e1863f079a0eec227844b0d321a543e58df5104221946e38de502fe05ec1e183cd1a6a08b401f8201137e2a2c3ba8a8c8267379421a86fa817b05e40bd812501ea37940648dc7131e03d40bc817b024a03240618de50c9218fc09980bd1bae11fc01d8dc70fae35b40bf8179027210f44678801070e078a09ccdc702b61f5c2fd81390d59056e485890d2796200421d815703c504e62a28827275a056a05ec0c9079a0f0c05e822d00b204ca05ec13302f205ec09280f50192371c06186490c7e02f4241818f027205f4510800707ca34140c9c01b1759063e0be8a27000e0f94682801b178502f60bf8179007600346e7800b001200046df8d8b031e0ea46b6806103c621dc43788ad10ae0f7c05e818c831f373c322864902b210ac0454139818617ec1c0843502f205ec09280f51bca03246e381391ada057c42688f1031e064c9fe81e2832705fc0bc8386831f173c3bc85a2827303d40bc817b024a03246e380c31bca01840f1886f120e1abc3bc81390d3237d209cc17902f604946fa83c907860f341dd87a103961e72099c0f502f205ec09280c91b8e030c1e183cd02fa04cc1168a8714462f445d785d10bf60e041ae81391bae151c1e1863f0f9637d43bc8bd682731f5c0af884d281a02dc09d413382fe05ec1e183cd10c9032609c80c902f205ec09280f5026626640bf83c30c7e07dc02e8d35032600f45568aa1031e1dcc3bc87cb1561064e0bc817b024a03d4064817f026626644eb89ef031e05fc1e1863f0ee61de43e589f2831f05e40bd812501ea03240bf8de503ee017469a82051b7e063c1e1863f0eed04e60c7817902f6049407a8de50266375c4cc80c3027236fc0058d35032637d459f87a10d5e242c40e93cb0876011c242817f02f2018c03d8d6c832705e40bd812501ea04e46df83cb0192063c09989990c6e0f0c31f83bb0ee61f2c2c9862b0fca1a5c0c9462b8c5632cc3bd8cc0832705e40bd812501ea04cc4cc818f019204e46df83cb0c7e0f0c3b987cb0e462f5c5b781930ca51c8e0c7817902f6049407a8de50f46500c6f645938ee618dc1dd8c5b175e2d4c3158193282e1f921e5c0f502f205ec09281330192063c4cc83c30c7e05f42c987230e7228e452583cb0eef37d434d8b3f13b61f3239cc019000a3412391c17f02f605f44bf80b712dd164e07a817902f604940078d8a87970f0c31f817d0ee61de43e58a4e827303240c7817902f6049407a8de5026626640618ced02fe05bc1e1863f02fa06041e587cd1bda2cfc6fa87a30d5e316c55889f3149e2f5c485890d07020d7457188ad27ce373c1ed9467031215cc17f813887970604064818f02f205ec09280f5026626641e58b3f1bea164c6e78ae317a22f5c3bc8bae8b2703d40bc817b024a063c1e58b3f1bea03246f281331332)) (q (ReplayFast.packedGroup 6 0x1a645704a518d3229425abc66b26712d5622c8a7c96a74d4423f8f848297052c0ad4b518d1e1a543854b4da13e19b485f459b8b364cea59fc69104320ccc0f94b3b8c261f82595c68f165525be25984bb1222097455c83ff0af225bc2194b398fa221e2599c4e908652cc6a759218964b1c44a1647418e8a1d0443e8b24965f116c7f84b2d8b7e022256fc45b1fc514ce322863f0a662b7a595c49909460b5c23885ab089d2ca622d81fd14f92c9e337866321e51fa61dd863f07860d443f44b258b0214d24dec2af13792c8e3319268964319cc337938e963f2c7c337866b23012c7e8e6867322fd2c761588804963718ec31984e10b82112a58cc2530d2e1dfa46dc8db23b92c56334914c961f1c64a084b078ce64e02582c5ab08952c0e34c941a96031c64a164aff89c219da39fc30d00a10e5e1cb87e68deb12cc12e86f512210c3e3a2873f061e150a430c69510c12bee34c93ea95f30b9c4c74af795de28aa57ac1ff03c51aa635485f095e74adc32a92ba95e342cc32a90b495df1164a7048e9909223a2576d3490caa4d32250c4b109420b5a575c4b108052ba60c68ae7a9c2217a572c5bb02b52b8e257840295c316ec2274adf82fa0f0c0bd83c905a6036a56dc1ff1bd52b4e945866325112b2e56586690cc64912565d2f10cde490255fd2050cde476251cc4bb096609744889445157228e4a864ab9897612cc12e8911288a543401a83fe956f109c2004ab1a57219bc91a483b875620ea54fc4a7075627e246dc6630cd2477a24ac8db092920ee54f84a710752ab6333930c949f293c32d8657272d2a8655086590caa487a551d2730caa49da550d21b0cba4e5a54dd37b0caa4dfa54bd14b0caa453a548d3690caa4db2546c0491517207442f4a8784020792538ca71242e197c9894a718cba196c8fa4a6fa06a19747f04a6da5de19549794a6b8caa40fa534ca690caa195c9894a69a61e196c9c34a67a38a19548e04a6186ee07ca52fc66d0cce4df252bc53301b529462dd8450945707fca10478f895a28ac12b84510f1e1bda527d31d0caa4c62525c6750cce493251fc2af100928ee0d98307035d28e61458a26945f199c9204a298c9a1fde12887f719a5289e0d781b3060e076a511c66d0cce4c6a510c4170382245a509c511055e27d2508c34703e5283e33a866723b9282e317863b096d28160dc81c11ebd27fe8968663226127ce33689f18cce45324f7c86920ea199483b48698ce621a24f3c64f0c9a0ce4154839903e9052e23a814b14b1276e20b81c5838207124ecc5770a79052e30583bd029618ec25f49d7873201424eac40d038926fe1fb843a937b0c843fc499b8722266a315c64f1379045e4df811714be04445794117822e18aa4dfca97182a042c57649bd8aa22ad4282463d88a227a431e48d985ce23640d8499b872606ca4ccc62f0c6214f24cbc63b0c8214f24c7c1cf036125fe327850692f31d7c60b432589120c924b7c49f0e0a1bd24b6d0870cca422a4b3c281014525460da82dd0359253e2f187c4929704842e1492b84a6228a112c2251243427c332909a844b19c433390b6843f089410f82ce8297182c1de814b09be12fa486c671217d23de8558663214d238e33390a691ab0bb41524891815e4162446c40d07b921fe2aa840090fb177c2f3844e90f70f749e1843e90d319a485b48658012415a430c4a5089a20ee4f884508c4b16d4312838d08a120ce2ef82d6905b078c0d381888a770d1415345398a7618e429c482b8cd2429a413c7a30d5d208633390b4901b0f54330480586461fe23ffc32303c91fe60ff93e318611fb60be817b01b635aa19ac21706691fa62e08088841b083412381f080a71a44029418f82ea063a391c7f10e45024e0ba80928e7305dc39c476982ea1da23e5c17510191ec63f7892087d305d41f4479f898e28fa3c0c41f10551dfe3fc81b28e071fbc38147798e26534a09ac271026904661b581188eef11b44b647758ffe06ca3b3c7ed100907ae18981ea822715d408941d78d1e28ba0eac1d7078e0752314c6970c511bfe34789e68df721ec48846258d32189235fc1790fd11ac612988688bb30d1409445cf8ce6497a2e3c5dd11ed0f4e34e844e87470e8c4ea4315862a0f4a280c57b0a0117161cb8a2889fb1a740fa448d8b0e530202ac5eb00a911fe20b83dc88c706c40d981c9038e294219ac69b06690ece840825321790e9e18682a4863f171c31785c48637092c0d942738ae21a0c3b342098bc61f22103c27d04bd07ae2c0876e83970dbc3c387c8829b09c438041358dba1c0208cc79303d60d3a089c3030ecd022623f80890232022423f810f08fe02240bc817b022a298205ed3f701ed024e2ba8303296502260bd8089154611fc0bc8112811311fc05e869f02f21dd4502814d04e604d41d3831f16ae173c2ba80930112284447b894b296203dc23f8775021205e40bf8997140a0534139813506fe2b9c1be83b315f1024e23f8775140a04240a68273026a2d5c2e7857502f205ec1c18a7106fe2b9c1be8af9063605fc4cb835d017a1a7c31b816f0c92082437d84d7040e21743638b15007e176c0e5891b0bb22354480809308c6123402f843516361bb425e41cb82fe05e44cb84d70c6e0eec0e584658daa1f9a103c4d7007a081c43f85d9012e0ece00b8019157a) (q (ReplayFast.packedGroup 6 0x48418b81e503f621dc2de93cb087e121405d807b1d46122c6bc41fb9b3a05e40bd947703f50a7e31b817902f618fc0918121069616f2109c34d165901fe1c583d50c9218fc109817907860f340be807f053e0b4404480e5000208c436287af054220ba168c07f071611e4220850d053e1a741ea86490c7e084c1e183cd0006000411886c50d820b4441b830b03d21bcc6d9866b1b750c2e34e8637079a0eec0fa878d04cd0b46286869d0ca61a7431b83c3079a0eec1688c5f0b6a1c6c1a887e303ea1bbc13342d18156029c299872b01523a1214fc73107aa192431f838b042601fc001829f1b1e02a46ff429f87aa192431f838b04260f0c1e6807f08f2000411886c70d8a000c0bc81f708a605ec14f84410112048c0f4882f035e06cc0da82a10312217c40e81391a86366c9de8dca853f1cc434e83c3079a0004118800307920b4414f830b18be362c0548dca861720bc31f80030c8a0f5429a869d08a205e40bd8533024216ec0f481b3061613ec38e45339b1602ac6ee429f853e02bc0568e84853f1a74228882f02f205f440c407f871611e41ea86490c7e084c229817907860f340be829f0882016411886c500fe0414056882f0a6602bc742881989fe039a299c63716021c6c5dd41599592041c53c4153815e3a1203fc69d00fe36fc62f872b1c1202c46ff407f83ee14cc1e183cd046201fc69a88191b96054c6b680b1293e295c40d88a9017605641ed415382fe05e41d586a702a5206631b8b0117761c6c417407f8d3a07dc0bf817902f6317c090872b03d201fc52b80b11a8635dca4f881910222dc47454a5787920f0c1e683bb1aa20e94a4f881910222dc477445338d3a14ca0a9cdc31a0a054c6df45338a6634123a0c0a71b4114ce62f872b1a3a02c4688447987160f54324863f2a3611e214fc05907160f54324863f04260f0c1e682310d8a05e40bd812301120f541e183bb002a14cc1a8829f106d1ad628789f4853f19140bd863f02fa1c5414f871b14ad14ce0448347106e1c4438b853287170f540bc817b0786192431f83cd07760164116847b0d8a0e2c2208b0287170f0c1e68059045a1b1c36286b50c7e19241ea847b044e18dc0bc817b07760e2c22887410e261c54388834f17f51d06228819b001e0f541e183bb0e82317c2da83532a4e277a1c5c3cd078601641138191045a1b0435a863f0c920f5423d838b02fe05e403d8637079a0eeca9481af04ca1e36377878d0fc50e2e0bf817900f60eec1038b1707860f3402c822d0d821b1c34f863f0c920f5423d8645079210cc3b783ff13860e2a3f6c7ed143702ac6bf438b87920f340ec8a1b07152c0e04481231605286e1dd8207132235cc6c081bf19f926460bf817913211ce632283c90ede05fc0bc8cfd1a3e34ac693875f16210e2e0bf817902f605f45b38a1b159229e45b58b6913422d0c3f8827b060617741b384d70716063c39c85fb0c0a2d942208b6097f704842e04b1780b20f341e193f296070d345818352961712b413049df93be04e6056813893bf366c0538dca93872c5c68f840d1d89264658589df1386019c4c849df82fe05e44ef494b8c6e05fc0bc864900f201ec12e84b68f232fec31b817902f60f0c31f83bb17fe1e4438b834f12951e4631b817902f618fc2df85bd0f2204825ffc6450c6e05e41e18649077602241c4834c97f7191431b81790786192431f83bb0e321c6c2de808907120d4a5fccbf91b0a35cc11d848906792fe6245898d067a08e472047ab8f22194a163c47f058e1eaa5fbc1c903612fd613f81b3073e0b3a5f8c45b2789169e3e387cd0b4e17a45e5427f836209fc0d94bef839a09240d749d38fce274c309809897d715e49d24be9851602925f3c327064645925f2c5770bd20b5a5f1c39907260edc1da82db05a21c541544be1873603a2198c3311269166e5f091a30b364cba5f0cbe1268e16748d24be18b32165c8d748f1886e173444f88f10b45256e36c870112b61f6a5efc4e508f52f7627785a0851f13ac1474bd9853602645e580d701c60492070c0e101b52aee38a8aba93af0924a034777860a1ddc4eb941297af096c5474bd58e2a0a9a5e9c5df0c1a0b5a123c255048d2f4634b886b0de11fce3f9861929ae06ca54cca99097d2f3e34e8339049e07d2529c69d14a52f2e38d8506975721f45d54bc98bc211042e142c9859219740d14bbb97760c7a530ca6102412ef65de924b24a6144c8754bbd977a43e48784bbd8a3214449374bbb8b82178451b4bb384220b045d981f2975f071c5d74bb985820cb41514bb38ca20a9a147c28f01412ec619c83470fc52ebe12281ae8ed716143b54bad8aaa040c0724bab8aee18f25d3c5df0aee182416b4b8588b610f25c0c61109792df613e8b7c81a7015c06989409637136c58d472382ee1c8a39cc7f10e712ac60d28ab08c4b1a643124a1193e627fa495c69712551dde34d8a10826b132409a47298d1e1dda37dc7290df52df6094839f04cd2dee0a8812096f305040904a4d8b7625524b7ca4d0de1091e12382ce8deb1bd4a22896f0e1f0a343874b778e221a3475447f78e521fda5bac4450c692dce3da879496e3105c0e0891e96df00740234b6396c6437c0028f4296c7003c0018f54956319a45584a298e5228a25adc4a912f92d6625384028f1b11443c686ee95c3) (ReplayFast.packedGroup 6 0x46619e80190c9219143d580bb085213b414981190b6e04e4086821301160f240bf83cd03b602b41d28de11a0a36fc04281c11341046619e87ab017604640fd822300061cd2111c6370c9212e4322842902f205ec31f810d011600ec23d8207015a088c09081e90615088e3338de083f718dc32484b905260f341dd84fb04ca0c2c240800503f5081e0cc808a83f70a4c1e483cd03b6064600189de82330cf405d86370c9212e40bc817d01ca006435584ff0f1a1eac1498119021a12040028003000206ac0fd89590f2504663c6833d017618dc32484b900321aac27f817902fa039432287ab08520a4c31f808b007611ec0cc81fb03221b7c08c41fb87860f34118820703f6111435842078d26194c10386bb0c5106660bf817b080e2a9c4ee803d177d04e6001813880731b843f24019867a0eec1e1829301121e9c1a887170a0e0d3434d87ab017619140bf81790c9218fc1e6817d0852006407286eb0072001400081ab000650b40f889450a7900661e1808905260eec3d3834d067a0d443f480bb0c6e19241e68019282a12fc3c6871704a650b40d78199144d006619e80bb0f560434324864508520f0c044829307761e9c1a687e90c6e05e40be84b90eca0394111817f02f6192431f81ab03d2022c01d840708f600641c58cfc8fd30a4c1e4817f02f20eec0be86a71c591eae00887348f4f05e40bd81228f2713ec4ef479187860eec3c9834e8e6b02a439a478d85261eba39ac6711b751c9628789d48dd70f240bf83cd02fa1cd219ec0b106791a8e375817902f60f0c1dd86a28dd718dc3f444b781763b42218c63702f205ec31f8089024216fa209c45d047222da1e5ccff0156347218ec17f02f20c741e584130086262403389a6882705fc0bc817b12f6019c4ba43cb82f205ec0208063007e296a18ec3cb007e0c721e5c17f02f626c40218980871705fc0bc89dd1612018c63a401982fe05f45af8a3d0032277206cc0d90e620462086c10d13863a8a08cc3cb023213ec109c00f13bd046611483cb02f205ec1dd82130242048c0cf81190f550cf677a86651dd10c2e322864908620434111c9910cce36020cdc6450c6e05e40be94dc832f2e0c71a410f9b42029c6e9410d93863ab42098d1281e338c470e8e3d032e391a06cc19b0c8a18dc0bf817902fa088c07880790a1a1bac06c80e7021e157a06cc22302fe05e407880790a1a1bac2428233021a066c1e4817b07860f341dd8229040e084c0908123062e16349f480d8848719d472c4229845a13ec35942078e2e0c2a087c71b061503c6078810d9c62066c33a8ebe81e303c40cd86370c9212e41dd820707960434087800b1a5a116c0098d78821f0f2c0cd83bb040e18dc32484b901e204340fb82290b1a29f418b810f02f205ec090422982f205ec09183cb021f35b400780a71ad504360fb817f02f604342458e2b1dba08e443b93cb045225ec121810f0879090e0058d4b08b6004c75142299dba21dc9e58239091605e40bd806314ba043c21e803f0016352a087c58d02f205ec08781231ba504360fb817902f6090c18e838b279a0cf418b8239021a08a21c5c31d001600fc6a586671aa50c760bc817b152a0184532424382fe271c11c823b8eca38aa114c1211b8503c60cd80f08447066c07883cb063a088c31b8649033612dc28683cd077609840fb817f02f6090c39282291d9639046c28d5b091608e43c642298e4a0f341dd826102fe05ec114838b1ae634b411d878d952a00fc4e3438b879a0eec130817f02f60e2c54a89c7007e12465a58d3c848718dc32484b702f605f475f8e311dbe35f42488243152a28b405b800f1b490c761e683cb07860c72392cbf91af6263476546c19ca63ae46b78eb088f31c5c1e7422d8c6e0f0c31f83bb08f1066e3d783cb001e066c0bc83c3079a05f405d80e5001608b43608db301563bba360c6590c6e18fc58786c10b7a0a8404446c18d1654a2359c637078618fc1dd834f0b7a02222ccc17f02f212cc03d42138c6e0f0c31f83bb042513ee0bc817b07860eec43886a288f30d4c2e180888883397c0578dc68337066c1e5800f079a0eec36a826102fe05e403c8d6b0176286a1e7c68d2a510c2e1e583c3079a54a4329822d0cbe22c20cdc6370c921b5402f84bd079a0eec13080bb0f5e066c1e78441061611e41a4866f1c6238d42cb8e4a88f319bc7188e350b32370a220c6370c7e16fc1a485bc879f18dc31f8089126a16f20cdc19b07950e2e1e483c3079a0eec1c543cb87860f34113800d03f50e2e11f82431c3d0c2e0bf817913920f2a114c489091e35ea0fdc3cd0786089c3c8800900020c2c0fd803b045207dc32286490c7e10cc04589c30716110420b8d0919fe11e415582b71a4e0f3c05d853488f300240008cff02f205ec0c6885b276e079418b87a68883270c6d680ab01763ba21e7c7450d66194a185c1fb079a0f0c113803b045219141e4817b0c9218fc0be86550ede000400481db086614f416d808b0616382c7818d1f1b5a0adc28c8a31003e0f3a185c3c907860b6c0bd817d082e34246938cff06160adc6118689079d0e2e73384171a190c2e28c8cff0382105c5a4872516d10b460578e3483f70f341e1822703ee00246ce817902f607ec09180a71b9d07ee6ce8ea71ca618dc0bf817902f618fc2c680a71b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc1e483c31c3e1664121411582f202dc0bf807881df022418b817f02f205ec5a08ac714e6267401f810b279a375a05bc1fb01e203640338089062e00641e4817902f60f341dd817d02ae03bc6bb8cfd1ae235d439881fd04be07446b981e5036e21bc5a08ac714e6285459a88570bf604542e88237016e04cc0c240ef82ae03c40fd80d900ce0f240bf817902de05ec1e183cd077605f4103825f03a2066c6788e1f1a1a37ec0db8085134a25dc4b28987133e26742e88363021617ec1358241011a057407794ac83370f3407883c902ae081c0e883bb04be066c0fd80d900ce022418b817f042637e46848239010a0c744cf421382fe05e40bd81fd03ca21bc42b82131a1608e44d38acd14fe00fc3eb421383fa05fc1d29461047238e2103c15701e2019c044831700321cc47278dff1a2207f40f2886f10ae51847454157800e055a0cdc1fb00323a043988e310cd23b620abc03b01e207ec06c806701120c5c0bf86490c7e0f341dd847b04461cc412f8157033608a42428227040e39747188d1b0426381a103c45b040d089e0bf8e531c4e344c700821384720e92103c3cd079207440bf82071bf234246fd8239010a2712103c3c902fe0f0c1e683bb040e387c68681b7010a268a103c1fd2799066e1e683c903a218fc324803b08f6036467e8d711ae635d46be8d7903fa06dc22d8b3c82af0f341dd82230e62097c31f864903f600ec23d80f101b2019c044831702fe05e40bd819b1ae235d46be8d7903fa2ca422d89af171221b49e6812302ad066e0be817903f6039c11183cd07761cc412f863f0c9200ec23d80d90c6e08a425c83fb0dd503c6033808902f205ec1e183bb01e21cc410940f1800a05e40bd80670246004c0fd80d900ce0224322863707920f0c324863f079a0eec1a6822d001e1c64113843303b20b240d1800b0a7a1934a1386590a0e081c3e6830b03361e541ff87e7090a1b542cc80f10fda0f2c1c58ed9082e3a9a1c5c6c10882105c2098efa861735346b18d3f1ade355a113c3c300ce02241dd834d02f205f4441412d9b4204b46a541fb80ce0224111817902fa0394150829b01ce14fc1e683bb03f61cc412f86450c6e05ec1e1812306a61a642278451090a089c252855f1796142c1f5830b001e1d0c0018b471b62043439c838b1c56280c713438b82fe05e418e867513422d0c56480611af50c760db81bf1c150c2e1f586450792192431f853d0ee22fac375810d011600ec24180150f6a3452113c06701120eec1e1817902f6088c09183530d32113c228817d01ca0a8439881fb0c6e192431f84bf0fce02ec3ca86530d860fb42418009063a0cf43398ef48447019c044817902f60f0c1dd821382460d320fdc067011205fc0bc817b07860f341dd807900f612b4130873102462b52033c17f02f20f341dd81fb0e62084c0338079161601ea0cbc0a71a5d019e0fd873100ce02ec3b2822280cf05f40bc830b079a0eec0fd873104be19141e4817b078618fc0be8067000e001400180010a6a089c18e84071cbe35fc6a88da91c1208e40fe8b8d143a030453f40b3951200fc4d9406783f6191431b86ab0abe084c39883c9078618fc1e683bb00ce0034004800b0a6a065c1e683c903a20eec12f83cb0716101c6d48e09036e02cc11c8d7e816705ec0be8b45142e030453a406783f61cc410986450c6e1aac2af8067079a0eec12f838b0166218a1c5c637077639cc72f80af1b8e16ec3f1866b1cda1a5425286f6816705e40fd83cd07761cc412f817f02f60f0c059831702420e2c057833d1ada003c11c82271b7e34d41d2c08503fa269a1c5c3c902fe05e40bd83c3079a0eec6bf8d511bbe08e4042897b0212262a059c17902fa039400c83c902fe05ec1e183cd07760e2c6bf8d51047202144b4897b131627042e289cb016e041c0598607071e21340ae438b8b1a05e40bd83a5015e101c14d82cb001e00440908d351b9e36fc6f6838b2a5d0e962c68407074a19cc6b14407815619cc6dd43a582f605f400780db0a1613dc1c586731c290e2e46e885703fa52da033c3cd0776097c0bf8179078638d47238d731c3a34f468580850156364c00782271bf207f44d389890cd6019c72084a513610cf605580af1b150c761e483c3079a0eec0cb423b9a9e02bc69a422982fe05e40bd831d132608a45c4803d152508a603080651625084e0fd863702f205ec31f82130b7e51dc2de4213817607ec398823b017619d410942239c56084e3398ed083f704e400c81fb0446084c73d801304510c2e29f80e6845307ec11186b30032084c73d8e8101b2393c2c68dff001a10c46a183170f161e440fe89e314fa3a3c22986570da1088e2db85bb0d45084e00c8e4f0b1a3a040fd82131a86116c21e88cb11be18fc32483d508f603640bc817b0d56048427d82290a7e0c5c3c587911d0a54bc59489e31d2e37fc747865d0da1084e2c6817f02f205ec1e183bb024213ec1a78e85001216ec6cd80d91d02144402e8453278907ee00c8dcb0272054a08cc6450c920fcc08c4139803202ec09bce7f0ce23a6a08cc42b026d006619e8019017612dc3328ec48033192432287ab067a02ec2148019052618dc0bf817907860f340be86ab0f1a039427f81190d4e252c03d807909f616d45e484470356194c240810d0116081c01d819f044d) (ReplayFast.packedGroup 6 0x19a4337921c86ab02c48f2434d8daa1f6a19ecfd10a1e3f52185c16302410bee2fb84c511e10bd605182f385e601cc03a8acc85e72b5c0388b8a8327158432081750a7e064c05f80c1173a2e445cc8b9f0bea04442c087f10c5a2e844249485060604f401d82f301ed064e2b0864105ea0bec00b819317da0c2c3f880a3014a00ec48c86010bfa2b640398bda8327005c2b0864102ea17d419e890f0c5a00ec42480a51176064c4d5433d81da1fc45db8bf30222160406d81271b190bee2b08175067a17d417d862d0fe20ebc5db81110ea10bee4249485117603e417d8b90867b15843188175176a2e745e18bed05f61fc43a880f9020a042441c948510ba201c3cf816d17b6017c03989b7063b09ec04a42f58ac205d43f7830305ea03e4a4e94b1127223e42fa8bc317da1a0c13985490f950bd63f7875d0a7e1584320801705e600ec48c890f0c0217f456c830b17b601cc05142f3802e029417982f5061617442fa831d0e0602fc5c9801b13510c765e3801b13750c2e5e1801b136d0bd617a8bc509ae26b217ac01b09a626e2179cbc1003626d2174c3c1078e0b5216cc5b929022f6449e42d78c16100a168c16301cd0b3e206848b10f50b260fe818c8543116c21d429f866629820e7c0fb01cd07360e681cf026109ae34c883a84c30aa4152899b06d204c2096c64f025a4eca00cc0191575091e00c873e84870064123424180322f9211dc019175508de00c863c845b0064529422980321dda113c01917a5088e00c8ba6843f006454c421380322fd2103c019163107ee00c8b2a83db006425041d9803218920e8c01910c106f600c821e83770064231419b80322aa20ccc0191095065e00c838c832300643fa418580321ea20bfc0190f0105f600c89f882f700643ba417980321dfa029c01900a5014600c805082df0064174416980320d5a0acc01906a9055e00c82f482a70064a31413980320bca09bc01905b104ce00c82d682630064167412f8a1e4f12096c55b02330064201860b141a14143158832822b05a4a1e410f82c62dfc086c0e70612040a085c4231b0d041e0c680f19516527a077c48917f90366236868f0d9102ee2cb843c816f07f43fe8a6281171b9c366408984a6256203fc6551ca1019e467843a803f1c641a382a88033036403f80190e62019c395817f02f605f40448dc30116007400f80b712c202ec0788e2b0e8e103469e800d1c4d022e00c873100ce1cac0448dc3002e01fc1e483cd011603ba078c07f00321cc405d80111c561034713408b80321cc4033872b0112370c00780a71b250226044801900ce1cac1c34089802e01fc04480bb016e022c00c873107920f340ec40b780fe019c00c872b0c6e05fc0bc817b0c7e05f400e801f12c2258c085810912e21c244b5408980fe019c00c863702fe05e40bd817d01e2041c00e81bd003e06fc0dd896112c604244b58bb112e6181c1c780891c0a002c007812c81131fac03f816f081a1044207810d016e02246ce410d826204bc450410780320f3439883c9002e041c0e8800f0cea1d02083c08b00fd03c603f81b7079a006439883c9002e0604077c1d1011705e40bd817d0116006c50081071411022e0bf817902f6043a03fc0f100120f3400c87310792036400b80f1001e074403f817f02f205ec04580ef021a352c7158e05010a06dc087c977020e261a086c0bb01de04340578ef4821b006405d80ef0e6219cc16840ef80321cc4033872b070e370a045c07f00ce006439580ef1ba6022c6b640ef879a006439883c901b2005c078800f03a201fc322817902f61924077808b1c5638140db801108560562077c07f1af602ec07740f180fe0064033872b021e006403380bb0e5614cc033801901761cac053833d1b51036603f80d91a2e01fc00c80670e56374c001874081b302ec07880030032019c39580d881e300640788066811705e40be801901ca039c05d806702fe192431f850d00f20fec04583ab08620a840f481ed0332194c1f6847a81e31cac68280af1a3902de00780111c0102260088dac80ff006439887648033006409b8089003201fc2528e930cd63a6a03fc01900fe39ec0338089146e0f941ff407f80323a6c03380890d3a28dc03f81f10f5e094c3358e928113006404480b71cfe350c000800d1a22046473d40b78032019c0448d430176002414f89de8113006403380891b9604e414f4089811218dc31f8105027216fa044c0190f4e372c04480bb02a502260bc8019016e388c0bf80670d4e35dc3d38dcb1d0218dc3248e7f0972122c04480850322344205bc1a50f5d02260bf817902f626044ca810b13ed019e00c8067011202dc5ff8d4281df02bc6bf40b781de02dc398808909221914324800d0856043404540ef82f205ec0338123011202ec11d800901b30f241e183cd07760cf46ef80a71b5102de0bc817b00ce048c04480030002065c69a408983f6019c04486450c6e05fc0bc83c30c7e0f341dd817d016e039c07287a7069a08b439882a101b2143403c89fd04c21a4c2cc87950abe2f2c0018737000e14f206cc8670266045411980f100ce022418b80d91bf207f40f3886f10ae518471c40d982660f341dd811504c203c41e481d102f207ec05b80f101b2019c0bd81230a1a166433a84851c0a07f40db80ee82670f341dd811504c2)) (q (ReplayFast.packedGroup 6 0x15842c2857908a22e845cd8303006a005c052803b027e024e42194b1113100d618187ef0ea22d3c082810900760c0456780a500e200d45c38b3706fe09b404940bd86ea0de40198a1f006e0dec540836f06b20f040998117129a029402f8017006a2cdc17f8227016a02f405f422797222a040aa8751027615a441f8b9b275a12320aac10902222b3c3078b9c817b0de41ba83c1022e029401a8b37002e253401b81330066287c1bd83bf02aa089c29e83e108462e543b78ba10fde15d42448729017a13142678b97173e12d433e40bd966e0bfc2f98a8102e602f2244c4ed0be60dec1bc8375150205cc1b78b9107821f14a2687730b622e7c5ce84cf02223b9a113c37506de00dc1bd837915022e441df835907820ed43db87bf0e661cbc1138ba082ab0bfc01b81330be60de41ba83c10a6a51441f0871f0f7e1ccc5ca944d17422e7c3f786850aea133c0ba8154822f000408b415d8702057208bc03706ea0de41bd836f077e0d641e080a30012017c0998a81001a013c21584a1172a18543048557091a045c29a884d281a1222250caeb085512362f98b910c2a18245678117067b0e040af4033877e0f042c38032806f0dec1bc837515020dbc5c883bf06b20f041da862f0c7217b43de85e90f821f0c2f18b95173a04442448843108a5034a588807091a00dc19e8033806602940048102867b2e445408b9d02222e645ca80db143e0cf405280a3001a049c865842b21aa116486784a708950cf600b8035107a2cda01bca81172a12345c88b9d02222e640b9805d135200fc268803701b6287c7da8fcf1a6215bc3bd889f174a16442ca87e51f8a3f0c34a8202806f2e445408b9d02222e6401b81030022049c2158fd9067a09de2ad8502806f005c01b809704ee2cda246c0b5017e040c246801700662cdc4d4803f09a209dc04b4489827a04ec01f80b5017e26a4019810288a315fc2c380be81ef0de41ba8169011a2e5c1b78b9107020dec54081090782172431185d70bb617445cc8b95173a182c09985830afe287c5c9830302ba213ca5880f7002e006c4d4804f014905a61bc836f06ea2e441c0837b150204241da86330c8211442ed85d1172a2e740b484e509c613645c989a9173e2e5c341806302be21443698ac10daa1b645d287830fc91146261837906de0dd45c8837b150204243f78173018a05c49d6889d0ae22e4c2708489172903163f78173173215b4250408d86f20dbc1ba8b9107020dec54081090fde05cc1ac83c108a22e6c062808d107e50344a993ad11de057c02f80631352028c00b84b7173215b441a889f143e131c0198b92896f0de41b7837517220e041bd8a810212088c1208b9d0c262e940b0c77b0fb6123c2d140c586ea0de42288b9b06f62a042eb84b70aee2e62046c37506f20dbc5c8838106f62a0408487ef02e60d6409d808d173215b40b880c502c226a2046c37506f211445cd836f17220e041bd8a8102120efc1ac85e90aee09042ac808c89931af4385445186f20dbc1ba8b9107020dec54081090fde05cc1e0856702ba4eb426b889d0992131422844d786ea0de41bd8a8106de2e44084838102ba213c4768567076a175c2e88b99173a12dc318857f17260fd42a7874b174a12e63c187e2896f0de41ba837b150217445ce85c902660de41b7837517220e041bd8a81021218243068b9b174a159c3a584b70fba151c4ae44b786f20dbc1ba837b15021fbc0b983c10daa1b645cf870b0d7a2e542ed84c5094322749d68170844f04cc2f984a1159e04241c0815d109e214c476895d09722e5c25b84ed0ab22e6c28485670a9a089c3a58ba4897317cc30b860b0c222e945ce8b9b0ef61d2c3ec44b7826617cc0ae885312ba02342e88b9d0446089c5cd8ba50e961f7436a86d90e162e7a046c15d109a50349d687ef02e6023409e80b50a6a12dc44e85710aea2e4c50f83e102062e54019803f135112de26384c517260f845ca44a182d6059c307861b0c2a0c045ce8ba517361dec3a591d289231ccc3b7448986f20dbc1ba8b9107020574426940d275a130c1bd8a8102e60d642ed813d007e26a427584e9173e2e4c3f8889d090315c42b98ba108c7287c3998314860304240888acf173a183c0b640c586b22134a06813d0076202c9d6837906ea031428580bf016a0efc1e08301004a040a228cb95088f2e7c35e94e6860319042c485870afa02945d08b93173600c43f78b370f3e0c045cb8d21146a09b45c3417197220e04084815c8183133444f940d027a00ec01f80a1135102fe05f8a1f01822e6205fc0c5017e2892030c06104de02520b0c1710996018c0b04441820604cc184861101d50586302816088631d5c3ec417582ea15d448044298446177c27c84e3089a16f218ec4d70639104e2148413253a08147fb4429a4063f7c10091e2882707fc0fe901e80330bb400c405384a61a5c0fa86470722014a208ca5104ea16ec1a58592881f2ebc098833f0459101e26f8be887db0f041da81f303de1a5c133421f93d2156c0e884a70946140c43e821e87d7436c0df90e2879b06e479e43cb8cce4af21e4c49f02650f0e5f0816c877743748f643afa1ca08047db43ab81624ac21d2c0b122090e3e3349116871b02a48a2438b815204ea1c3c387055e0adc9794387a29e0ac488b436383ca21bc42b93dc86af) (q (ReplayFast.packedGroup 6 0x17fc47c8919296200ec0798017003602944d44073811a0de41ba803317260dec540836f17220d641e085ed0bd2178c5ca8b99173a15ac03940c186f20dd40198b930ae200d4046837b15020dbc5c883590782030409985ed0bc62e540398b9c81830de41ba80b906de2e441c18033172615c401b8b9f09a602341bd8a8102e60d641e083b50c7202f45cd857d143e02fc06086030c0e2e5c56780e3171e1d343b4811304f609c449889a9170e503403a808f02750306181817311f2063c48c94b104f600ec07c89a9002e029205ec5ff0e9624044ae89390fb21d8c3b9871f0f8902e61bc837500662e4c01b8b9f09a600d42f4824102662e6c2c185ff0e960fa450f40a18daa0de41ba8033172600dc5cf84d3006a02341bd8a8106de2e441df8359078204cc2f685e9172a2e641eb856b00e62e943768b87029a246c3d688951176107405a80bf002e040a04acb990ac22e445408b9d02222e4c5cf84d302e6287c05f819311762e6c422940d0af61b4c44f8ba1158205342fd88351352005c17a409386f20dd40198b93006e2e7c269803506f62a041b7835907820ed41208b9b0b06064c50f4061973215ac2698173022217dc480862d1236212444d8ac1117604f459b89a9017e00ec0188be8806f0de41ba8037174a00d41e083b5289a1eec3f1403786f20dd41e08037017a2e5201bc035012604cc1bc837500c22e840198b9306f62a041e08453012a181c2ff8acf173609042be8b99017e036c1eb80e3171e1d34893803707e102561bc837500662e4c266803506de2e441c18061174215c4046837b150205cc44e8953012a1b54a07874b0e9a2e6c5c78241018a038c567409587821c32039c4cd02e604443bd82fb0bf203045cb862d00be2124405833d027a2b3c01f80731351024e1bc836f06ea2e441c18033172601845d08571011a0dec5408173078217b43e185e3172a1c2c5ce84cd0daa1dec2fc8e88811b0dd41bc87f10fde2e7c5d0806187820efca2687bf0ed900de35b944c806b0de41ba803317260dec540836f17220d641e0862f0c62055401a8b95011a00dc3f887eb173e2e9430d81530c1a2e5c5ce8125086e37645a88448806f13340aa85f302e60304316805f10160cf4567860f0c3618645ce8ba5172e1dec478403586ea0de41b78b9106f62a040aa86310be618bc0198b9302e60d641e08035135200dc567838100c2257c04680930c5a131c2698b97173e054c30586bd174a2e74385877b0699024e1ba837906de2e441bd8a8102aa18c43178b930fd62e940a9860d0c262e5c0928b9b07ea0ff46ea408d8c620de41ba83bf0ad615c45cc806389222e82030c35907822124405813d067a00ec02f80a0806f05540b9860f0c36186430a8b9d174a2e5c5cd877b0fd60e0c3cf889310920e2c194403586ea0de41b78b9106f62a040aa85f300662e4c0b983bf06b2135401a8037143e15cc0308acf0c1e186c30c8615173a2e945cb8b9b0ef61fac1c183f511f2240445e895d083619943ec40618c6217cc317838100c2018c5cb8153174a1fac40b406182be21449d68807113a0ec404a403786b20dec1bc837515020dbc5c8803317260efc01a84d50be605cc1e08061159e05c401b811710a101862f9860f0c36185406e8b9d174a2e6c5c7877b0fd60e0c2b28c9b086100de26a86310be618bc0b9806302e22e5c9d681530c222e945cd87eb0aca227201acb911502055431885f3002e006c50f8103016a024c09d403386f60de41ba8a8106de2e441df8359006e00cc4d480350266055409f813b027a02d401d803f172a018400b8103017e0f844cc87bf090501861ac837506f20dbc5c8837b150200dc01989a9006a04cc0aa813f027604f401f8b95018617cc1e0808d174a186c0a98acf172e0e040af84cb10a2201c18e8061173e2e1c37284c8811b0d641ba837906de2e441bd8a8102e600dc01989a9006a04cc0aa813f027604f401f8b95018617cc3f581590c1e182c0cc8acf172e2e6c05c808d09964eb45d0889d0ac615a42318b9882b30d641ba837906de2e441bd8a81006e00cc4d480350266055409f813b027a00fc5ca80c3007617cc5ce877b02b216842d1815d086a2e6c4738da30c2a1efc3dd8b99024a144c8e8415986f20dbc1ba8b9107060f0447a88c107c6257418e87db173e1b5426440c3807604cc2f980c3159e183c30d8615173a2e945cd83830ef6057447a889301520ca2061c1330be60e040318b9702b2054c3058b9b174a2e743bd80c302bb16842d184ef086a368c5cc413f97222a0409981550be6024e41f8953275a23bc049813f02ba2b3a09fc5f30c1e186c30c8b9d174a2e5c1c18160812720fc47793ad12a621245c88a8102aa17cc0b9848d17360cf4567860f0c3618645ce8ba5172e1fac1c1877b0fb2132c2d085410c5900d61ba8379006626a41bd8a8106de2e441ac83c1076a15842c2858708a22e8450f83030126017c01a8b4f01f200fc41c8b95022f201c18e8b9f017b1af4a264093811e0f9c09d408f820a0c0201ac37506f2161c50f858517420c0c2bc8b9b06f62a04228863106de2e441ac8035007e023c5ca8093027622ec0828b9d0e0617f42ff8b97174a1e0c5e440358b0e287c2c28ba1060611442b088b480670dec1bc837515020dbc5c8835907820ed40198a1f017a) (ReplayFast.packedGroup 6 0x2e64320856d0ee22e8201bc03306f20dd401b8b9f09ce2e4c240837b06f20dd45408033006e2e7c2718b950bb613745cb84eb1352139c5c98633098605cc1ac83b500e602d442088451092201c046862d0f3e180c2fb8b9b174a2e743c18039085102361bd837906ea2a040198037173e138c5ca84eb135200fc2738b9309861fbc1d88ba1012e1ccc0f5801d166d01ce1bd837906ea2a040198037173e138c5ca85db09d626a401f84dd172e01742738b930c82130c0b9836f17220efc1ac83b500c201c446b807311860f5420c8461090e18b40038cf880e70ed41ac837506f20dbc5c8837b150200cc2618037173e13ac4d484e3172a00fc2ed83bf0c82139c5c9806100e213745cb863b02e6265c29a873317421fbc316879f0bee2e6c27c8b9c80e321241f1813d0122018e02f808e80c3005c00d8103143d00de1bc837500c22e74019807109b22e5c2fb84e1172613944d4836f17220dec54081110ba21fc43208633098618ec0b983b500c622ec05a8037174215c43418901113a246c4778ac10daa1b645d287e50ee61edc04685a080c70de41ba8061173a00cc03884d9172e17dc2708b9306f62a042e887f10c82130c0b983bf281a227c2b8806280e30de41b7837517220dec5408061173a04442e8803309860d645ca80710bea17dc2fd8b9b172e2b3c26f84db13522e4c01f827b027a211440380df012e006c50f407186f20dd45ca836f17220dec5408061173a04442e887f10066130c0b98359006e2e840b48acf00e226a401f8093027a50fc5cd4071876a0dd41bc836f17220dec5408033098618cc32087f100c22e740b48acf00e601c45d281110ba218ec0b984e909be2e4c5cb85710d0610dc480889d05f6246c4778773026a167c3f28b8709da1ba439b853681271fc40b9803f027a503444f80df0aea287a039c5d102e602d445d940d113e159c2ba807280e30de41ba8061173a00cc32083bf00e2018a046c4ed0a6d01c62fc837906de0dd45c8877b07060dec54085d10fe200cc261817302d22b3c038895d120205d42b38073943e037c5cd40718fb21d2c3a68093173501863f8850b0066190431d837b06f20dd4540836f17221e842c68037174201843b987bb0f6e1e0c5d2838300e62e542ed8071173613e429b80b5011a180c5cb84df09b626a402e8b93007e1a0c81f902f0e5a0bf427b408d86f20dbc1ba8b91070600cc1bd8a8106b205a4567808d0fb21d34049c0e3171d02362ed84c302e6255c4ae940d120221042b889a909d22e4a039c4c309ca138426c89a917262e5c13d86830c06256a030c37906ea00dc5d0803300c213845c9868309ca26a413d84d9172e18cc261837b150205cc1b78b9106b20ed43f18ba50706180c36c816928162b3c17b830300e62e3a030c37906ea00dc5d080330c6618ec1bd8a81076a2e542ed8061011a13e42de87e3174a024c30f857502d2287c04ac0df159d024e21a84f906f60de41ba8a81172a176c3f880330c8218cc26181730abe0fcc24c8b970c061b6424a408d8f7e0de41ba8ba1006618cc1da8b9b00e21f8c5d2407381ba287a038c5670fe200cc261863b06f60de41ba8a8102e60dbc5c883830e9617fc05e888b0d061b645c984db172d01861bd837906ea2a045ca85db006e2e843f886f9006618cc261863b02e60dbc5c883bf06b20f041da87c50d3e1f8c5d283830f622cdc03086cd0d221a2c34785bd09f22e6c2b3874b0bfe05a44458acf0db21b6c5cb8b8700ee0992030c6590cae076c0018996806f00cc32083bf092100d626c8b9680670dd41bc837b15020efc01985d7173200d45d08581092100d61bc836f06ea00d45d2837b150200cc2e88b9d0bae2e6411185db172a189c30e85c906b20f041da80f7159e183c099857f0b06287c223830317262e6c3a58b9107061a0c1398769125e09ec138895313522e1ca0780710daa1b641328b97080209a201ac033076a0de41ba837b150217445ce860d097100ce1bd837906ea2a041b78b91077e0d641da8033172600d40468037173e01cc5d2809302661ef42f487c10bc61f943b78b9d0daa2e8434180a100c22e5a049c37906ea01cc5d28033172600dc5cf84d3006a0dec540836f06b20f041da80930af616245cd8a1f0972064a049c37906ea024c5cc856100e62e940198b93006e2e7c2698035011a0dec5408173076a0254316889d109223bc0608b9b0fc60dec1bc837515020dbc5c887730f062e740888bdc81830dec1bc837515020dbc5c883b50afa02fc45d80b98fc61e0c5ce409586f20dd40398ba5006a0ed4232837906ea00cc5c98037173e2e84341809300e62e9401a808d06f60dbc1ac83c1076a02e45cd857d0fc61e0c5ce85f7012902e61bc837517262e84341837b150205cc1ac83b50a7e17d42fe86010b162e745cb8acf0f061f943768b8704e20e1406e8b8e81270de41ba8073174a00d41da84b9012501ce1bc8375006e2e7c01a8033172601cc09980c10b022e8434180b8818300d403981330ac20de41ba8033172600dc5cf84d3011a0dec540836f06b20f040618ba10d06030434f87bb018a17fc5cd857d143e02fc06d91530fa61f5408985310df9031634f817307820ed448080c50e46246c4d486fd11e61b5436c8b87172e0bcc51a8ce304c9030e2b081730af616245cd8a1f017e)))) (q (q (ReplayFast.packedGroup 6 0x2b405880a1017e008c32e871f01da29c4001811d1eae04f41ed88a910360024537949f008e4194041816305a2030c03d80fd0c1616ac24e8132827b117c0048fe081db0314050865b01da04e605886632622199c0e892fc81db028405f80c5015a02c401181110006002408e81351442117c076413581623cac22f891707b652240da81b911520a5c7af93b703ca198c0d78f6304a63e3a08ec40b01f1046608880ad0162028405f80c50046197432d919b236a45a40048fd508be28840018f4e822302b405880a1017e0314011865d022248440048205205d044606280b10142197408881178cc6199c089d21503a247fa088c0ad0162028405f80c50046081406280b1014202fc00480ed8cc640cc0e886672035008e32e86550e3e29a4909937b236e000c011800903ee1c7c534865526f63e3420b865d24260704326903103fa4ab43d981f101da0f6c45388110cd22dc49358a29215103b62298043008211342278a35023e04744bb8abd01d5008e0018f8d082e0704a3088591022008401180ed05a242a40048085206103160508655016203149af937b0e3e29a405f80092062116ca618667267d031605f80a10cba196c05880c523ea4c349838111040a00248064111815a02c48cd8009201a1174089885f121604440c44113903a4f2c024843b087a04ac242858d28ea100ca0c908e818b02fc05080b1018a116422f80f7801240a2062c0bf0142197405880c501f20f6c45488af11fe4f9c07b94c326ba482c0049029040a245c088c67b0d5903de32e91ff267a03dca3082050213002480d40f9880a100499e841701ef000c7be40c5817e028405880c5081a102c079c0031f15031605083db1152232407980c5087503ce05880df8cce4d72062c3db1152232405f80a1016202b421e848b0b1a199c8da90a701870b440639474817f028432a865b015202c489f9141224202fc89c8459298602e205fc0b1015202fa060c663228502fe331914303a202e6333912a814300d432a871f015202b40508a970172199c89740a18c9e142401a865b014216dc05f91230172199c88f40bf8c9e141428585090b1a00d49e380b9017b44ec33391288173193c08c85088143193c01a850921a6199c08c90cc8133026411d8bca812b0aa41518651027207ca049c2a70c860142048c719290208a429d408f8bba0d9c09e408d876a0f0413240738c1612f2038c7c706f227ea031c2af056645ba030c52500c6140c31d863907f60184292897e80c725fc1f84061999e0fc201fc579026500e61c88184806f2a0c13a822a806b1c4c297850480670a3448e401b86f20dd41bd83bf150205cc01984c30c8200dc5cc85d70072006c4d484eb09d2137c2728b9f17262e5c5ca87f107ae00d405a80bf0206023400b803111f62cdc2ea8687083900d61bc83750066006c4d484e9172600dc5cc84e5172a0f5c2758b9f0fe2137c1ac83bf06de2e441bd8a810072175c31984c30c7605cc01a862d11f22124472813b1176146c0828b9d09da16fc2e08789089900d61bc83750066006c4d484df172e18cc031401b806e00cc1ba837906f62a041b78b91077e0d641da80710036188401a8b9309c2136c2738b95172e2e7c01f88410c0617f42fb827b108a2e945cd8b9d100e1e0c2a18545088a2e8402f8b8f05ee023c1be8914806b0ed41ac83bf06f60dd41bc836f172200cc01b807100362a0401c8b990bae130c31d8035011e04ec421884511ca234c3698061173e09ec0398b9709b22e5401f83d70ba6146c28f84610d3e1c7c2c787c5173a1e0c33c8ba50dae1c02039c0330c660dd41bc8063876a180c2fb80b9174901861ac837b06f20dd454080371732175c1b7803300e20ed45c88035011e04ec42288d3108623941df801b007213742718b97172a180c2fb803f07ae2e945ce85d30a3e1e0c34f871f129d00d61da8359077e0dec1ba837906de2e44019803700e2006c3108633098618ec540817300be00d45cb86030bfa17dc5d28b9b173a1e0c2a184450fca2e845c786d505ee0df40308b9f09c61b945ca8a9d170e00fc2e1826f020a2452030c27b0d06502a01ac4d909ba2e545cf803f0cfe210200dca8100722e642eb8633098618ec0b9801b01b601845cf87f112322274316803f280221245ca813b117613840828109011e2e745c98acf00be037ca2c8b9b086a00d41fa849680c3020c5408b990bae130c27384e317262e5402e83d7007e24640088d4680372a0401c8b990bae19040318103143e01843f88d01173e006c2738b9280c319042618173123218b401f8849172a04ec270808f1726017c03083ac80c72a045cc85d7098605cc00b8073173e1fc447d862d100e212418e8063027501ce0418b991502139c2718b93000e2e5402e83d7007e3efa038c083076a0d641df8b91150200e45cc85d70c82130c0b980b5017e040c00b8073173e139c26e84e31726001c5cb8b9500ba0f5c046803f1a8e01c43164073817e0efc32080b50206005c1da8359172200e45cc85d7098605cc3f88073007e2e5427084d917262e5c046889d11f64eb447585d502e22b3c06f8b9b07ea1064288854a811b17f43028095173501ce13d87f11732175c31984c30c7605cc03880970c5a20a4a06813d020a0424088808f159e2e7406f8b9b28b217f424e8b968073) (ReplayFast.packedGroup 6 0x140cf847d225e44b421687a5082e01c40c19136852b04b417d80bf0cce0a5217ec67121cd0a561ea864f0c9a438ca948005033e11f48a58f47085a1e94206915300e2060e3d18c7a8223057c14a80b9025a008c05480b1015a0a4c15882ad0222060c17dd133032b19c48ae418388b604b432780030306141c2c6843d118a4f5c42b88a5008e06241ed801d032a09ce3388fa4830705a422d803b017e0f54327850b0a5203541ef93c51152163440d88c90a12049c091804908760ccc07183a30ba217dc3e4813b107e23bc2d0818308fa1b1434f87671751060e1e88c3882d338a42dc834b01aa049a088c64d03ee08140c181f303e20ccc08881811019044608881690cce065689980031f0105a67cd8003070d04460ee845b02224d3420683db114e22a440886751192008455193b5010a28a41d941118cce198c334935500a6498205cc023016205a405c82b126fe19949c940b98162057c0b482730172065417d80a90232044400480f8822302a4058811085f7116c17d80ed15ce19340c5818d036a06dc0fb926903620b9c955811783e607c419f8333022d06560ca80b904e605a40c0815f07aa008c058800900063cac22d82fb1ec6538442f818b0cc23e2c59f8663140a014c7c742fb88b607f457442f787820f1c16940b9817202c4159d35d0cca4d92139c0b9016209cc06f932e84e705a40c0815f004602a405882730cce44ac0f582b31efa03b422d8108856702c4139866701520aca139c0b104e64cf217ac8ad279626fc1ed4227a91206341fb873c82d302c40b480a9044d0bce191938282d302c4179865902d10bce0af8023015202c41ea8661001e0442159c003225509ee331827a84df43c40048fec8447117c11140b9816202e4139933d04de09ee335938084e719c49c04271864602da137c1d126f9089e908800f227d088e10294888173057c05480b10446199c11380b884d3155455b42278cc619941348003044e07040c5885910224d14326883b001207448198b71215509a689581d12285089e7be81d11f1d03b620b81c115f902e633380b9016203b2060c5bb128d02e605480b10182003c05c40c1815202c40e8800f0181088e01180a90162199c33186650446003c8a3422383d607449c682b1242907ae8ff82b1268505d68a280031f2102fe32785b7017e14220afc15f02ea07ac11186570239088e333817483d705340bac1eb02ea07ac058818e83d7057c05480b10cae07ac008914083d7195c0b8c12d0227044c9a4415f815205c40af8195025a066689686652269065605481938162044489f415f8022057a0c2d3510cca4d6a0b8c15f0152004409cc6670271046608c913e82bf057c0c0817082bf02c40af8185031f4c343329314830b057c0bac12d029a05760ae92fe829b199c0a641718d3e008c330415f8cbe057c0b8812d02e74804332920882e3197c0588b3082d3199490c41618cce48420afc65f02b3199c3389220826b060434f8660822f091409840a18a5a38a2011c117026a0284011865b0ab605640aec6652609045e08b81350142008c056855b0cce19948d641598cce04d208bc1350cce045c01180a1017e04d433281538ab64ce208bc135022e028401180a902a505562978e2882a7116432e86550c9a199c33286630cd2156c2ac9357226a4824931874300122f5c2c685b9204a1f8c21e82050c6a384c12992a2826b0284011855b0cb604d497f814d8ce24c7a09ac0ad026a04fe8d38671238d04d60508023017e04d4998813d8ce24dba09ac0a1015204d4297813c826b045c05080230cba19540548135027b44b409cc67122a104d622c864f0a0e163421e88c5114a4f2c7148135269e24240018f9c826b193433887610cd64804515934b2536094c5ba8646822f02840118655022e156c9a4811d8ce24e6208bc0a10046156c32a8667022719949a940bf8c9e19342db823b0a0d0286050865501624dec3329388814302a405880a1017e04463329146817f02fc0508009016203e63329036817f02fc05880ad0142031633291bc817f028432e865b016202fc8fa80c500063dd2062c0b1018a117409c9306818b0814a30885b276e217c40e949f008e423c041816300f208cc0f1866925221a9c92540bf814219740588003017e0314102811681db198c08940c588be00ec050865d0c9a02c40628f57082e0f6c454881b0cce527c8ff883b20c903160588a21026a10142058f7d07fe12943318f8e817f117c01d80a10cba02c405f80ed0cd228840628f5f1f0e04d47b18a2b081653847be40ed88be482c7ab8415082e22a4561881b11920214024843d20ca04ac2c69474818b02c43348a211ebe3e1c09a840b1efa5384103890b13d63e3a05fc0b1040a08048f286630cca19a490a820723c1028605480b1227e000c058865d242202a489f8009205e081432d930d1f1602840768405081a4cf41ff9381017e1294335937c81874f5ca4f40bf880a196c986840d267a0ffc242865d242208149ae94e10876217c462818927ae2dba050c65b023a4c32011c65b016202b405080bf018a008c08880c3261a000c7c580f901da047622f8119801240ba076c65d2422196c986800901da40ba07cc40d01f103b648b83db032a06d445488af24d2206c9db93e715b6527c9558a43214d030e06281190222)) (q (ReplayFast.packedGroup 6 0x7fc42f8877031206340f281e305f209b415882b506fe225a216c1db03aa0c1c0d944298c22184c37744238156439a20ec4ad14a1106e0558fcc875f199c9ce4395875e07f40ff8fc8823f183c1ca811f02d90e5e309839685370a6c72d839105e10fae05880ab21910f361e683fd07d5106631c864108f506e60df8f7703723d6a19dc5b30265024e1a29515012607ca0d6c5a90a52140a066c2ed02c6236407282c5019a0cec09881ad04920a2c03c40cd819a0a8a162c143065e048215fc2bf058a04c220ac5b91c5224f41a494810e7653c43cc839d0d26274a205c45b025d101e10294a087fb06dc0e090f287f702a486c41bf9ea647dc0df91d6879b3d1c1e68f3a87870f0c07343f7836e06e47b242e98346003c17443f5a1c24514158911481a70dcc06943e78e360bb41f382a48147119c0994075814601d414581ae87d31c443468b7287cf0f245ae43e389321e6a1e4c369133609fc1e443d785860cc21e8c45f040a38dc1ef43c9861a04c21e3c4db09d201ea1d9c40d07f210fc29f858d07ba142c28143b181f603921d6d47519920db40a743a1895e0f221c5c6671cc901d626f8074870b0b2c352438384b22a3a12dc25b0c6a0e740d9435f8e2e504215dc2bb00a10af638c835e849b0b9415e82a2828f058c126813102de051a126c24d013601e21c0c50906fb14141bdc403141a182c2ef8ab50265034634880d086df182c26c813286cf082c1d08130835b09240d6425f876a0f0412f435f868e0c0e153830305510d6630a861913a10d36094812306da250219fc45f121101d603a8966867b07f40f142a1891e0a82181c30509fa1ecc5038050853b0c1417883b505a50a6e14d829d1cb50bae175833905450bfe145809c827f199c33280b1268a199405480b1228e199433492710cc64e3c09f90af001240dc10392b303a2003c001936524323e4c00881fd010a4c5420b8ac2827f003c51c411388b64ea2062c0b1015a031207ec69928ad02f620081cf01ce03f42194023816202b401180bd022604b401180ad027d089e33890d8838b19ac8d5415f80f2101c04041538ce246f205ec0bd236904d633991ac8227008c05880ad017b199433391bd025a46b205cc6712279008e05480b9017e044c011812d0179008e001802280e307f43ff4023826a02e40118113017e054c09680bf0cca4cc2011c11300e202e409680bf02be008c32794ff0a0a142c09a93371ef64cec0e287a30e5a2414455847f2661071699993310cb2105c0e291fc826b02e409a811382be02a401180710226089c34f86710cce0f54330800f22a1089e33886670c9e193411395292731089e17f817108b60bd442f86750ce219b4333939d24f24884113818b03fa06d436f92bc85ff19c4333813d80124542089c0b9027a044a17ec669203904f6334812d0ce64d3a089c13d004602e4096807102be193c32680a905fa0bfca94811285ff04b417f8303033e04b40b9845b03ee0f54330812d03fa0cfc19e934f25362cfc029866b26950cf6076833c867f193457c8003022e440219ec6651f050c0e7f590ed24b6476422d80ed00063d7217fc12d033e193c17f8302863b19948964303825a217c0c6817285ff116c45693cb28610bf605c812d01520bf489a815f00461a7c1ea800f0cc10bf60af80b9004604b434f83d50152199433082fb801e44b216fc76124c504f6005813c858f19a49a7413d8152008c05c812d06020b1c16e800100e202e4096815f07aa008c054829305be04f40d8827f0012240c0f08f43226a10b489684170ebe306a16fc0b9025a02a416f800922690b1e0548023017204b4180800100e202e4096815f07aa008c32780a9052600240f08f43226a10b48968417058e1d7c607850b18361404282413d801243b2038c0b9025a008c0548071027a0bec17e82ff05620c06004913285ff04b400490de85fb3f7c158902285f704b4005819fa03a1994812413d80e204f400581718cce19c4820413d80e2008c054813d056205c4004819482e319c4824413d80e202a409e86711fc904f600482fc80e301c405c812d017e04f40b4d3310cca4ce209ec071017204d605f811d8cce04f2038c2970172057c011864f0c9a02a405880ad00e204d40b4819f04020beca9481710cce047217dc12d02b205ca0cfc19f052b199c33892bc833f04b40c1d29b0cca4a8a0b4c45b02d2116c09681830a160f7c9e288a90b1a206c46488ff009210ec095835f0ba217dca3a813b107e23bc2d0819f23c6122c82e419f8c9e1934a94822509164a7441392a08307116c327864d0a0e38a42c693c5087a231446593d7114a241c49f804907b60d7c2eb856b0276210c472851d0e4e1abc3be91e92a524b120b4c64f02d229f209ac07102be0a5c05c812d07aa008c1588135033e07f40c1419fa542199c579418388b6193c594816983ca163443b8507115a38ca088ca0f23b219a4900407182be116c01d82970172008c054811100e1015671485b90f4a0d2c02a812680e304b4038800f02d2481c338922a82d305a4007812d0c9e060c0cf850b0e4e141c2c6843d119619c449f877d2459067e007864f07be4f14454858d1192141c21d867101aa122ca3a906a830748041ea8661167e198c334920500a64762038c12d017e0f54327864d05f60a5486f8b632a52) (q (ReplayFast.packedGroup 6 0x199433591c288871a5c36f864704a61c3c22186f089f715143328562812713ac2ac85650a5215842a286650a1a464c8e480930a9a4624a348d87090a1014335811323860ef47eb40938d3e0ac415791c50126434c01a852f0aae13ea2b0c561238e14ac2b3c667235915961f385288ac7462457b91c08ac314ac2acc6710cca469a2a8c85f1112062c49482988a9f19c40e2454d8646153416e82991102221442b93b70316374423b454d836206cc0da823303164f8423b454b8316116c57345158bc62aca263c66d239909b68d091cb15ee4632062c0c5236908a622c826d115a4f2c9dc83db0be210f428a8517098e17dc773401f8452007a2a4c3170545151e32b8e508a8b19948b5428185021de22a1c6572845150633391c68a7b116ca70453ba8d2156c24f8401197e0fbc21945318ab60df2294c5290a610d1e8da80c523210a9e33891a484531c641a38229054d14de05590d28a6b465413c91828a6719948da4531a30219a48e3452d8cca02c48c9452b8e2e1402294c6730cca45f228fc0b12331146e01188be8a2703944c280e88a1b46cc33291b089f71c4c187850716ee13ea1f8c02306bd0a062ab85510cb614ac1f8828102650df6389837d1955141638d85018ab60e0227fc651070113ee2f185c2884b04cc1d0842507fd13e60e8866f22d9137685c8a3f20a90e36058838c807f182401f44d3a4c619b493f44a58c2e1f8224ec0b12379126e337918a892b48fc0579174879323541e4942e891b156c086444f82060c249f6444d95ea4f84a4c42318462080a224c9cf0405108634a844909361232104c4dd0871036632b868f01b2075c10486cc86f3127424a420986f208221f0c71b07010cee34a844d089e126c238410d821a03aa052c04f09c20f84210833b0a05013e2f085e70a05009e14584e5009e009c052447f8a12140c389899888d711bc008834c846319442834191832207c445183b904610806100903103fa484a100c20108fe3f8220fcbcf02610fc632d8713061e178c07a4281883e0fc426c879a814711ac051407f8e2601fa03dcac500f60a04a9241bf919e12920dcc1b9037e134c0e0924c89ef029c8a344f1814e445226bc45f09ad11fe10281ff1ff111c62d7847e88d311c4234813289df02b494344eb8cca467226fc665205d136e05580b1015e432226bd3f929e9135633492aa89a706dc0df44cf899e4a1a268c0b12521133e0569186899b07f4a7444af838e072409843a983fa4f9c6fb416b88b21aba047c2cb17a9010e43b886f103a22b442b804707b6007600e81888083171c401808e807b00f44c18041155500f601e804313d9020654e83a9095a1784562808102d617021eec4af07b9132e30b87e2898b1314264c6730cde411a262cff50cd63fca17ec2fd1fea19c47f542fd8cea0bf2261c1ff285112e6122832d026112d6308807a8813102401184b50cca402225ac409074e12be33286691fe90b5e2ae82d6895702ac7dc40d181a204c2222c0a91f910aa638c82a90f3a1e643498aa48663169c1ba833081a70d2449e8ae10b76034c0934443888a110c2014409804640141d383dd9fde19cc82042a5881a32ea0efc51508120f72049c09303bd02666e8833c81270a9425a8001095e0264255809315e512ae43b885f1542298c0d3833c813302645488001095e293c22d864f115a4f2c1ef850b087a163448985071535024e0118a6d0126000c25c8a66854b19d457682a515e612ac0578a67012602c453642a58cea2bb45508a4f01322a440db82a5096f116c5738a62854b12bc0048a97015612aa04cc09915e612dc1528a668973029c54b42a5815e0a9454d4099813212d425c8003152d12ae0968a9a83bf12ac551409981322bc455081df10b64edc01184b914da2a5c1d38aa300123b740fe84ae83bf008c53684b9152e077c1d38aa2854b008c53683e7025a0a945514099813222bc45c8a4f0c9e193441d8aed081a0f6c1ee84530a16113424283f90a7e14142788a9a8133193404c8af110762bb42558675154512e605380ab153602fc533409989562a8c04c8a67015e2a6c09682a58cea2bb204cc02314da02642558aa3017e27845798a9b01562a5c00182a5096b3e6c32a8f96854b4f9c0efcaa1296e07f400484ae813312ac551880127ce2a840fb818d0556026453384b50c9e024c1538af3062e077a04ccaa127ce07dc0c682ab09562a8ca5b864f014e02b454b8a6d015e0a9c152836b07220b94337813104fa0a2404c41df8472077a04cc64d00063e6437885c50132113c362937a896f024c25ac02314d912be535903a8957008c53683a785da0e9a049c64f0c9a279c04944a5915e3732232c465054912861bc86c71505027e272809e839b07340d7423f891e08fc9f444998a5a14bc33043a784fe193c1d38260892f27a42278471026512562558132892310842a884008037006c3e3448d895204ca188c3111509122697484878cc64b9a240c3b703b511fe2d2813288fb0ac422844678e2201fa232c3c90551118e5d680ea88c33ebc0fe906488a307040c5436784220d9a08ac6330229014e495805286af0d5c46d40d98cae0362223c24517a10c1e1968bb280730c1c01c443189660ffa1b7c5e106dd083634b820c87170e2c72b437f848a0342141c283035d0ad617680e884db) (ReplayFast.packedGroup 6 0xab401181a50a5202c420e42ada54a53fc2ad8675252d04ee09d86731f9904ee1548135094204ec29b418988b603c40c4413b847219a4058913b067a21dc437881d115a4f2c42b8673224e01260fe845b170a063402483df07b6172c15882ad027615ac474851c8a6f0aa409a84a100c602c433a85610cd214dc496913e8ac3440449691048a5316e41af85288ab319b4885453780aa44aa198c22f02510aa633482a9066214da2abc009222d152e055911686630cc433481350942018c04890a320fe42cc13c90b6866304d42508063127a0aac334854b04720cc433993988a9704d425080630122151e334867325790aa615485458cd214de33992f4855314d443481350942018c1548669160e19d4250813500c619a404887190ce60b1c2a192bd263e08e429b800920820cf42a0c45b29c514de05591508a6b04d4299c6690ce64dba296c673251914a61a5827516fa1e921f4c9e5072e0fa2198d3e515e90aa6a7f85b9082a24f4a40834905b20aa418282db0f760cc2292c0ab2205147e247843a8a3719bc9714515a79620c2250c675094214ac16344fb8ab6073a27cc66925ad1286057849b8cd22c1a226c673206d10763399364859f0f7c9e182a0832f2dc440a893682ff02bc053912a82a74abc3369298826b19d40a981350b762944570819702fe0744590417f82a604d42dd8a5115c2065c16741538162054c069817f06cb19a48f7417f8cea05fc0a9836507932b842dd805780ae51d21b2c17f02a60d9400080d315ca0f240e883b287930f24058908525b24b5c11c844c86cb03040698ae108de114c1b281d115610f260588f6886cb00049478f61250a06dc50980092201030657080c100b61e920a9c17f02a619d4055866f0792074400490d682ff19d41b280d302fe02c48f581d10cde47c21b2c17f02a613e48b3417f8cea05fa15ec5bb06ca2b820bfc17f057a034c52884a7083a19bc05892da882319bc94f436582c60d3215ec675026905fe33a82bc8147128c051817f10fd04d60a98134857b02c427d8153057a04d45288ae101a61214229836503a210443378514882310443379006882307f43378f7101e252da1b2cf69210a40040db80850472298c1b2806c826b04d40e881a5163d0af60a982bd01a6059494281d10cde4a2a0b2c5bb15c20d2c13a87a5025212840b28410857b126c15e918f03a2146a24dd18503a2126a28dc66f232d13ee001815309f6034c055866f2226074488c4515a10a074484444fb815643340e8866f21ad13ae83081d120cd132e33491e688a3215c228449d876e05b224cc0031ee5111e05691148853004488444218ce24bd21fdd2b3078b199495541538cea02bc0a943b38ce619bc334939c858f19cc16343858d321e3a1a9c7b505b50d1e33492e682a719bc0a942cf8ce64d12153c0ad25a9054e334869902a64d2c99e85b50e2e2bec46883c50aee0a9c34f8499014e44b2153d349014e44b4677842108d21ae4214415383a214ac9be410d83fa07940c68317055624d2031c063018a0432031c06302a6018c2ac409384a62f5c513886b088e132c3144063854e018c0498529059e0c3e248801128d2042c24686bf0fe5061e1888186821b043404980070a52024c03182a7059e502417682450a2606c418881da859f290c1288007144e0ee41e0828528120d440f742a7850214a418782cf093a02c4153430f8a52018c140851b059f09b4167918e850314ac062852904da04361d99198818b02c40624063821a018c0a9c541235904362ac8063861e018c8cc809300220fea031c063061e14b2031c153061e024c294828100c60e1408691bf23221c748dd866b163a0d4a086c50d0ab6042c00894690922283408684850c3204cc292800d04ee163421f86651c2607f47eb40638126054c1878281057245a48b1916522e645bc6c3801117ce1dac0f090c522d6018c4bc428185020d1a1f5c2ed08c90ef6176891086a746e42a391b6861f054c0498529061e0f9c8de800701560d4c86c430f877a0c3c294809302a6001c1a9c2ed036209fc0ed83b7077e0d4c12643bd8a5219941f391b4861f199429b415382a60c3c1f5801101250e163329188861f09b42944153812614a4286830f02a609b438b854300220e141fd80a9218e09e486a430f861e024c28691ad234a461438b854304f246a2187c50d0a52024c136830f0a56461c8de8279236d0e1629a9198861f150c38b8346859f199c8c940fb8cda465a049c093061e03ec33891a081f714a428683bd0ce2474c05891990b2e02ac33690d9239a0bb41c281b31222473c82d85130a1e03ec1678f50877b14a4338826d0a3d0c3e0498529061e0ef21e4c55923590ef6a6591ad0156433417681b3036209fc33591ab12220f22187c093077a024c18785288887094ca04430f861e13ac055844321b113ae33280ab21a6110e1769409036209fc1e4c513062203ec0ed430f8dea151418791c6877b14b428f43b38cca464a157d3cb0765024e0498533237909b638c82ed0791024e2b08093238e159c28691c722e214a4157826d08860c3e33191cc855f14a428691d3238e46848b8856523320abc2a6918d0cc6473436f83bd036a152c7ed42af85620abc8e790d90e2619542978743006a1454187409389d6156428685290ac2024c27d84430a8b))))) (q (q (q (ReplayFast.packedGroup 6 0x18c416ec587078503ce05480f30016003ca3484851b0e1014332912702263f32079c43528d204dc103853101520b74332915f22ba443407990e685bb10d4a348137040e1214298855b017a06b429d826902a203741d082dd156a148c2c6811b01b60aac17b8a27046610fc33288c711964fd4443806f0532420c19190c286c751a42428d87080a02a403a80130016003c7e381132245087e295821f061f0d8c9204269835a100c20084270741087e1348013061e087c134437da9b2495210fd469090a361c202866524aa087c9d4430f815a09a48be800b1fde156c21a84030802121420280a502264932134c075061e0d8c21a80ad00c610d4134430f80ea0c3c1b1c665248d0c3e03a830f0cca4952187c0a91b0e51a420284850cca43ec00481131fe90ae615c9469090a361c20293a90cca116c0009008857319947b9429b8226411a010c6790cf60082134cd87014a51a210fc45b00160f7205eca0d017908060ee820081b311b406c41f1843e51a20e5c24f097106f62db846a82cf1a3c24b41358cea0b1a086c5b7089101260c0804881970c1414d404d8d2e013203ac43500ea032c086855b080610040528011061e292208cc011222d04360658505248202a400890f28197043421a855b0196100c506813700e612f43f980bd08fd032e08680cb24e9043628280750ab6100c2008485080a04341039289252602a4883811300123fea086d241026a4932065c66b24f101d6282843500ea04642b9855b080612142008405086a029408680cb17ae2b8c3f1922323ee0c8c0de93a900022b7a065c4350ab6100420180a507021944242837d141a04b40ee8aaf00e612f413b816708fe142c9f680e700120bbc065847b024a072c1a7836b0da207c435492270cd648920f8d1f90cd647ea086c4350ab6100420180a5090a10140f893210226410c00480a922a502962ad810b09220294008848d0c3204320f8c3230ab60df42018435026e2f5c57187e3037a09a421281ad070e15320dec55b070219442018485148a2ad413b858d27d208cc0d7842d051a1bc209bc55b141a01cc25e863102ce11fc27d8a448233156c03a91dd24f60c8c09b924d001a1de47f7811924ed04de6c39469080a121409ac11307ba0024a7d411983fa0d8a079c2b10a9901d68f7843500ea018c0ee82b90ab6361ca34837d090a4bd497b876b0b3a0c9c46687490ea6318203ac0750cd64bd203acd8728d21014242924100ea0004085900502264b3a03acd870ab62834a34843500ea4bc45718bd701e60294086c1370b520182079c55b28d212146c38405148a4b3c1f78ab50b0e2bdc08993a905ce09dc07392ef200a114c08d81bd00b9026622d84b729c60262026c4b30862095c520807d03e2139c014804d1465012627c8049026a03cc24c80ad0232018a079c0f30cd213e4086857500aa02a488340f381e614d22b4c0a9227503ce33a80f2821b13e4086866929e503ce02485750aee19a4086801101e604662dc85691c5103ce05a933d023203cc98681b7096d15de33484f9021a04d4056806329e61c5c2dc93b3015244b22bac4f9026a15ce0568062818b02b4062457183fa0c84a1443ad8ad20eb22b7c0a700c513e633a84990a56126427c8505058d14de973852d8cca4baa24cc10d09350fde1e3807a859719947fe410d816219d4334810d003e0b2c1c7c0110a950b2e08682cb00920e3c0d2801f15950e3e12b84bb096610c42aa807d00522cca165c10d003e13e2086c10d015619a4339801122a10436055810d0cd219cc98f410d8a6a0694165810d071e14b41fb841d80120f721fbc1b708b6298c57382c6821b012409a81a50cd210742a380af00c60d2408683f6883b19cc8a842cb8a6a15bc165867309310b2e02481a5059610741a483f78a6e0f72165c45b083a24f408682ab0596000c1fb86b51ecd15be1c78049083a12842b6c0010cd23d1a2b5c0b1015244aa2b4c0d528e9159e0fe845b29190eb6a3a85eb0759159605892988ac702a489c456181563d0203dc16300f514de0b18b788a67116c0fe94e110be21dc416452981523d1228ed139089b02a496f410d83fa0d2422d844d021a163440e8721024d12861a4893d02c62b441b99476821b21dc42f810c872f1e541cb879c889b2e1446288cf10ae2004086441d826a1046057806285533d8402a8f7c809319d402482a9026a12840318411125a02c424d44118ce602a4156c011226908e60549100809319d40248239211a04d42508063055a24b48474239855a104409a84a100c60aa4024841d089a08e4334892d214d08e60048238889b02a4334905084733eb484c81fd08b638a40aa850b0472427220ec41d0cea425a20ec0b1125a4282208c0490cea04d42508063055a104402a882a882341ec496907c855b02c4154423985625232024c049055219a4054867302790626004913e80930aa4054804882774a3c02a92fc80930aa409a84a100c604ec2998049016219a481794ff0ab619d480e4049847219a419e80b110ee21bc40e88ad2796215c3398049263d04ee15481350942018c09d818900aa02c422641898cea3fdc058892d1ff104ee09d82a9026a128403180b100460ab420887a50cd2015498681f701e606dc0c444118cea04d42508063082224b426a4411a5320d7c20842ad8162) (ReplayFast.packedGroup 6 0xb41a34017800e001424b80170006070c55c90e88387000c24e8001092e43a424081c306c651720e1c481259e198c9684017893a0adc00084970902005c25d92391c4a388483791d51fce07f425b845b29c2217c43b818d067a079417c8235047a0d6c0e18d21111e0ca42cb868127a112ee25d84e70132039a273c001097b4024332900489774b3c33292d2897307f4258c45b13190d8e04c836323e1127624e8003092e12c410390e88963120405e44a58006501224ec48109334a343329288892f1204016923f259a0014240802d092e00048014497805a12048f6849701324a1a24bc02d0902081c9758481005a19ac9744481884a02c42404491815644f2240c02d09011236332935c8903000c2b14425800e02c42128003005a53ca212c669084a02c4238c02d24d211ae016813e88a3199487d444f8cca49c2224c0b122f511060fe81e4884b02c421244278cc619948234425805a00145988427084910b60168ff9040e40ca213c427013200b400080f8884f00b4213820700b1109e01683fa884b00b40c742cb85963fea07cc0f9205d0fbe334804924210f865908b22843f087c928866324990f0e016921126f62bdc9554309a46e199491a42f1a55e19ac95942b7815a02bc01680a70006445214ed4d5270219a4938427ba596199495f41eda52a199494941ad815643d2017c02f2431043e15c810ba3ba19948f0405984f6016207fc663270103ce8fd866523ed039e8f9866523dd02f618480778cd6198c97a4059a9ca4e3a017c66b242900b6282855b00b22d64016802f00ee1432016c02d0ab601641688403080228342588587017a04ca03bc059005e156c25d82b6805b00bc02c855b005a01dc073850d00b200b4017855b0976039c14e80ad0a35039e2ad8b5900b100be02c855b005e12ec1d9407782c60b445bf80ff004a0bc41cc8078809f10d42b9402f80b2156c25d804f00c20f5421a83ef005b156c200840300b200bc01681af00ee039a027c55b07c2013c009810b086a0fba027c0590ab612ec02783c300c102f60d6810e809f042c21a804f07dd018607980bc809f01642ad8779001a12ec21a8403092212140f6804f00220184087858d00c610fc4628857015a2b4c21292fb23e64024602911a884b199433592f087df156c02c8403080229142588639156a161c16894488787156c02c84ff0fed042e08583c307de4c7a1e1c10b0ab6016425d83c30cc64c921f7c55b00b2042c25d83c287d34c2c332930887bb371459740b7864e02da1e1c66b0cca4c6a1dcc66b0a4d03ce33580f324e90e8659d84a508050e5e38b94ff0b7238a434689d90f720e5a16ed4ff0b7238a409380d50bd627620f8c68f107501660f8805880eb19948514073a9fe16e41f440598a0a01cc02c82dd25ca003c03a43878cc64dba16ec50500b2046c0398059001e19942b440a58cd60b4a03ac0a9227901ce0f882dd00b201cc03a80a526e90b760f88073014a19ac02c82d38cca4daa03ac6d500e90a76056923c817b49e4331927e80e7141402c807303a202f4134d2e50237199497040bd80e602f402c81d1241e033e332920c817b01cc0e88059019e09a405480bd227a02a403981d100b2033c13480bd0ce643ba05ec55b0a621004a3481ad07420fbc55a85870a4602f414e811b01b509de332926484d3033c03981d100b2081c16e80a90ab60e1c191827726de44f40048269205a3e240e080b684ef081c054855b0a620e1c280840103a20ee458e83c3148a0fbc55a82e70cca161c13b913b26d2039c08d800901b6106456e82d2878702a40e882690cca44ea1dcc66526d90e1e0e892a90703199495342dd80e6074402c802306be4de43329370819f01cc0e8857280e707c42ad8a0d28d212f403980ce83e3156c2808a0d1b0e51a432884a303e216dc16e8470819f09dc30c80cf08fd0d8e33591f286134be433292f0856f02b4096d2e30cd64b92081c27f0362120413140a58ab62b8c05240758216156c5069469014a124455786190022110407340598a561414298810300ea069421a82b70ab604b42808a0d1b0e51a43288073097a2abc13b861927da039c18482f1076a0ee43e487cf0d921b2c02c8da2856f0adc2a2807485ef000c88b42b780ea10d42ad8ae3014a0ada15cc6730cd2488215bd469090a361c20286730cd24c7c0899041015204f2081c103086a156c506946900e612f4318861905ee1234085847e820701d421a855b1b0e51a45718405090a0adc052d4691b0e156c0858491014a0f0c008844f093a040a15bc6730cd24e649dd931e843f19cc337932482d71e8c0b541cd868a003c2ec8307045d04de098824b039901d6282807481e7198c332927e80eb14ac10f843501e6156c6c3946900ea04dc15b80e70b0e0bdc24680170216001403180a70572444217bc55b002202f215bc7f30c322f5c0b64137a8d212146c38405086a029409b800b0cca4b4c0899008826f10d4a348d87014a04dc29882f70cca47cc969911b25f60ae428c82b713b50bde2ad8ae328d2121450680bd035a14ec13480dd02662ad4291858d023610fc06d8665118a0aac8f984511ee501d6a3484851b0e1014079807500264b3c089800b200903ce10f8435015a361ca34836301e6004c052806281e7361c2ad80ad086a03cc0318005148a)) (q (ReplayFast.packedGroup 6 0xc058811509fe04ca0bcc009004904ce23f92da822b02c433680e58cd64b7204dc5bd0c760de2027c25d02c608d2025ca0b026500ce30581148063289c03c809b046900ae33683e4804b00ac66e802504a205ec00b81c2804b00ac012822f0df6018c01893bf090e02a4895914922720c948a34031804a136a015c0311472039402583750742013c8a491052286451c89c802b00c60c7c019404f8062012c1ba802b0add00ce2ce83270fa208dc59c84850dba08cc1ff8cd9006606ba025c0e50096013c22390d0809f00c451c80e50096013c0bc84ce809f4ba490a804f08e207c49b04179867e012c01880e502f214740f7848682f307c40bc866b25d628fc9c4417989f646fa025c03101ca012c870911502f200a489c404b809600c407281ef14721222025c0e500961132072c03101ca0dd4208802b01cb02ac0188a3901624464335911a809700c4014c4a707fe1304014803f894e0ffc5ac804b007d00c622580e502fe00960728031225602a401292d480630394225817f00620d3a0bfc17f00c50d3e07280ab13fd039622580e5069e018c33884f6869f112c072841085c319c488640e581ca00c6225803081cb039452f42d182c60d3c66440e5804a02ac0588671223500c612e8a3b288a244427f8bef02c60b8403c80e500620b4227fd44504ba289c14583d88543511412e800d000e0a8227dd149271626f4976444b8896009c27d8059004e13fc055913089ff19ac0bf91ac89f7112c01384fb0cda340c8dc44fb804e112c33680ab015e435a273c0ab2269135605480ad21a1112e012844a875f19c41d7402585da058c01284d4896b0e5488482051f75112e013844b096a44c40559340896b112c23f844b095b02c40549142804f12b412e8027153911fe33892f888e3450c97492af270a28fc9c8444b8cda536c49943e58cd60f8e331934e87a302ac88743c78f460f421b6c66725cd009e03e8027035d0d8e32c819b0d990d3e091836d13360d3a170c12905c2048a1a6d13f0162445a19fc6d50cda0d340168abf069a1b541f3833e869b0d8c055834c875b0d1417694090362093c04a439782562dea015c4d505da058c01581b084c70bb4a04826313362f8c151410385da040ca044375907619441f5435386ea0d4a141c283051a1f3a051ca5101462b8219fc4f9077600b4a6242bf805a1a7419f82bf02810e4e0f7920a87230ffc58d867681d30c442aa82e701d104ce30585bc80970f8c20183ff0aaa15741f28b05026500fe0b1804b078e16ac01f437988e22b121a6c66b21cd0cfe0a085b702b50afe3488b3f18be16dc10186ff1282048c1ac84be847722b419f41418b6e317c10189e9097e18bc1ac8611037a048c241814108fd082634e8208845f1a743fb4209979e0bb4a8a89e1048e522a086c4390e52036410484be820300340b18cc900220a7c11740c181820592072c6090b7a18e42af40c780e60e5a02bc05702020432025c163199251d4025836d069e00541c880c701c908de3e8859d09cd052611d8508821b16dc0b1834d075a08c2025c163199251d41b6804b069e0e4c03c40578b6e015ca3a41018b6e0eb4a3a85230a06141c0a28651046d015e02b8149021a112c2a9837881d70afc352402581ca03ac0808025096a157a015c02b01c913e633686712451139e19388cc89ab0334176816316fe236477f43bb877602a405890e0897716dc07a44a582c63bfc5bf449da1b602ac8ed4497868a338a247c24d0485034612180d088d311a419d4471a83a1302235cfb100124142228d15f0012412a17bccc902c60b5c17b4425816207ba1f0c45121e50d8e335921885ef16f42f2812082f300b424d8043005a05e49348363009a41cc17b802d084a3d7c92582711fda02a42354363805a05e4194c3e124d905e6021820702f10bce34d87f682f3010c149842502f2070c01688f682f30bcc0bc42f78152004487842f3805a02a4008832883df00b40f7829c84e3116c0cb41ef805a0164103804283871fdc52182510d362a3c51383c1050a0a2c0f786a702c60d420bcc04303ba10940bc81c2808700b4021813f242108d60af81ae8087109411a836300860034238866904e206dc01682f303fa40ba179c049005a0bcca144271805a3e2a0f2c13f24d1010e1b1823505ee123c0218669036e012401681e50a6600b481741e5a62e09c48064043805a492c7f6845b03fa010c0f2829715d1123e11a802d015211ac334818888d700b400490f0885b00248a042f7884a00b47af8f750a660bda1b1c02d046a135491943478012441211ac235005a02a409f8011227d08d611a802d08d64c3404c902f001253ca17bcf2b001214a215bca4304a20a860b1815e82f300b415b8207015205e417b813f054200249be8459005a19ac28f88c527ae101c81b42a1805a0ca20bcc0a9040e00b4348817904660d1c150842d06b7116c0cb937c8543123c1ad80850542208c036435b8cc640ba1a3c207005a0024194d14305f319ac8a342f7805a4e143359388856f00b41038f8f0cd63e4a11ac02d027e4aaa0e1c02d24964a44016820702374c443359314802f120400b92e50902046c00bc007000a120400b823503860adc17c859717e219a428882f685f3000c17c804921b90be6055911c856f12940e1423583860004001945c8387) (q (ReplayFast.packedGroup 6 0x406c80e802306be109a039c043014202c404e80f1004602b403180a9055208bc039835f03d501ce0fe828b1c52142c03980fc845f0aa411c822f1c52142c07e815504f244ba07ec15d0ace0b3c07e42a9a65e4cc41af866326690a2e97e84b1268108e6011823884f309e489a40a1816203c402180ad0152018c15681eb01420c7211cc35f051507ae09f933c81fb0ac49aa40f1808603c405881d9213103c602180f1016247fc0118afa81e303f40588043013a03c40118afb000615aa078c0f103b207ac05691a515ca4cfc3fc8317149a15aa078c0ad004608e457d81eb203646940fe8ae1031a114c078423983b23df209dcf29203a407c0e084c2814711b4570404b9efe19ac7c14043805a02740ee804b014602c402190a08147012c058802d03a223da025c02d013a07740518059090202c402182bd00963e1c1548b7726be28ac40e813b001208e481442a9805a077402184811f0e012c15e9363056204ec004902903fa063442c881105032dc49ae423988be4e6a02cc0b1005a074402c40a3813a00b40ee80b100860acc01680a30189083633192ce81db081c844409d813a1264060c2070179027604e80c123c600b41aa40c1818202c407691fe818300b4084802d01810426058804a813b042404e8239015200b41d24109821200b4060809d021204ee01680a9016207bc89c4109813a15ac076c0ad05a10276008813b013a03b405880091ff103b607680b1001207bc060902881db02c408440c3841a094c513409d82760274061800309a20a0405880ed256203f601180fc81db02c41588f63015a461c570845301da4aaa140c0b1016d030e04e813b0ac9027609d80ad0162008c0618003164a0274060c0c1018902760f7803b0ee60a047c390a126c609d43d2834b040e02141588233049e09140fb824726c2063404e885910be27349fa881d00da01a4022849306ba0caa061d1a525fa426406082750f4a4cbc12981f708b64d0428f8003118a030c15442f180d20e5c022413b827602b401682d103b24a5a168c05503b2018a09dc02d09da10d416880ad0046018c1af80111c52015409d929f0a1641ec167c45b059d0b4621a8573005a002402a8ff684bb02a48ac4027804e00940168251046e009e1688027086a097216bc67122ad0b46012802d026704cc01542b78152442212ec573288a097427f816319ad009e0138025005a015a135c441209105a694b811d8ce24aa201fd3790ce24cea013c027007d03be3389376819b04b404dcb572669015e08e8168807f009401f802d00ae03bc96e4057805a19c433592da807f015c01680ad02fd0096012826d004a00fc13582b71472033404d42bda60e07bc96642b781620094136803f147202f2052c0a526ea19ac1c3403f807e0bcc01242a183fa411a12dcea1082108d6904866b240900fe012826d04b600fc1b692d4807f096c01f929902c319c4959403f84b600fc07dd34500f3199499e403f82c20adca2281b504b600fc15082bd00f208d416880fb00490b4609082b10316217c338903708b60bd2090c671272501e601280a900f2080407dc0ad01f6018a03cd445036a00943499429062e0c843388063228e058c03c8120857b00fc12d80de85430a84556416184b605848ff42a1854215ca15bc25b045e096c52f40678752116c03342a78cda4c42145d34504f24cfa12dc0b1046e094696e866525ad08de3338420846b119c012402b805620249ab4079a88a09740b18079051628ec0a1825b02610716981866325fd054e1f19356828f19c496341338cda0eba096c66d0ce24dd207dc25d14762f5c0a3403f807e03ec013822e822b050c09340fb804e00fc52f40e583fa40ca01fc027007e02c407292da807f02bc08a803f016200940968027079203ea096c12d0006009c336928b232e3dc4968900715c210341d48453115e0f6a096c2bd09b50456013813281df19b497c403f8022136c008800d057a009601f802514720162066c1ef091102de94381ef254900a69b381ef25d9009601f8029046a018c01286fb19ba0712012c115005200fc11a8063004a02dc1de8153025a00241938a5f2682406c2cd80cd268902de0778009288a06d411b84ef016e249a11bd2b5207215c497640ef801208dc27782a7124e0c9c2208877279602b497480ef25bd08de05692ec822b00a401f823500c60454a778910846b00fc0138a5f045f4d043359344838b297c153403f805210440e28025007e0f5401484a700060e420e2c1c5005210420e2c029004e02bc0bfc17f0a9e131a0e1c671231905fe0e291ac82f319c48e9413389f2521a01fc029082200a40128011004e02bc01f40cd888221d4601403fa33e19ac8d04029804a033401280290012000c15b4031881a044a014c03f004a00440188009147200a40258133250e4b7c9668099200504ce0f7809ba6c219ac9b2404b872647b2014c029006300c400180248063058c025825d0061012e1688133009605e4019809a8267009400182d10b1a00240b1803f004e045446c8383046a0924098814302420c5c09682f10266297c80d41338752297c4a1934118064d12096ca5f268d045627c91fe807f00940018009056e009408a8003147200240b182d1046a00fc2c682d704660bdc2de83170c760de424280b1025a4fa45694115804a) (ReplayFast.packedGroup 6 0x19b407bc009228500a601180b100523fe47b1840d04464ab4347871d0ca500a605886670cda00a49be40eda52200e4153409f8136008405880230cda4e3438e80868137006c02c80210b76026c158809f01da2b9405480b1085a1fe418b89550ce2451a076c2b115c2114c05880c501ce03860fe8106818b199c7c5409f813e038457280c50ce24b0a070c1650162058204fc69f013e031405480b1068d027e1588165013e08140c680b110be4a4411d8f62813f19c47fe409b80b22b84229801b0042026c04f80e115ca02c49c340e1815202c40ba931300e240d41ed808503fa531a04fc02100b2006c04d8ae10b76027c004838c813f07fc34f81dd0d3227a41f9809f090608ac31c842b015202c40ba8071206a02144d6409b81c203b4572809a81db026c06292c081c31a7c04d80c50ce24b22062cae108e629442dd833504ea0d2c1a087cd0b25026e0b283aa8037016406280e10022078401083f303b2026c00680ed0562006c078825d01261112078cb1d015219c48af401b80220adc158800d045600440ec80a9096a443c00d87a3174503b600880a9032903862db8011057e0f4c35f81bc818b031405480b10022413a062c0e10042016406283f3016203b404d80f10cce4dec58e80a900224522078c02107e6016406280e1016203b404d9395270e201451f801107e903b62dd8ae103ae114c237820102420ac40c6885f103a527c073c671206d038601080b102c202a433680110072450a06cc0110719032679a8b1d1e71031605880a900223d1204dc09b021902de245840d2775027611b802080b3008402c8236813710e406c87070dce289a03bc66720fd01662b9802107e6031405680590e26008c043817e80b3016405680c5004202a4011807705622bec0bc809301360024113409b8ce23f6a03bc671239d0166056805903860082038cf91081a4c4a02cc021015a0fcc103817e80a73e7c2069320808719b448640218042010c0b9404b950e514c9cd40438042039c0168021008607440844043805a0084058802e804300840218250808b165c5c281fd1c25010e010822500ee011401080a900a60004021804b030a016400191011f8201c40fe887710de22b49e5885727ba44cc3898007223e12e46e6913100fe44ba02cc0a90006026a025c0032251011601080530086012c03b809d008a06140c1832300b21d0c2c6823f00121d0c2c68011064602dc810900b00fe104c5aa901e816f0c8c4f18b29038a01fc980405980860084025809d030a060c00480590562024c0cf40598012408c02c934c808b4cec7bd929700124064042807103fa024c43b82ab05622074a199337008a14bc01a812b01c102760548198812701c40fe93e28097014c0108093013a002402583e5040e4084008930304e24d2a050c949103e101a025c20700950276054809ba26a081c05b4093840e026a03bc021016207aa029c02100a601dc05680a9012602742db8743014244d434a80b78cd644c2050c7130292032201cc2530112191c36f803909f901de0298021008601dc05680a9012602742db805b02b60c04004912f163a440204ec0092199024e004856a80b7052c34e805a80ef02a4004913680b7050410185b70d7e022402d812280e71a742db89e90406050424186bf0bde048a029c0210086014c05680a90162061403b80730126000c7e04093804607f4038886f027e199442b93dd00561a54329871326b101de80e91a7225a4cf40fe80710b6e21bc3a1885727ba4d32039c323016202a4056866300b23f4c7e0901b204216dc4be8523027612a42344059864607f4a14866503823e0a029c021030600840218059203a014c00180930cc6408202cc0b10042014c00180530052004405681eb00b24d2c335934e80b31a740e286631efe46ac0cb84530405014e01480a9015a15ac15f90cc80531a5412986df00a628ec0c84021805225b4014802d0a6e00a401080590156155a02cc0ab0012199488d402180b200a40108073097a02641344073805201ca010c02d00e6005c03b92e7200600847b64077802e01dc04e92cf1ffe00860428020813b02ac04e80111f79027603b80ab002e021408c802183fa518442c885b10224edc01081e3046606bc51382ff051a0a144dc4077802e3dac0508f7280b30164014908720f2198c0764059805200b40398059016e00b40148077040e4ba203bc02d090d0166014807300ee0164055800921f901660148207001201646f140778932027403b80f1040e4bc2078c0f101ee09c4103900681ef081c971409d813a03dc10392d081ef081c0558011223103c600b82071ee102761068663071d01ce0e880bc80b3198c2a5402980e6010c02c802906461204016842501623e1c9ae81c1015250a489c81fd01ed00a601680b1005101ce02c802d016202dc0f7935d0cc6081c9b0404380e6010c073407380e6010c1284073805a010c03992e7005a14b2039c0730086027407880ab01fa4b4c88d8099001212f207ec0fd001208be332911681fb19949678099200903c602180ab01e2004488d40f18cca0462050c435002e19947b74073808601cc0e8826880e702f4021c04300e602c48ff920107e2198c90240738086248402180b100e602841f8933c81430fc409f407380e6010c0548009142101ce02180b100e6)))) (q (q (ReplayFast.packedGroup 6 0x44006841a810f165c00a940905da08cc12581b1000e076c18688d906260a8c08f831710f21d543a48c3e80ff01fc0558011221901fe05586650022441a03bc06b008607441f48077002a074403f82ed286607f4006902c80ff074400a800d0cca1334815407783a20044292407180d6008403893210cca4cb2038c01505da004400683d1286607f40558fce80d7010c02cc4430029010e0158039007e0054021811b00a70eb4208404b8d220d1459f951503e60dfc127824702620b8ca454043802a50241d682ed048a144c0c381b0807f005401a8039802a040ca0482ed131e02341318213076100d65e783ad02f605f425194d705da23640d881cb0129008613680158042056404e8021002a02a40018138806313c48c840298a964b9a00ac021046e00c401a8015004200fc01487130072012c338804300fe02a485d809b075206fa025c667212100fe01a80210022199c05490508063005401f8059006a0084018871303b202fc2db8087106e194c3a1868f00ee19b426e90c0807f00d40148020806b005402c8021013e00fc025806b09161c4c05480230cda19c4333807102aa00d43a1852f0a7e163421f88c7118a232c46788b310ae221c49f880107f2014c19184770efa08cc3d0874505560a644a8818a80e3456c03f91271e9a02dc8ab406b8916004400680f50cda163421f80a91c2607f41ca807f1f95012e025848b0e2602a4011806b00fe194c34b8071006a1d0c29f858d087e19c433388c711660fe494a840d1ec901c687f8f3f016e4422035c0a90096122c336867122b600d43a1853f0b1a10fc46388b307f2288c2068fa28097122c389865b0022003433680a90cce194c8a6807f0d2e10a479f80a11f7500fe00a809f00b2008405c83f300e2030c054802300d619c4096803f00fe0c8c89e930b00123e249b9804b2059030e38985b7010e1d0c05489f280e312ec00880708173005404f871300b200841f980a9004602e4329812d0d2e05a205cc7130b6e20dc04387430ab1021e05f8086813f008405880938ce201ce33393808097117c025401b9e9a00247984015802a006c0108821056200e4054802300e619c48618093013721947d9407386be010a01cc3f30ce22d3410390828063199c8514015804200542458059003600e401882b10152008c039809b013e19c433380090172019c82040b9a65a024c80a409f80460ac424580a900e619c48af8f4d224e0c8c2a88873115a0aba04dc02100b2004401182b1015201cc338800d22be024c7e6407389da04143b9871706be19b44f880110ce2194c346932527423c5c78a82288063008400a848b015201cc0ca867100123e949948031209101ce0108011032900e6010829500420054054866d0916081c01c807313e2002404d8671081a0a6a04dc207144501ce3388fa28073081c00889f0802b008400d8015004603bc158803900d601c4004809b012601ca04dc3f3007d01ce338902c80e302a405c406b87e60d7c06640398042005408e8021002a19b410382d326e9006e010801b005302c4471401b8042006c05480b1005200e40358aad0cce03f42458071081a044c817407180ce3caa035c2b1091601ac336807301ee01c404d885f031a07dc0448346813710341f98873115a4f2c1fc81df111a0f6c21f86710a2e11542fa8207071639845864073891601cc038840d0ce2044c81b4073a0660d6c7c74071840e3d8a035d291040e0a9a01cc0210052122c00d80b1071a01c49898113001240d2014c01b016202a400a9139260e4d8c7c3802910be11f49ae40299f0e002440982812051006e010801500b2041400d80b101b2037c006848b056200e4061866700d620949e5843b087e17348178085012600a201cc2b1007201ae42f8671031a016e0fe903680731dcc2458825279610ec21f85cd0052039c04280c4805301b4035823d10a9006e01080b102c202c41038a5f0041005602c8021003600a40ec85b7002a00e441082b100b6056c03980c9013622bc9f3818d015207fc004905280e7425458e909280b70ac40ec805b00e6026c45793e708fa06340fe8fb080e73ce40498f2480b742540498faa802b16dc0ec8039002a056c02d80a9001203c416b405b8b6e056c02d80a900e6026c456800914564552039c0091e95016e2db815b03b24cac9918a3f0012449200ac0390b6e076402d82b1013e005403985230136035458e80930cda3cb40708f2e81ab19c47d3409f85620054291809f01aa2c74049866d2022404c070cb5b02cd035680b932d01c219ac229833b264d027e79380931ef1016e01c85b700b609cc04d88a9276e005403982970ce209aa02dc671265100e61f980a90072016c00482e0807300e414a409b881a16dc44683db0a16114c1184073915e22b49f3855103160c5c0da8127025206c406a80e30a0500e62db81d907e601cc1e98b3f0d420dfc2db869d13d2505405f8039033a289c25f86cb06b207a409440298036016401080290136027c05480b1209e42b485882b10012024c7d7409f81362b8422980a90162413c8478f33215a1034158800908c2522204dc0b120fa00e433690aa8053008404d809f005202a405880ed01fb199c0c440ed8562199c9c18093205d030e79580931f2900a604f82b10136006c01080a9016203b401483470186) (q (ReplayFast.packedGroup 6 0x4c415d82e5291501c61a2812680db19bc58a406b8ce619bc7d14067808a003c030c0ab00b719cc3349150808b011424d405983a23e840f88f3680af058c21884b307ed014e058856080970de427284c08063136c26a8030808b00b409a404384220ccc1f640339992058c18581450b7a18240e78032807f116c204403981620a7201ac3d507b900be0c0842480570ecc03040278042476a012c0270029008601280148037005408740198e2e150a00ac015003600d200ac0150032006c5984015803200844488019004241ac33880190042417c276802b17ae0054176827f01d641a42878ea120da1b5427590630b2e2fc47d480ab00124132010c015003213b4015802f0042199c9104021804248248fd81d1241e3a845eb82ed245a09fc2cb80eb2456143c5f88fe50012108a017c67109da00e40158019002a00fc079802f00d6010c33291e680871484021853f056a283420085870865010e0678bd705da09fc07582ed036608cc0d8827f03b60c3446c82a302a20c5c0f381a110ee538c33288e1086e54bc90f402f97ae0bb457c8137065e0a8c161802e807f13b420880398ce2006401581d10a4100d600c8b31003200d40088422806b0064008802f81561994871402b8056006401783b9245100be00c8003067d00ae00c84f9046a005401583ad02060052015c019005e00fc2084021815e45c200cc01900370f9c00a4019805600640398671003300ac00c93450056006400d8043002a00849b283d505da0e9ca0484430362119411992b3036a194457b8099286602349c4903703ee53842298034804300ac00c80ff271d006601580790032006c015848d00b200ac021801505da06c40da940904660fac32883c5011a5384229943303ee0e9c1ea8021008a00d636680010e0a1b9c33b40218cca0f0a00cc039002a006400a8043003600ac010848d006a014c0258015003600ac031866b05da502413f824f0a260c4409881cb0546029c1619142806b2bbc335890b12464e449c681a90069014e3359384808b010c04c802b09bd00d63359391271a450c0b58009040a40ca015c035044a0054021801b006a01c4022802b03ba026402980951f66002413140538086006c01a804500560264055866508d500ae00a801b006a00ac0299082808b01d485240358116006c0438043006a02bc031848b015619b402b80151d4201141768bd7063606c4a198067036603ac0da81f90466016c03b808d104a22b49e582f500da01bc0ef843f08ae11540bb80970bf6165c4038f2111f501169d1915b008a0024823408b802a010c02b8087006a0084045809526b60114812800909cd025604c80ab08a2165c176940917ae0c6c0d8823301d606d402d93cf0119022e02b8153002a010c02b8087006a00840ee8099015611442cb82ed2812098c0d88233001206d482385150119016e824800922b900d604380570086006c00a803504da016c965859705da2f5c18d80eb2592143c0558bf1221a00247fe408780ae006c00a808705da50cc0fe902d00121242043c0570036005401a84432551015e33880430036005401a80210056021c02b82ed17ae0c6c0d881b3286603ac0da823303fa023445688e10116143c04a85972a5e14fc3a787530eb20ad45b683150746311a04ad02700022d4a045d02300121f7a043c0150032010c00d803500420054015808715ee104404c808b05da0e9ca0483eb036250cc1198651036a07dc0468825115a2384a708cbb08a6101420083ff0a7e15742aa8485093e1b9ca97806f0d9a16342cb815107124112045c0990156022a046c85f10ee062c04681e6811719948a78009207d021e0158015003602ac17694330cca07f489d8009205500ae00a802b0042021c00c80430116143c0558095001209ec2cb8bf10595025633291068117199495d4087803600ac1c04071803601c202dc06b082100d601c802b802a014c00dc01b005601cc338802b806a00ac00d80150d2a074417683a7286606cc0fb81fd03fe406c99f8a5908ea022a01ac015003600ac04981d108864a62015c01b14be006c0159345002a006c01a81dd05da098ca19800900b500d601a92b28057006c00a802b03ba19ac176826328660024072402b803600543359341006a4aba00dc0870056010c00a80950ce2026c05582ed036606c4a198233036a07f403b801b000205c203bc2a50e4a22a415593b700ed026e1768bd7063603ac333939e812b021c01580150ce2110c1e540878056074400a8087015602541769433226a07f40049024812b005405581d105da50cc0fe8665225a002480e408d85561522043c02b03a2005422181828057023400a802b0cda02ac338915b05da021a046c02b002a02340a380af041219c48e6408d8cda00ae01f802a810f50cc00482a080ff02ac893406b84a61a5ca8a404380d60534021406b808601ac04940778a92079a035c04300d60a5400a82ed001a50cc0fe817080e3096c00a406b80d6014c00a406b8086005400880ab015e19c410490d8808701ac021815d002a081c1768183286607f40388665001a4092038c00d203901ae0358071031e0fec00a82ed286607f400680f880e301ac021801500e201dc03f82ed03da50cc0fe8087202a02ac0049126810f199480780ab0012448a03fc07f002a021c176943303fa) (ReplayFast.packedGroup 6 0x136403283c104421eec19b86cb0c961b8c0e8821b0f310196009802d0042002c03280a101d603c45bb8001128201f42dd81f103a207ec09380ed01d2071c0b7407d81d6136401680210832086c52280d528ea2e02032c02d00bb003c0104055805a0084007802d004219641e7868d0016015407386d11c361eec27a87870f0a0494141803d0115015601680210442028405381b1039203ba025c0190002009400780230ad60106009835f018d0066056801908f2476200cc013249202c492c81d91c52015407b850b246200642b38feb001250e200cc2b116ee03f2009c04b0002004c012830f0082012c02e80010026009405180f7005e0064056405d80960004009802502150106020804b80260044024800100320eea020c0010026009400c805f0002004c01280b1145d00fe213903d0cd6410201ec3b50736084a000c7190a8602441a48001068600f40198049099500f600082d906920d0c010837d0082000416c834906860084a4a80fd01a603dc01e8009127a5204155809108b600fc7f6805d0f42012ca76405d8e321a343ce879702361b241ce828902ad012e00082d906920d0c010949501fa002406980f70082116c7f68fdd127a0aac4918925115a4f9c65d818b0d023fba020c00105b20d241a180210012525407e809101a603dc49e82ab0d1a010401091d7245e3fa416481fd10be216c40e93cb276e011c21d833d01061214032823300fa41c2020c0210122034c07b893d05561c641a480410b1a1e7408787a10256017401380b31fd900f601e8091009600cc043404b927a52041828001292a034c00484190ede0d241a1845305b2008415580910e321a3407b80fd008216343ce810f0f421ee435e812b01ae11ec270804b0196009c02e91d6819702cc91782c903fa2a32059c05d246607f41b0809480bb143c18c94ec809700847f78fed1fd23f7428780f513e90106010843d118a215c020804b05923fb40978fe880970084013812f23ad0106919812f245d00f60698001001210641a487190d1a102436286c30d721e743cb858d0b5a0dbc001893d29020c141eb839d0262034c0048bdf05b20d241a1802103aa0a44119803d0096039201ec0d317be114c04880f7087a233c40084c100360cf41844001927a520418282ab01a60d243468773020a1a7c05981170caa196429c82db00420d4c1e0837306e2044c0e9858d007a00ec02e86cf08a6000418580e501ee038407e8119278a01040dc8a7a80bb0d2435c805d00020c2c217403d927a520418281170cb21a3432a82db06e20dcc05980210a720d2420480cb0d720c2c072828f01c200f2065c68d0166045c32c8021022624f4a4083050caa0b6c1a983710122034c38c86cf08320dbc06584a104be042208dc6d10d96138c10d4119887a4f1492588c511fa02aca7690ea822f1a34a0d41138d1a24f4a4083050e320d244f2879d0f721eec16d810f0016053a087c349024d02ce38c8349082a16e4059879c81ff19c407f410d8cce43ca025c0090095042634986f280b3291c02c41038ec2040a083ca2f2475040e93180ff8cce49e207ed2810cca49da07cc53d012903de13b926681eb03d46628687190d03d63448ce481e713e48ec40f18cb2085434880e7022d03b607681b081df084c23140ed802a19640d7839904ca087417440eb95fe0ffa073c1c9061a068a072c0670092006a070cb771779037e009802081b300941f38020813302bc04c40d5a97a2f5c09882e701a9029e17380a681ab2f5c25781b08193032414383d881a3216442f93f5103a0bc2067c2ed065e0b0415140cd815643aa064cac514ee0f62062c1d90187003c01840b9975e0c1ca7e841e811302741298089125602e427e8a1906ce53f41a84097812e02fe0f981f50432090a05cc09d04a625bc35840b7a48608147f340b38e2e02cc4cb850681671c5c28394b51332090201ec03d01662f32056c0b124b1029e177819a814300b40028020813f02c47ac409d804a337400a409b815643ea04cc0a721e1025e196833901a1020612b8385010101b687580ab249501ae24a80ad0891017e333926880b3173c269404581563cf2019c3b30066026c09a804500b219a433980ab0279016602c81d10cd219cc82081fd0cd219cc0d289ef26de150476e4059813a02ac334867300b6004498f40338cde19cc04d813500b200cc0e884a700be002403581350066074404f405f836e19a433781a5013e40f404b80af04662b1458f403380b204d404d805f006501ae055915a80bf017c00480610139017e0db866f0ce6069402f84c5096e4dd2019c09b00b204d401980090ce60274055800d224d00ce0db866f0ce60124016806700be027c26481fd285202bc055831700c600cc8ad405f80ce026404e4059826a017c334866f013601ac0e884a707fe101404f80a1015601b47a4800900b101b6001806c80b3074433780591e5e07fc22f84d7034e245a050c1d11f32001c98d409f805a2c82035c135008a01ac05580090ad901ae03580ab0006016a04cc0af013101ae03380af00c6015c035409d834a00b414e409b80ce0ae204cc05700c5025e0fe942a812b21dc42f81fd12761102046c667016244fa045c1310e0e0d8a043cb0f156101e6055912280e701cc03a40778b2e102a03ac34503e501cea8a820b073e))) (q (ReplayFast.packedGroup 6 0x1fa007c6f5001d008600b8003004a019c02a40178006004c00b80210939005e0198001802e0004014800300c100a6009849b0001005e00983fb000602ac00b4027804a007e00180ab00b5006e004800f8026006c1638021001d006e00d801f01560bea00fc01b00061994273400f801e496200dc013001203ea00cc0a90023004c0018192801f000c3ad400da28e02a497540098cce19c400191510156004c0494003802601740018033005e02d40144003805e02d400f800d0036000c009806f01620792001c00d0022006c0078009004e000c01a89ef030203dc00c809f08b607f4015949e806b07f401a80f708b6538c220831706163324095858d00d900d601d84a700f5009e009801b00d50026009801b016a0024a2a826e801f003c013402b88b6206c9eb88a9118a00e2013c01b23aa004c05880268037107401580f7004a0044007845b006a00dc00d8095115a4f2c01cc3df09e62e1201bc011004a00ac07b80350076003c00680f911b602bc02b9160806b1c6438a807d00ee03f2015c00d03a200aa012c01305390046008837d005e00cc012402f80260a74000800d00ce02bc01581d10d2e018c01783452a2a01d412a824d0486014416281432916038c06e807106f6036a017c0b10a8a0002016c085123e203c0344025816a0044012801e8053151c00f40258ce64a5200fc0170026003c0108308802f441c332910c8027005c00940158016005200bc3e7005a007c00b8250803f005c11b401d8492096409840178152005c09c802d0331005e0078293004a004e016800d826a040a003c0a9005100060068001000e02a40588013040e0be425640138002081c0168007015200345084007800e030400040078002001c1768bb9037500360078007813a000607f8013003e000403180af0071000601c82df00ca0b7c01c801301ee07740038017000200340088009008200d401b802f0f4a01f405880bb1eb2490c05b801c805f004c00082df001a00240ee80110082001c017401d9fce23149e993d710ae0074023402f83ee004c07b803505be005c0178f591442490201bc039003e004c07b858d0b2e01f43d2834b022a00da006c00721d200e2000c0070072000403e90e9002200240ee801305be010407b80390b2e005c00693d101623d6420b9240801b515401c400785be00e400980f703ba02441a2807d000e0104006845b0086125c7fa80ab0cd63ee47f9824d0111010e00980f703ba0b7c0038041068a024403e800d08b200e401a80090359003600980f70072165c055812f01fa023c1f04007800e0044006809100fa00e400f801301ee012c02180450176231442b804d21ea0f34423404d815600e2025c011001a12ac01c4045800e0044006801301ee00e422e81ad008700e41a28691167e01d4a8a8045066207dc1078233073e02ac098810105ca27bca458085055603441fe818a807300e42279268803f0b7c01c81810086019400f4043815600e4194800b0d2e013405580b500720264054917b247e010c03981cc807300b4081401f801e43c2009c04b003e004c01c925903a20ca2025c01f0026017c01cc02d0206004e009809c803f007c2768021002700e4025801280730efc17381ba803f016400f8345007101be0e88aca803f007c02cc0b115960744083401f803e00e60579181163e19c40e89178803f025c01c83030e2a03f4287801f00fa1ecc27e827d03ee023404584ed010201640c682ab05d60a8c13382e503a204c4041821724ba0f1c17e4059812e13b4181808113de1c5407e80ab0072143c27e82330d3a216442f93f5115a23841ef8cbb08a6101451b83d3090a1634037952f02a214fc14f840121da123c02c4081953e020402c409787e600e4181871501fa143c00f807d0f6613f413e808d011601643388255012e04c4126809a812f085c10c8ff5078e49f201cc0390022025c0e880ab164e43da04bc75b01560432046c10303020192045c4ed0036020403280f281131a5c04b40838d2e02fa02dc05b07c100de0008036807b0edc01e407da506199493d406d8ff610f2032c06500da01341ab406d80360196007805581560f82020d22f005a492ca27925501ee00b49258055001e02bc8bb83450082093434880970cd6494202ac02d00d9012e20783330459012630c8615080501068eb8091068a495c066924f0012023c7f48dc501fa081405d87a3276100e6525821f03a2492200cc02d03de48fa009c0b9018a1a74009802d011204ca009c0b90185000600c802d0026012c05880130092000402083648027006400083f3002600e2020c01907e6004c0008067007300e4187401980260004020801900fa28ba00cc001003248ea020c01300920102025c06707dd010603381108027000400986590049004e02a8001004a004c11080d50265004e000802516ee020c046801305ba0194020804b0002009405880d514bd01960008041046e012e0008025034a1a3401c804b0d9a09441418bd701ce022a025c1a5007200040328250808300040d2868d0f761b44032804100960942020c001008208da046c16f010f0b9c5fb4083843a071c1744041800200940078001004a196402080a9011901f607f803880f713041ff84e900f500e60258055005a00e202ac05500cb00b4010800b0cb20284009868d01d6) (q (ReplayFast.packedGroup 3 0x360068665000d0036009800c801700644b64009800600140d881c90036118c024803d0426033c0b640078026001c1a640018002008400b8025001e244400580870006001400d81b313ae08cc00e802304c20b041518651062e20ec0f380a50a820022011c013094a00c2007c087001e008c166801d14a9008e176800f010e000c16a8369004500a6009853680470dcc18580130061003e00982ed001e002c00180050062058c0278029004602f2014c1a30356057a007c013000600a4176803080130024007803e805300a41b58377061500a60058087000a007406482ed0026000c01840258006004c0c780790cca) (ReplayFast.packedGroup 2 0x4e03640c080130002000c14e801f0007004c06f4001804200040038003000a0bb400980112229001e1768005015200a2002c2ed0156000c058822f223500060008025002e00840018005036206d40e48009003606cc231823302a20054005800d000e014c20b802d2999)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37856 : (runProg 6 (evenMask 217) (s37856,get4 s37856 0) p37856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h116 h123
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s37856 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3328,Z6983,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1105,Z4905,(R Z7533 u116 116),Z1105⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5537,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2408 48),Z6362,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3553,Z7115,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5089,(R Z7630 u123 123),(R u96 Z1235 96)⟩,⟨Z1975,Z5767,Z1975,Z1975⟩,⟨(R u51 Z2638 51),Z6502,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨(R u75 Z600 75),Z3762,Z7229,(R u75 Z600 75)⟩,⟨(R u32 Z1431 32),Z5263,Z7736,(R u32 Z1431 32)⟩,⟨(R Z2130 u97 97),Z5963,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2865,(R Z6660 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z883,Z4760,(R Z7421 u123 123),Z883⟩,⟨(R u32 Z1575 32),Z5415,(R (R Z7821 u116 116) u123 123),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),(R Z6146 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,Z6853,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3382,Z7005,(R (R Z164 u2 2) u3 3)⟩,⟨Z1139,Z4955,(R (R Z7555 u116 116) u123 123),Z1139⟩,⟨Z1846,Z5634,Z1846,Z1846⟩,⟨(R u48 Z2459 48),Z6405,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z403,Z3619,Z7145,Z403⟩,⟨Z1293,Z5139,Z7657,Z1293⟩,⟨Z2010,Z5792,Z2010,Z2010⟩,⟨Z2748,Z6532,Z2748,Z2748⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3847,Z7250,(R (R Z665 u69 69) u73 73)⟩,⟨Z1483,Z5293,(R Z7758 u116 116),Z1483⟩,⟨Z2165,(R Z6008 u116 116),Z2165,Z2165⟩,⟨Z2958,(R Z6711 u123 123),Z2958,Z2958⟩⟩,⟨⟨(R u66 Z929 66),Z4789,(R Z7451 u123 123),(R u66 Z929 66)⟩,⟨(R u96 Z1607 96),Z5440,(R Z7844 u123 123),(R u96 Z1607 96)⟩,⟨Z2318,Z6198,Z2318,Z2318⟩,⟨Z3158,Z6874,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z263,Z3452,(R (R Z7025 u116 116) u123 123),Z263⟩,⟨Z1165,Z5014,(R Z7582 u116 116),Z1165⟩,⟨Z1899,Z5701,Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z6434,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z472,Z3658,Z7169,Z472⟩,⟨Z1338,Z5189,Z7679,Z1338⟩,⟨Z2029,Z5816,Z2029,Z2029⟩,⟨Z2776,Z6572,Z2776,Z2776⟩⟩,⟨⟨Z702,Z3871,Z7273,Z702⟩,⟨Z1507,Z5322,Z7778,Z1507⟩,⟨Z2192,Z6056,Z2192,Z2192⟩,⟨Z2994,Z6753,Z2994,Z2994⟩⟩,⟨⟨Z1005,Z4815,(R Z7474 u116 116),Z1005⟩,⟨(R u96 Z1649 96),Z5467,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,Z6296,Z2344,Z2344⟩,⟨Z3203,Z6908,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z308,Z3496,Z7086,Z308⟩,⟨Z1196,Z5062,Z7602,Z1196⟩,⟨Z1946,Z5740,Z1946,Z1946⟩,⟨(R Z2574 u116 116),Z6467,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u75 Z548 75),Z3704,Z7208,(R u75 Z548 75)⟩,⟨(R Z1385 u11 11),Z5224,(R Z7706 u116 116),(R Z1385 u11 11)⟩,⟨(R u112 Z2067 112),Z5869,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2815,Z6620,Z2815,Z2815⟩⟩,⟨⟨(R Z749 u11 11),Z4733,Z7398,(R Z749 u11 11)⟩,⟨(R u32 Z1532 32),Z5374,Z7799,(R u32 Z1532 32)⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3056,Z6820,Z3056,Z3056⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4861,(R Z7499 u123 123),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z6326 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3258 u123 123),Z6952,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3337,(R Z6990 u123 123),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1121,Z4921,(R Z7537 u123 123),Z1121⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨(R u112 Z2428 112),Z6374,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z357,Z3560,Z7124,Z357⟩,⟨(R u96 Z1242 96),Z5095,(R Z7637 u116 116),(R u96 Z1242 96)⟩,⟨Z1989,Z5772,Z1989,Z1989⟩,⟨Z2648,(R Z6509 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z621,Z3813,Z7233,Z621⟩,⟨(R u96 Z1445 96),Z5268,(R Z7742 u116 116),(R u96 Z1445 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5974,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2887 u116 116),(R Z6672 u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4769,(R Z7428 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1579 32),Z5422,(R Z7825 u123 123),(R u32 Z1579 32)⟩,⟨(R u112 Z2287 112),(R Z6164 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3139,(R Z6861 u123 123),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3393,Z7009,(R u66 Z180 66)⟩,⟨Z1143,Z4964,(R Z7562 u123 123),Z1143⟩,⟨(R Z1865 u116 116),Z5648,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2465 48),Z6413,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3635,Z7153,(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5156,(R Z7665 u123 123),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2017,Z5800,Z2017,Z2017⟩,⟨(R (R Z2755 u50 50) u53 53),Z6540,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3853,Z7257,(R (R Z670 u69 69) u73 73)⟩,⟨Z1489,Z5305,(R Z7766 u123 123),Z1489⟩,⟨Z2169,Z6020,Z2169,Z2169⟩,⟨(R (R Z2967 u50 50) u57 57),Z6722,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4800,Z7456,(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1629 32),Z5452,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2328,Z6206,Z2328,Z2328⟩,⟨Z3175,Z6887,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3458,(R Z7034 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨Z1180,Z5020,Z7588,Z1180⟩,⟨(R Z1918 u97 97),Z5707,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2485 112),(R Z6444 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z497,Z3665,Z7191,Z497⟩,⟨Z1342,Z5198,(R Z7685 u123 123),Z1342⟩,⟨(R u48 Z2038 48),Z5849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z6584,Z2781,Z2781⟩⟩,⟨⟨Z706,Z3875,Z7277,Z706⟩,⟨Z1511,Z5342,(R Z7782 u116 116),Z1511⟩,⟨Z2206,Z6064,Z2206,Z2206⟩,⟨(R u51 Z3004 51),Z6760,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z1017,Z4821,(R Z7478 u116 116),Z1017⟩,⟨(R u96 Z1653 96),Z5471,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,Z6304,Z2348,Z2348⟩,⟨Z3207,Z6912,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3510,Z7092,(R (R Z321 u3 3) u5 5)⟩,⟨Z1200,Z5068,(R Z7612 u116 116),Z1200⟩,⟨Z1953,Z5746,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6472 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3715,Z7216,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1397,Z5231,Z7714,Z1397⟩,⟨(R u112 Z2074 112),Z5879,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2828,(R Z6630 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z765,Z4737,Z7404,Z765⟩,⟨(R u96 Z1546 96),Z5379,(R Z7803 u116 116),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z6100,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,Z6830,Z3078,Z3078⟩⟩,⟨⟨Z1070,Z4867,Z7511,Z1070⟩,⟨(R u66 Z1754 66),Z5497,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2386 112),Z6334,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,Z6961,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3352,Z6996,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1126,Z4932,(R Z7546 u116 116),Z1126⟩,⟨Z1827,Z5597,Z1827,Z1827⟩,⟨(R u112 Z2432 112),Z6388,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z375,Z3595,(R Z7131 u116 116),Z375⟩,⟨Z1250,Z5105,Z7645,Z1250⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z628,Z3826,Z7238,Z628⟩,⟨(R u96 Z1456 96),Z5274,Z7750,(R u96 Z1456 96)⟩,⟨Z2145,Z5986,Z2145,Z2145⟩,⟨(R u113 Z2924 113),Z6688,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u66 Z921 66),Z4774,Z7437,(R u66 Z921 66)⟩,⟨(R u96 Z1599 96),Z5432,Z7829,(R u96 Z1599 96)⟩,⟨Z2307,Z6180,Z2307,Z2307⟩,⟨Z3150,Z6866,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z184,Z3399,Z7017,Z184⟩,⟨Z1147,Z4984,Z7569,Z1147⟩,⟨(R Z1869 u116 116),Z5662,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2473 112),Z6418,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3642,Z7157,(R u9 (R u1 Z426 1) 9)⟩,⟨Z1316,Z5163,Z7670,Z1316⟩,⟨Z2021,Z5808,Z2021,Z2021⟩,⟨Z2764,Z6550,Z2764,Z2764⟩⟩,⟨⟨Z678,Z3859,Z7261,Z678⟩,⟨Z1499,Z5309,(R Z7770 u116 116),Z1499⟩,⟨Z2182,Z6035,Z2182,Z2182⟩,⟨Z2979,(R Z6729 u123 123),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4805,(R Z7462 u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1640 32),Z5456,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2333,Z6216,Z2333,Z2333⟩,⟨Z3182,(R Z6895 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z287,Z3464,(R Z7047 u116 116),Z287⟩,⟨Z1186,Z5028,Z7593,Z1186⟩,⟨(R (R Z1923 u69 69) u97 97),Z5714,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2515 113),Z6452,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z501,Z3672,Z7195,Z501⟩,⟨Z1354,Z5211,Z7693,Z1354⟩,⟨(R u48 Z2045 48),Z5860,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,(R Z6594 u123 123),Z2785,Z2785⟩⟩,⟨⟨Z724,Z3879,(R (R Z7281 u116 116) u123 123),Z724⟩,⟨Z1515,Z5363,(R Z7786 u116 116),Z1515⟩,⟨Z2217,Z6076,Z2217,Z2217⟩,⟨Z3009,(R Z6791 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z1036,Z4839,Z7487,Z1036⟩,⟨(R u96 Z1657 96),Z5476,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,Z6936,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z334,Z3519,Z7097,Z334⟩,⟨(R u32 Z1210 32),Z5072,(R Z7616 u123 123),(R u32 Z1210 32)⟩,⟨Z1958,Z5751,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6484,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z585,Z3735,Z7220,Z585⟩,⟨(R Z1408 u123 123),Z5239,(R Z7719 u116 116),(R Z1408 u123 123)⟩,⟨(R u9 Z2087 9),Z5907,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2835 u115 115),Z6640,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4746,(R Z7409 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1556 96),Z5389,(R Z7807 u116 116),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z6114,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3103 u116 116) u123 123),Z6835,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4872,Z7518,(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1759 u97 97),Z5502,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2390 112),(R Z6342 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6966,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3373,Z7001,Z158⟩,⟨Z1130,Z4939,(R Z7550 u123 123),Z1130⟩,⟨Z1840,Z5610,Z1840,Z1840⟩,⟨(R u112 Z2436 112),Z6398,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z380,Z3615,Z7138,Z380⟩,⟨(R (R Z1276 u17 17) u57 57),Z5117,Z7653,(R (R Z1276 u17 17) u57 57)⟩,⟨Z2004,Z5785,Z2004,Z2004⟩,⟨(R u113 Z2724 113),Z6524,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u9 Z637 9),Z3830,Z7244,(R u9 Z637 9)⟩,⟨Z1475,Z5283,(R Z7754 u116 116),Z1475⟩,⟨Z2156,Z5996,Z2156,Z2156⟩,⟨(R u113 Z2937 113),(R Z6696 u123 123),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u66 Z925 66),Z4780,(R Z7442 u123 123),(R u66 Z925 66)⟩,⟨(R u96 Z1603 96),Z5436,(R (R Z7835 u116 116) u123 123),(R u96 Z1603 96)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3154,(R Z6870 u116 116),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3436,Z7021,(R Z192 u67 67)⟩,⟨Z1160,Z5003,Z7578,Z1160⟩,⟨(R (R Z1892 u33 33) u53 53),Z5679,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6426 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u9 Z465 9),Z3651,Z7163,(R u9 Z465 9)⟩,⟨Z1333,Z5184,(R Z7674 u116 116),Z1333⟩,⟨Z2025,Z5812,Z2025,Z2025⟩,⟨Z2772,(R Z6562 u123 123),Z2772,Z2772⟩⟩,⟨⟨Z693,Z3863,Z7265,Z693⟩,⟨Z1503,Z5316,(R Z7774 u123 123),Z1503⟩,⟨Z2186,Z6046,Z2186,Z2186⟩,⟨Z2990,Z6747,Z2990,Z2990⟩⟩,⟨⟨Z993,Z4809,Z7470,Z993⟩,⟨(R u96 Z1645 96),Z5461,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,Z6224,Z2340,Z2340⟩,⟨Z3192,Z6904,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3489,Z7068,(R u66 Z292 66)⟩,⟨Z1191,Z5056,Z7598,Z1191⟩,⟨Z1930,Z5721,Z1930,Z1930⟩,⟨(R u113 Z2555 113),Z6458,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u66 Z505 66),Z3680,(R Z7200 u123 123),(R u66 Z505 66)⟩,⟨Z1358,Z5217,Z7700,Z1358⟩,⟨(R u112 Z2058 112),Z5865,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R Z6606 u116 116),Z2795,Z2795⟩⟩,⟨⟨(R Z745 u11 11),Z3883,Z7286,(R Z745 u11 11)⟩,⟨Z1519,Z5370,(R Z7794 u123 123),Z1519⟩,⟨(R u75 Z2228 75),Z6084,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u51 Z3019 51),Z6807,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z1040 u116 116),Z4854,Z7492,(R Z1040 u116 116)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5480,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6319,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,Z6943,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3525,Z7107,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5078,(R (R Z7621 u116 116) u123 123),(R u32 Z1219 32)⟩,⟨Z1971,Z5758,Z1971,Z1971⟩,⟨(R u51 Z2634 51),Z6492,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z591,Z3758,Z7224,Z591⟩,⟨(R u32 Z1424 32),Z5253,(R Z7728 u123 123),(R u32 Z1424 32)⟩,⟨Z2110,Z5955,Z2110,Z2110⟩,⟨Z2840,Z6652,Z2840,Z2840⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4753,Z7414,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1560 96),Z5411,(R Z7817 u123 123),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z6130,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z6847,Z3115,Z3115⟩⟩,⟨⟨Z1096,Z4898,Z7527,Z1096⟩,⟨(R (R Z1787 u3 3) u33 33),Z5506,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2404 48),Z6350,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6975,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3331,Z6985,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1112,Z4911,Z7534,Z1112⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5543,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2409 48),Z6364,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z353,Z3555,(R Z7116 u123 123),Z353⟩,⟨(R u96 Z1236 96),Z5091,(R Z7632 u123 123),(R u96 Z1236 96)⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,⟨Z2645,Z6504,Z2645,Z2645⟩⟩,⟨⟨Z617,Z3763,Z7230,Z617⟩,⟨(R u32 Z1432 32),Z5264,Z7737,(R u32 Z1432 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5964,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2866,(R Z6662 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z894,Z4761,Z7423,Z894⟩,⟨(R u32 Z1576 32),Z5416,(R Z7822 u116 116),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),(R Z6148 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,(R Z6854 u123 123),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3384,Z7006,(R (R Z165 u2 2) u3 3)⟩,⟨Z1140,Z4957,(R Z7556 u116 116),Z1140⟩,⟨Z1848,Z5635,Z1848,Z1848⟩,⟨(R u48 Z2461 48),Z6406,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z404,Z3620,(R Z7146 u116 116),Z404⟩,⟨(R (R Z1301 u73 73) u81 81),Z5143,(R Z7658 u123 123),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2014,Z5797,Z2014,Z2014⟩,⟨Z2749,Z6534,Z2749,Z2749⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3848,(R Z7251 u116 116),(R (R Z666 u69 69) u73 73)⟩,⟨Z1484,Z5298,Z7760,Z1484⟩,⟨Z2166,Z6012,Z2166,Z2166⟩,⟨Z2959,(R Z6712 u123 123),Z2959,Z2959⟩⟩,⟨⟨(R Z931 u81 81),Z4790,Z7453,(R Z931 u81 81)⟩,⟨(R u96 Z1608 96),Z5441,(R Z7851 u123 123),(R u96 Z1608 96)⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨Z3163,(R Z6879 u123 123),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z267,Z3454,(R Z7026 u116 116),Z267⟩,⟨Z1167,Z5016,Z7583,Z1167⟩,⟨Z1900,Z5702,Z1900,Z1900⟩,⟨(R u112 Z2482 112),Z6436,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z475,Z3660,(R Z7172 u123 123),Z475⟩,⟨Z1339,Z5191,(R Z7680 u123 123),Z1339⟩,⟨Z2030,Z5835,Z2030,Z2030⟩,⟨Z2777,Z6576,Z2777,Z2777⟩⟩,⟨⟨Z703,Z3872,Z7274,Z703⟩,⟨Z1508,Z5330,Z7779,Z1508⟩,⟨Z2200,Z6058,Z2200,Z2200⟩,⟨Z2995,Z6755,Z2995,Z2995⟩⟩,⟨⟨Z1014,Z4816,(R Z7475 u116 116),Z1014⟩,⟨(R u96 Z1650 96),Z5468,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨Z3204,Z6909,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z309,Z3498,Z7087,Z309⟩,⟨Z1197,Z5063,(R Z7603 u123 123),Z1197⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6468,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨(R u75 Z557 75),Z3708,(R Z7209 u116 116),(R u75 Z557 75)⟩,⟨Z1388,Z5225,Z7708,Z1388⟩,⟨(R u112 Z2070 112),Z5870,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2821,(R Z6624 u123 123),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z761 75),Z4734,Z7399,(R u75 Z761 75)⟩,⟨(R u32 Z1533 32),Z5375,Z7800,(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),(R Z6094 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3073,Z6822,Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4863,Z7503,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1750,Z5493,Z1750,Z1750⟩,⟨(R u112 Z2377 112),(R Z6328 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3260 u123 123),(R Z6953 u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3339,Z6992,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1122,Z4923,Z7539,Z1122⟩,⟨Z1821,Z5561,Z1821,Z1821⟩,⟨(R u112 Z2429 112),(R Z6378 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z359,Z3564,(R Z7126 u123 123),Z359⟩,⟨(R u96 Z1244 96),Z5097,Z7639,(R u96 Z1244 96)⟩,⟨Z1990,Z5773,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6510 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z622,Z3816,Z7234,Z622⟩,⟨(R u96 Z1446 96),Z5269,(R Z7746 u123 123),(R u96 Z1446 96)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z2890,Z6676,Z2890,Z2890⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4770,Z7430,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1580 32),Z5423,Z7826,(R u32 Z1580 32)⟩,⟨Z2292,Z6174,Z2292,Z2292⟩,⟨Z3141,(R Z6863 u116 116),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3394,(R Z7010 u116 116),(R u66 Z181 66)⟩,⟨Z1144,Z4969,(R Z7564 u123 123),Z1144⟩,⟨Z1866,Z5649,Z1866,Z1866⟩,⟨(R u48 Z2469 48),Z6414,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3637,Z7154,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1307,Z5158,(R Z7667 u116 116),Z1307⟩,⟨Z2018,Z5801,Z2018,Z2018⟩,⟨(R (R Z2756 u50 50) u53 53),Z6544,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z671,Z3854,Z7258,Z671⟩,⟨Z1490,Z5306,Z7767,Z1490⟩,⟨Z2170,(R Z6022 u123 123),Z2170,Z2170⟩,⟨(R (R Z2970 u50 50) u57 57),Z6724,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z967,Z4802,Z7457,Z967⟩,⟨(R u32 Z1632 32),Z5453,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2330,Z6208,Z2330,Z2330⟩,⟨Z3176,Z6891,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3460,(R Z7036 u123 123),(R u66 Z284 66)⟩,⟨Z1181,Z5024,Z7590,Z1181⟩,⟨(R (R Z1919 u69 69) u97 97),Z5708,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2487 112),Z6446,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z498,Z3666,Z7192,Z498⟩,⟨Z1343,Z5203,(R Z7687 u123 123),Z1343⟩,⟨(R u48 Z2039 48),Z5850,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z6586,Z2782,Z2782⟩⟩,⟨⟨Z720,Z3876,(R Z7278 u116 116),Z720⟩,⟨Z1512,Z5345,(R Z7783 u116 116),Z1512⟩,⟨(R Z2211 u11 11),Z6066,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3005,Z6761,Z3005,Z3005⟩⟩,⟨⟨Z1018,Z4825,(R Z7481 u123 123),Z1018⟩,⟨(R u96 Z1654 96),Z5473,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z6306,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,Z6913,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3512,(R Z7093 u123 123),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z5069,Z7613,(R u32 Z1203 32)⟩,⟨Z1955,Z5747,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6476,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3716,Z7217,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u75 Z1398 75),Z5232,(R Z7716 u123 123),(R u75 Z1398 75)⟩,⟨(R u112 Z2076 112),Z5887,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2829,(R Z6632 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u75 Z768 75),Z4740,(R Z7405 u116 116),(R u75 Z768 75)⟩,⟨(R u96 Z1547 96),Z5380,(R Z7804 u116 116),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),Z6102,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3099 u116 116) u123 123),Z6831,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z1077,Z4868,Z7513,Z1077⟩,⟨(R u66 Z1756 66),Z5498,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2387 112),Z6336,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6962,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3357,Z6997,(R u66 (R u65 Z71 65) 66)⟩,⟨Z1127,Z4933,Z7547,Z1127⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u112 Z2433 112),Z6392,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z377,Z3596,Z7132,Z377⟩,⟨Z1254,Z5106,(R Z7646 u116 116),Z1254⟩,⟨Z1997,Z5782,Z1997,Z1997⟩,⟨(R u113 Z2718 113),Z6518,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u9 Z630 9),Z3827,Z7239,(R u9 Z630 9)⟩,⟨(R u96 Z1457 96),Z5277,Z7751,(R u96 Z1457 96)⟩,⟨Z2146,Z5990,Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z6692,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z922,Z4775,(R Z7438 u116 116),Z922⟩,⟨(R u96 Z1600 96),Z5433,(R Z7830 u123 123),(R u96 Z1600 96)⟩,⟨Z2308,Z6182,Z2308,Z2308⟩,⟨Z3151,(R Z6867 u123 123),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z185,Z3403,Z7018,Z185⟩,⟨Z1148,Z4992,Z7571,Z1148⟩,⟨(R Z1870 u116 116),Z5671,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2474 112),Z6421,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R u9 Z429 9) u11 11),Z3644,(R Z7158 u116 116),(R (R u9 Z429 9) u11 11)⟩,⟨Z1317,Z5164,(R Z7671 u123 123),Z1317⟩,⟨Z2022,Z5809,Z2022,Z2022⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨Z679,Z3860,Z7262,Z679⟩,⟨Z1500,Z5312,Z7771,Z1500⟩,⟨Z2183,Z6036,Z2183,Z2183⟩,⟨Z2984,Z6741,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4806,(R Z7466 u123 123),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1642 32),Z5458,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2334,Z6218,Z2334,Z2334⟩,⟨Z3184,(R Z6899 u123 123),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z289,Z3465,Z7048,Z289⟩,⟨Z1187,Z5051,Z7594,Z1187⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6454,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨(R u66 Z502 66),Z3675,(R Z7196 u116 116),(R u66 Z502 66)⟩,⟨Z1355,Z5212,(R Z7695 u123 123),Z1355⟩,⟨(R u48 Z2047 48),Z5862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,(R Z6596 u123 123),Z2786,Z2786⟩⟩,⟨⟨Z738,Z3880,(R Z7282 u116 116),Z738⟩,⟨Z1516,Z5364,(R Z7789 u123 123),Z1516⟩,⟨(R u75 Z2219 75),(R Z6078 u116 116),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u51 Z3016 51),Z6796,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z1037 u116 116),Z4848,(R Z7488 u123 123),(R Z1037 u116 116)⟩,⟨(R u96 Z1658 96),Z5477,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z6314,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3223,Z6937,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z335,Z3521,Z7100,Z335⟩,⟨(R u32 Z1215 32),Z5073,(R Z7618 u116 116),(R u32 Z1215 32)⟩,⟨Z1959,Z5752,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6486 u123 123),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z587 u11 11),Z3739,(R Z7221 u116 116),(R Z587 u11 11)⟩,⟨(R u32 Z1414 32),Z5242,(R Z7720 u116 116),(R u32 Z1414 32)⟩,⟨(R u9 Z2090 9),Z5938,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2836 u115 115),Z6644,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4750,Z7410,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1557 96),Z5401,(R Z7810 u123 123),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6118,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R Z6837 u123 123),Z3105,Z3105⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4874,(R Z7520 u123 123),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨Z2401,(R Z6344 u123 123),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6967,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3375,Z7002,Z159⟩,⟨Z1131,Z4942,(R Z7552 u116 116),Z1131⟩,⟨Z1843,Z5614,Z1843,Z1843⟩,⟨(R u112 Z2437 112),Z6400,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z382,Z3616,(R Z7139 u116 116),Z382⟩,⟨Z1281,Z5122,(R Z7654 u116 116),Z1281⟩,⟨Z2006,Z5786,Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z6526 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z648,Z3831,(R Z7246 u123 123),Z648⟩,⟨Z1480,Z5287,(R Z7755 u116 116),Z1480⟩,⟨Z2158,Z5998,Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6700,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u66 Z926 66),Z4781,Z7446,(R u66 Z926 66)⟩,⟨(R u96 Z1604 96),Z5437,(R Z7837 u116 116),(R u96 Z1604 96)⟩,⟨Z2314,Z6190,Z2314,Z2314⟩,⟨Z3155,(R Z6871 u116 116),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z247,Z3437,(R Z7022 u116 116),Z247⟩,⟨Z1161,Z5007,Z7579,Z1161⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5692,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z6428 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u9 Z466 9),Z3652,(R Z7165 u123 123),(R u9 Z466 9)⟩,⟨Z1335,Z5185,(R Z7675 u116 116),Z1335⟩,⟨Z2026,Z5813,Z2026,Z2026⟩,⟨Z2773,(R Z6564 u123 123),Z2773,Z2773⟩⟩,⟨⟨Z694,Z3866,(R Z7266 u116 116),Z694⟩,⟨Z1504,Z5317,Z7775,Z1504⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨Z2991,Z6750,Z2991,Z2991⟩⟩,⟨⟨Z995,Z4810,Z7471,Z995⟩,⟨(R u96 Z1646 96),Z5462,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,(R Z6226 u123 123),Z2341,Z2341⟩,⟨Z3193,Z6905,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z293,Z3491,(R Z7080 u123 123),Z293⟩,⟨Z1192,Z5058,(R Z7599 u116 116),Z1192⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u113 Z2556 113),Z6460,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3684,Z7202,(R Z508 u73 73)⟩,⟨Z1359,Z5219,Z7701,Z1359⟩,⟨(R u112 Z2061 112),Z5866,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,(R Z6608 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R Z746 u11 11),Z3884,(R Z7288 u123 123),(R Z746 u11 11)⟩,⟨(R u32 Z1520 32),Z5371,(R Z7796 u123 123),(R u32 Z1520 32)⟩,⟨(R u75 Z2230 75),Z6086,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3022 u57 57),Z6808,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z1041 u116 116),Z4858,Z7494,(R Z1041 u116 116)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5483,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6320,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3235,(R Z6944 u123 123),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3528,Z7109,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5081,(R Z7622 u116 116),(R u32 Z1221 32)⟩,⟨Z1972,Z5759,Z1972,Z1972⟩,⟨(R u51 Z2635 51),Z6494,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R u75 Z593 75),Z3759,(R Z7225 u123 123),(R u75 Z593 75)⟩,⟨(R u32 Z1425 32),Z5254,(R Z7730 u123 123),(R u32 Z1425 32)⟩,⟨Z2112,Z5956,Z2112,Z2112⟩,⟨Z2841,(R Z6654 u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4754,Z7416,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1561 96),Z5412,(R Z7818 u116 116),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z6134,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,Z6848,Z3121,Z3121⟩⟩,⟨⟨Z1099,Z4900,(R Z7529 u123 123),Z1099⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,⟨(R u48 Z2405 48),Z6354,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,(R Z6976 u116 116),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3333,(R Z6986 u116 116),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1114,Z4916,Z7535,Z1114⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u48 Z2410 48),Z6366,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z354,Z3557,Z7119,Z354⟩,⟨(R u96 Z1238 96),Z5092,Z7634,(R u96 Z1238 96)⟩,⟨Z1977,Z5770,Z1977,Z1977⟩,⟨Z2646,Z6506,Z2646,Z2646⟩⟩,⟨⟨Z618,Z3764,Z7231,Z618⟩,⟨(R u96 Z1440 96),Z5266,(R Z7739 u123 123),(R u96 Z1440 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5970,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2869,(R Z6664 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4767,Z7425,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1577 32),Z5417,Z7823,(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),Z6154,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3137,Z6855,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3388,(R Z7007 u123 123),(R u66 Z178 66)⟩,⟨Z1141,Z4959,Z7557,Z1141⟩,⟨Z1851,Z5636,Z1851,Z1851⟩,⟨(R u48 Z2462 48),Z6407,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z405,Z3632,(R Z7150 u123 123),Z405⟩,⟨(R (R Z1304 u73 73) u81 81),Z5147,Z7660,(R (R Z1304 u73 73) u81 81)⟩,⟨Z2015,Z5798,Z2015,Z2015⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨(R Z667 u73 73),Z3849,Z7254,(R Z667 u73 73)⟩,⟨Z1485,Z5303,(R Z7764 u123 123),Z1485⟩,⟨Z2167,Z6016,Z2167,Z2167⟩,⟨Z2962,Z6713,Z2962,Z2962⟩⟩,⟨⟨Z936,Z4794,Z7454,Z936⟩,⟨(R u32 Z1627 32),Z5442,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z6202,Z2326,Z2326⟩,⟨Z3166,(R Z6881 u123 123),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3455,Z7030,(R (R Z268 u2 2) u5 5)⟩,⟨Z1175,Z5017,Z7584,Z1175⟩,⟨Z1905,Z5704,Z1905,Z1905⟩,⟨(R u112 Z2483 112),Z6440,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z478,Z3661,Z7188,Z478⟩,⟨Z1340,Z5192,Z7681,Z1340⟩,⟨(R u48 Z2032 48),Z5847,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2779,(R Z6578 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z704,Z3873,Z7275,Z704⟩,⟨Z1509,Z5333,(R Z7780 u123 123),Z1509⟩,⟨Z2201,Z6062,Z2201,Z2201⟩,⟨Z2997,Z6757,Z2997,Z2997⟩⟩,⟨⟨Z1015,Z4817,(R Z7476 u116 116),Z1015⟩,⟨(R u96 Z1651 96),Z5469,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2346,Z6300,Z2346,Z2346⟩,⟨Z3205,Z6910,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z310,Z3500,Z7088,Z310⟩,⟨Z1198,Z5065,(R Z7606 u116 116),Z1198⟩,⟨Z1950,Z5744,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6469 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3710,Z7210,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u75 Z1389 75),Z5227,(R Z7710 u123 123),(R u75 Z1389 75)⟩,⟨(R u112 Z2071 112),Z5871,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2822,Z6628,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z762 75),Z4735,Z7400,(R u75 Z762 75)⟩,⟨(R u32 Z1534 32),Z5377,(R Z7801 u123 123),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),(R Z6096 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,(R Z6823 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4865,Z7505,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u66 Z1751 66),Z5494,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2378 112),Z6330,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3261,(R Z6957 u123 123),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3341,Z6994,(R u66 (R u65 Z68 65) 66)⟩,⟨Z1124,Z4927,(R Z7540 u116 116),Z1124⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨(R u112 Z2430 112),(R Z6380 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z360,Z3575,Z7128,Z360⟩,⟨(R u96 Z1245 96),Z5100,(R Z7641 u123 123),(R u96 Z1245 96)⟩,⟨Z1992,Z5779,Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R Z6512 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u9 Z624 9),Z3817,(R Z7236 u123 123),(R u9 Z624 9)⟩,⟨(R u96 Z1450 96),Z5270,(R Z7748 u116 116),(R u96 Z1450 96)⟩,⟨Z2138,Z5982,Z2138,Z2138⟩,⟨(R Z2891 u116 116),Z6680,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4771,(R Z7432 u123 123),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5424,Z7827,(R u32 Z1581 32)⟩,⟨Z2295,Z6175,Z2295,Z2295⟩,⟨Z3143,Z6864,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3395,(R Z7014 u123 123),(R u66 Z182 66)⟩,⟨Z1145,Z4971,(R Z7566 u123 123),Z1145⟩,⟨(R Z1867 u116 116),Z5652,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2471 48),Z6415,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3639,Z7155,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1312,Z5160,Z7668,Z1312⟩,⟨Z2019,Z5803,Z2019,Z2019⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6546 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z676,Z3855,(R Z7259 u116 116),Z676⟩,⟨Z1497,Z5307,(R Z7768 u123 123),Z1497⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨(R (R Z2971 u50 50) u57 57),Z6726,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4803,(R Z7459 u123 123),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1636 32),Z5454,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2331,(R Z6210 u116 116),Z2331,Z2331⟩,⟨Z3179,Z6892,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3462,Z7039,(R u66 Z285 66)⟩,⟨Z1184,Z5025,(R Z7591 u116 116),Z1184⟩,⟨(R (R Z1920 u69 69) u97 97),Z5712,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2507 113),Z6448,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u66 Z499 66),Z3668,Z7193,(R u66 Z499 66)⟩,⟨Z1351,Z5208,Z7690,Z1351⟩,⟨(R u48 Z2041 48),Z5852,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,Z6588,Z2783,Z2783⟩⟩,⟨⟨Z721,Z3877,(R Z7279 u116 116),Z721⟩,⟨Z1513,Z5353,(R Z7784 u116 116),Z1513⟩,⟨(R Z2212 u11 11),Z6070,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3006,(R Z6762 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z1021,Z4827,(R Z7484 u123 123),Z1021⟩,⟨(R u96 Z1655 96),Z5474,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6308,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3210,(R Z6915 u123 123),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3515,Z7094,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5070,Z7614,(R u32 Z1206 32)⟩,⟨Z1956,Z5748,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6478,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z565,Z3719,Z7218,Z565⟩,⟨(R u75 Z1400 75),Z5236,Z7717,(R u75 Z1400 75)⟩,⟨Z2083,Z5895,Z2083,Z2083⟩,⟨Z2833,Z6636,Z2833,Z2833⟩⟩,⟨⟨Z774,Z4741,Z7407,Z774⟩,⟨(R u96 Z1548 96),Z5381,(R Z7805 u116 116),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z6110,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3100 u116 116) u123 123),Z6832,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z1083,Z4869,Z7515,Z1083⟩,⟨(R u66 Z1757 66),Z5499,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2388 112),Z6338,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6964,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3359,(R Z6999 u123 123),(R u66 Z87 66)⟩,⟨Z1128,Z4937,Z7548,Z1128⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u112 Z2434 112),(R Z6394 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z378,Z3613,Z7136,Z378⟩,⟨(R u9 Z1257 9),Z5107,(R Z7650 u123 123),(R u9 Z1257 9)⟩,⟨Z1998,Z5783,Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z6520,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u9 Z631 9),Z3828,Z7241,(R u9 Z631 9)⟩,⟨(R u96 Z1458 96),Z5280,(R Z7752 u123 123),(R u96 Z1458 96)⟩,⟨Z2150,Z5992,Z2150,Z2150⟩,⟨(R u113 Z2928 113),(R Z6693 u123 123),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u66 Z923 66),Z4776,Z7439,(R u66 Z923 66)⟩,⟨(R u96 Z1601 96),Z5434,Z7831,(R u96 Z1601 96)⟩,⟨Z2309,Z6184,Z2309,Z2309⟩,⟨Z3152,Z6868,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z186,Z3433,Z7019,Z186⟩,⟨Z1151,Z5001,(R Z7572 u116 116),Z1151⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨(R u112 Z2475 112),Z6422,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z459,Z3647,(R Z7160 u116 116),Z459⟩,⟨Z1325,Z5177,Z7672,Z1325⟩,⟨Z2023,Z5810,Z2023,Z2023⟩,⟨Z2770,Z6556,Z2770,Z2770⟩⟩,⟨⟨Z680,Z3861,(R Z7263 u123 123),Z680⟩,⟨Z1501,Z5313,Z7772,Z1501⟩,⟨Z2184,Z6042,Z2184,Z2184⟩,⟨Z2988,Z6743,Z2988,Z2988⟩⟩,⟨⟨Z989,Z4807,(R Z7468 u116 116),Z989⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,Z6220,Z2338,Z2338⟩,⟨Z3189,Z6902,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3467,Z7049,(R u66 Z290 66)⟩,⟨Z1189,Z5053,(R Z7595 u123 123),Z1189⟩,⟨Z1925,Z5716,Z1925,Z1925⟩,⟨(R u113 Z2553 113),Z6456,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u66 Z503 66),Z3677,Z7197,(R u66 Z503 66)⟩,⟨Z1356,Z5213,Z7698,Z1356⟩,⟨(R u48 Z2048 48),Z5863,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2787,Z6600,Z2787,Z2787⟩⟩,⟨⟨Z739,Z3881,Z7284,Z739⟩,⟨Z1517,Z5368,Z7791,Z1517⟩,⟨(R u75 Z2224 75),(R Z6080 u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u51 Z3017 51),Z6797,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z1038 u116 116),Z4849,Z7490,(R Z1038 u116 116)⟩,⟨Z1712,Z5478,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6315,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,Z6939,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z336,Z3522,(R Z7101 u116 116),Z336⟩,⟨(R u32 Z1216 32),Z5074,(R Z7619 u116 116),(R u32 Z1216 32)⟩,⟨Z1960,Z5753,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6488 u123 123),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z588 u11 11),Z3741,Z7222,(R Z588 u11 11)⟩,⟨(R u32 Z1419 32),Z5243,(R (R Z7721 u116 116) u123 123),(R u32 Z1419 32)⟩,⟨(R u9 Z2096 9),Z5942,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2838 u115 115),(R Z6646 u123 123),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4751,Z7412,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1558 96),Z5409,(R Z7813 u123 123),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z6122,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,Z6841,Z3108,Z3108⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4875,Z7524,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6346,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6969 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3378,(R Z7003 u116 116),Z160⟩,⟨Z1134,Z4952,(R Z7553 u116 116),Z1134⟩,⟨Z1844,Z5618,Z1844,Z1844⟩,⟨(R u48 Z2456 48),Z6402,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z400,Z3617,Z7142,Z400⟩,⟨Z1284,Z5137,Z7655,Z1284⟩,⟨Z2007,Z5787,Z2007,Z2007⟩,⟨(R u113 Z2726 113),(R Z6528 u123 123),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z654,Z3832,Z7247,Z654⟩,⟨Z1481,Z5288,(R Z7756 u116 116),Z1481⟩,⟨Z2159,Z6002,Z2159,Z2159⟩,⟨(R Z2942 u123 123),(R Z6704 u123 123),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z927,Z4784,(R Z7447 u116 116),Z927⟩,⟨(R u96 Z1605 96),Z5438,(R (R Z7838 u116 116) u123 123),(R u96 Z1605 96)⟩,⟨Z2315,Z6194,Z2315,Z2315⟩,⟨Z3156,(R (R Z6872 u116 116) u123 123),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z261,Z3439,(R Z7023 u116 116),Z261⟩,⟨Z1162,Z5012,Z7580,Z1162⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5697,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6430,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u9 Z469 9),Z3654,Z7167,(R u9 Z469 9)⟩,⟨Z1336,Z5186,(R (R Z7676 u116 116) u123 123),Z1336⟩,⟨Z2027,Z5814,Z2027,Z2027⟩,⟨Z2774,Z6568,Z2774,Z2774⟩⟩,⟨⟨Z695,Z3868,(R Z7270 u123 123),Z695⟩,⟨Z1505,Z5318,(R Z7776 u116 116),Z1505⟩,⟨Z2188,Z6050,Z2188,Z2188⟩,⟨Z2992,Z6751,Z2992,Z2992⟩⟩,⟨⟨Z997,Z4811,(R Z7472 u123 123),Z997⟩,⟨(R u96 Z1647 96),Z5463,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,Z6230,Z2342,Z2342⟩,⟨Z3194,Z6906,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3493,Z7083,(R Z297 u69 69)⟩,⟨Z1193,Z5059,Z7600,Z1193⟩,⟨Z1934,Z5724,Z1934,Z1934⟩,⟨(R u113 Z2557 113),Z6462,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u75 Z544 75),Z3697,Z7204,(R u75 Z544 75)⟩,⟨Z1360,Z5221,(R Z7703 u123 123),Z1360⟩,⟨(R u112 Z2064 112),Z5867,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,Z6612,Z2797,Z2797⟩⟩,⟨⟨(R Z747 u11 11),Z3885,(R Z7290 u123 123),(R Z747 u11 11)⟩,⟨(R u32 Z1522 32),Z5372,(R Z7797 u116 116),(R u32 Z1522 32)⟩,⟨(R u75 Z2233 75),Z6088,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3052,Z6809,Z3052,Z3052⟩⟩,⟨⟨Z1042,Z4859,(R Z7495 u116 116),Z1042⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6322,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,Z6946,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3531,Z7111,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z5087,(R Z7625 u123 123),(R u96 Z1229 96)⟩,⟨Z1973,Z5760,Z1973,Z1973⟩,⟨(R u51 Z2636 51),Z6496,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R u75 Z595 75),Z3760,Z7227,(R u75 Z595 75)⟩,⟨(R u32 Z1426 32),Z5257,Z7734,(R u32 Z1426 32)⟩,⟨Z2115,Z5958,Z2115,Z2115⟩,⟨Z2861,(R Z6656 u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4758,(R Z7417 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),Z5413,(R Z7819 u116 116),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),Z6138,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6849,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1101,Z4903,Z7531,Z1101⟩,⟨(R (R Z1812 u97 97) u115 115),Z5508,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2406 48),Z6356,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,(R Z6980 u123 123),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3335,Z6988,(R u66 (R u65 Z65 65) 66)⟩,⟨Z1119,Z4920,Z7536,Z1119⟩,⟨Z1819,Z5548,Z1819,Z1819⟩,⟨(R u48 Z2411 48),Z6370,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z356,Z3559,(R Z7122 u116 116),Z356⟩,⟨(R u96 Z1241 96),Z5093,Z7636,(R u96 Z1241 96)⟩,⟨Z1988,Z5771,Z1988,Z1988⟩,⟨Z2647,Z6508,Z2647,Z2647⟩⟩,⟨⟨(R u9 Z619 9),Z3810,(R Z7232 u116 116),(R u9 Z619 9)⟩,⟨(R u96 Z1444 96),Z5267,Z7741,(R u96 Z1444 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5972,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2870,(R (R Z6668 u116 116) u123 123),Z2870,Z2870⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4768,Z7427,(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1578 32),Z5418,Z7824,(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),Z6160,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3138,Z6856,Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3392,Z7008,(R u66 Z179 66)⟩,⟨Z1142,Z4961,(R Z7559 u123 123),Z1142⟩,⟨Z1853,Z5647,Z1853,Z1853⟩,⟨(R u48 Z2463 48),Z6410,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3633,(R Z7152 u116 116),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5148,(R Z7661 u116 116),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2016,Z5799,Z2016,Z2016⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3852,(R Z7255 u123 123),(R (R Z669 u69 69) u73 73)⟩,⟨Z1486,Z5304,Z7765,Z1486⟩,⟨Z2168,Z6018,Z2168,Z2168⟩,⟨Z2965,Z6721,Z2965,Z2965⟩⟩,⟨⟨(R u51 Z943 51),Z4799,(R Z7455 u116 116),(R u51 Z943 51)⟩,⟨(R u32 Z1628 32),Z5443,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,Z6204,Z2327,Z2327⟩,⟨Z3167,(R Z6883 u123 123),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3456,(R Z7032 u123 123),(R (R Z270 u2 2) u5 5)⟩,⟨Z1178,Z5019,(R Z7586 u123 123),Z1178⟩,⟨Z1911,Z5706,Z1911,Z1911⟩,⟨(R u112 Z2484 112),(R Z6442 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u66 Z496 66),Z3663,Z7190,(R u66 Z496 66)⟩,⟨Z1341,Z5193,(R Z7683 u123 123),Z1341⟩,⟨(R u48 Z2035 48),Z5848,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,(R Z6580 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z705,Z3874,(R Z7276 u123 123),Z705⟩,⟨Z1510,Z5337,Z7781,Z1510⟩,⟨Z2203,Z6063,Z2203,Z2203⟩,⟨Z2998,(R Z6758 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z1016,Z4818,(R (R Z7477 u116 116) u123 123),Z1016⟩,⟨(R u96 Z1652 96),Z5470,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨Z3206,(R Z6911 u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z320,Z3505,Z7091,Z320⟩,⟨Z1199,Z5066,(R Z7610 u123 123),Z1199⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6470 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3713,(R Z7213 u123 123),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u75 Z1394 75),Z5230,(R Z7712 u116 116),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),Z5872,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2823,(R Z6629 u116 116),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z763 75),Z4736,Z7402,(R u75 Z763 75)⟩,⟨(R u32 Z1535 32),Z5378,Z7802,(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z6098,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,Z6826,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4866,(R Z7506 u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u66 Z1753 66),Z5495,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2385 112),Z6332,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3262 u123 123),Z6960,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3351,(R Z6995 u116 116),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1125,Z4929,(R Z7544 u123 123),Z1125⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R u112 Z2431 112),Z6384,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z366,Z3589,Z7130,Z366⟩,⟨(R u96 Z1247 96),Z5101,Z7643,(R u96 Z1247 96)⟩,⟨Z1993,Z5780,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u9 Z625 9),Z3823,Z7237,(R u9 Z625 9)⟩,⟨(R u96 Z1452 96),Z5272,Z7749,(R u96 Z1452 96)⟩,⟨Z2144,Z5984,Z2144,Z2144⟩,⟨(R Z2892 u116 116),(R Z6684 u123 123),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z920,Z4773,Z7435,Z920⟩,⟨(R u32 Z1582 32),Z5431,(R Z7828 u123 123),(R u32 Z1582 32)⟩,⟨Z2306,Z6178,Z2306,Z2306⟩,⟨Z3147,Z6865,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3397,(R Z7016 u116 116),(R u66 Z183 66)⟩,⟨Z1146,Z4981,Z7568,Z1146⟩,⟨(R Z1868 u116 116),Z5658,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2472 112),Z6416,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3641,(R Z7156 u123 123),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1315,Z5161,Z7669,Z1315⟩,⟨Z2020,Z5807,Z2020,Z2020⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6548 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z677,Z3858,Z7260,Z677⟩,⟨Z1498,Z5308,Z7769,Z1498⟩,⟨Z2172,Z6034,Z2172,Z2172⟩,⟨Z2978,Z6727,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4804,Z7460,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1638 32),Z5455,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2332,(R Z6212 u116 116),Z2332,Z2332⟩,⟨Z3181,Z6894,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3463,Z7046,(R u66 Z286 66)⟩,⟨Z1185,Z5027,Z7592,Z1185⟩,⟨(R (R Z1922 u69 69) u97 97),Z5713,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2508 113),Z6450,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u66 Z500 66),Z3670,Z7194,(R u66 Z500 66)⟩,⟨Z1353,Z5209,(R Z7691 u116 116),Z1353⟩,⟨(R u48 Z2044 48),Z5859,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,Z6592,Z2784,Z2784⟩⟩,⟨⟨Z723,Z3878,(R Z7280 u116 116),Z723⟩,⟨Z1514,Z5362,(R (R Z7785 u116 116) u123 123),Z1514⟩,⟨(R Z2214 u11 11),Z6074,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u51 Z3007 51),Z6786,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z1023,Z4828,(R Z7486 u123 123),Z1023⟩,⟨(R u96 Z1656 96),Z5475,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z6310,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z6916,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3517,Z7096,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5071,Z7615,(R u32 Z1209 32)⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6480,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z579,Z3733,Z7219,Z579⟩,⟨(R u75 Z1403 75),Z5237,(R Z7718 u116 116),(R u75 Z1403 75)⟩,⟨Z2084,Z5902,Z2084,Z2084⟩,⟨(R Z2834 u115 115),Z6638,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z777,Z4742,Z7408,Z777⟩,⟨(R u96 Z1549 96),Z5388,(R (R Z7806 u116 116) u123 123),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z6112,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3101 u123 123),(R Z6833 u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4871,(R Z7516 u116 116),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u66 Z1758 66),Z5501,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2389 112),Z6340,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6965 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3372,Z7000,Z141⟩,⟨Z1129,Z4938,Z7549,Z1129⟩,⟨Z1834,Z5605,Z1834,Z1834⟩,⟨(R u112 Z2435 112),(R Z6396 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z379,Z3614,Z7137,Z379⟩,⟨(R u9 Z1260 9),Z5116,Z7652,(R u9 Z1260 9)⟩,⟨Z1999,Z5784,Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z6522,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z634,Z3829,(R Z7242 u116 116),Z634⟩,⟨Z1466,Z5281,Z7753,Z1466⟩,⟨Z2153,Z5994,Z2153,Z2153⟩,⟨(R u113 Z2936 113),(R Z6695 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z924,Z4779,Z7440,Z924⟩,⟨(R u96 Z1602 96),Z5435,(R Z7834 u116 116),(R u96 Z1602 96)⟩,⟨Z2312,Z6186,Z2312,Z2312⟩,⟨Z3153,(R Z6869 u116 116),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z187,Z3434,(R Z7020 u123 123),Z187⟩,⟨Z1159,Z5002,(R Z7576 u123 123),Z1159⟩,⟨Z1873,Z5678,Z1873,Z1873⟩,⟨(R u112 Z2476 112),Z6424,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u9 Z460 9),Z3649,(R (R Z7161 u116 116) u123 123),(R u9 Z460 9)⟩,⟨Z1327,Z5183,(R Z7673 u116 116),Z1327⟩,⟨Z2024,Z5811,Z2024,Z2024⟩,⟨Z2771,Z6560,Z2771,Z2771⟩⟩,⟨⟨Z692,Z3862,Z7264,Z692⟩,⟨Z1502,Z5314,Z7773,Z1502⟩,⟨Z2185,Z6044,Z2185,Z2185⟩,⟨Z2989,Z6744,Z2989,Z2989⟩⟩,⟨⟨Z992,Z4808,Z7469,Z992⟩,⟨(R u96 Z1644 96),Z5460,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,Z6222,Z2339,Z2339⟩,⟨Z3191,Z6903,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3488,(R Z7051 u123 123),(R u66 Z291 66)⟩,⟨Z1190,Z5055,Z7596,Z1190⟩,⟨Z1929,Z5720,Z1929,Z1929⟩,⟨(R u113 Z2554 113),Z6457,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z504,Z3679,Z7198,Z504⟩,⟨Z1357,Z5214,(R Z7699 u116 116),Z1357⟩,⟨(R u48 Z2050 48),Z5864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2792 51),Z6604,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z740,Z3882,(R Z7285 u123 123),Z740⟩,⟨Z1518,Z5369,(R Z7792 u123 123),Z1518⟩,⟨Z2226,Z6082,Z2226,Z2226⟩,⟨Z3018,Z6799,Z3018,Z3018⟩⟩,⟨⟨(R Z1039 u116 116),Z4850,Z7491,(R Z1039 u116 116)⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6318,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3233,(R Z6940 u116 116),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z346,Z3524,(R Z7105 u123 123),Z346⟩,⟨(R u32 Z1218 32),Z5075,(R Z7620 u116 116),(R u32 Z1218 32)⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,⟨(R u51 Z2633 51),Z6490,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R Z590 u11 11),Z3756,Z7223,(R Z590 u11 11)⟩,⟨(R u32 Z1420 32),Z5248,(R Z7722 u116 116),(R u32 Z1420 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5954,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2839 u115 115),(R Z6648 u123 123),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4752,Z7413,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1559 96),Z5410,(R Z7815 u123 123),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z6126,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R Z6842 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z1095,Z4878,(R Z7525 u116 116),Z1095⟩,⟨(R u51 Z1771 51),Z5505,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2403 48),Z6348,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6973,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3380,Z7004,Z161⟩,⟨Z1137,Z4953,(R Z7554 u116 116),Z1137⟩,⟨Z1845,Z5624,Z1845,Z1845⟩,⟨(R u48 Z2457 48),Z6404,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z401,Z3618,(R Z7143 u123 123),Z401⟩,⟨Z1287,Z5138,Z7656,Z1287⟩,⟨Z2009,Z5788,Z2009,Z2009⟩,⟨Z2734,Z6530,Z2734,Z2734⟩⟩,⟨⟨Z660,Z3842,Z7248,Z660⟩,⟨Z1482,Z5289,(R (R Z7757 u116 116) u123 123),Z1482⟩,⟨Z2162,(R Z6006 u116 116),Z2162,Z2162⟩,⟨Z2946,Z6708,Z2946,Z2946⟩⟩,⟨⟨(R u66 Z928 66),Z4785,Z7449,(R u66 Z928 66)⟩,⟨(R u96 Z1606 96),Z5439,(R (R Z7840 u116 116) u123 123),(R u96 Z1606 96)⟩,⟨Z2317,Z6196,Z2317,Z2317⟩,⟨Z3157,(R Z6873 u116 116),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z262,Z3451,(R Z7024 u116 116),Z262⟩,⟨Z1164,Z5013,Z7581,Z1164⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5699,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6432,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z471,Z3656,(R Z7168 u123 123),Z471⟩,⟨Z1337,Z5187,(R Z7677 u116 116),Z1337⟩,⟨Z2028,Z5815,Z2028,Z2028⟩,⟨Z2775,Z6570,Z2775,Z2775⟩⟩,⟨⟨Z697,Z3870,(R Z7272 u116 116),Z697⟩,⟨Z1506,Z5320,Z7777,Z1506⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨Z2993,Z6752,Z2993,Z2993⟩⟩,⟨⟨Z999,Z4812,Z7473,Z999⟩,⟨(R u96 Z1648 96),Z5464,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,Z6294,Z2343,Z2343⟩,⟨Z3202,Z6907,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z300,Z3495,Z7085,Z300⟩,⟨Z1195,Z5060,Z7601,Z1195⟩,⟨Z1943,Z5731,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3703,Z7206,(R u75 Z545 75)⟩,⟨Z1375,Z5222,Z7705,Z1375⟩,⟨(R u112 Z2065 112),Z5868,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2807,Z6614,Z2807,Z2807⟩⟩,⟨⟨Z748,Z3886,(R Z7292 u123 123),Z748⟩,⟨(R u32 Z1531 32),Z5373,Z7798,(R u32 Z1531 32)⟩,⟨(R Z2236 u123 123),Z6090,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3054,Z6811,Z3054,Z3054⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4860,Z7497,(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5486,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6324,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3252,Z6950,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3533,(R Z7112 u116 116),(R Z351 u67 67)⟩,⟨(R u96 Z1232 96),Z5088,(R Z7628 u123 123),(R u96 Z1232 96)⟩,⟨Z1974,Z5764,Z1974,Z1974⟩,⟨(R u51 Z2637 51),Z6498,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u75 Z599 75),Z3761,Z7228,(R u75 Z599 75)⟩,⟨(R u32 Z1430 32),Z5260,(R Z7735 u116 116),(R u32 Z1430 32)⟩,⟨Z2121,Z5962,Z2121,Z2121⟩,⟨Z2864,(R Z6658 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4759,Z7419,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1574 32),Z5414,(R Z7820 u116 116),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),Z6142,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6852,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1102,Z4904,Z7532,Z1102⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5511,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2407 48),Z6358,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,Z6982,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37856 ok37856)
