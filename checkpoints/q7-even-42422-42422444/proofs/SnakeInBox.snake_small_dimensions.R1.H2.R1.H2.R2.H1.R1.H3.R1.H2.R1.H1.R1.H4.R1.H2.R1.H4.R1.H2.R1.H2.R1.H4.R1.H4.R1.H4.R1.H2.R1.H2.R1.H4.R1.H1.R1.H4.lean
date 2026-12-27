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
private def s28420 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9371864802941729341456) (lf 1155209) (lf 1155209)) (node (lf 131403384938639) (lf 1157533966220705818) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 9224317870850037137422) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731837104) (lf 1062957271447568452) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 26939175854089) (lf 9372026945722454507560) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639143) (lf 141300532576326) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 6567779565245240213530) (lf 14564384979) (lf 14564384979)) (lf 9372076526007534436538)) (node (node (lf 120409073901723) (lf 9298239976024551850036) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 7453376393276635529224) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 8707755005684329529380) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 89464347826477860678565896) (lf 9150666037728258162766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877828) (lf 7748524300655548481548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 8781451913285289263146) (lf 66528037642313) (lf 66528037642313)) (lf 3227987))) (node (node (node (lf 1188989886728896521) (lf 9297933718055750565916) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 1157559255659610148) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 7305649324896429572116) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 1098987168515031110) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 417819) (lf 9297996777246626889772) (lf 417819) (lf 417819)) (node (lf 12416639145) (lf 141303216980072) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 7305676349792728727578) (lf 8120901705) (lf 8120901705)) (lf 9445872510601273245884)) (node (node (lf 8117414157133615939724) (lf 8043708259921224646714) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 6051198665889813790732) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 6567806593440074252326) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 163831125213227) (lf 9372081016405773746266) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 6567707501054132387854) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 909820590197129258) (lf 68727060930605) (lf 68727060930605)) (lf 3342701))) (node (node (node (lf 42334217805837) (lf 9371783745845017919518) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053122248883) (lf 1157562554328760358) (lf 133053122248883) (lf 133053122248883)) (node (lf 133605361377491) (lf 7748398204264028389396) (lf 133605361377491) (lf 133605361377491)) (node (lf 16711868599) (lf 9224435001823744327762) (lf 16711868599) (lf 16711868599))) (node (node (lf 12147957909) (lf 8855419034664868462636) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 639585920856735752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 8781541976481743814682) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 1319069) (lf 9298077857433082495048) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 7305649320498383061004) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 9224173768856100552742) (lf 1827025) (lf 1827025)) (lf 3359035)) (node (node (lf 97318390292621) (lf 1157559253780561928) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 7305658328797149446158) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 8781532982476628590642) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424633))) (node (node (node (lf 43433863553039) (lf 7600959370658021179432) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 141299190399026) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 891794097059708948) (lf 119311307530389) (lf 119311307530389)) (lf 2056315)) (node (node (lf 14362787998) (lf 9298140893534214635566) (lf 14362787998) (lf 14362787998)) (node (lf 9224227824150620029098) (lf 6567788562548890320904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 8781397866791225835556) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 1026919682631073957) (lf 9372081006510169096264) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5302198343) (lf 7748398199865981878284) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 909818391173873702) (lf 16443547845) (lf 16443547845)) (lf 3211591)) (node (node (lf 25841409253391) (lf 1157562552583929868) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 8781451897892126474254) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 1062947375842918450) (lf 131407411798191) (lf 131407411798191)) (lf 3506557)))) (node (node (node (node (lf 1220749) (lf 7527046284777389129752) (lf 1220749) (lf 1220749)) (node (lf 8781505959783715651726) (lf 141297579786266) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 9003083042754686468110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 909835983359918150) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 7527055302971760164908) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282388647) (lf 1157562556476244038) (lf 12282388647) (lf 12282388647)) (node (lf 1777879) (lf 6272640667264605274138) (lf 1777879) (lf 1777879)) (lf 68727732019261)) (node (node (lf 119859250954395) (lf 9371783759039157452854) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341807) (lf 9224263824355973709832) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 7748542328248197529636) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 97318121824393) (lf 9150666041026793046100) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 9002902897670079692812) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 7453367404769078444074) (lf 16040960235) (lf 16040960235)) (lf 3490133))) (node (node (node (lf 13490069641) (lf 9371846795140289593372) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 1157518573862993958) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 6272640663966070390804) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 8707809069770579001418) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1946361877) (lf 7600977387255553949740) (lf 1946361877) (lf 1946361877)) (node (lf 12416622745) (lf 1157559260491448428) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 9002776804577094483994) (lf 16711885015) (lf 16711885015)) (lf 14093889002892771967038)) (node (node (lf 10551816850933027127310) (lf 8043735281518988918842) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 96718788214909369626001440) (lf 7748299120674179547148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 765703203097755686) (lf 17114587351) (lf 17114587351)) (lf 3309867)) (node (node (lf 102266259734699) (lf 9372081032898448162936) (lf 102266259734699) (lf 102266259734699)) (node (lf 1053962173398221003) (lf 9002677718788222386190) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639378441600868396) (lf 8781596028473365381162) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3441009))) (node (node (node (lf 10537279629) (lf 9150666011339979096094) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 1157533967294447658) (lf 64325524299827) (lf 64325524299827)) (node (lf 133055538446547) (lf 7453286327881157722132) (lf 133055538446547) (lf 133055538446547)) (node (lf 139654621708470) (lf 1099008059235991656) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 14295474325) (lf 9298239971626505338924) (lf 14295474325) (lf 14295474325)) (node (lf 138001394393267) (lf 7305577260705321746440) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 945840591123136538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 9371873840927309676616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 9002749775282748817420) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105565) (lf 882796793409601574) (lf 2105565) (lf 2105565)) (lf 3408193)) (node (node (lf 130303739125925) (lf 1157515273583230988) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 8707610878401625505806) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523751535) (lf 891810589734125618) (lf 8523751535) (lf 8523751535)) (lf 3539321))) (node (node (node (lf 1216014783430770703) (lf 9371846801737359360040) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759972) (lf 1157562555134066738) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 9224263830953043476500) (lf 134704470319301) (lf 134704470319301)) (lf 69827243499579)) (node (node (lf 84628054252200188107194376) (lf 8855337974269622157364) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 8707610875103090622472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 7748398213060121411620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293455)) (node (node (lf 100617059377319) (lf 9371900864724097204300) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 7231925394598193938444) (lf 118211393167559) (lf 118211393167559)) (node (lf 909417) (lf 9002956955159259398182) (lf 909417) (lf 909417)) (lf 3457353)) (node (node (lf 91277957943850287122137102) (lf 1157555955648282638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 9002893891570336563214) (lf 61029271330831) (lf 61029271330831)) (node (lf 1080995317913600174) (lf 7453376426261984362564) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1613973) (lf 8855355973274968883224) (lf 1613973) (lf 1613973)) (node (lf 3288719377) (lf 1157562553523453978) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 7231817312605183361044) (lf 7583965263) (lf 7583965263)) (node (lf 1990867) (lf 9224281872839343685702) (lf 1990867) (lf 1990867))) (node (node (lf 6493974569610265067656) (lf 6862999537914772619308) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499303) (lf 1157559258209747018) (lf 1499303) (lf 1499303)) (node (lf 14430134471) (lf 7453232287984164061210) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672121417788)) (node (node (lf 85837127663781805736280084) (lf 9371909859828724056118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 8781596009781667708936) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 8707809048879858073636) (lf 16980353181) (lf 16980353181)) (lf 3227941)) (node (node (lf 792726454291169416) (lf 9372081013107238862932) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7969930299079227113608) (lf 8707809035685718540300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 7453376411968333201450) (lf 16846282987) (lf 16846282987)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 9371927859933582409756) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 1157533967026012198) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 7748380189865518874644) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 1062960569982451786) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704687637) (lf 9298077842039919706156) (lf 5704687637) (lf 5704687637)) (node (lf 16711622809) (lf 1157562559563251828) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 7748434236359582302234) (lf 14564368537) (lf 14564368537)) (lf 1056895)) (node (node (lf 12819095695) (lf 9150666026733141884986) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 6567734521552385032204) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 7231925408891845099558) (lf 778329) (lf 778329)) (lf 3506477)) (node (node (lf 1417261) (lf 1157506477221642248) (lf 1417261) (lf 1417261)) (node (lf 128657491869899) (lf 9002704740385986658318) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091621) (lf 1071950177185366058) (lf 139104396091621) (lf 139104396091621)) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 9297933724652820332584) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524299813) (lf 1157555957527330858) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158293) (lf 9002812830075578630164) (lf 64327135158293) (lf 64327135158293)) (lf 2039929)) (node (node (lf 12282224793) (lf 8855247898978539700270) (lf 12282224793) (lf 12282224793)) (node (lf 105015911276715) (lf 6125012661583527231496) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139083) (lf 1071941381092343834) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 99517413531813) (lf 8855419050058031251528) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 7305658327697637818380) (lf 13758963909) (lf 13758963909)) (node (lf 9445732885817342951584) (lf 7453376409769309945894) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 130303739076749) (lf 1157532865769537548) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7305676343195658960910) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 7748542335944778924082) (lf 69826572574767) (lf 69826572574767)) (lf 3244411))) (node (node (node (lf 113260302041231) (lf 8855364989270316662824) (lf 113260302041231) (lf 113260302041231)) (node (lf 9002857885867424645268) (lf 1157554859760517188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 8707809040083765051412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578791643)) (node (node (lf 14564139161) (lf 8855355988668131672116) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 7231925392399170682888) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 7748434241857140441124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833)) (node (node (lf 1384489) (lf 9150666036628746534988) (lf 1384489) (lf 1384489)) (node (lf 14362984647) (lf 801717706465624076) (lf 14362984647) (lf 14362984647)) (node (lf 909351) (lf 1098969576328986662) (lf 909351) (lf 909351)) (lf 3244363)) (node (node (lf 97318524477583) (lf 141297177133076) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 9002902898769591320590) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 9002902928456405270596) (lf 62129856946281) (lf 62129856946281)) (lf 8855211853688846254096)))) (node (node (node (node (lf 22541666230281) (lf 9372026936926361485336) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 1157533966891794468) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 8781343814799604269076) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 9002956972751445442630) (lf 16309182643) (lf 16309182643))) (node (node (lf 7674638256168252833928) (lf 9371765739143089799212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 1157555960211685458) (lf 8120639529) (lf 8120639529)) (node (lf 1761479) (lf 8781397861293667696666) (lf 1761479) (lf 1761479)) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 9372080996614564446262) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325179) (lf 1098953083654569992) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1062939679261524004) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 1400875) (lf 9298239996915272777818) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 1062926485121990668) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250155) (lf 8781541985277836836906) (lf 16846250155) (lf 16846250155)) (lf 3514795))) (node (node (node (lf 1155085) (lf 9372080982320913285148) (lf 1155085) (lf 1155085)) (node (lf 1378133375436881971) (lf 141298385092646) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846528083) (lf 9002758786880050085908) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513076) (lf 1098993765584797778) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801187861) (lf 9371873825534146887724) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 7305541231908302716936) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150562459341049888920) (lf 9224254827052323602458) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105599)) (node (node (lf 270365) (lf 9372080998813587701818) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 9224065668171392303116) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 801732000116785190) (lf 663585) (lf 663585)) (lf 3359031)) (node (node (lf 33538124849165) (lf 1157533965012746248) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 8781388847497343172622) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 7453367409167124955186) (lf 139104127393965) (lf 139104127393965)) (lf 3309941))) (node (node (node (lf 112711552966797) (lf 8043618178033072422952) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 891810593559330866) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 7748515297854340235284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872528070709319761976)) (node (node (lf 12215107736) (lf 8855274920576303972398) (lf 12215107736) (lf 12215107736)) (node (lf 138001260109995) (lf 6567779555349635563528) (lf 138001260109995) (lf 138001260109995)) (node (lf 122610245066907) (lf 7231871364596804927524) (lf 122610245066907) (lf 122610245066907)) (lf 3326217)) (node (node (lf 125906229469349) (lf 9298239987019668127816) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295867589) (lf 8781397853597086302220) (lf 14295867589) (lf 14295867589)) (node (lf 16242262244) (lf 8781541983078813581350) (lf 16242262244) (lf 16242262244)) (lf 3260741)) (node (node (lf 8707709976289488486540) (lf 141296640262156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 7231925395697705566222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 8707809056576439468082) (lf 69826438094895) (lf 69826438094895)) (lf 3375485))) (node (node (node (lf 1187857) (lf 9298140890235679752232) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1157536168196784198) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1062930883168501780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372081034555501134010)) (node (node (lf 50029859676187) (lf 8855392017465150701620) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 801715507442368520) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 8781532974780047196196) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 26940786647049) (lf 9372062994310682837068) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 9224173754562449391628) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 7453286339975785627690) (lf 7584161833) (lf 7584161833)) (lf 3391821)) (node (node (lf 131403384971431) (lf 1157562553120800788) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 945833994053369870) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 8707809066472044118084) (lf 132507192107217) (lf 132507192107217)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1220745) (lf 9372026932528314974224) (lf 1220745) (lf 1220745)) (node (lf 7010555477762724118670) (lf 1157536165243994138) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 1062927584633618446) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 1071964470836527172) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 44531361898505) (lf 9298275998224501112872) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515703) (lf 1157554859894734918) (lf 1515703) (lf 1515703)) (node (lf 14564384979) (lf 7305649328194964455450) (lf 14564384979) (lf 14564384979)) (lf 2072701)) (node (node (lf 102265185861787) (lf 9372026952319524274228) (lf 102265185861787) (lf 102265185861787)) (node (lf 12684992669) (lf 7748524298456525225992) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 8781541981979301953572) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 97318121824421) (lf 9298239990318203011150) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 891789699013197836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 9002812842170206535722) (lf 66528037642281) (lf 66528037642281)) (lf 3277139))) (node (node (node (lf 1188989886728962057) (lf 9371720694350722990108) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702673) (lf 1125990077601628196) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 7748371182666264117268) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 9003083073541012045894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 679963) (lf 9371783753541599313964) (lf 679963) (lf 679963)) (node (lf 12416639129) (lf 141303619682408) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 7748398207562563272730) (lf 8120901657) (lf 8120901657)) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 8855364999165921312826) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516153) (lf 6124985642184786214924) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 7231889380094826070054) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 163831125229611) (lf 9298276037806919712880) (lf 163831125229611) (lf 163831125229611)) (node (lf 129206509478091) (lf 7305577264003856629774) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 9002920928561263624234) (lf 62129722466349) (lf 62129722466349)) (lf 3285391))) (node (node (node (lf 1206988891270283277) (lf 9298077834343338311710) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 133053390684339) (lf 801734202965245994) (lf 133053390684339) (lf 133053390684339)) (node (lf 119861130461395) (lf 765693307493105684) (lf 119861130461395) (lf 119861130461395)) (node (lf 16309215415) (lf 9003083080138081812562) (lf 16309215415) (lf 16309215415))) (node (node (lf 14295441557) (lf 9298140892434703007788) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550600218) (lf 6051198663690790535176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694811) (lf 9224263834251578359834) (lf 67626072694811) (lf 67626072694811)) (lf 3252619)) (node (node (lf 1319065) (lf 9371864833728054919240) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 7748371178268217606156) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 7305793449980110340134) (lf 2105567) (lf 2105567)) (lf 3473723)) (node (node (lf 130304007577771) (lf 1157506477490077708) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 7453232281387094294542) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 9224254840246463135794) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251))) (node (node (node (lf 1215997190170869775) (lf 7822320299542938452008) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 134702322573461) (lf 1157554858552557618) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330785989) (lf 8707754996888236507156) (lf 121510330785989) (lf 121510330785989)) (lf 69827377979483)) (node (node (lf 1253401) (lf 9298239972726016966702) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 7231871349203642138632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 6567806592340562624548) (lf 138003407855771) (lf 138003407855771)) (lf 3293453)) (node (node (lf 1368103) (lf 8855365009061525962828) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 8707628891700623392780) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 945847188192903206) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 61026049810471) (lf 1157509776159227918) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556239) (lf 9002812826777043746830) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1071954575231877170) (lf 140203773255855) (lf 140203773255855)) (lf 3383707)))) (node (node (node (node (lf 1351821) (lf 9297933715856727310360) (lf 1351821) (lf 1351821)) (node (lf 8781505959783715618958) (lf 1157554856941944858) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 6051225691885624573972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 8707773038774536716358) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 7600842279266732589100) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499315) (lf 1157540566511796298) (lf 1499315) (lf 1499315)) (node (lf 14967038163) (lf 6567788572444494970906) (lf 14967038163) (lf 14967038163)) (lf 68727329366077)) (node (node (lf 119859250970779) (lf 9371846809433940754486) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341791) (lf 7748542312855034740744) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 909817291662245924) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 101716168335497) (lf 9298239993616737894484) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 9224263826554996965388) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 7748515309948968140842) (lf 16846266603) (lf 16846266603)) (lf 3539285))) (node (node (node (lf 11342651529) (lf 9371864809538799108124) (lf 11342651529) (lf 11342651529)) (node (lf 16174686381) (lf 801732003941990438) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 6567788569145960087572) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 8781596046065551425610) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 5704458261) (lf 8043699245025388494892) (lf 5704458261) (lf 5704458261)) (node (lf 16711622837) (lf 1157562559026380908) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 7231925402294775332890) (lf 14564384921) (lf 14564384921)) (lf 17114816751)) (node (node (lf 10551960982613844549658) (lf 8855419042361449857082) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564861) (lf 666609717644263436) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8707628905994274553894) (lf 14967038111) (lf 14967038111)) (lf 3326251)) (node (node (lf 128654538801323) (lf 141303216980001) (lf 128654538801323) (lf 128654538801323)) (node (lf 119860593524939) (lf 6125012664882062114830) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639371844329504812) (lf 9002956957358282653738) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457393))) (node (node (node (lf 11611021453) (lf 9372026940224896368670) (lf 11611021453) (lf 11611021453)) (node (lf 29140480991253) (lf 1157540564364312618) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 7748434233061047418900) (lf 1744981) (lf 1744981)) (lf 136355683942582)) (node (node (lf 117110136348821) (lf 9372026947921477763116) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916399583387) (lf 7748299118475156291592) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 8707809043382299934746) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 160531650773029) (lf 8043735289215570313288) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 6272640659568023879692) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777873) (lf 8707745999584586399782) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 103915460059277) (lf 1157516373094875148) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 8781397854696597929998) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 8707755013380910923826) (lf 7584211023) (lf 7584211023)) (lf 3162491))) (node (node (node (lf 113811198713999) (lf 8855355982071061905448) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 1157533969039278148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 7748542319452104507412) (lf 117112149942421) (lf 117112149942421)) (lf 1702429936701104218)) (node (node (lf 10268876937) (lf 9150485879449511854132) (lf 10268876937) (lf 10268876937)) (node (lf 4094124061) (lf 6567806576947399835656) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 8781415881189735350308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408145)) (node (node (lf 11678318759) (lf 8855419052257054507084) (lf 11678318759) (lf 11678318759)) (node (lf 117661570236615) (lf 7305712370893166362636) (lf 117661570236615) (lf 117661570236615)) (node (lf 860231) (lf 9224317884044176670758) (lf 860231) (lf 860231)) (lf 3490121)) (node (node (lf 97318524510375) (lf 1157559254183215118) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 7748524301755060109326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788145326) (lf 7748524331441874059332) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371648630159615164432)))) (node (node (node (node (lf 1613989) (lf 9298077831044803428376) (lf 1613989) (lf 1613989)) (node (lf 7583703087) (lf 1157518573728776228) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 7305604288900155785236) (lf 5436448841) (lf 5436448841)) (node (lf 1990835) (lf 945864780378947654) (lf 1990835) (lf 1990835))) (node (node (lf 7674566190327676371080) (lf 7822230229749414133804) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 1157562556744679498) (lf 8120639543) (lf 8120639543)) (node (lf 1761491) (lf 7748380193164053757978) (lf 1761491) (lf 1761491)) (lf 114852675792886373586534460)) (node (node (lf 85837127663781805736280076) (lf 9371927874227233570870) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9002956938666584981512) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 8781596025174830497828) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 828755251310133384) (lf 9372026971011221946454) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819656) (lf 8781596011980690964492) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943819) (lf 7748524317148222898218) (lf 16040943819) (lf 16040943819)) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 9150666010240467468316) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 1157536166049300518) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 747678908983590932) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1098989367538286666) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004497941) (lf 9371864818334892130348) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 801725403047018522) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 14966579343) (lf 9298239979323086733370) (lf 14966579343) (lf 14966579343)) (node (lf 1548473) (lf 7305604284502109274124) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 7305712385186817523750) (lf 761945) (lf 761945)) (lf 3359023)) (node (node (lf 24741897609229) (lf 1157509775756574728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 6125057700878335901710) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1098971775352242218) (lf 132507057823949) (lf 132507057823949)) (lf 3178869))) (node (node (node (lf 11611119757) (lf 7379508369780556333096) (lf 11611119757) (lf 11611119757)) (node (lf 64324987297813) (lf 1157559256062263338) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045637) (lf 9224173758960495902740) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710125199448)) (node (node (lf 14429708441) (lf 9371756733043346669614) (lf 14429708441) (lf 14429708441)) (node (lf 105015911211163) (lf 6567734519353361776648) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1098962979259219994) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 11611218085) (lf 9150566955237920948296) (lf 11611218085) (lf 11611218085)) (node (lf 14295834821) (lf 7748380185467472363532) (lf 14295834821) (lf 14295834821)) (node (lf 1925349) (lf 7748524314949199642662) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 6936768500368374268044) (lf 1157533965281181708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 7748398200965493506062) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 909824988243640370) (lf 62129856700463) (lf 62129856700463)) (lf 3277179))) (node (node (node (lf 113261375783055) (lf 9150512894450206359592) (lf 113261375783055) (lf 113261375783055)) (node (lf 1499191) (lf 1157555959272161348) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 8781596016378737475604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204578791611)) (node (node (lf 7969822190145161560200) (lf 9298077846437966217268) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 7305712368694143107080) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 801730900605157412) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 22542605918217) (lf 9298239989218691383372) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 8707664920497642422284) (lf 1646665) (lf 1646665)) (node (lf 581671) (lf 1125991174495862822) (lf 581671) (lf 581671)) (lf 3260747)) (node (node (lf 131403519221927) (lf 1157554856539291668) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 7748542316153569624078) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946225) (lf 9224263857341322543172) (lf 62129856946225) (lf 62129856946225)) (lf 9297933711458680799248)))) (node (node (node (node (lf 40133852274697) (lf 9372062965723380514840) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 141298250874916) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 6125057704176870785044) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9224317901636362715206) (lf 2007157) (lf 2007157))) (node (node (lf 221205) (lf 7527109346167288709164) (lf 221205) (lf 221205)) (node (lf 8120639513) (lf 1157559258746617938) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 9224119719063502241818) (lf 8120901719) (lf 8120901719)) (lf 9445872513900345131228)) (node (node (lf 121506572230805) (lf 8043681238323460374586) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 6124958620587021942796) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1071946878650482724) (lf 8523604047) (lf 8523604047)) (lf 3424553)) (node (node (lf 1342104577880981547) (lf 9372026973210245202010) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181424653697099) (lf 1098955282677825548) (lf 181424653697099) (lf 181424653697099)) (node (lf 15772246187) (lf 9002902914162754109482) (lf 15772246187) (lf 15772246187)) (lf 3178861))) (node (node (node (lf 24740957921293) (lf 9371720695450234617886) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 1157554857747251238) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 6567806583544469602324) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618382004) (lf 1126015363751673938) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10537345173) (lf 9150539918246993887276) (lf 10537345173) (lf 10537345173)) (node (lf 67623924949035) (lf 7748263089678137262088) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 7453376403172240179226) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 270361) (lf 7600977402648716738632) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 6125057699778824273932) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 8707664934791293583398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506487)) (node (node (lf 59926403915789) (lf 141296371826696) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 6272640660667535507470) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 7748515314347014651954) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342709))) (node (node (node (lf 918828892453732493) (lf 9297996775047603634216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915996995749) (lf 1157533967831318578) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400518164) (lf 882786897804951572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 113643749955257345633878072)) (node (node (lf 14362591384) (lf 9297996778346138517550) (lf 14362591384) (lf 14362591384)) (node (lf 138001260109979) (lf 7748371176069194350600) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356811) (lf 7305658340891777351716) (lf 138003676356811) (lf 138003676356811)) (lf 3178765)) (node (node (lf 15369314469) (lf 9372026963314640552008) (lf 15369314469) (lf 15369314469)) (node (lf 15369609413) (lf 9002758782482003574796) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 9002902911963730853926) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 8707709974640019669132) (lf 1157554856002420748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 7305712371992677990414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191861423) (lf 8781596032871411892274) (lf 132507191861423) (lf 132507191861423)) (lf 3391869))) (node (node (node (lf 9346855575561) (lf 9371927866530652176424) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639155) (lf 945864784204152902) (lf 12416639155) (lf 12416639155)) (node (lf 9003002018649834291348) (lf 1071938082557460500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9372081034555501002938)) (node (node (lf 50031738724379) (lf 9150539922645040398388) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 8781451894593591590920) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 7453376408669798318116) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 31338833158153) (lf 9372081008709192351820) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 7748434245155675324458) (lf 8121032777) (lf 8121032777)) (lf 3490125)) (node (node (lf 105015105904783) (lf 1157515274522755098) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491851) (lf 8707809036785230168078) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192107185) (lf 8781596042767016542276) (lf 132507192107185) (lf 132507192107185)) (lf 9371783738148436525072))))) (node (node (node (node (node (lf 1351817) (lf 9372080975723843518480) (lf 1351817) (lf 1351817)) (node (lf 8781505959783715651750) (lf 945844442769276954) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 1071934784022577166) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011597390000) (lf 1098986069003403332) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 26939175837705) (lf 9372062974519473537064) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819292339) (lf 1157555959406379078) (lf 12819292339) (lf 12819292339)) (node (lf 14564384967) (lf 7748371185964799000602) (lf 14564384967) (lf 14564384967)) (lf 68727732084845)) (node (node (lf 119857371906203) (lf 9372080995515052818484) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091053) (lf 891787499989942280) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 9002902910864219226148) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 101716168335525) (lf 9298140914424935563348) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 8707754992490189996044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 9224173771055123808298) (lf 62129453998121) (lf 62129453998121)) (lf 3391829))) (node (node (node (lf 10268844169) (lf 9371765730346996776988) (lf 10268844169) (lf 10268844169)) (node (lf 16174686383) (lf 1157562554194542628) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 738671709728833556) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 9224444002425929318470) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 679987) (lf 7527172396562072010796) (lf 679987) (lf 679987)) (node (lf 16711622839) (lf 141304022384744) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 765696606027989018) (lf 14564384981) (lf 14564384981)) (lf 69827243663455)) (node (node (lf 1302559) (lf 9298086856935755857978) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 6567707499954620760076) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 7305676356389798494246) (lf 14967070879) (lf 14967070879)) (lf 3244331)) (node (node (lf 102816082665643) (lf 9372063014101892137072) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 7748299121773691174926) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 945849387216158762) (lf 68726792233005) (lf 68726792233005)) (lf 3375473))) (node (node (node (lf 1207006484530069517) (lf 9298086841542593069086) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 133053390700723) (lf 1157522972178006058) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 7231925398996240449556) (lf 133055269994707) (lf 133055269994707)) (node (lf 17114521783) (lf 9224444009022999085138) (lf 17114521783) (lf 17114521783))) (node (node (lf 117110136316053) (lf 9371927868729675431980) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399648939) (lf 6124985639985762959368) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072629275) (lf 7748542322750639390746) (lf 67626072629275) (lf 67626072629275)) (lf 3318163)) (node (node (lf 1319057) (lf 8855365006862502707272) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 8707601870102859120652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 7453367402570055188518) (lf 1810649) (lf 1810649)) (lf 3506491)) (node (node (lf 103915460059301) (lf 1157509776025010188) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 7748380186566983991310) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 7453376416366379712562) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473785))) (node (node (node (lf 1216014782356914191) (lf 8043681228427855724584) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 134702322458773) (lf 1157555958064201778) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206611) (lf 8781541973183208931348) (lf 134705007206611) (lf 134705007206611)) (lf 69827377979451)) (node (node (lf 10330573028833030774804) (lf 9371765743541136310324) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224227824150619963546) (lf 7305658325498614562824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 7231889378995314442276) (lf 138003407790235) (lf 138003407790235)) (lf 3326221)) (node (node (lf 3154452519) (lf 9150539935839179931724) (lf 3154452519) (lf 3154452519)) (node (lf 5839118407) (lf 8781415867995595816972) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 8707809049979369701414) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 34637770743823) (lf 801729253887852558) (lf 34637770743823) (lf 34637770743823)) (node (lf 61029271330887) (lf 7748515294555805351950) (lf 61029271330887) (lf 61029271330887)) (node (lf 1144046262788374734) (lf 1098976173398753330) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473791)))) (node (node (node (node (lf 1613965) (lf 9371765728147973521432) (lf 1613965) (lf 1613965)) (node (lf 8781505959233624260750) (lf 1157555956453589018) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 6125012668180596998164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8781560015069509140550) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 8855220876281263800364) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292327) (lf 141300801011786) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 7231871359099246788634) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 9371864823832450269238) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 945830695518486536) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 8781559996377811468324) (lf 14832803997) (lf 14832803997)) (lf 3178789)) (node (node (lf 6789194545579406164104) (lf 9372026969911710318676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 7748542315054057996300) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 8781532978078582079530) (lf 15906726091) (lf 15906726091)) (lf 3359067))) (node (node (node (lf 13490135177) (lf 9298113862040845713436) (lf 13490135177) (lf 13490135177)) (node (lf 11879653521) (lf 1157522971909570598) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 7231871355800711905300) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 9002956974950468698186) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3557007381) (lf 8855355984270085161004) (lf 3557007381) (lf 3557007381)) (node (lf 12416524441) (lf 1157559260625666158) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 7305712378589747757082) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 10551960982613844549646) (lf 9150566947541339553850) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564857) (lf 9002677717688710758412) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 8781415882289246978086) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 128655344107691) (lf 141303619682337) (lf 128655344107691) (lf 128655344107691)) (node (lf 128656686547147) (lf 7305604285601620901902) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441399271468) (lf 9224317886243199926314) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3482023))) (node (node (node (lf 13758505101) (lf 7527046293573482151976) (lf 13758505101) (lf 13758505101)) (node (lf 64324987412517) (lf 141298653528106) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 801722104512135188) (lf 64327135158341) (lf 64327135158341)) (lf 139654621479094)) (node (node (lf 14295670933) (lf 9298276000423524368428) (lf 14295670933) (lf 14295670933)) (node (lf 138001394393259) (lf 666607518621007880) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 8781596019677272358938) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 160532187643941) (lf 8855392028460266979400) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 6567788564747913576460) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 8781532975879558823974) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 130304812884139) (lf 1157518572118163468) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629963) (lf 9002758783581515202574) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584210991) (lf 8781541989675883348018) (lf 7584210991) (lf 7584210991)) (lf 3187075))) (node (node (node (lf 113811198828687) (lf 9298077839840896450600) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002839869819446395028) (lf 1157540566109143108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 909808495569223700) (lf 134704470319253) (lf 134704470319253)) (lf 1702428837122097210)) (node (node (lf 14563877013) (lf 9298059832039456702516) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 7305676339897124077576) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 7231925407792333471780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440913)) (node (node (lf 12215189671) (lf 9150566957436944203852) (lf 12215189671) (lf 12215189671)) (node (lf 13826064583) (lf 7453286323483111211020) (lf 13826064583) (lf 13826064583)) (node (lf 860199) (lf 1062940778773151782) (lf 860199) (lf 860199)) (lf 3539273)) (node (node (lf 97318524510351) (lf 1157532866306408468) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 891790798524825614) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712696787118) (lf 891820485338775620) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6641584550441164013584)))) (node (node (node (node (lf 882795696851353736) (lf 9371864807339775852568) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 3288702993) (lf 1157522971775352868) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 7748326146669990330388) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 8707809067571555745862) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850316) (lf 9150395803058917769260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 141301337882706) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 747682207518474266) (lf 14967038151) (lf 14967038151)) (lf 139105067245789)) (node (node (lf 85837127663781805736230924) (lf 9372026953419035902006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9224317867551502254088) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 9002956954059747770404) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 828759099802173576) (lf 9372081014206750490710) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972891882211803272) (lf 9002956940865608237068) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040943787) (lf 891806191687614506) (lf 16040943787) (lf 16040943787)) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 9372026939125384740892) (lf 110512261177481) (lf 110512261177481)) (node (lf 3691421747) (lf 945847192018108454) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8707610881700160389140) (lf 6107603027) (lf 6107603027)) (node (lf 139104664330421) (lf 1062964968028962898) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 8855364991469339918380) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232299) (lf 6124949611188743929864) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564270233) (lf 8781451904489196240922) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 8191210140627843104910) (lf 9298276008120105762874) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 7748326142271943819276) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 7453286337776762372134) (lf 761937) (lf 761937)) (lf 3277107)) (node (node (lf 59926403964965) (lf 1157518571849728008) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 7748371179367729233934) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 9003083058147849257002) (lf 132507057823917) (lf 132507057823917)) (lf 3228021))) (node (node (node (lf 13758603405) (lf 7822230227550390878248) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 1157562554597195818) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 7305793440084505690132) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710125199416)) (node (node (lf 14429905049) (lf 7600896323561772761134) (lf 14429905049) (lf 14429905049)) (node (lf 138001528610971) (lf 7748326140072920563720) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245066955) (lf 6272640672762163413028) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 125905692598437) (lf 9298140907827865796680) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369576645) (lf 747674510937079820) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 891803992664358950) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 8707709976289488486564) (lf 945844441829752844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 8781415869095107444750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 8781560004074392862770) (lf 8523735119) (lf 8523735119)) (lf 3309947))) (node (node (node (lf 927837191354318991) (lf 9298113868637915480104) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1396149973103861798) (lf 1157559257807093828) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 9003002018649834406036) (lf 9002956945263654748180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204578660539)) (node (node (lf 1269787) (lf 9371864822732938641460) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7453286321284087955464) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 8781451909986754379812) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 57727112241189) (lf 9372026965513663807564) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 8781451896792614846476) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098345) (lf 7231925411090868355114) (lf 8121098345) (lf 8121098345)) (lf 3293515)) (node (node (lf 105015105904807) (lf 1157555956050935828) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 909805197034340366) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991730552880) (lf 7748542345840383574084) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371720687753653223440)))) (node (node (node (node (lf 40134926016521) (lf 9372080980121890029592) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 1157554857613033508) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 6567779561946705330196) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 1062958370959196230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417813) (lf 8043618180232095678508) (lf 417813) (lf 417813)) (node (lf 94300641405253634983526424) (lf 1157562557281550418) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385289) (lf 6567806586843004485658) (lf 5973385289) (lf 5973385289)) (lf 9445872513900345131196)) (node (node (lf 121506572230797) (lf 8043699252721969889338) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 7748272099076415275020) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 1098968476817358884) (lf 8523603999) (lf 8523603999)) (lf 3457321)) (node (node (lf 1342104577880981547) (lf 9298276025712291807322) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 6051198666989325418510) (lf 181425459003467) (lf 181425459003467)) (node (lf 1941613) (lf 9224263843047671382058) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 42333143965709) (lf 9371765731446508404766) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 1157555957258895398) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 7231889370199221420052) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040562678857908) (lf 8781713144053909782610) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516339658901) (lf 9298113870836938735660) (lf 99516339658901) (lf 99516339658901)) (node (lf 67623924949019) (lf 7305550239107557474312) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 7748524308352129875994) (lf 52232909905947) (lf 52232909905947)) (lf 2105593)) (node (node (lf 270353) (lf 8855355999663247949896) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 6272631652368769122316) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 8781451911086266007590) (lf 1827037) (lf 1827037)) (lf 3277113)) (node (node (lf 90673421238059478307602444) (lf 1157554855733985288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625468941) (lf 6567788565847425204238) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298240007368016167084) (lf 882803390479368242) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619))) (node (node (node (lf 1171471) (lf 9371783751342576058408) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 1157536166854606898) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311307530437) (lf 7453376399873705295892) (lf 119311307530437) (lf 119311307530437)) (lf 16711884985)) (node (node (lf 117659959279768) (lf 9371783754641110941742) (lf 117659959279768) (lf 117659959279768)) (node (lf 138001260044443) (lf 9002749773083725561864) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245001371) (lf 7748380198661611896868) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 12148121765) (lf 9298276015816687157320) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964864197) (lf 6567806579146423091212) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 9224263840848648126502) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 8707709976289488437388) (lf 1157555955514064908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 7748434229762512535566) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 9002956961756329164850) (lf 140203773485263) (lf 140203773485263)) (lf 3416479))) (node (node (node (lf 26939175854093) (lf 9150666016837537234984) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639155) (lf 945864782056669254) (lf 12416639155) (lf 12416639155)) (node (lf 1761367) (lf 1098959680724336660) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 120407194837147) (lf 9298113875234985246772) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 9002812823478508863496) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 7748524313849688014884) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 57727112224777) (lf 9298140911126400680014) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 7748515293456293724172) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 801734199140040746) (lf 8121032745) (lf 8121032745)) (lf 3359055)) (node (node (lf 131404458746027) (lf 1157518573057687578) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609439694991) (lf 8781596013080202592270) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191877809) (lf 9002956971651933814852) (lf 132507191877809) (lf 132507191877809)) (lf 8855355968876922372112))))) (node (node (node (node (node (lf 1613961) (lf 9371648634557661675544) (lf 1613961) (lf 1613961)) (node (lf 8781442908838841073806) (lf 1157540563290570778) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1098956382189453326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007283) (lf 7748542346939895201862) (lf 2007283) (lf 2007283))) (node (node (lf 82209907429036952849072140) (lf 9372080988917983051816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388647) (lf 1157559257941311558) (lf 12282388647) (lf 12282388647)) (node (lf 14564384967) (lf 8781388854094412939290) (lf 14564384967) (lf 14564384967)) (lf 68727732019293)) (node (node (lf 981886983952629915) (lf 9297996782744185028662) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 8781541966586139164680) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 9224263839749136498724) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 92919941079177) (lf 9371927890719907987540) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 8781541968785162420236) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 7305793452179133595690) (lf 66527500509225) (lf 66527500509225)) (lf 3473749))) (node (node (node (lf 11342585993) (lf 9371783744745506291740) (lf 11342585993) (lf 11342585993)) (node (lf 11879686313) (lf 765703206922960934) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 8781388850795878055956) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 945866979402203210) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1220629) (lf 9298059827641410191404) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1157555961956515948) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 8781415875692177211418) (lf 14564384969) (lf 14564384969)) (lf 69827243663423)) (node (node (lf 52228882915343) (lf 9371873833230728282170) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 7305577262904345001996) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 7748398214159633039398) (lf 14967038159) (lf 14967038159)) (lf 3260715)) (node (node (lf 129205167038635) (lf 9372081028500401651824) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 666610817155891214) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868428) (lf 8707809052178392956970) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3408241))) (node (node (node (lf 1207006484530167821) (lf 9371927861033094037534) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1482805) (lf 1157532867782803498) (lf 1482805) (lf 1482805)) (node (lf 133055538430163) (lf 7305712375291212873748) (lf 133055538430163) (lf 133055538430163)) (node (lf 139654621708502) (lf 9224471030620763357266) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 12147990677) (lf 9150666019036560490540) (lf 12147990677) (lf 12147990677)) (node (lf 103916399648923) (lf 6567707497755597504520) (lf 103916399648923) (lf 103916399648923)) (node (lf 104575551798932480008470554) (lf 909811794104107034) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3350935)) (node (node (lf 1351717) (lf 9150512912042392404040) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 8781388846397831544844) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810641) (lf 7748515307749944885286) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 95119232770189) (lf 738678858970333196) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 747675610448707598) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7748524321546269409330) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 1216014783430656015) (lf 9298059825442386935848) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 6936804533563976614036) (lf 1157559256599134258) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 9002902902068126203924) (lf 121510330785941) (lf 121510330785941)) (lf 68727731871803)) (node (node (lf 10330573028833030774792) (lf 7527172400960118521908) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9224218816401005428890) (lf 7748380183268449107976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 7305676355290286866468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211535)) (node (node (lf 1324087980348211239) (lf 9298113888429124780108) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 9224137725765430362124) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1099008066820014244) (lf 8781596026274342125606) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424585)) (node (node (lf 61026049810447) (lf 141296774479886) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 8781532962685419290638) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 9003083062545895768114) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9371630615761105649680)))) (node (node (node (node (lf 1351829) (lf 9371846792941266337816) (lf 1351829) (lf 1351829)) (node (lf 3288719401) (lf 1157559254988521498) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 6567734525950431543316) (lf 5436465225) (lf 5436465225)) (node (lf 2056435) (lf 9002920943954426413126) (lf 2056435) (lf 2056435))) (node (node (lf 114908697059469) (lf 9371729710346070769708) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292327) (lf 1157554860163170378) (lf 12819292327) (lf 12819292327)) (node (lf 14430134471) (lf 7305658335394219212826) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700)) (node (node (lf 15944730714125) (lf 9371900852629469298742) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 8707809033486695284744) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 945846088681275428) (lf 14832738461) (lf 14832738461)) (lf 3195173)) (node (node (lf 828759099802173604) (lf 9298276022413756923988) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211819716) (lf 945832894541742092) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906726059) (lf 9224254835848416624682) (lf 15906726059) (lf 15906726059)) (lf 3539291))) (node (node (node (lf 13490266249) (lf 9371900838335818137628) (lf 13490266249) (lf 13490266249)) (node (lf 16174686377) (lf 1157532867514368038) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 7305658332095684329492) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 9224317903835385970762) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704491029) (lf 9150503889449974857772) (lf 5704491029) (lf 5704491029)) (node (lf 16711622825) (lf 1157562559160598638) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 7453286331179692605466) (lf 16711885013) (lf 16711885013)) (lf 2105473)) (node (node (lf 10671579279) (lf 9371927876426256826426) (lf 10671579279) (lf 10671579279)) (node (lf 1564849) (lf 6125012663782550487052) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 9224137740059081523238) (lf 14966972575) (lf 14966972575)) (lf 3457325)) (node (node (lf 128655344124075) (lf 1157502079175065608) (lf 128655344124075) (lf 128655344124075)) (node (lf 128657491853515) (lf 8781343811501069385742) (lf 128657491853515) (lf 128657491853515)) (node (lf 130307900154029) (lf 1062942977796407338) (lf 130307900154029) (lf 130307900154029)) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 8043555127638289121320) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 1157554858015686698) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 8781451901190661357588) (lf 46734814781461) (lf 46734814781461)) (lf 139654218825910)) (node (node (lf 954862087519273109) (lf 9372080991117006307372) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001394393243) (lf 9002677715489687502856) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 1062934181703385114) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 160532187676709) (lf 9150539933640156676168) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 7231871351402665394188) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 9224254833649393369126) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 130303739125901) (lf 882794047046451212) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 9224119712466432475150) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 9002902918560800620594) (lf 69826572574799) (lf 69826572574799)) (lf 3219847))) (node (node (node (lf 95668115996815) (lf 9371864816135868874792) (lf 95668115996815) (lf 95668115996815)) (node (lf 9002857884217955877012) (lf 141300398358596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 945837292588253204) (lf 134704470204565) (lf 134704470204565)) (lf 1702429936633724986)) (node (node (lf 14563877001) (lf 7822338320538517733428) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 7748398197666958622728) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 7305712384087305895972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490065)) (node (node (lf 12215238823) (lf 9298140910026889052236) (lf 12215238823) (lf 12215238823)) (node (lf 14362935495) (lf 7748434228663000907788) (lf 14362935495) (lf 14362935495)) (node (lf 909383) (lf 1071947978162110502) (lf 909383) (lf 909383)) (lf 3162443)) (node (node (lf 131403519221931) (lf 1157540562887917588) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 8781541969884674048014) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 8781541999571487998020) (lf 1974385) (lf 1974385)) (lf 7527046280379342618640)))) (node (node (node (node (lf 1122313) (lf 9298113859841822457880) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 1157532867380150308) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 693635713455046676) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 8781596043866528170054) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850312) (lf 9297969755648862617644) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 1157554860700041298) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 8707610884998695272474) (lf 1827031) (lf 1827031)) (lf 139105067245757)) (node (node (lf 86322065875085) (lf 9372062982216054931510) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1062924286098735112) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 9224317882944665042980) (lf 6376087583) (lf 6376087583)) (lf 3326245)) (node (node (lf 828759099802157192) (lf 9150666044325327929434) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1663051) (lf 9224317869750525509644) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 8707755008982864412714) (lf 16846250187) (lf 16846250187)) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 9372062967922403770396) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959857203) (lf 1157540564095877158) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 8781397857995132813332) (lf 6107619411) (lf 6107619411)) (node (lf 9298276040563618513108) (lf 1071972167417921618) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801155093) (lf 9298086849239174463532) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450027) (lf 6567671468958578475016) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711884953) (lf 7748515301152875118618) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 270367) (lf 9372062984415078187066) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 8781343810401557757964) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 7748434242956652068902) (lf 729169) (lf 729169)) (lf 3391797)) (node (node (lf 59926403964941) (lf 1157532865501102088) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 738668411193950222) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 7305793456577180106802) (lf 130307497500845) (lf 130307497500845)) (lf 3277173))) (node (node (node (lf 13758734477) (lf 9371765736944066543656) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 1157532868319674418) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 7453367392674450538516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872528070710125068344)) (node (node (lf 14429905055) (lf 8043618181331607306286) (lf 14429905055) (lf 14429905055)) (node (lf 102816351084699) (lf 6125057697579801018376) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003676356819) (lf 6567788577942053109796) (lf 138003676356819) (lf 138003676356819)) (lf 3293449)) (node (node (lf 12148088997) (lf 9371927884122838220872) (lf 12148088997) (lf 12148088997)) (node (lf 125908377247941) (lf 8707610877302113878028) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 8707755006783841157158) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 8707655931444491223180) (lf 1157540562351046668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9002776797980024717326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 945853785262669874) (lf 8523735087) (lf 8523735087)) (lf 3342715))) (node (node (node (lf 113261375897743) (lf 9150566937645734903848) (lf 113261375897743) (lf 113261375897743)) (node (lf 1396149973036711974) (lf 1157562556342026308) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 9002984002601856041108) (lf 9224317874148572020756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9372081034555501134042)) (node (node (lf 32437673631771) (lf 8855364995867386429492) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 7748434226463977652232) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 7748515306650433257508) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 57727112241161) (lf 9298276018015710412876) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 9002812825677532119052) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 7305712387385840779306) (lf 7584161865) (lf 7584161865)) (lf 3342667)) (node (node (lf 96218744414351) (lf 1157559254585868308) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 9002920913168100835342) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279994892218925104) (lf 945863680867319876) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6862999522521609830416)))) (node (node (node (node (lf 40134926082057) (lf 9371702679952213475356) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 1157555957124677668) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 7231862348601457147924) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 1071965570348154950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 679957) (lf 8855274919476792344620) (lf 679957) (lf 679957)) (node (lf 12416639157) (lf 141303082745960) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 7231889373497756303386) (lf 8120901717) (lf 8120901717)) (lf 9445872513900345000124)) (node (node (lf 8117414157133615939732) (lf 9298077849736501100602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 9002650696090946486284) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 9224443983734231646244) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 163830319906859) (lf 9372063002007264231514) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 6124985643284297842702) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930637) (lf 7748542331546732412970) (lf 68727060930637) (lf 68727060930637)) (lf 3309933))) (node (node (node (lf 42334217707533) (lf 9297996769550045495326) (lf 42334217707533) (lf 42334217707533)) (node (lf 102266796671155) (lf 1157559255793827878) (lf 102266796671155) (lf 102266796671155)) (node (lf 133605361361107) (lf 7305676346494193844244) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712097975) (lf 9003074072938827055186) (lf 16712097975) (lf 16712097975))) (node (node (lf 117108525703317) (lf 9371900847131911159852) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924883483) (lf 7748272096877392019464) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 891797395594592282) (lf 67626072694859) (lf 67626072694859)) (lf 2105585)) (node (node (lf 1319071) (lf 9150503904843137646664) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 6567779557548658819084) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 9002812839971183280166) (lf 1827033) (lf 1827033)) (lf 3309881)) (node (node (lf 97318390292645) (lf 1157555955245629448) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 7231871352502177021966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 8707746006181656166450) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 7527172394363048755240) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 1157540564901183538) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 7748524305053594992660) (lf 134704738771155) (lf 134704738771155)) (lf 1153058410180837560)) (node (node (lf 14362787992) (lf 8855419035764380090414) (lf 14362787992) (lf 14362787992)) (node (lf 7010609527555859234970) (lf 6272640657369000624136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 747687705076613156) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 125906229502117) (lf 9372062992111659581512) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7748542329347709157414) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 1433647) (lf 1157559254048997388) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 801718805977251854) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 9224317890641246437426) (lf 140203773485231) (lf 140203773485231)) (lf 3473789))) (node (node (node (lf 44531361898509) (lf 9298239969427482083368) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639143) (lf 1157540566243360838) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 6125057707475405668378) (lf 119311441748167) (lf 119311441748167)) (lf 9298289549712696230074)) (node (node (lf 120409073885339) (lf 9371900851529957670964) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 7748515291257270468616) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 891802893152731172) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 89464347790445215167578120) (lf 9371927887421373104206) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729259970569) (lf 7453376395475658784780) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 8707664936990316838954) (lf 7047028777) (lf 7047028777)) (lf 3162451)) (node (node (lf 131403384971407) (lf 1157522971104264218) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 9002956941965119864846) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837136) (lf 9224317900536851087428) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 9298077826646756917264))))))
set_option maxRecDepth 524288 in
private def p28420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40798197072a26ec782880c935b2a3455286b90a92150c2738a95097e244a484c5530d7a155c35d858f0b163b843978f010c6e163435c89170d7e24542a785490a860cf419b81d30b8a0f5c77384691216139c2c08913154a2a3425f8a948e5f1ae435e89170d762464397861b0c3a3a1c487472f935a3b842c5858f0aa61afc35d854f0a9a1cbc0e88e7d0b8a24241e98ef0935b3c0c770858b0b1a163c2ab85530b3a1ae435e89170d7e245435d89190d5e153c2a4833f066e048c41284ff05e61a4c3ed86c90f4e26b473e863712123b9c2e2890d02a2105442b821b0b0617da781cee10aae154c35c86bd122e1aec48c88e50c72187c78189ac9dc3003c77049098d720cc419b82e112121af448b86bf122a242c2c08f0f94c2293415d8aa49e1b155c2a986bd0d76099431c4f0985c22422770c0090b1a163c2ab85530d7e1af435d854f0a920cf419b81d30b8a0f5c770846f0c6d3b862c78f091dc13c2e3338a109e131ae435e89170d76246430e861f121e03344724f059216007c42b4f0380121cba3efcab114a60aec533472f8aae154c01c859d0d721af448b86bf122a1aec48c86af0a9a1524780814703a222642e2821705e206f41e9872f08f61b3448787df0c3a13e43494f018d721af448b86bb12320cec19b827111ca187c51089f7049609045334a0f949e276c0d98a1c935b1ae419b8549067e048c41289df13ee043c4d68a0e831b1ae42a4833f06760cdc0c68f031e0227dc09188251e0a28841388f089e032a1c35c854f0a9a3c02781c18d150e277c35c854f0a9a152419f8337141e0484412810f13ee3c060018011138229d41c8837b121506364d68a0f13be1ae42a48337067e0484412810f13ee153c19e80030022063404c8f03101a1fe4060803d0076243444c83d707f201cc0fb81a5047e3c024d6c6b90a920cfc19d8337135a27dc09188251e0a28841388ee11e1323941258a671e0f0b5c11f4f058d72153419f833b1d0e001448780f3016a2032770ca5313be1ae419e83371e0a28824d6c0f50d721afc48a86bb123226b4357833d066e029c770882509fe0bcc08887010d9e1f84349859d0b42226400781dc9dc31ae408b80bb101a06364ef86b90a9e0cfc19e833b066e000c00789c101323c0c51087f90032215c0c68ee103ee294c782c1d303662262781c9eb0d72153c19f833d1382025c03d87f89e031ae42a68549067e0cec19b8f01000a003c743800b01e627dc091890f101a02d44124f01947e299c35c833d06760cdc510826911ca092c4fb8003138206340b988569dff185c16d82449dfb293c55381e314753bee54483df155d39f62b1860d1cf93be635f86bb0b1216ea77bc2e102153bd609781049cf30edc73c484d8b062132779c54f0a9a0034778c00107293bbe24883709ddb094c0a74eeb8d7e1aec2c785ba9db7150c35c8eda8e6f0cc42a1813484ab1cdc12a4ee98c1215624e8c21f03b1273e4e789d106813b9e1a6850907ad181635f86049dcb0e842044ee38b2a179a770c16f03193b7e0a881969dbb181c3244edb881210342c985e69db3184c1214ed78d961f0276ac7dd0f091dee29f84088e6313f42d281bd077e1cc43cc877a9da70af46ba4ed188de09a2767c6170489271e4e489c70681288e5118a2506813b3630785589d9716642ac4ec982a20bf41344ec78abe15941ea4ec5869a0e52521c58b0ab128a65228a430681289e5138a29068139d61cd8e7503413b0e1f08dea9d831e443ea4ebf8b2a156275ec59b07613aee355864e8d63166435847418fc61d02358c2d9035d1aa62c885588a371ac428d86a89d731f7437e4eb78d6e17d419487ab0f5a1d2a75ac6b30d6e16a274ece9d0edd3ace3ee87a68fa31ef43e84eb18ac61562757c6130ab13ab6390879b8f9a1e6a755ce7507393a76360879b0b593a262a78549000e00041ed4e6f867a0cdc009800d03b91d8e3088e888d8b058c35f86bb0d720cf41988e6f0b223a7430b86770cf212ec15982d90bca179c1ee81df0406100c1ff86c48e4b1e443b146c58d8a15cc52446c583461ca43628775073e15cc53c46c38d861c92363c6c70e553aa6363875c9d4f00140e94ea5873e39d40d14e9d8c1e3a2474e46e78f9e1b9a751c54f0a86137c204849101c13a8630a85589403028450047718f7a1dc274ece9d140e3a7e0508a5e9d3b02947484e6f9cde15c450680a315313a6e36387169d171afc35d8e8a9d3306d474bc14f1d2b3a143904e93814628323bfc7530efd3a4605189fe9d1f1afc35d8e8e8f071e8c3c14e8f839216f2746c1e3033d3a2e1e485ba9ca702947294e6f8c2a39ba744c6bd0d72398a743c54d0a92003c009847a9d0b1f343864e818d7a1aec19d83370c723a041334e838f9a1b6a740c6bd0d7611b431b47358f461cd273fc08d00e539f635e86bb04c218e273dc3b51cf30e7473bce69068d39d63948e738f221dd2738c56d154139be2b885731cce2a12736c3b51cd70e741a58e698ede1d4e3e687529ccf1af435c848f0c8d399606180f29cc7124c3234e61821e011a72fc1b5143d39761da834a8ec31f3c3b047258e4a068272dc7bd0e49396624884489caf168c2d289988e331f3c38c4e558d7e1ae40fc85e69ca702845034e519532078c51b4e4f814a39361488a369c970cf419d8169031d) (ReplayFast.packedGroup 6 0x77409188250e3a24264068e8901e51c760a386b90d7e245435e8917064e242c2c084a10d5e0a6c059865b11ca1f140a886cd10ae1c7410d801f03010d4e35c86bf122a1af448b83271216160405e86bb12320d4c737872f9132168454f43538d72243c2a4854f017a1ae435d89190d7e2454193890b06a624341ed86bd122e160454f85a100ae22621a9c59f068a29c2193c0bd0d721af448b86bf122a1aec48c854f0a9a0c9c00b872f121a167c1a9890f0c3a2aa41ca883d8d7a1aec19d83370ac218f431b860d0022004c133435386a61ae435f89150d762464397890d0b3e0c9c00b80bd0a9e0cfc19e883d121202644ed87f9007a03244124909801220f619380170a9a153c1c88549067e0cec07984730922037a397c327002e153c2a6835107291c5e54b80a514c51bae02b83da810f1aec35c891905e613fc35f8915083a087409e86bd122e1abc19f865b0f7e1f0436486cb0dfa1bb43cb8113010e14ec07a812700ba1cdc41e4327817a1ae435e89170d7e245435d89190a9e153419e833b064e160c42b86eb137a0e540cb85a10b3e159444c890d02a20d34472863d0c3e2702375c6b90d7e245435e8917064e160c01788568d23022c29cc6ed0d961bd40734327817a1ae435e89170d7e245435d89190a9e152448485a10b3e2264486872f0e2e14e41ed803900a201643fc8825027a087427f82f3031a1bac36486fd0226045419384a3101a3a24348472f8d721af448b854d067e0cec14d82970e5e203447280c101e51c5e4dd86b90d7a245c487849f0d76246430e86af0cb61f14366871d0f821b2c37686bf122a24242cf890d0b42226405e854f0a920cf419b8717031a0f6c0ee834f028e2a8c0c0863d02a2215a0c6c03900a21fe409e818c921302f454f475f86921d4c3af472f85320a6c42b803710191c5e10d821d10ae00d43fc46918a9a0cfc19d8e648a7302f435c86bf122a1aec48c834d0a6f24342cf8a9e864f03d405e86b90d7a245c35f89150d762464357854f0a9a152419f8337014e11ec08f861b104a196c29a810f0f8216842cf86cb1132243437683db00a21fe410e818d883a022a05ec6b90d7a245c35d89190a9a152448480bd0aba156c551861d0c3e243c47280cd08f502f6484872f0b3a1ae435e89170d7e245435d89190d5e15342a485bd0b76063405e85330a6e127c25084a3121e242c406834d08e211cc30d80bf104a0bcc34987db01d61b2437b87a70ff208742fb40bd831a1afc35d872f0b76167435c86bd122e2464357854d0a92150c29c80a7017a186c30e861f121e239423880c501960f244068825027613fc17983270d921bf43ed81110d2203d427489130986131454543278d721af448b829b02761bcc07240bd8a72029c484859d0d721af448b86bf122a1aec48c86af0a9e0cfc19e80bd104a04e427f82f30a6a1a4c193829905361f6c3f08857101a1b2436787a70e0217dc08a8419083a00e448587f9006e026205ec539014e1afc35d872f0b7616f4484859d0d721af448b89150d5e1c5c32d87bf0f821f1c36486cb0d9e1f6c3d486f9017a203409d80e9002e1bdc3fc87dd843a10742fb40bd8d761ae448c86af017e02f448788e509f21c6e17786928e2f0a6c14b880d017a239229cc18d0d7e1aec39785bb0b7a1ae42a4833f066e14e438b882500b2048a38bc9090b3a1ae435e89170d7e245435d89190d5e153419f833b09fe0bcc34985350fb60c9c14c829b0d92215c40687a701e617dc01b8419121514e635c86bd122e1aec48c854d0a92186c30e8475121d14d617984ff0cb61a4c3df843d8fba1f6a0c6c6bf0d761cbc2dd85bd1212167435c86bd122e245448c86af0a920cfc19b818d10ae0a6410d843d014e14e438b865b0f7e1f0436486cb0fb61ea42fb8535083a1a4c3fc82f300a226b238bc6bf0d761cbc2dd86b90d7a245c2a7854d0936127c2508911121e242c1a68491071d14e621e80a70e5e1aec35c86bd122e246419d83370c36187c472871704d510f635c86bd122e063442b829908621afc35d872f0b7616f448489190d5e153419f833b1e0a243c7818f11087a196c30f88e50a7226ec37b87f90032203406280f28def153c19f833d1e1114e635c86bf122a086c35e8917053224242ce86af002e060438d871d0d961b343d486f70bee14e420c841d01d2242c3fc8033101910f635786bb0d72246435e8917121210c40c6885705323c14487872f0936244421e85589e231ae435f891504361af448b82990d761cbc2dd85bd12121674357854f067e0cf43e087c50d961b343d4871d0bee060420e80170ff23c2602880989e0b187424f84f90cb6116476a87be9e071afc35d872f0b760ecc2de81b112121ae435e89171232243c4f8846d08d62a8c537861f1e033bc41a5470d8d821c340a74ef18eba3b2674d814e9d531c543adc7910eb51c5e30c85588293286c53781490e2e3aa41a5418d8d7e1aec39785bd0d721af448b891906760cdc1988ee70ab2186430a8ec911ca187c0c687df1e11063639786bf0d7616f40e7818c9dcf182c2ac49ad82462092484c6b90d7a245c35f857512291cbe35c86bd122e1afc48a833d06761cbc48489ad0b06215c770c001032d26b6484872f1dc2162c2c6833b0aa61af42ab86bb1e0218dc35c854f0a9a0cfc19e89ad08d2)) (q (ReplayFast.packedGroup 6 0x6f63d681bd14d60df4537483d8ad62a1a40ac6bf0d7a1aec2ad86370aae16f23c7c6bf0d721e3c2c0883c8f1f1afc35c881512b51c1619e833b1dbd1b46368878e8db71f8c38246c18ede1b0436d804690df15ac541472f892211121a9c72f00060d4a400c6bd0d722002132c6bd0d7609942b1863890d31af435c86071003126432347ad837a0dfc3d647698d7e1aec35c87691002269a412c6bd0d761834131863886a705241a9882510af030435e86bb0186060241ec5871101209619e833b104a20ae0078196904b153c2a683950d7a1aec35c87ab104a167c4d48961103a1db644385810ed90d4e35f86bb067a0cdc193855b06a63bac132800903a520962a7854d072a1af435c8a9f14e226f41bf895f102b160c434480d8d761ae435e89a90d7e269c2a7854d072a25842c0801b137520062d188ce8ff31afc35d833d066e0c9c2ad8eeb03a51da635f86b90ed11eb61bd8a808f571afc35e86b9134a2064440895b0b0e1db600f89ba8ed3167c2d288ca8e5f11bc41e472d8de20d1a38fc33b066e3b44133471d86961bc6754814c82bf1b44378414982be052435e86b912f21afc4ba833d066e1c740ee871f10de160c77980010096250c4dd801d10011c7e0af81490e3a0cdc19e81dd06763b8238ec15f02921ae435e89790d7625ec35f8975067a0cec45985a1153e16042c1894310de1bde017819682bf002c0af45c58d7a1aec2a685490c720604305847282bf1af435c89790d7e25d40af858310de054c2e246cd8b2a39522e2c6b90d7a25e435f897502be16044a1858310de170440081490d7625ec2a4833f066e22cc2d089db007620ac00781228b83153c19f833d006a02620afc1490d7a1ae44bc86bb12f61afc4ba8a9f0b4222cc2e0856302be2a8c30f88f48b830cdc0a4833d0d721afc4ba86bb12f62a7c2d088b303b217045518685154a171430a86170c7b2a5431dc0a514c117162cc86bb0d7219e416c82dd14c2028450445c18d761af473e8a610b8218e4132809d13e1170673e8a610c16029454a45398936196a29bc3470a6b3aa40a543538d7e1af435d855b0c72155c2dd42f18d9a1eaa0a4c6bb0d7e0c9c2ce86bd0d7225e44bd86af0a9a0cfc19d83370292014c004882b06a6000407982f1102a23d4251829b0a6a186c005827086a71af435c89790d7e25d42c08ef312850c9e2e285530b810bc635e86b912f20a5c35d897b0c3e1674357854d067e0cec0a48053001220ac0798535094620520a4c59d0d7a1ae44bc86bb12f61afc4ba86af0a9a152419f833b066e0524002815d02a6003c47a886f01e6048c30f82970b06205441584a30a6905262ce86bd0d7225e435d897b0d7e25d42a7854d067a0cdc0e98eeb0ab615740a488f50c3e2a8c2c08583128621bc017839482931af435c89790d7625ec35f89750d5e153c2a6833b066e09c406080cd0006031c40a8969072a20ac251829b0c3a05244a142ef867a0cdc0ae81d1800207720dec9b9136e0de44dd418d8f5a1da20c0c63d0aaa18ea0a4c5810a6902fe0e885bc817b004c0038196810f0cf419d818f000a0652027c6bf0d7a1aec35c86af0a9a152448c8915122e0c9c4858419094216041a98149010e203409d829b009e226410b85a10bee1ea436586f50ece02f407480bf070902f605e80390d72021c40683271216153c19f833d002e006c04c87f8817b1ae435f8915064e242c20c86bd122e160435d8919009e22642d086af042e17dc3d486cb0dea1e9c364872d029202f4554861f11ca0bc4043880d053604ec250833b066e06f40a38271014e0392027c6b90d7e245435e8917064e242c2c080bd0d7624640278536817f0d0c053847a809f1ae435e8917010e203414d813b064e242c25086bf122a02fc02780510ff2087429c818c809f02fc35c86bd122e1aec48c804f0c3e2394043880d05361afc48a8327121616042508419017a153c2a4833d066e0f6c0ee8343028e05441c288570eda086c0c082558da21c7a027c6b90d7a245c043880d0536052435f8915064e242c2c084a1083202f435d89190d5e153c2a48aa90cb6167c3e2890d0d9a1da405f8385009e0d0c1ed40bf8d72021c40683271216005c00d86f70ff1021e1a986b90d7e245435e8917064e242c2c084a1017a1aec48c86af067a0cdc38e89090e5e029c06280bf11ca209417782970cb6021c3df81dd0d92051c12a472f829202f438e83530a9a152439749098e3a05241a980bd0d721af448b86bb123215342a4861f11ca0314397ce6f08f51c7635c86bf122a1af448b83271216160405e86bb0e5e2462027c0390d721afc48a86bd122e0c9c485858109421064357829b0cb61f04365808702761bb4412804f0ff20874045408780721ae435f89150d7a245c193890b0b02128435d89190d5e14d4043859f0ff2014448641498c360d4c22586b90d7e245435e8917064e242c2c084a1017a1aec48c854f0a922a7c2d0859f1132243438e83db0072014402c87f9104a021c14c829710ae23940a881488e3b1ae435f89150d76246405e86bd122e0c9c4858581153e167c48685a11132186c1a984a10a9a0cfc19d846f0e3a00e402880590ff22094043829b12111c7635c86bf122a1af448b8327121616044f886bb123202f454f859f121a168444c854d0a920cfc19e833b066e) (ReplayFast.packedGroup 6 0x20ec462896911450df635f86bb0ab616f208ac6bf0d760524193876902290c9650589db021e27ca191c6bf0d76156c2c785bc861b00b435e86b9126e160c42e421981f603dc4234215867a0cdc3fc81dc82531afc35c85e4822b1ae419e833713b6076407ec0810fd601043fa4081807a00fc411402d8d7e1ae42a4833f066e244401688350246000c04040c58b1619f2040c0c5122203f404089de81fb244435c86bf005a20d419b8549067e048c069c6bd0d76031c06481808103020435c86bf0a9e0cf419f89110132200c0628549066e00b441a8121024615344e0807b13d6034c40c801b12b600441eb83db072216341fc83b101fa01c2069c9110d721afc016883501070cdc2a4833f0176048a040c3371222152419f86b90d7e00b441a812306a60314040808312b5031619b89110a920cfc35c86bf005a20d409186bb134e1af44d2861d0c3e1e22041c6b90d7e153c19e833f122202644018549066e00b441a81231382006c05d881881031ae435f854f067e244419b8549005a20d44bc812280ff0c9c3b489da80fb156c1ed404f866e0cf40e986bf0d7605241938769141d00c619b83310b36165c172402d8d761ae435f89a705e613fc35e89a50d5e0cec19b802d0d921f6c03e80310b3a0df434989030c3601fa018c081005a1b2437e89110d7e1ae42a7854907b6020c7448031009e26341a6895a81071ae435f8911066e0cf403e81dd1196153c040833f0076200c7448098810301f448886bf0d720cf419b81490102077446587690082276a040c07d005a1b243ed86bb0d721afc4d382f309fe244435e89a50d5e0cec19b859d0ff20df4349890300ff187413880cd131901f6002802d0d921bf435d86b90d7e269c27f813912221af44d2854f067e0cf404c88030062263403f861b0c3e240c040871b0076232c0a8808312b61eac062807c8107244435c86bf0a9e0cf419f809910061aec4d384ff027200b436486fd00fe186c35e89a50c3e240c040871b007a0524018898d0a9a3b12040c6bf0d7200c44c6854f067a0cfc488809910061de437e86bb134e13fc2a685490676029c04080f308f620641a1834d029200f420b8083077d01fe35f86b9005a1b24018898d0a9e0cf419f89110132200c3ed86fd0d76269c17984ff0d5e153419d868f0d26167403f80a701e62064059890301020e541a68149007a020e3b489af02a2006444040818d721afc19f833b0a9a029c07988190166240c2a7833d12220264401895b0f56013c0a8803b119501fe33086b90d7e153c19e833f1222026440186bb134e0bcc27f81390a92150c38d8111007a03d40a483db069a256c03e846f08d613ac54d84c3133501f635c86bf0a9e0cf419f89110132200c2a6833b01e626c400d881880631ae435f854f067a0cfc488809910061f6c3c286fd0d76269c17984ff02721af44d286af0a92187424f86930b3a00c438d845b007a0d0c1ed814880631afc35c854d067e0cec05380b50061013e35c86bf0a9e0cf419f89110132200c35d89a705e613fc09c854d067604544d780a7003600c60798818805b1aec35c86bf134e0bcc09c89110d7a26942a7854d067e0cf4379807d120600b440c84a30536039c0728017016a02644c688030032006c440895b0062051c0a888cb00760e5410a8343069a052420b873080630cf419d8196805b1efc48886b90d7a1afc4d286af0a9e0cfc19e80811326126c0168803013226b4018888105321962016c6b90d7a1afc4d280811326126c3ca87070d76269c27f813912221abc016832305320a4c440804f01a60344075884b0a3214ec096808300fe26ba016c6b90d7e01f448180811326030435c86bf0d5e1efc35e89a50936153419f833b066e03cc002802d04e2186c32d40d3867e0cec2a6802b01e5020635c86bf00fa240c3a486bb134e0bcc09c89110d7a2694357854f067e0cf406980d51096013c149830d0652020407580991006086410a88810e0a232a040c6b90d7e1c1c09c89110d7a26942a7854d067e0cf419d80f30102200c04a89ad00ba27c44ec810f0251020635f86b9043200ac440407d8e921c1c37986bb0d721afc4d382f30272244435e89a50d5e153c19f833d052e25d440c882b0a62126c4c980d301aa212c027830d065204b402e80951006020435f86b9064a01f409680d31095020635c86bf0d7a269441584a112b6126c4c985310de625d440c82970e921c1c35d89a705e604e448886af01a60354425804f061a0ca409682190102220401b89ae935b00c4019878e90571ae435e86bf134a0a5c35d89a70c3e1abc3df865b0de625d440c854d067e0cec41580f3005b00b4015878e90571ae435e86bf134a0cf419d80eb135a20ac3c749ad8a9e25e62a68011072925d614b8139094602cc072496981f23c2a4a1c6bd0d720a24309864892330bcc47a49178d7a1ae476e49158d7a1aec234860b0c6d244e2a7833f067a01ac04b491192120cf419d800b00023bcc0cb87aa921f28844fb824b14cd243635f86b91dc5242e35f86b90a9e3b6c2f54789931a032c48146cf8d9e1e2239cc7e30e7124262a6833f0676002400080f291eb1abc2a785490dfa1f6c38d8693007216741ed48e58d7e1ae410085e6916716242f2489995022a341ef8aa08f5b0a44324471b85e604521bec61f0e35))) (q (q (ReplayFast.packedGroup 6 0x160425080e7110e086c14c865b0f821f0c3d485f70b3a0bbc3b48e8912f5039e35c86bb0056207205ac6bb0d7215342a484730372264203fc6b90d76013c30d86bd135200b4357834300fe258420c8581094202d400b83850ed61e643e38652816b00b435d86b90d7a26a42c0833f0a9e153419e833b01e626ec40e801b100a003404c407f8d721aec41c854f0a9a01fc1c9800d004901fe35d86b90d7a26a403f82990536221c01b881c80ff005c30d86bb0d721af44d4802d0d5e01fc40e84a301ce160c4438035100a195c016841d043a1aec35c86bd1352128c09c87c10f8e1f0c3cc86ed0df2022c074803d016a25ec1a6899081cf1aec35c86bd135201fc40e84a3002e039609c861b0d5e196c3e387990df2039a03fc017027201fc30d86bb0d721af44d4802d0d5e00cc01b8805110e087420e85830caa181c3e086370f860d34376897b007a022a059c6bb0d7220e412380b3103a01fc02785c5067e0cec2a6800701e502ce35e86bb009e1ae44d4802d016615d44f8407f8ac608542b0804f0d761ae419f8549066e03e40728123119e25ec03f80411071085635d86b90d7a26a4016833d06763bcc484800112c220740cb876c837327c4537844f1529043e3058e80809f000c02786bb0d72153c2a6839312c200440de40fd8b361562027c009004900ee0da8a1a804b013c012835300220392012c04f00761afc35d86b90a9e152419f833d066e048c0dc8149064e01fc07e8095013204bc35c80fd000e0094087849101b506e60dc80e480ff1afc35d807f029106e635e86bb06760cdc0dc83590026099c0c041b98ac21af435d860d06b218da087c769152e27cc35c854d0a9211cc538844f105e010445f40e58a9e15241eb83db0b1a0df2069c5611229013e01d80f50c36153c2a6833f067a0cdc02780a706a6003c06980030022077404c859d10ae0e5401686bd0d720394087881b0b02203a072c02d0d7a1aec35c86af027608540dc89a9100a03944b04215805a1af435c86af106e20a43f580e58536160407287dc837313fc1798693022205763f081158f321c02072c13b0d7a1aec35c87a70f521b2436586f501ca14cc25189a9123220da087c02d0d761ae435787e7100e207409e841d043a13fc17985f71d6623d2040c6070ab1013e07c804f02ba004c2e2404f866e03e419e821503ba16bc027860d0ab1013e35e86bb06760cdc133818106b2171201dc337066200ec08782e505c639f43068549066e0cfc090861b005a1afc35e86bb0d721abc0278115064e05241a984150ed20c944ed8a1d106e20e44118081037213f410b87eb04321a4a087c03b0a9e15243048391021e0fac2cb858b07b10fae2a7854906fa15642b083da821f00ec30483eb0b16043a1f5c33d066e013c0ec43918c12198430d833706620d4c1c882151cfa013c16f4391805a052420a8549066e0cfc09086bf0d7a1aec35c86af064e1da419289db106e20e4411808109fa1a3410b87eb04331f6c36487a70bee160c2c0881f0b8220a208ac54f0a92013c19183d907b6166c03ec5610ab1013e07c81a70ab100ee303803b00fa013c2a48337067e048435c854f022a163c2cd83d902920d4c10c876914160c945558a8f098a20c210cc03b022a163c35e86bb0aa618e419b833d02ba077208ac03b035a043e2ac80f9867a0cdc2b1855b03b901f635d86b90c12166433c404f8076153c2a4854309da13ac2cd860b035a013c07c856100f903e601d85490a8613b42cd8ee709d5013e75882148077152419b833f02421af435d854f0a860cf401d804f043213b427583bf0c1603e42b18639000a057408780990229086601d8549066e0cfc09086bd0d761ae42a78543067a182433c85530b2e162c31b84e907b2076410c404f8076152419b833f02421af435d86b90a9e150c19e8e7d0c1a074c02786790aa6165c2c5863709d20f6410cc43b022a0dbc0148098809f0cdc19e8e7d03a618342a4833f02421afc35d86b90a8613b4275824304c6043c0a48327009e1da41928822821f153c2a483a506fa0f6c1ad891481f30cdc19e81d3005a1aec35c8939114616840278a0f074a0df201dc549066e00b435d86b90a9a0cf407c803b1cfa074c08782191272228c2d0804f141e156c40a8417104a0d642394219866e0cf473e81d30a920cfc090802d0d761ae42a78391134220c446282190b42013c39b8a0f07d620541ac83d687230cdc19e81d30d761ae419d833101f620e4411866714aa27840d98a22821f0cdc19e81d30d761ae44e289fd142227ec0d988cf118a199c45140f98d761ae4304867a8077152419b833f02421ae42a7833d08b60efc497810f012a1cdc3fd884101f227144f1803b00f60e4475389b2821f1ae41df892f0a920cdc19f812108b6043c50883eb140612fc20b8a0687d71af435d854f0a920fe41d583b10aa6155c2c6836d0c6e0d341ed410f80ba1ae435d893905e613fc497861b06be00b43578417021e2a7434784c1097a1f6454986d307f21df4493841107d5043e35e86bb0a9e152426284c31516275c1fc83ab021e0ec44f785530aae163478686390c6e1c7c1ed44178c1639621dfc3bf082e0af415f8a4488b71aec35c88391062209c33383bf082f295415c8a68818b1aec35c80c4877f27f450882bb13fd0e4635d86b9119e) (ReplayFast.packedGroup 6 0x5aa40cc16f02da077c0b8880e902b0dcc1ee836c901f067c406ce9502951a5630486950cfd201e38a87290f9d201673b839a8ff706d41da87fb0735200e3ab87930b591fee3b787771d0a1f8e36387cf8296067c3e6c17103be05aa03ec60900f91f0e0518c8e8f7b06dc1dc85ac8f6f185c16d82428f67027c61947a38efe0d2a3cec6091d611e6608b81088f2f0ee41cd4791814632523b5c61704851d461238242816704dc059470b8cae1c2a32cc6b50cb1194e35a8652822704e4089411182720442347c6b30d1d1c0e3a887028e8f1e643b547098f321c22372c7470dc91b663a386d88dc71e4437146d78f221b5a3b3c7c30ecd1e363f1878c853b1e8c14e47958f461eda3c9c7bd0f391b7e3de86de8dab1f3c36a474d8f9a1eca29dc7970a751d2e3ca853a8e931e4c29d43298e9a0ca239ec74b06510a7639e829c8e7f1cfc14e412b826e04aa044c13d011104b609b812c8437165c3a4405380a6086a10ac521042903e617b80f8817313dc05c4099828a0262049c145012502460a28090812f051404b411f8282047a04ac145012904860a081208c071afc30146018d7e18022ffc6bf0bfd03ce0a180f28ff3163474546a18d761a8232fc6bd0cbd04d609f81348d5b1ae4356469f8d761a7a34ec6bb0d391a6e35d869a8feb195c52447eb814a335a3a7c3290ea21d3a3f3c12f00e108362018370840f081c197820c8fc30ed41a347dd8d762abc50f8aa714e62ab44fa868508aa094c47e47db88960d223dfc7a50e671f8c39946578f7e195c3e9ca850f8f15a454047bf8d7a1ae43df87c18c22398a3dfc56f0cae1cac32a47ab85221df23c7c3b1020201da3c4c00707251b2e2cc86ca8eeb3b043ba47858b1e073c0d6477d83ee05ba3bcc5731511132616e80e58d761ae407244bd897a13f4264476d9516029452e47698d0a2a8a264c6bb0d721322041c0830209199e097810a8caf1d8c33386568e931aec35c84e50c1e19da32bc6cd146e195c37646678cae15cc33346578cae1cde16b87318c260a2c122465b889a0d2232bc72b0d9a1d8c32d872b0ae6195a374c7910dd11cae35e86b90c261c7e14586488d971aec35c86170d951c6e72f8a508107020c06c470b949229341bc8a468e0f1af435d895d0cc6254a19fc33f0a9e0cf404b800101291c162c188668a731afc29c87050b0e160c4a247058d7e1af44c08585128d1c0627083b08dfb1aec35c84df0ced1be63d187d28deb030c06d46f38c3e243a29cc6bf0d7a14e2377c4e50ced1bb60528a2c8da721dc2c088648da306d40d046cb85b219e2364c02b01bd1ade35e86b9005a267c2c1887a8d271afc35d802d133219944954691834a16f2346c59f029119a6262839e8ccf296c0528a7e81072424041465b9ca628b232bca0114b5195654c8633814a299228cc6bf0d7a1aec28c45338d7a1ae4016878f0a6616144af462d825e03822fbc34d0d7e1ae449185d1124d17d6395866f0e8e1f5a2ecca690ba7029454e45c18cca198c752453990e221cc2c088608a671af435c878f110914c609780768a33268c43f858712b113f63348667003d132625e897f0cca25f225ec6bb0d72248449386631249116e35d8149123e198c48e4419911a173c445441786f20d1a1f5c9dd036e2a9a1c8c89d0cca230a1c2c9e107722aaa1a9ceab03410d362ec85d300590c9650682bf155d0bbe4b7896b0b4222aa142c62d0c66156210dc0c90606048a10cc285048a0c5c06c4215883e3b920dcc4270a0615420abc6b70be9048e0a0812281f306944e840e98c261122073c4a70a4e10842a840b982720bac07d8110816704ac26486d10e15013e1268253188d00ce305846d088d007e19b833b0a92153419f86b90d76007c02780e701d211ec05980331322048c41c80b9120a001413840e98006039a019c0e7009e007c4fb80050065039e2a7854d009e0e5435c86bb067e007c35e89a9005a153419d89610b02039c40e80f30182241406189910c422a8a073c6b90d76153c19e833f01660264402804f101902ce02780010016002405940e58c1e19e2027c007009d02de0fb81ae809f004c35d86b90d7a26a4016833d0676065c44385830022013a05ac1d307ae0c9a059c01f0d761ae419f854d0a920cec19b827101e600cc23d8905103a27dc05b8990809f007c5518a1b0d761ae419d8337009d022e2c7855f1d1d01fe3088e66809f27c41388253120900ce00f86bb0d721af44d4854d0a920cec19b827108f624143108990804b1ebc3cc86ee803f013c35d86b90d7a26a4016833f0a9a152419d8337003e048c01280f3103a00cc4b085811376006c024880480670cfc02783370a92007c7798122804b0cdc0278549067e007c0008122803f1ae435d80b3120a013c35e89a9005a0cfc2a7854d067a0cec03f802501e60e5440e89610b0226ec00f888702ae065a012c07f0d721aec41c81390d7a26a4016854f0a9a005c019829b0946022c2c0858312c2221c1c78035004a201401c821d083a1a42045c6bb0d721af44d4803309460a6c00b80e5107100ce00b807f0d761ae441c8139009e186c35e89a9005a1abc2a7854d103a039c1c78033006e009440288870072087420e85830532022c05a86ef09221e644ca87c70a71039e35c86bb0166241430d86bd135200b435789610832)) (q (ReplayFast.packedGroup 6 0x1624324829104093bee1d089e30d7a1aec35c854f0a9a150c19e83370662156c30389170c8e18dc78985890b1608140b4894305c23c541868a9314d2029454e807f01a60e3c2038efb0a713c562a485430876139a789c6071e153c4618685d8948b29145254f0d88160db2522c0a5148922ce35f86b911653a8e4728135050e3a8a785c55b0ab13c2633c867705b613a2348c58b0742153c2a485430d2203141eb84e905ba1e12768c5890ab128361d981b1110b22141cd48598c320912186c859061926764f186bf0d720cf419882050406162420185e4925b0e8450646b78aba0d44775430d861a13f435b487987421afc35d854f0a920c9c2de834f07ad216e2c783a113c61afc35d854f0a9a15240d283270b7a0d3c1ca800107ad214635f86bb10a2160c46448598d7e1af435d885909fa198c49989350b06216a42cc6bb0d2622e42c188790cca216245cc6bd0d762674332892c817f1afc35d855f017d02d61d086bf0d76153c2a483d7117202d24abc01303a5255635f86bb067a0cdc1938013001a074a48dc6bb0d72246c4ab866512a92a162c78ec4821f0cdc19882e10ab60e842a48543016a043c2e284e70f312826550837915091fe635f86b9067a0cc4102820307fe179210dc3370662086a1d0c58d1da20e8432b833706621fe4552872b0437039410d82de8ff3195c19b83310ada15ac5188a8901ca086c4a182de87433b442c686bf0d7a1aec35c83a10b7615543fc856d0ad61eb451847f98d7a1ae454085730f5a28e21d0ced11e0a1f1c33087f90cae16344f181df0d7e1ae419b833107663c245408aa10ae617941ff8a3907ba0e844f3894305c2298415d81a30e461b9c03480a1024a042c5044f098cc2195c35f86bd066e0cc42b6856b1462250c1708a5b0576068c394875b068e15ec2bb89309e0b195c3fa856b14991fe63fc8ed114d615ac5374f03830e06f237ec6150df93bc6778834688830dc42208ebc9da3163477b8e7180fe195651e89430c7a15a432a4a3d9da239c451e4ef78d7e1ae41fb85e49ddf15c451f45f58bea068a773c6f90e4d3b962a785490a860cf41d884eb025e3ac4038469193c61afc35d86b9064e16ec0d285550cf103164f186bf0d761ae433b80c50aaa1a42771c56914353b86225872e9dbf113421c4edd8b1e073c0d54edb813e27c2768c5690ae228e2762c55f0ab1203640681a09d830cdc198828701ae3bda759c07f09cd238635d86930ba2238446b4a0583622812506cef30a9e153450680b49d6300a404c4e8f85e21bfa024c103009201ba4fec0a5149523862e888e093c727f44f188009d17027c4fa45d78bae17340164e89814a299a05ec33d067602f252bc0a514ad3a0616e81ae91c319944704e7789321af435c864c9ccf0e842734e65952a11345514e6391b22a6c22789f691b3113422a89ee91ab236446a4e5f89320dc246cc6bf0d72236446e4e5589320dba4f1c61313c627f403f85690c79394e321836e951f299c04e89f694930b5c0d748d98b9e2362508ca8b1cea292a2e2c33b066e099c2e24a0d800a0e524f1c9fd13c601fc54c86130c6501d606b8074869b1afc35c834c940f15ac5424a0587660c9a3f2c2f10fc9280e0c3816a9403250c17048b98abe16ea447ca8914ee0de455240b58d7e1aec2a78549067a0cdc05a441983a60c9a1a6c34d0832223a1a6c34d0d7e1ae445a85d1117127fe2c683d1075927f64f189fb93f61f1e2b787c693f72a142b58aa08ff315743fc49f38ae62a024f1c6bf0d7216242f349d78b1a0eb24eac0950002025a090c2f90241274628084ec938b01b44dc49bb840e0824110816c93730c7c09a49b7895a12941b5491f8c2a247a4d9c07700e226c611180988dcb1b943bb49ad81b212ac07949a9850e05b24d3c39d01f6011a4d2c4e3120509e60c2827902d9268669880a11919266e04e8c2e8a2f0ed428b492189c624824ccc2fd043e0d024cacc5f013a371a495c6810cf214144954993836e067a4c8c9d713aa0d024c6ca07140a0d024c0c09d18dd25fe226862a92fb02944bdc09f188d25e604f8c4492eb0ee41da8b4e92d302845b7496187c20e6a4afc42306d91f861bf87e092b709841204947813e30ba49cc0a5013e30aa49bc1b7008924be0db8836910b22143bb42fb8d0219dc17d86a092570c04350492781420a1c67846c38d861c42491ccef013a308228bc39d0976111c225834a8167145c05949218922240a48fc4e3088d24761ee8eee9233119c22349158e5220563ad8e73068e20541cd49118c2a111a26bc4cd09ae1542482c4690889240e30a844891eb10d41a548cf8b2201f20a0c105028204742a848cb8dd21ca245fc0a3014a32b2446c347008a222e372875c910f0dc41b783dd06e62012442c6c7033d19f61c3836c8cf719f42ab867a910305cc0a5487b83ce067a3dfc7bf03d11d1609587090e8921de04f8b2490e702945a64871814a34c2432c24d029d2186734839a903f06d440f485d89760e7242bc1e1033d212e04f8c4e908f050c09f80da85ab04bc03742cf859e0b541a04841883a3ada41dc2b3034120e61dc883780f6011241ac1b5104d20c613187b69057108c415482f813e3072415c22f0c0920a60528cee904f05f40a54823814632fa40fc1a10ea3053c1598750903b1b8c394481b8402) (ReplayFast.packedGroup 6 0x22940e988e68bb301f443745bd8cae1cac52245af876a14e22c2c5a30b4a256229cc6bf0d7624f42d0894088df077c2f3443f8ad615b45188291122d102e2b48a0683a7074c42f41138d7e1ae42a785430816044c21f85910bca1024472846e8a3b15ac53c446f8ad615b4518443f8ad2102c50344198c2e1aec35c85490a863c22089c40b022615ac544440b80fe0f4c089840b0ada250c520440b82260f4c2ec43d78c1e1aa21e9c60f10010e8603e833d06760cdc1988aab144606d452a4345941e0d1450981b713910d160da81bb1399080e2a785430d9a07dc20541a795260ed453b41138cc215dc01682030742199433186870d12069c2bd8112862301f42a7854906ba04ae00683d8822700b403e86bf0d7a153c2a48543132e24c44b884ed01fe04041ec80f51066212401c83110a3a044c09586fa834f080c1d086850aee00b433186650cc201f435f86bd0b4a15ec4cb8931118e39bc2a4854309ce01f419e833706620d142ac81a705c2075473e83d2868b1afc35e843f0c1626241a28a74874315dc35f86bd0d760e82095c6db02550f4e54883b514e9080e2bb86bf0d7a1aec10183a18af6268a101c577005a1984331807d0d7e1af42a485430ad615ec5418eb3132d074e0a881d4811739f4170407d8742022c546807d13c61afc35e86b90af615dc2bf856d040621f40e98a3284070e840458613040629721c5ca4b014a28a21bece650695031635d86b90189022e045807d06470dcc72a40c58cee19e425d82b31d4902fe1b986bd0d7614642c28581110502d65528569155d022e03e86570116154c2ae81bd000202d2045c08b017e22cc3e9807d06c2278c0ef86bf0d763c14191833d0cae01f419b80c50b5e25540de80011d4d0316782808b017e0e844f181df0d7e1aec2a78549064e0ecc442838b07ae0df40d9801301890e2e03e83d3000206f21bec56b13b103162ab807d06e6278c35e86b91436074c29c40bf8742153c2a1840708121624472408b8cae01f44f181df0d7e1aec19e8337066208142c488b31df216f41ee83b30362221438583d312ad021e129814c80fb02fc2ae80870d7a1aec04580d3152a01f42ab863708de3b6a03ec3a1010e2a340628a4d017e022c0698a950aba278c0ef86bf0d760df42dd807d03620ecc552819f097e3aaa062c087017e022c0698a950aba163c2ac860d0c75022e0438aa30742021c54680bf0aba278c0ef86bf0d76022c32b838b149a03142c48ef9141a16f2062c7c71541022e05f80c501161adc1b6408b810e03140458a1b017e157477586bf0d76163c2de81b107660f7420c876f1d0a3bb400889f088330e841cd8a8c818b021c1d08a8d017e293406283dd0ef21c44087c013001a004450d89d913e206cc77640c5817e1afc35d833d066e0db40098ef306a2106205fc0c50d2202fc1ee892d06d902fe05f83a1010e2a340628a4d0ef21d5c3488a6f00fe39941a440bf8742021c54680c5149a1de43ab8a6f0d7a1aec2ad80bf0aae1f6c31b40bf8ab61afc35d80b506fa15642dd80bf0362182430683b31cea043c1df477993c6077c35f86bb1cb61dc40cf8a0507351a4604383a113c6153c2a18a810d22101c20482010ae628e2348c087071615342a7838f0d7e1ae44598949128a1724550438b87420f744598898864716f450685ba834b14dc50940c5818a163c1d086bf0d76153c2a4855b064616ec0e783d6818b021c53783a1151a163c32b86bb0d7215342a4807f01ca2a54732869108e22a9425f8987130a252c332885b1251021e1d086bf0d76153c2a480870cae163c0d28785018a0f5c32a85ba818b021c0d2858f07420394062865700fe15742ac86131e22022c32b83a113c6153c2a1833d0676063c0cb86cd03ee0e2c78641a5810e163c32b89e30d7e1aec0d285bd0cab155440045d39cc629d446c8a6d08a227b2264c6bf0d7a253c43185831299039632b807f0a92150c27384c909d1021e04380e504070e8405287631515074e0b4864881cb3c54043865501ca278c35f86bb0ef2074c2e987c1061a392c3b1855f04051f0605287631539174e35f86bd0d761ae432485550c22080e2de85bb076606c41d080a514220f742b488b31531074e78a80870caa039435f86bd0d761ae40e986490aaa18442de85bb03620ecc10182bb13f9080e4f181df14aa067c3948e73073615a41ee88b3155d074e04382331e2a195407283bf0ef2278c19e833103a605a4333820283a7021c78a865501ca3bec11987df077e1de419e8337061a174c3e0809d13f21e640e988788ba73b1430885d28f8308cc35f86bd06760cdc1348a25049a23ac429858311d11de678a80870caa03941d085490a861d8c273465584661af435d86b9066e0cc417082df0c1e19dc32484e30ada393a043cf15066e0cc404386550e560b8232ac6bb0d72183c33b872b09760acc1d089e303be0cf419d83370662297451482df09c6068c3948e730caa0e7c1ee88b2810f278c19e8331010e08144a1856914c9021e78a80e50ef21f041d089e30d7a1ae42a485431166021c4ce807f02d2250c2738a5f0c9a297425f83691235021e4598f1501ca1de43e083a113c6153c2a184090402021a3bcca69128629044ce87788f8303941d086bd0d7215242a1830d0f82139a78ac9e30d7a1ae419e83310aae)))) (q (q (q (ReplayFast.packedGroup 6 0x1f435f854f0a920cf419d81550ac2158c1ea8197031e07441018159149e2a9c50e8a7100020d144ed8819076e392c0a488890ba222b20acc1550ac615840c08a1f02b229ca0c0c2990be2060214cc1550ac6158450d815914dd06060c6833d067605542b1854f017e152403e856107aa07440cb833706620a641da83b90002273a0acc1550ac6153c05f854900fa15841ea83b50d7a1aec0ac8181048e0d3c0a4818d02e2053438887930b920a640d885aa869f06340b886bf0d7a2a8450f814d0e2a1d6c1a385770af625c20acc18d067a0cec0aa8563031e05c422581d10406056450f8a51036a14d472e415982aa15842b181d108960ed42a780bf0a9201f41ea81590531074619d818d067a065c03e833703a10a660c6833d0676063c0cb807d0d7e080c4568001068905662a780bf0a9201f40aa856107aa0ed40a485cf10c239720aac18d017e01f42a7854905321594763815902aa2a8454f8aa314de0ed40a485c9070105560c6829902b2153c05f85491d8e05542b2807d069e15a45538a73076a0e042058581087d102e35e86bb12ee168445743818d7e1af435d897312e2187c478434f8ad22ab214cc18d067a0cec0c785550d7a1ae419b86491286392c134829908161afc35c85690bae2a8c530824d11a6172446842999dc6287a101c0bf0aa6195c1b68203035506362058419003e172420c85d513f60d7c23780bf0aaa1afc35e86bb0d72268c4c1887f0532191c1b489590a32128454686590f8a06341c0834f12e50e0620983b507010d3e05f807d0a9e15241ec83d5069e00e428c86548833153c05f854900fa1b2c1ea846f081610642cf85c9029110663e9854f017e152403e86cb07aa17544fd846f0d2215542a986bf0d7a1aec35c833d066e1f6c33b864700fe18cc0728419076a075431e897110d6258c456858706d214e23edc7d30d9627ec237840b005a153c05f854900fa0f5435f854300fe139c2b48a6f154a0ed4331896a8fa702fc385c70b08151b2e05f840b0e161f4c2b085d508de1a442058569017e15542a986bf0d761ae419d833714362a8c3428aa50cf21f6c52686cb05ba298413486c5049a28e447b820302d51f6e2a985550bae03123e9c5610baa11bc05f840b0aaa154c35d86b90be216842cf8a8d15461a1455286770cf20acc73a80e5149917562ea83dd13f60d541b6468d939205f44d74655801a27622eac54f017e152403e83d508de102c2ea868d0ca917562ea801e8d1b173c34646558baa00b2237c07d0816195423747c7923a0e7a348c40b0d2201f42b48a9e8f831d6c1a44691817e102c348870b8ad22a32348c565081615a453783b50caa153c05f85491d8e052435f8543080e22642e489628c67154c05f807f14da106452b44c98d7e1af435d897310da160c4bb440b954239c4205443f8a72229205fc6b7017e1f04385843f0aa601f42a68549067a0cdc0ea85650ac6055423884c90d221f1a264c5530e161f0405f8337067a01f40ea85650ac605542a4854d087e11c4319807d0a9e15345538a7115522a7c77b844d071e2a0c1bc84c88f8f153c2a68aaf14ee2ac45528ef7089a0e3c44784c88c67152405f8337067a01f40ea85650a9a10fc2b1847102aa1f0438585530d7e1ae42a786330d0e3bdc2f3838f14d62a1c54087f9089a1a143e384c88d0f1afc35e86bb14e62ab4550844d0d0a262c4c7858310e918ce2a480bf066e0cf403e81d50aca153421f856308e205543e0870b0aa61afc35c854f06be0e3c3ed85e714e62ab45508a09089a132205fc553017e3bdc35c86bf0cae15543e940bf8c661c2c21f855300fa15242a18aa714a2195c0d680bf14e61a1c3ef83b307760eb41d789dd07f213ac19f80ff00b51f7e05f86330e16294432b807d154e154c2a78549067a1f7c004800f000627741ed8a1f137e02640dd83ad0fde0fe403d89e88fbf1f043858e8a8d0f1c2c3e086871d2502fe3ef870b0ac22ab455085650c6629442a981ab00fa2a9c2aa86bf0d7a1aec35c86490d22392c55786851346233405f85a312ba0d3c4bb47df8e1615845568aa10aca287c3198a510aa606ac03e8aa70aaa1af435c86491c961a44557868510a206ec00689dc8e1b187c38647d38fa6179a319c7c10e16154c35f86b90fbe179c39586328fbf06643edc5550aa61f4e3fc87ad8d7a1ae43d6403b80fa00ec54f47c79e0602fa3e0c43f0aa61c2c54c8ef714fe15ac54a4779835a0ebc15984bb0cd91c7e50d81bb13b11c2e385843f0d7a1ae42aa86490ae23932385c70b0ae21c7a3b4c7930b551c7e2aa80a50d1228b2385c6bd0d7215543d646ef805a167c00f46db805a007c2f887688d6f155440086568d2315542a988010d12195c10d46898d7a1ae438f46878aaa154c35d86b90ddd18ee37487148bef13841d745d98bee235228ec59f113510fe249843e88df15bc541443f8aaa1ae435e864683a7074c006840b087e176428e807d0d7e1ae42a7854907b21a1c1ee856b0fea274c31d83b9036e164423788848d0f1afc35c85e50b2215ac31dc657067a0cdc03e81d90d761fd44e98a89036e0ee434288b0887f10fc41e41d3822617642a7854900fa0f542a6838f087e147432b883d03a60ed42b58a6a8b0b1afc35d858483a701f435f86bd0d760cf419b893d128224fc29c861f0b06) (ReplayFast.packedGroup 6 0x43c551401b81ca085c1ce87770d8e1dcc37c81a50536074c1ee836d01160d4400d429b842e06940e983dd06da0dcc03e8a9f01ca39ec5374217834a039425f807f1529074e03e8a9f01ca074c10b839a83a7039433085490a861dbc3b987770f361be436381a709ce2a5425f808b03a601f454f80e50a9e15241ea8a6f076a006a0e9c0e500fa2a7c0e98665001a1ef44ec408b80fa2a7c0cc8661066e0cc433681a10d0a00ec2d08aa301161a4a0e9c07d153e153c2a486ef025605220d3c07f034b00640e989f30a9e150c0d38409080e00640e9865700fa28e45268a9f04020a6c01d81b71406276400681a4853700640e9854f0a86101c20488e50b222a94100816f01ca195c52683dd053639d415d828714c10a6e03e8a9f01ca085e1da83b90caa29ba0d3c01903a628e40d38217053601f400c81d3153e195c52680e50d7e153c2a68549067a0cdc1ea838f14de0ed40a488a9110a258c49d81d903be174450481bd1cfe242a14dc217034e01f400c81d3153e195c35f86bb0a9e152419e83370026075445b88b50b3e04ac45442178032074c54080e50d7e1ae444c83e10bd608044f341a780fa00640e98a9f0cae293401d81b7001627620d2c54f0a9a0e4c03e801903a62a7c072854907aa29bc0de85ae82b31b1c0d040e581ca00640e98a8c81cb039403f89430ed905560da8818818b166474040bf8d7e1aec01688e30cc6237a00cc555100202fc00c85530d7e1ae40aa85e50a9e150c062840881cb2a342b68a32818b239453c85731465006635b80bf00fa153c2a4801906b60f5200cc0190aa61ae435f81550bca0f742aa85e703be031407285c70d7a1aec0d28159110a0e6c0a483a10eee1704363897312ee068c10b82b5056e000448485751226204c3ff813b053621020acc0190aa61ae435f81550bca0f742aa85e703be031407280bf034e00340ac41a7866e0cf403e81a503aa006407285530d7e1ae40aa85e703be17941ee86bd0d76069c2b0834f076a1bbc5378a170b8206d477988c9119a1604453434f8ac21ae42a986bf02aa17941ee85e703be0064072807d0d760cf419d8a71153e28740008ef305de26f40cb85c102fa0dfc43342ef867a0cec0008ef3032e14ca0d3c07d034a03940068566834b002c072415980fa069c555401b856613f414c401981ca002c072800d148e153c05f854900fa0f540ac8a4f0aa61afc35c81550bce17942a680011212244c4da8019034a1684408801b0ff9069635c85530d7e05542f285e71226153c05f854900fa0f5435d854d10261ffc00dc01b072a14e200cc9b5066e0cf403e81d50fde202400d801903490b7e2d0889285331aec0a4896f0cca116a0acc07d149e03941da800d148d039619885530d721afc0aa85e507ba15542f381df02b2031419b833b067a1aec33c80e505ba0b6c514867709c627f2072c6b90d76154c2aa86790cee1afc0aa85e5017e15242a1833d06760cdc19886c509d2039416f8ea3144d039635c86bb0aaa154c33b80bf01c9080e4b6857512d5061e33189730aea25da0c0c6bf0d760bba0acc07d0302061c1c281590ac2080c55483b913bd080e03e8203153e0a6452783450aa61afc35c81550bce077c2f283dd00fa067c394856b1ce62a0c1cf807f097e2a5a14cc155031b01f4366818c840705642b08685077200440e8c331066e0cec19e89c700fa077435f86bb04e2270c129818f912e168c480418780fa0cdc19e818103ba02fc2a7854907b21ae42a986bf02aa17941ee86bd0d760cec1988187031e2aac51189e103760e6c45888af0e1a1dba0c7c07d066e0cf40ee8155031e0d1436681d10e3e2a7a0e8c0bf00fa153c2a483d902aa0744101418f817e01f42a7854907b2154c35f86b902aa179c0ef85e507ba1aec45888850d0a2a7c52786cd03a1061e05f807d0a9e15241ec8149066e0cf40c081dd0aa61afc35c81550bce077c2f283dd0d76061c5528a9f143627640dd88b1110a198c52680e51155061e03e8337067a06040ee80bf0a9e15241ec81550d7e1af419d83310406061c5558a2313c20a640dd86cd115a22bc0c7884c840701f419b833d03ba1aec19d84c91162063c3668344830f02fc03e854f0a920f640a485530d7e1ae40aa85e703be17941ee86630b820e643b78e8500fa0cdc19e81dd017e153c2a483d90d7e1af40c38a13068a22b445785830295061e0aa86570d9a15b44348a3e830302fc03e854f0a920f642a986bf0d7205542f381df0bca0f742b2856302b205240ad818715462ac426485c114a61b340c041878aca056435c85530d7e05542f283dd00fa080c54f8aa5030e1a140d88e9d0735080e0ad80bf00fa153c2a483d90aca05640a485530d7e1ae40aa85e703be17941ee84c904060a6434285c1149d0a662a986bf0d7205542f381df0bca0f7403e8aab14aa27840db88848407056c05f807d0a9e15241ec856502b213240aa86cd03a215b452041d180fa1a140c6c56d1475061e2b281590ac602fc03e854f0a920f6435c85530d7e05542f283dd0d762a7c53789d9154a1a14458839b036e1dbc782875300fe0df20acc33d06760cdc19881590772273c1da8158830315b451f415980fa29c41db89da82ab05540c6854d0a9e05642b28395030e28f20acc1550676063419e86f682ab02fc38580bf031a)) (q (ReplayFast.packedGroup 6 0x6c00c802d0063164c2ac402d806200f403e802d154e293c05a833d066e0cc453182e105761764102807d005a298c19b833105c21af435c8649016a006c03e8169014a028454f8a9714161384186403d80fa00b405a8a4f066e0cc40188a6305c20aec01e801b003215641d3802d00fa028450586bd0d72191c7608648807b01f4553801b00321aec35c833d0662081477e88dd11b6198c2ac83a711c100c6016807d154e01f42b88943147500b605a801b00321af435d8083017e15642c98a51005a00c43428aad0c7239f41238181143e1b0c0a74031805a020c00d80190ab2164c528807d067a0cdc06981d5030200c41d983a302a100c600d86bb114200c405a803d075612ec33681590fad00f635d86bf119222c420a80f50d7a233400f801b0b2626ac1cb86af0a9a1524045851509ea00f40068009121229cc4fa880b09461d243c684c70862113c23988bc807b1aec2a7833d13ba0eec5398113000e208404c803d0fe5034e0168083003600642ac859314a201f419e833701a6061e00581d881a7006c2c9807d01a60ecc1d1818702a106363ad87b882a3007c35f86bd0d76233446485ad116e1e8420886c7033a15d41878213034e146a069c07d0d76002c4ee83eb11620eec0098a72805b020c00d8019017e15642c98a51016a01f42a68549067a0cdc1598325048600b406981d503b2054473e825f15420c342708a9908ea003434340d38566006c00c85590b260c9405a84fd00fa034c0c3818081a7007c121801b003215642c980b50d7615342a4839109c22a640698e7d04be2ab423a89f508a222f2069c247003600642ac859306760cdc50f80d3155a09c40c6862b1d921eea0c6c44d002229ca069c01b003215642c988251d1500b627e801b0b2601f435c833d066e1a143328aad005a034c73e818c817f00642ac80b501060cdc19882e1017e006c03e86bf067a164c5328a510576074c3428aad042e080c44f42178106006c2c980b503a61a145568a5114ca0aec19b833105c202fc35c859f042e228c44d8663074a227210bc0830036164c03e833d066e080e0ea8265013a27d20e9c0830036164c52880b514ca0aec19b833105c21afc35e86bb126624d42ba801b0b262a820d3c7e502ad02fe00d807d017e164c0c08a51030f002c1f540bf80321562041c0190ab202d40c384bb00360cdc19880830cc600b406983a3017e0b842e584bc817f02d40c384fd01061a14331802d0b42006c06983a31286171c03e833d066e0cc4102834d0bb207541708e7d1ddd020e00f85c70d7e1aec19e83310bae020c10285c911c5020e2eb80b5030e13f425d85c7034e02d400d86bf0d760cf419b8331017e24cc104803105c204bc1438082834f172400f418d83aa16840c641878d12061c2b48a4c830f02d40c3833706620b840d282bb0ad229820d2c685003e1afc35d85c91265061e35e86b9030e191a0c6c3a51189061e0c38a67014a124c54d41878d7a1ae4324833706620b842e380190d7615242a1833d0c6e18e43d682050ec621a42de80d7030e063427583bf11ad06362a68549066e040c0658123001a11ca0c3c7630b8e078c3768e508303006c2cd85930e35022e00d83a3074e022a072c6f1069102d60728a89016a052600d85931ded03962b58aa48037039400d8aa5034a15b473b8291148104ae35e86bb12ce259437988ee8227152419b8011001a048a087c59905ba06b207cc2df11f103961e981a481a71bbc0a4408b8d7e1aec04588ab1186167c460408b83621afc35d8e57030101fe30c82428037069403f808b152a006c0048eda81170064089801b0a9219842a184e701ca01f42a7833d06760034000800b02560bbc1ea8197097e198c08784c880371524330854309ce006c03e808b01a6293c54f818d0ad22a9a069c07d0a9e15241ec801b01ca1afc0698a4d13b20ee40c08149053225ac07c85c9121a2a82069c07d0a9e15241ec80e50d7e1af42b4856d01a627344ee86cd1395034e1dc8202811701f42a7854907b2039435f86bd0d760cf419d8337066212fc54a8a9713220ee40c3814880371984072807d066e0cc40cc801b011612ec25f84fd0ada069c51b894305c2034c54b80e500fa153c2a4833d06760cdc19883d913220ee422d40d3867a0cec000800b032e034a087c07d152e0ed453640d38036022c25d801902261afc35d8ef305de1c1c331870512b1022e33081a50a92150c759801b00fa1afc35e854f0a92022c1ea82030116006c0cc80e50d7a1ae408780d3042d043e0cc86ef076a198419b83310ada043c5008a2e82571afc35e833d06763bcc000800b12a625440cb85830da5022e0d2812b00fe022a095c19900fa0cf419b829b03a604ac0c0800d03b104ae03e854f0a9204aa14dc01b0d7a1ae410b408b80361af435c808b042f00b42ba899e81170064003801b0332039403e81d30772022c225831100263bcc05e8e6f0d1a0d1442741d380360664069c66100fa0cdc198856d021e280451d408b8332022c3308337066215b40878a01146d022e07281a501a610e423e837107ba0e7c3b987770df21b1c08782b30115034e3c080d30566043e34985751171034e3e88e5b011706842d2866c8037039403e8a9f0536006c1dc865480370a6c10b80e50cc215242a1839d0ede3a1400d84e701a6) (ReplayFast.packedGroup 6 0xc341b643a38b260ffc1d643a1851a05ba1ccc4230bfd0e46151816c871f0e541b7438b884a02621c2c1ad035e07140df838183ea00f20e4c42303a206ac0df81c90c090df62b18080812b088c035809486a3166c1a7c321063206ba1a6c59b06360c4c0d743458bda089430243418b360eb475e808b86da0dc428f808a867f17c42d5433d876e0d1a19dc52b13710cde2ca81aa86630b7408443258a1e048a188c37f068d0c3e03d8020861b10b430142ef8966197a174c20102dd0b9e15b802085c3126406f42df8c92193c254865e859f14b435642b78db21d7215ac37b068d092615680d8816f092405b429b89be240a14cc1af05ee06aa14bc5950bd9022e253808a8527163c2ac4275854a197c31f8f0a84df0734136c2cd0359047e0e7878500b60be407f8009023d09ae1e3838900f909a62cd8265835e09260b581ab06260a8410b423d835e085c0d542278b2a07e41138317035605bc0b5827f042d089e2ca81f9035d086e2cd81ac842f089c17b803c840711541a441d9828a04fc0eac1f700dd074e30c844483a3108c2ed82250c05071e0fc816e837b12940dcc52700f9069e3558646834b179c2f6882b02d5067626f83ae831f185c1204187892618442224181855e197a0acc59b035e06ac17b822903b9054e1e489d682a312dc15880f2829312dc255864c8283129c25a80de827706dc49b881d033d04b625b865e8257137c488412983f23b72089c1ab062a06b207cc5030a12111a073c593079e0eb200cc0191331034e00c8140817b006426b40b580320b3a045c0190371020e00c80e680fb00642a8403d80320d0201dc2e706560ba2016c26f066609b200fc1c30355006e00c81ab02d605bc0e182a10681006600d80190b2e007c395821a803f1cac00d80190b2e1bf419e833b066e0cc400f802d1d3e2632016c72b014a3a4400fc01900361aec35c84e505ba19ea00cc33d06760cdc198802d0032007c30986110715007e01d80b50576006c0168557003e3bdc05e8a610ad6296a01dc02d00fa00ec30980828077006c0168557003e3bdc782803b00320cf419b807d007a061c045403d8076006c0168557003e3bdc2a7854d002600141c781bd0b0a00f429c403b805a155c00d801f1dee006403e833d066e075404581b5007615ac50c408b805a155c35f86b9003e179c0ef801b02520ffc77b8019016a0cdc198819d0e421c9c3cd86f901160ecc10a85ad017a0b844518663113902f6309802c811700b42ab801b003202d435f833706620ebc25d866d0116184c170408b8a3a227a01ec54f00fa152400583da803f00b430380b5017a007c045807d007a2a9a045c0bd016a01f404586db1551022e05e801f011602d403e802d0d0a02943098a62817b01f4069802d0c2602f453140d3811600b43098607016a034c3428e8881a700b430980f901a615a400c8f0e81f302d406986a70d4a0cdc1988019005a184c17086bf0d760cf449985d10b9e236c49282050412058c02e806d107e0a4435d86bd126a241c1498275025a1c2439d40d3805a184c53280bd814a022e0168611016a01f400c802d066e0cc45258a971532181c3098a9b05c2297c15d81a4807b1a145564019803600b42ab833d0662006432b8149017a082c0d58549011618642a18a4909d600f41d740bd805a022c30c801b0cae155c2a4854307f23af41d684eb05ae00f40d6408b8116029405e40bf8b52169c0d883b30ef102f632b814914ca00642b88a2c811700b4045861114bd022e00d8657005a155c2a4854301160fe475e83ad06da1104275812f1dca0134038408b8032195c0a4801b005a155c19e83370662082c0d581af05c6022c01e85f6811700b42ab833d0662006432b8149041606ac03e8337013a27bc007800903b9006600d802d0aae022c0d78331066e195c0b7823d05c606ac0b5814900fa15342a4833d067639bc01e81530bee07740048909003209ac23a85d30fba1c5c19d833704d602d40698a8e811700b43098657005a022c0a480b500fa15342a4833b066e181c30880bd001a0024005890908e209ac2e987dd01a62a6c48780be81a71afc35e86bb0d5e1a1400f88fd1316263c40b86a70be217cc14b813b094619643e4874f04a2092450a40bd805a184430381f70cae0cfc04580b50d7a1aec2a6854906760cdc069815104d203e400880bd000e11d40b6864306de0d440898685030205644bb86210255056635f86bd0d76056431089a30b4623320c0c6bf0d76063c479411386760cdc13489eb13be2a8c4e08a21121e01ec0be87ec81f30cec0168607066e195c045801b01a6054413483310aae06b41718611016a01f435f854f0a9a152423883db075e03fc089836f072a000c2e9812b02b21a1448780f882b31afc35d88bd0b46262a089c54f0a9201f41ed802d0c0e1534308847106760cdc069815104d202d435d833d0c8605b40cb80030ba6044c095868503a222f4020882c82a300b43088607016a01f435f86bb0a9e1524009800f1d0e0f6c2e981130d0a22f44c585a312cd044e54d809f13ed034e016807d0a9e153419e83371cde07740028153072a394c0b640198012006400681c70b8902fe2a68549086211d435f86b90ba623fc2e488f8811701f401689430107184438b403d80fa39bc2a785490dd500b600d801901fa))) (q (q (ReplayFast.packedGroup 6 0x1c3602d85d70cc50aae155865e82530f4409489fe8e170dfc37ec17d01c9055614881548afb1b5c38a41298a4204a42be85470819175e00485550bae00b2336c6850cd91bce0a785ad0d971e4c3884663894e198c5e043cf85163bfa1b5c31b0031016e02d83cf00120d0c2aa86f306d50f3e00483cf0c721154365451986c20e6a1e7cbf108aa2e8a1e2c3c5079d0dae1b5851881a71bf4069470786261c1a384c55508fe0f6422241b98762139c0dc424984fe09240b64707862a05ba37cc03d05021be2382c53d0a7e11ea37ec5470a9611ea33bc6ab0ced1be60c5816c8b63155422341818aaa154c2f285b10ced016e004805b03020d0c2aa86f38922396422283d90de51bde148816c812f088c04b46f38a0211ea378c75d0695016e004805b0aaa1b2c35e809d17b61bbe2b58bde8ddb0c8435646db8a0a1a6a366c4930c951ade0fc82988afb1484094811f084a103223bc37b0f821ee20c0c05b0d9a1b6c35b800917fe0d0c5d2847704a62fe40c0834901ca1d642be87950c511bae5fe857b8ad22fe20c0c3730afe15ec1b7885511f612140c046db80121b6c052809f17411b6e2aa85d68d9b1b345f586d38ad62fe2366c0090d991b46260839c8d9b027c365cba30ad62e9a362c2910baa12642e48e5e8d6f002435b8bb48d7f155414886ab0bfe05b4324848903011af614482408d772f342b88c0880b7016c349c693179615a45e346b986f60d22349c5710d251ade04f8b9c8d5f15c45fe46a7813e2ea2352c48706dd1a4e2b68c048a13140428483ae8d230fbc1e283ac8d13038c01146878906111233fc2d900fd19961fb83ad0117022c1d8463d89be067407c83b080b7155402d84a70cca19fc31e86630ada112c3978bf88c7b112c31e467f8cca1a1c33186890ada19fa13ac275095e111233fc67f17f11a36280807c8cff123c2aa867e8d1315b45fa46878cca15545e18bc1178a123c33fc6570eae1dc422484bb0f8d19ce0a6857d0c51199604f80a50ba600245d046638ada2fb232cc09f00122e7a32bc643069119565d9856d176d190e1b9836e86470c8c072463f833e05940a5463d97821cbc5e2447985ae090a23bc4790a8a11da31cc56b180d18de3ca8712894f15cc2b58bc6817f12fc736405b8ba6129c02d80bf0c6e27fc2d283f717d613840508bac8c6f0d0c2b340e78576168a05fc9e517ba039c5ed405b894e174c02d8573017d18ce15d81a0817f15542a98bbb17662f345de8bc5049a02fc5e782bb0b462f241e885f701422eaa2d1c1b51d2e1b4202dc573094e174c2aa8bb3179a2f1405f805b037b112c0c340bf8d5606f202dcbbd049a154c02d8bcf17921a1431587b90f6a1eec3ad87930fa23a6c1a580bf0b46053a253c4a70ba60294319405b8aa6135c02d463397b618161fb8e5e894f174c2b9826c80b70f443c28edd0b4a073c253805b062a03fc17145c98bc6193a136c0a51779072e0e5826c879f0f3c03e4519974a11545ff44a7866a0bdc17c805b8aa60eb42e4805a837b137c0ce85a5079e06f21b5c44d089e2ea2073c55307ee123c1b583ad01ce0ec421384a689af07040f781aa8037163c00d426b870e09aa132c26502dd11c63058904882b0f24238426984d205ba19cc4ff0829064e2c685188323064c19c819088b7164422d426f8b1a135a113c59904dd06762cb819c827f04fc11345ff8c1e3aea0d3c60f034d0a5e0fc82968b8b166c1d7451d86321712158c3030a3904b6158812c8be7166c0d740538a1a014a2f5c60d12b50e061bf8348830b05b40b7818503060e02136c59904d9175e14385d70bb30a9c12045d7850e090412282f504e113c616281ec89df13c429e84ee8bab0a440b745d38c260a2c12045d18a0a1a7a2e7c4af0cbd172621289d48b8b19d429186ac8617183c33f42c386161d1416145c18c2216f624984488b5f162478945a787fe11d22d2c58d07a20eba2d0c4690b3f182c223458783f205aa2c2ce8f0221160e2cc867e8b03184c122864501d115d614486130489154604d80a31845153e10f81dc8a9b06cc0a545498ae215cc2b68e1e871f13f41c74543827204f4021453983ee05aa29ac5950bd114ce2cd83ac8a3b0164192451b8452026228cc3c9075d14562ca81ff035d143e14882e889fb0dbc210837089d31d7c1b344e7875e107c1d844d7878617da264c1b707720d4a263c4230c0512f616b821a896f1c0427081fb8aae11220f6c1fb03da00f2256c243053e09120dec59705f503e620f861501f2185448181bd088d129e30884d5091e01f44db844489471184241844288eb164c1d8447182a614841d7446f8376052a0a1c13f0286126406d445b8d5617921e9c44d07a63b7a220c13f02860a4406c4145828a04fc1fc8070887f1a1422a82530c5510660b98536882b0bcc347440b8516102a209c60d0481104633986ac8817050c09f80d8812b109404a42a7854e0a7c0b644098206141c09141db84820bd412241d783ae0cd40ed4407876e22320cac21d083a055a0b4c2a1044205a40ca43178c3210241228317026a123420344098c320c7406b8135080f149422443eb8aae05bc0b68241048a0c5411082a704ba00f21ecc4ad094a0dba1eac64f0c92121432f43d38efe0d221dfc3f907590e9e186895f0c050e961b68371094e0e52112c22503a2) (ReplayFast.packedGroup 6 0x9960a182648037050c00d40198286006205ec143017902d60a180b48107050c041407d828601f201ec1430079173e2268e6a892312442e1c14306e2148427e84450e121a322ddc62f095e04b432f83878506037a157c29102da192c157862f0b9d0c360a183c90aba0d741c48387082a19940c9807d0a0a16ec2e1822b06190146028851a85470a8c07944d9891a136422448ef8fba20da475c561010123a62c58ecc91cf184475f46d98db21dda472c20b0be519a61ef866891c70f242c685ba91c312fc1ce48df8b263aba361c1b30d86153246ec7290f3e264c2e685aa91b707e419b48d98ab63b42423c777073513de34286f2888306cc361440b8c1e192a0a1c40b028510e627d84f70871050e423814314b211042b98a2a91af15742e1484791ae124c423435986b2111a46bc44111b20d7c05288d691b302940a18a7a91af28d42b98a7a91ab11a40c348d18c2a2342469c5891d8923462c58ec48cef183c33b48c99d2a215a3b5c61304811c3618c82e48d3b0edc73544cd8d3a1a84266850b118112ae0b6822102dd12a625584b108890aae25482aa8d63184c35e426786360c54196832b04e2099c3068244863b0c7406f451185921daa261c5111976130c70345118a22386c2628cbc8a23130425f8cc284771444350410789262692065c23b01d2230406580d7020d1196232859e86d70a7c386836b0d61231e13e82570481213e427819e87d70a241f548c58c1a090a0f7c1fd03dd230e2cd82d103ea06ba1c2c59b0709230630c84469153142445448b98b3606aa45bc50309d922c6249828b01c11d0e178874286070c0c08148af84f60aa406c425b838a096c45881ac8307060c45748b58c320902459c25b116505860b08555048122ce162823e9163155c12148af83d605aa456c5bf0b760c14285869e9157069c15285fe915312940dc46778b2219da453c56b1a5122961db839c914702946904427843e228a063c055018e0c92210c421084d227e0b1889e8f1b164c3c6463d8b2e18f2239c32308e50efe2b583be8edb15ac3b646b78b2a1ada386c5990e1910562c684148d23164c34848a38216228618f820a824b04940814799822e040a187c4e50f3107260e485e683df07bc01e41f78c12162c78541d986fe05f418740b783ee076405b489f8ada051244ec5691a59226e1fb83708e57076439548258b2e20923bcc5970ef12266252864a911f164c040488d8c0e3afa094c1290b49222670685711aa1130e2618e10910b163c0e682cb0359220e3048eca90ff0edc5ab487d8b1e3c4a43cc1e703450d4e1db81b306a521d61fc8e5e90df0eec1a346cb8d96052a436c5691ac521ae29486ac90d3093407344278a8e150421384eb075520264048cde90cf165c766486387ba397a430c599035d217e262839c90b70a9c00c479d8b321e7203ac59700e919962c9866490ab165c7504853849e3412106c499041921462aa84990c950b3e19085e3059d213e75685aa909b06d40cf48499b5e156c6d948419806156c603483f876a205241ec7030f1520ce70e855b1c4120b60a7882b902a1c5224ac4e50b49100624a840106e1209627283ae8df307ac37c4695859a1a523e7c1b50f9d1be60fa86f8904336042b48d7c9023204440bc56d102715a464c481199a215c464a47498e9215b42b48d3c8e93378c2b88d388e2f340c2b88cda878b19541a543b1860a19e203ac3b109b613441e24035841a100c10082e9103600d43a48074806b0834201820105d2206c03a803506d90ec61d88717075d0e36242838d06dd05166d885711a51022e0a2808a90170fe40a28340901315a42b68ce0877f15a42b68d5881170efc1fc808a900f31c42ae8c58854b0a9432f48018ad637da3ffc5730ad635c23fec56b1ad91da63b485610aba39223fcc5ef08b51fbe3f7855f0ab634723facd6d0ab635c23f9c50f18651fbe68c85631c911fb671a855b1c711f9663c855b18f91f7e718855b1c651f7637187148fb706dc0d047d78fae34542b28dfc8faf158c2b08cf68fa72e542b18b428f93222c02347c79bc2156c6f247c58ab62e6a3e0c7c10ab615746fe47c19bf2158471f47bb99a6156c66747b9877606ec02346818d561a023dac1b310311eb614888188f1f06ec7764303860606b23c6c51503fe0ffc3c7478584962cb220bc3bb082d1e0669581bb16951dfe0fc85d48efb15bc2b58e368ef313941d8476d8ae615bc6b74675836a201a2f6c3ff0a2a07fc1d886750bd91da6702855b1c011d8e6c78cb90572370a3afc5730ad635223a7c24b01cd1d2611687268e8b1a144bf473b8ad634e2397c28102dd1cae2a981f7016f02dc3be472782d605bc15081968e3b0dfc0be85368d971b2c2d5471b889e092c38e420386f6080a386c2d9035919ce2b986578ad6337a32ac7690ead190e0ba817d15cd175e144864a868b154c355834508b511ce630856918c90c8e2b7856b18f50396252847280b7016c2eb870d0aaa0c8c770805b0e1a0c8c32a82470cae123c00087270c86039232bcbcd178e123c32b875d0eb23a6c3ca86728647016c38683230e3615b45fc844d180d0c8e32a82470e56000439383228e5719645e2472782ea05cc56043c5878a01f41f683ac8e3f15542a982d1048a0c6c0d7471b979a11345e2471787ea0f12357c6af1789)) (q (ReplayFast.packedGroup 6 0x29403783b912be37d2037c1bb104e1c4472d87150dc620dc0228be500f204bc03781df033e15b46c581d51a8d02ee0208563014a000c05d83f7037605a2080c56902010fde1dd80390082158c2a980a507ee2b6c1bf83470eae1b7c2b5883719fa022c5da43f7814a1c744ae837306f22c0c1b683f7080f15a458840bb877600e4020803f0ac6029405d84070ada1c7420c8ae716162574577867506f2205458144078776342456d87e106fe1d5c20386df0ee201ec023839d176a043425d8ef4883302942b6871d15ce2c2c4ae8379160620543bf879f067e2c4205dc0a5037615ac24c8cfc808302740528c6f000602942b18d0f007e02746378009171e06ec2b08df7161a010405d837b0932384a04ace83106d01062b085391bed00fe2b080a50142170c4a68579007e02540208df700062c3420c80bb0a730eec29bc009171d02ee2b18d0f0ac237dc00480bb171d10661bd8958817714dc1a3841902e21d5c3ae8d630dbe396c74d87cf106e369429c8bf8808315e43e08095014202942e1894d007e158c30d80410fae000c3f48adb12c60d1c3ab86df00121f4c41b8045176a01e409788fb017601c4076852109a60fc403e4963877600245a140418af2170c2b0804112bf02942b48dfb0ad618146f540418b8625342bc80a1014a00fc04a800300121fa44ae871d077601024aec0a515760eec29b83471de205c40ba8757046e2b9c72d81a10ad205ac57781f916211fa61bc89588f83025405080a50b8625342bc803f0ac6158465b8cc9190a002459a83bb0e3a000c56a4095814202942e1894d0af200fc2b180951a1e00240dd8b8e812b15e405285c30ac602540b4c5690ad60406689860519f9025605080a50b8625342bc803f037615e405285c3129a0024020c569172618142b58b80807f158c2ad861b0f82344471a8ccb0006257400481b10c361f042ad8e35161e0dfc2b18d1102fa154c5c881b31b4e086c0d5803f068e1d5436a856d03b235943958bfa807f0ecc020803f075a0ebc04a810101fe1fa40b480e092bb000c587837f02fa209c38786d50042008c07188fb17f6002403d8b908af3170c2ad80a50af238a471a861b0f8225340048b91076e221c4a8c56b1c2915e64a685c30ac61584052895119ee37dc6fa8579037600245be45798142029465b800916fa0ee44ae87150f3e15e40a5495d8dc639cc023839b073a04341ee84bb1dea0dc47618be492a325342e180a512a20ed41dd895780122e324a8c94d0b86158c052895112b20d1c3ab875d0f263a6c4ab88871c4e34240048b8d037614dc2bcc5790b55255e2b18cfd1c26255c41381bb12b700245c0495986e60dbc709837f12af000c5814951929a170c052895106f60de44aac003161925462e183470eae1dc44aa89510735255605289538ad6389a4a8c3470eae1dc44a685c3014a02841ce83e1097615ac6648bf9017723ec05d8ef4929b170c2ad8561013a02946378c7118b2253463583b5110e25224a6c0a5013a25324a7c56918e525362b48c730c0a25262b58c5e8b8724ec2ad861b013a02844a487e50b8615ac63149498aaa112449d8561129213844a68c5b0b8615ac62a494d8aaa11142258449097624ec73685c3129731b42b58c5c8b8715542e184489293155449d8449182e15ac2e18c12928b03a433288c0928723e418b88b08f13090c256801886d7185c77f836b08f1179e35585910bcd03de07b81108b630cac19a820886d30b8c01d831503550c4e23187890886151c2a283690b620c4a4a0c09b185524fe04d8c2e8b63118c2d847898b620d72189c78906b9085e1898216804b06540128088927b153c06281d69277182c236844480a310ac0284089883a022249ac93b126a365c0dd8b5e927734045a081b719cd24d60da81b3170924ce308848b089124c617a8315007924b63098ed0925306ec1dc85f10d95249605280a3195d006e0fc8595035e071c189801a923b166c27282dd0615246e0c1803d05a60e1248bc0a1013630720d4c335065606b40d48595041505de60d817718490c760ba8ac4826b0c7409a4913905e33c2488c0a5188105760ae8110921f094c592490d8ada3132485c09f1af5242604e8c74920f241c12582531bc9241e63e824d189924160d98b56920706843908e8510c924062b685711a3523fe0528ce891fb23f45bc82b9167123f615f82bb16610ca61948115022112c609781028113087404440cb89c63bfc06587b681870a4424981870186037a151c0db01c212c415148fb825e036a47cc8b109261cc408080e88ffb1ff46ab48f783662192479cc35013a34ea478c1b3029d22a61db839a8ddb149429580e889670a4424c802e88170b5c122430385960c0a017c37106de05bc0b6802f071e14fc259840b0c9a178c37645f581d6036a0c5c2bf0be906260c4818b0079216e42d8ad915ba093c561485b90b62bf41298ac690b709341258ace8d03183c2c886808e13029464e46f9814a32aa346c24504821c1c17a803c892315542488e588287050c42d41ef828607ba332c143115106e60a181b8870b050c1c2436b82860daa1f5c14307d518f60a186f880eb050c03a462f828618f20c2c143030913c60a184f083db050c0f640f9828603e211ec1430479085e0a1821684d7050c135434182860d02134c14304d1) (ReplayFast.packedGroup 6 0xfc04e816902021c0c39587b5049a1f060048c668f6b1244396c00918411cae5a0824d17111c0e248800b170615b41578b50820305a4011809d0202002c379c56b0ae62cac0618b548d8b0ed4225844903ab12ec735410182d2008c01f809d03aa0934362800902011b16596857301862d6a0eac169004602740ea8b210ae6030c59d41d580120752321c771073d05a60b48023092201bc3218e090ada0abc6a8464382d2008c2e1c06f013a15ac2b98c6d0186358226ec67305a7336c2b68cfe80a7247c271810f05ba014c08441d58ae60abc60d41698176038c01141018ae60abc61c40e3830e0edc2aa844b1cd612ec2de4023817600fc04e80a50202075426e8023049a31d471680090c4e2e52011c4dd007e15542be85c303aa029404e84dd0176008c07185370ada158a071c3b701c60d544158553029a053c0b881730362358c0b6827f1b4a06b40d582d3059605a22e1c5c30046137405d809d014a2b2c00086271651170e01184dd03aa051c05d8343007e0294004800315760edc0718aef102a1c540a68567161a22142b4864300362c42071c3b7036620b2011c4dd03aa040405d809d014a31ac0048b8d0046000c58540239c4e0dfc0be814d0e1e1b540ec802317e6038c24c88fa89bb040405284dd12a6381a26ec1d5028e02ec01f809d014a13742b58c5f01ee170c5818355076e256a2e1c0a509ba15ac04e85c28b530a443da44dd83aa00fc04e80a51c2631bc00484dd171d14663ad8e730a320d1a0eac0a50b5202740ea45c9857638ea2d4c56b0176027405285a90b92157c6118cfd00122d0c313c3b70c4d17262d480bb068600fc05285670b920ed41db800b1721172605d8343007e159c2d4856b013a02942e486278932221a2e4c00f18bd170e0018c5e8b53040404e80a518d6003c684457d89320a4406f812d0c9515e6637800909322e3c1db88868ac730c420cc00916a50406080809d014a07540528101013a31bc01f80bb068600245c784dd1c2610642b884b31ac513763be85731ac60a4435f816d038e38ec0b88da5093f0aec36144198c0a38da0eacd0f001e31ba080c0bb013a02940ea856b0832040222bc57d029910662a985690ada115c001841906fe05f41aa814d07661c3c1d783ad0daa1374269802301c6127c70b8d5307de0a4403e848901bd127e2a9808b001218145c981d917f9115e62f860518e51066581860516210d561bf817d0e5904062b58355014a04021dec3b310490cc6272833086ab02740528355001e25221aac09d014a1814007894e83ab02ec1a1803f013a02942b585690ada07540078c310966317a0eac0f70c0a390c1268d1281ef33f41268e188177075405280bb0aca03da05dc1d5013a029405d8807002203de6fb856b083237aa05dc1d5013a029405d8cf70022308a05dc0bb03aa02941aa80f71a8e15cc2b88deb06b718146fd40f783aa029405d809d18b2000c57f803f1bfa09342ce800916fa06ec0a787150dc60d6c07b8dfe86b72df40018aff0aa6139441284e707660f6c41b811b1dea2f9207bc0a5007e37f412681bb029e1c4c3ca87110fa21c54371870f0dce154c04e868501ce1bcc31586271b160ecc1de849f0e560ebc1d6845717ca12ec1ee878b00f619b4381804300ca0bac07b43558b3a02ec0ea803f0aa602740528233002231bc0168c75049a00341ad835516520ebc41281bb0db631dc0a786850e2223b43c985770b5102ee0ea80bb013a02946fa8539802231aa0eac0bb00de075429c809d0ac6315c2b980c31a89158e037809d07ee31b229cc4911c11075603780bb0ad60754248806f0aaa027462e846b092611120eac4911bd101be2aa84e100de112205dc09d017614e42b181d50aba0fdc63c41d58ad607522b1c5390aba075405d80a50ad638d229cc1d5014a20040ea835f013a158a0eac09d03aa15e40ea80a51bd637dc20cc4991cbe15542b4856d1bf614e46a341d581760274052855d03aa0c8e0088c7083ab157404e849107ee318a05dc09d03aa02ec38a8e7308320c8c2e185c9092231842b682af185d172604e80a518be003459488630f2d170e0088418864710642e1809d002215cc2b58ba70fe60c8a2e1c1d501761c54739855507c20e7c25d85bd03aa02ec38a8e7307c21e5c04e80a50ad614de29b8c6e883307540a38418855f155424982af030d07562aa80a503aa170c6fb856b1bd615a46fd856d0d8a351a2e1c1d5013a15e624885638ac637b462a856d0186350a2b1c56b0ebe030c62d44198b3a00fc2b341d583aa0fdc20c85650aaa029467e8d0f0ad2344c2b686c519b914e614885c90ba910662b280a50832145e2b58d0e883307541fbc46b030d07562b2809d014a309461184910ad6308205dc03f013a02ec12681d500220fdc0dd800d16590fde126803f013a004463e81470466209c003885a83ab051c2ce85668177053c0a681bb017505a60f5803c8177051c2ce803f013a159c00880bb02fa00340038ab281770034595407988da247a020ce730a2d00fe0208493007d01be2aa855309c2199422340418ab602940208e3512a2126401f4041807e0274052804100de15ac24c8c5e80df00fc0378041001202942b58499170101be03780a50142010401f856b093232f2037c0410ac6158405280bb19ee01bc0018afe80df))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e143c4cb190ab62c5a3c2ce9b0ef71fbc44081b300121caa396c7130fea1b1c74d87ef0362053c12387850f761cb42aa86f304862124159877a8f0b1fbc74d81b1029e091c05085d30f8d1dee0f0819a8e6b1bcc396c0230f8d1cae3e28b988e27008c2ec87c68de715542a9871f051d0aae2aa85d305160aaa2dcc6f304810aa618285b90a9d030615480c101e51c1e1e883a28e0733fc2af8e1c8d1b11ac23685668c930b44463803c85f715542a982fa868b15841a2854b1155176614484ab0aaa176434642ab8d5617fc1eb82ab0c91188e27383af079a01f2310c3fd00f9187e1fd807c8c3b232c03343918722187445d862311991876310861f11790e4644b88950c3a224a1c4c3890d490ab61568390825b12640968850860f0cb40cb423b860e08ea356c3510d591bf6265807c8c63093431846098c1223622fac4991cbe17d4075852f02691ac635882890de70a9c12246cd963a06cc5da46c585220382318c17d02990aae31882aa88a3186c22840518b2a01420e2c6110c9506fe0e281be82bb0bcc0ae401b8d6e006a31ac901101114fe29f834e861b163418642a18aba238a12dc2c504b5085e15082168c07100c1b6434f8a060d3a26bc59509ad0896112816a8227081c1118113041516062b98d948a53149c29485e48a4302845d74405814a344a1f9c071080a0fca28ec0a5189d11462ee845108aa36ea125c57318c9013e1258dcf009e33ba17fc3ff0ef1093e12782ff121e2cfa0aec33909fe0572125c51d04960934633451d90a63082283c0a319390fce1f9807c863b029404f8c0e82ef0c742ef8176845708ac30144d18a4213441f6807c863318643bb86c70ede3a1440f42c785161cc4249851d0c32193a147c2d714921e240d642818516184c39883190ab1040e08c82c7020504861478281007903fe271891f0f6e0b6c31a85810cf5035606a8263118a24ec2368033019e002407f85070241093e11982ff049e093459046a98c22112233ec3b70b9d197e3cb83b900f61dbc74189368407184c16b828c80a307fc0d5805100e5021e1018ea9010d19363088ed08bd71afc1eb45e1837620e22efc17302fa30ca29fc53f0a8a399a18ecacd063a2b0a06dc13501b517766258c51089a3112096c12d01bd175e6118c75049a312a17fcb490f0a2dda063c2ff018d149630c82870a4a09022bac3c100f909d60d38ed104ea17fa296c61107b11496153885889df0fb433e42758aaa154c3208274854f0bd438384ab054d10961dd81bb10060d2a07fc43b01fe033a209c3c707820fd413586a500f90a9e153803c86b31554325863104810be62b084690c160d641ae40ef890603bc06f41239dea199c17c812286432174460415181be0544325406b884a01aa164c2630ba5097e13184128443097c2e9420584be1ac20f9c9ad0c59058630a86a882b70a1c13c8575040a07cc4988321007a0bdc0b085df02b63aba102c3210c2609e410286ad10d614fc14485d70bd6197a102c5750642081411089a8840b0b2416c803d04f2081220fc54b0ef501b6292841109d613bc03685030759104629289b884af185c2f0423f84f6095c11f43d9891e1124222837186e213f4290850107b201f218cc55706e2193c29683190bba104200fc58f003d0d3e290841f00f906fe0df834f007918ce25788988bc70eec0db85ac8bc30b64146c243051a09122e1c611088e1114265848100f914ae27083cb07820f1c235845d00fa0e8425bc52b0a5e12da1d0c10b020a0be4192409787760ad2035c06b012d0e56212807c870306cc0cf436f87c622a2146c29f0be6086c1a68018846b15a42b5856d013a029411a8d5318be385c14881c71b260a340078cfc827701ec1dc813a851b20640d9895a846b15a42b68023013a029424c82351ace31cc1488011005d08d61b883dd06de0dcc44d82351abe30c40088d4704e6106211ac23506e109ce1db8804846b0a442ea82e10bc2178c040812d0c99012605280a10ada15ac2b48c93197a333424c850f080201220a0c5971dd102ee1b785f501b603b41ca4049852217544dc80e0807f05041c74023814a028401f8023009202ec2488023014232fc2b982af192905a61d0828d063e0362024c0491991040611a814c8177008c01f80a5014201262aa856d0ad6012465e857d1925012624882af191d008e04e802300de012405d8491129502ee00180ba81c706cc31940bb8046124c02481010046124403780bb007e15544d284450896038c7078b011c2205a4342862b0f2a1d641c08e0882d3382c704855f06fe1bf467d40e38046170c024c0bb00460274024816901c61bca0b4c5730ad60abc0048c328093008c24880bb009205a407182398ada2e0a0b4c0490046124408080bb0aaa154c04e816904723b141578d56847312441578b51185e355466d83b706aa000c5724169804608e405d40418eb60102024c00b013a00fc01184910f8201240b487028473155424986c5030d05a60118491013a08e413980010202008c2488169029a1c4c3ca81bd0c5219442aa86cc8e07008c248809d0e5901260118491013a1cb40808023092202ec01f809d009208e6157805b801230ba024c0010aa605a40a6870f0e261c6439a8167047215b40ef82b3035e36540f0805b025e01220b4c17502e62c12080c0230922) (ReplayFast.packedGroup 6 0x325c1408c89111a2042140cad102fa06d440682bb0502322a21dc5af10210be60d08ee70cd90a9609a838f07aa324c15283d5026a123c00382f8826b16e41c783d5193631fc238843b026a122e2b58c8f014a191464541358c9e181c646848b191221f464b80bf089e204409a8c0c891712fc40b88d9192e0ed40da8e7b0afe15dc365443b8c9e14b4649418d9cba063431543d5871e11c4327848b071e0f541c784710876191446788128877122c1c78c7f08e213b421d83d489db16e4646864f0c1e13b464b81f70b1615642a983d489db0ed40da883f0e521e7c426833f0b56077c64c85ef0bcd122e1c7847119260f643274471871e3252231c12d07ad1006457827087270a0432242a58c22061c249846308ba112415284ec85f3158417c85a1072611c2152c52305490e4e24584810726151c276438f8bea1a242ff4135893208341c784fd080203b409a80ba8d131a2432282ee8d130a0417745f585de17d429686888093012466445f58fea1aa21c7c499041a17d41c745ff8ada17fa140c49905160d64140481f848e174a177c573050715b465f412d8932395409681a705060bba05ec60f017903a624980e8901307847524807813e303228fc09d182d0be623482f908e20d7428f88b6900b157414948039d2a3a32247c48f08e11ac62ae8a428ab7156c14946a98ada3322344ccc9009232c2327c56b191d0c660da83b5063217e41ce844b097623022ffc0a519650f6630a83d887ab0294645433b814a2cc206fc0d90676037a0adc16f0c26056c1ea45d981be05c434445b98bfe249432782890c2616e432743eb87d6176475746718c261ac2327c8031921191624c85530501188627882d10c8917fe4028cc5100e0abe308818705220abc354864f0ab2148c33889d081d303a40e982c7051622c42ff8620900f124c6624805992220142b98cba900b14b466248038ada331a3fac61907b10d162ae83448fe7117c21147ef8c0a15c464347ed8d56069c25782a488770f3c64482d985b21cc2072c43b01c91fa60528d668a7f0294484447f8ae6013a10ac21508fe14fa3f2c571194d1f8e2b98db68fc306d40d98b728fbf15cc69047cf8ae23732376cd370146322a35ec611088e1994354414b877206dc0a58715101a1b8c73989a6854f1af41538ece8c431bb44e842a58c8e0a94327461f909a3a5441a46018b1a235a193c49901c107460e883268ba30cd410545c38f9e17da211c6110b86135422341fb83f617da1d4c59307520fbc30f43af8846054a041c56108d211c4041835c832715742c682a103260ebc2df44c78b1a22b21f8c3f10c410ebe18285d08627131c0a986008267123409982a2845b132c18983aa8133164c1d683af07de0f32013c22d0856013401380988faf186414647058892110c30587048fa70f2c00883a08f9f155c223423d847a06ac14c832f03b91f363e68b91036634423e6c1b70dfa2d0a284c07d0a12170a3e4c8c3007917f601e81ef0bfa17a23e3c1d70a9e21822bac3c70ae91f1629984d10b891eee41e81108f6b182c46c42238a6201c41118eb083ab061c249844b03aa1aa23d1c0a10f13026c62546558776195237ec1bb036a2d8232ac655068d0f3626a86fc87870f341e1807c8ec71d8c3c482bf057632aa3c4ced3193d1e160508d7a8ef7026c63847698f920d1a3b2c09f014a028c607472d8ada3692395c44d0f463b7a37cc0a30df11c4e0528d8a8d671acc72246b583663a6c3f146b38ad238ea33dc1b3076e14441c045f986963c043ab82471cb620ec03f45b584c62312288c7290e421b8c3ad8e85008a0d1c00ec01d02950c860a78f010e2a112c739832080ef0e8c2d383ff0a0614c403b813309d506060da880c82cb14442ad81650302008c2a9855b0aaa15b42be8b4c8a23059428885b4830317e40c0856b0bf2008c2ec8b6a8303008c0c0464b813e2c8a322c2c5003f007c01e46258516192a2fcc1650ada15ac5a8427587fe09d22dac56d16ad14462ec802316e5133630b82450c8a19ea180c4cd06021442063c2db0f6e209427280c70211116e03788de82cb0594011861b16e2116c5c18553851604b222dc02316e215cc2ec8b5484eb154c0ff81ab0b6a17a20c0c5d916e102f613a86ab08b612040c085f9017912461bd865a88671acc35a862482cb059438943498f9a0e020b2c4330f120004395834902ca124442441658e521c543f7854d02ca0e021a4c3490fbe00043958769076e15543ad8e730696112c1ce84bb11ea111c3f6449180461f1c37980030e5a1eea219c573106610cc424849101461eec37980a50f8d10ce2b988330fde1da41a487df02e610cc39ac3b710561532219c72b00121f9404f849086930d24424873508661eea396c09b0fc910ce05184330fd90d261a487890f6a000c3f2449189221fb2389c7130fe90d261a488410fde1cb43888e5b00461ed43e387e50bb21fd4004885703661caa396c0230f8e1ed43f2877b0bb21fd2219c0230f8e149424887850fe90d26396875d0eca1da42aa8553011620cc1bd834706920ecc22583ad07ba0d9c23e844508661fb2396c5530e5a210404588330e2615cc3fa47b58136027c3f6806f0f751cb638987f50e5a1eec05187ed09221e162b988328e5b008c3e3872d0e261fd403784bd10921fb404f87e50006)) (q (ReplayFast.packedGroup 6 0x2d61ec856d00ae05d4096804d1b4a028407582dd0a2a02d229bc3d90ada015c327864500a6027462143d98ae614dc2b6804d1c1205d41ec8e268a6f15cc29b464f80ae05d42b689808a6f04b4322864f0ada05d400885370cf3138c064891e8a6f029c709853712aa37dc0b987348c9f15b402b8175009a028407589810c2a138c72c809d18c1191602b804d0c7f028407540498142012215cc1b30572203205ec0bd0c9918ee04d8c4489cb138c48f81238192048a065c09b01d5015e2b9805707b2032a26dc09b189d032e02b83990196139202bc57102ea04b402b8dc7041a376a02bc39302ea015a21dc09b189905d605285730ada05d416c863b055700442f3418f85ba03aa0bac12d0c7610ec0ba839902c608343a441758726183c006873105160aac15984db02ea063c40681e303662e1a26dcb8309b6387a21dc63b025a013421d8d791aee35f4006820d050605d45ae8d81125235fa21dc393087518ee04f812d009a18ec4868399093213f405d80a3025e03aa31dc04d079e1332315c5730f9d1776052809d18bd11462ee8451089e377230fc84b1bb503260648ef48c130034091450d83660edc78041239dea143409145ff814a364a2fac1630ae622222f5c09f158d088e09782228b670edc0d988150e2a1ca431f4529813a2b2a266c0a301d50dbe5768053160504b62b9812d009a0dbc07584cd1242008c05283d7018d133608380a500ad11ae04e8c3e88d3002463743cb9b0e014c6f542b780463b32085c4090215087e2b885731bdd04b61e584cd0ada04b41e5804d06de03ac6e9821f1bae1854271891f056e35f42cc82dd0b060424142823a856f112c6f081e1056e03fc3ad8e5d1b7a11a42358906843f04b41e5804d06de03ac0b185291afa166416e80c5021e087c30785b30d5619e4182809f03ba002462645b3818a043c10f82dd0b3216cc105831f0f32179e04f8c4c8a53378429481b50e42027c7428c4d1102000c57c44cd8ada2f7a096c56d0796183c26686090ae637240968ed0899b058c3a443cb809a0dbc1e780ea8763164430786ab07620f2a213c97b1b8d0c0616e80c5084e043a14fc09f187d03fe74c884c8197269427180ff0f6e3bfc16d80cb099a0a7c1388699060116e63a182c087c70f8c1cd418f831e091412382b3029a3a540d14547854611121b7c0a10ae60dbc1ec85468aeb0edc378454786de03d41cc84e5809a03a2252c56d18c1107e04d8c46868b16441eb88eb1156107c1a243cb8d56183c2c886810cf2141435043998ada37221b7c57306dd0d762ae835c870f15b46e9436f81460a6c25242b783c21ca42a3429b8726015a121c92b04850a0e30786b084af0d2c734836e8463076415b8310840f15b463741918136317a07cc57301e315c470b4075813a3102026c573009a0a0c2728779104a03e403a8605018f15b405ac5711c6d01d6026828309ca1de441280f900af15b4709404d814a0a6c063804d0ada33ca026c57304ae0a6c026882509ca015602a8ef4809b095c14d8163000206441e583310002031c41284e5092a1de40b185750c0a01d424382070732015c02680550462042405a80f1070d15d62dc80a517b6372c6e481e10c3d0f2e19880c7104a0f2c1d985750c0a227a25cc34706960dcc22584b88b73029457945758002361c5768d7702e61c6c0048c3e866320941988059021d0a6e12b829b0ae6027c18e85710aea18140048c188aeb0aac660431d80120c7217fcca10c0a329a12bc57305fe031c12b80a519de18142b88cf485ff095c14d87ef1905095e2b982570aea031c3bc83f905fe15c40528dcc8aeb15cc14142578ae6095a135c57504d61a92141c29b050618142b6857119a1095e05285b90536095c2f58779104a031c1ee83b30bea18142ff85710bcd17fe2ff857116e917fe0d9857115f623bc44045f595e62f6c5b5817300f607842a685ed8c76019a2f5c5eb050618142f68571175d17b62f68571166d17b60f0852e84af0a6c12b80c7055235dc30285711b010aa641280c5021e0aa448e42578bda095c2f5ccad0c0a17aa2f6cca10c0a1f922f5c571196916e6001829b0b72031c04f8571188e181462745e797b618145f045b9813e304c3028571183101461ff8051074516ce43081ad043e082c19587c68b43122c2d042ab85560f5a2d0c5750f89154e67e86050ae2344a2a3c56d109a3782043caeb02e6021a0cdc1b5033514be0d9819a853715cc14d419b8ba61cc412382b3029e3a540cd429b81460a6a294c1e11099148e2cb85ec89db000c62a44db903e11c2252c0a1091f15b46eb448b87ea136c75e429b8ae20a6a19fc1bb067d11c60d98803029d10ee2b68d94875302846e3429b8ada165c21d8e1f1c26137c30a8855053604ac25283a90b3a1a3404d8c608753387404d8c6112320ea41e185b30a5110ee30283d91c6d0cde0ff833687ab0274608413583660edc2fc40eb81d604d2156c2ad032d0e3e157813481d70a940758049814a0122075c38f055e19c40758cac871f19c46584327919e17aa157c5d50522397c193852f138903ae148856f196a0ba418e86f70522175425580df055a03ac0cb42a78ade32f2152c493055d0a0630b8287054d01060208674826b0e3c1ea8c9b026a0a94140848b19290a0664a864f0ac231fc64a80070876) (ReplayFast.packedGroup 6 0x4bc14886cb0d890c9620686a10a5a248a137c52d0b360c94137811688430cfc68443a586da10841d2426b86820fd4277826b0b8a134c1c4807c889314ac298440d8ade10343274443895e191a206c4050a4a10320d4c2d708f212b40d4440d8ade193c2b78cf5080a02740618c26864b045c27085a484df163c442870109c217dc1378325020a12dc20644118eb6025a204c59b078d0a8e0008493030e04bc00482a2878f138435e411789c21c042fb84e7081a14f425b8527078e04141ed81170e09044e2cd85a5039e0f4476e8113023d0fc62cd80b6866329242a784bc865f183412141dd8a9e07742f9832f05c50ab614884ab0b323b342ae86f701be065c08782dd001a0ccc3e340df8522175437b84ab055a037a195c153082a064c1d7840c8607166c195833504160a62154c00d025e199c00883030811097e19882a881b310142b780d9058e33d206cc0d90ade10141f880a1020e03aa06cc405058e036206ac25f01aa24ea06cc56f1a3e33ac2028cf501b22ee41f88d0d07c20aec04e8c270b82030c25d880919c10fc60508c87075713842e040d98ade33d420280d9014202740758c27023b124c0c3812f0de90366361805580aa036408e43a189260a4437b86c90de10826305845f0d0d062624985d50dee1b1418f818883f7048c22341b9892617542e084110d8905a63328448823b138409783a10246170a08dc9170cf2320202ac4e100aa3bd206cc4e102463bd42518443088e046c2ab81b880ab015408e81fb0756120c1f8402b8522175437b80d9095600ac0b4812f041116c62c68f1281b30a4437b802b01b106262d881888bb30a442ec86f6869f10ac1a787e68de3030c0a84405880a15bc338864e880b15bc67a856f08090546308829109260542365c24913591b0e0508c86833b0f240ce46a9852218b2352c0110d311a864898699813a0294611468d9836026c63f4679813a0284605464f8ae6338227ec4fd0489185e60d809f19b9020e1e4822d0105172627e88588b6733f404f8c20803f07bc00f41d193fe3b741e881cf03a116b61e18098819b061c06685d286b3124c1458358848309f412045798b261a4435e87f3079911861e6826388c2108a041c08302a507ce2e9828b025e22bc13181f28a5726c43f344cf8a56133a1d6c58d07e20f0c1d644cf87e20eaa163c61909260b1c224403f9caa1264148803e88af029419fc52d067e0274611800900222d0c3138cf6889f115c010433f889e133c296809d067d133e296844f1bee02742bc444f8ada012c296844f1ac616cc0148bc5099e14b43448ae71a8e0b845a9809d0b5916ce296844f0a23185c6b3444f80961dfc22784b2899f02740088c30889f14b404e8011129e31ba170c3b70461068614886f709560ab4170404b8a5a012c11a8d0e80971a2402584cf0342003433c856d089e05cc296851103662e3a288c0570a5a1724406444f8a5a2c3211bc2351ac50686267804b089e193c0d0856d02e6015c29682370b6614b45c742379bfe127c5be41a18a5a351c5a983b7036614440d082371059193e025852d013a16b42b684688b5b14b40048c308a5316bc639444f8d1214b45738aff0b66113a267c52d00961cb4693448f80123102025c04b0a5a027411a833f802231ba025c33f0a5a193c6fb804b171e00244c0444f957600242944387876e08c471b433f8a5a08d46d24037806e1a24132838682bb06cc35a867507761d743d086e30b5a011c1a5844f02b900de3448265006e34d2132c007000a1a24132868d091e0cfc34c84bf0d3a15b422784ce8d33000c34c8057105d1a6604f8c52867f0cfc247468d891e00040018876891f14b42474265800e0992300cdbd0ad23702132c265000600dc49c433f800625e2132c6890a5a34dc6dd80050d1214b4132800116dd0996296868919e209940258d7a84cb0edc296868919e21804658877f1bb620543cf82651bae0cfc6ec4689814a1a24001852d13011a262b68037014a19e62968d630c9f14b411a4649813a30c2322c0a5192518de0d981a084cb22142c7863d04c900de72a86f7052200dc17046238ad2376a30bc0c710d9180e3018d4d0ad23522301c5710ada380a300c0a1014614b404d8003189517f604f8c3487ab02841ea45d193a204bc15144c9813a30b2262c97510fd0c8615f86c284b3131415f84c884830964120407f876e112c19088c1048e12ec03f82b306a514de6c486051b190da625d88a4862b166c45c821b062a17441b4453589c2251228dc637087d14063088558860f12ac0b68307137513f612081db04e309c419682e4899f000c62644b58b2a090a232c4b501b5102e305855a85131844205844482b70a240ad44518b2a17f205dc4fd017510b61a18450863b028c18e440b8c1e1fb2201c1990f99064e1e4819287b30b143244215842a0d3a1e3c4e10fa50d262c6862281cb140407240e991f203a20fdc4e103f50ca61e48600845b0f1c116431b8b36251217ec613118d015e0a38056827304e419440298b2a00a2147c00916a90636342818c835309c417e81a88487102c147831b149106ae40681b5036605920bac2bb0366240a096c4cf08c9012e1db8735122a0d22014c4030c0607fc29a8073035610b4014804b0a3502d630b824280af015c096804d0a6e02d4050867901d5))) (q (q (ReplayFast.packedGroup 6 0xbc0278dc5020e371c0208dcb02861ed435f8160828703dc02582a68083371c30a8040820f37146db81071b96050c20282b88287113429341079b9216740da8569076a37342c886ab034a1fec0ef83dd0ff2213a027c04b01ee07ac07b804b005e07d40ae8dcb020e012c07b802f03ea05746e58dc903ee012c07b81f51b6e373c226802f16d606cc113804f076620940a18cac809f3c04001804e82bb07ac0da859d0b2e37246db86611d9a159c30d822700022dac051815c844f36dc579871d077a22fa0fac0f7009637242b483271b9907ae3178dc68313107c65640f7896600bc0cc800701ee233c1488042820f125418e40f78c1e15f2062c1891c2d012e02580a501ee028407580c5020e14aa0b7c2351c2503de02580f7014a18bc5f540f7809603dc0528cfd0046215207bc141014a012c01780f70046215400185dc81ef05bc31780f7014232f424a8e150b460acc18785dc82df0284011816f10aa03dc5c08cbd036620940a783b311dd05be3178b0280c72ae45c18b8502fa0602025c52d005e066403180bb014a012c5f940638a5a00bc0cc806301761a24052804b055e07c458581eb03ee38a433a86e304ae00240b78b8c83d714b40cc804b0d122c2c0f882af1c5a093412b8009171a06cc0a7870f0daa07660ec8e2683970edc1da8b4482df0eec49740bb8046219a031c02f0a5a066400380a50096018c0f88b0b017638ac062c02307ad02ee0cc804b0a5a00345c681b310f61c8474288271c4d018e29684ab0091010e183816e805f010c0178d7700c602ec6e38bdb19de36dc1e580c515e6050e04d8003188d03163178dc5018a2dac04d8009188d03161708dc88177028c65680c503f20a9a031c043005e35dc0318dc70c5e014c1524063808600bc04f8011188d00be0218063005e02543028820805f00bc04ac037007d00be017809506820fb4134848b0b320b3204ac02f04be122c13489b904d207ac0fa8249017600f40e58014805f09a40f5848b10ce159c113802f0615018e193804300c602546bc800d16ba36040038aeb19c635f40be8929050635fa04ac52d1af612ac283406380c600dc156406387121682021c04300c6339c29688fe80c7018c052809519f9018e29681430a5a018a0a1c0a503e1010e0a1804308d6027429689108287050c296806305850c2e1e187c4859b0e3431e84d10d2a01f2161c0430286095e296809d014a0cfc63541438086177404ac0a10795010e008825700860254052800916c1025604a80a500120cfc0318b8c812b02944ad409189ae07e4393404384ae010c04880030e26025405281431b5605060118140828702941268aef0142328c41283b306aa369204ac0a5032d024602182570bfd010e12b80a1014a008c04a80031106010c031c25f0091010e19f80390cc20e3c5858bf31c5a031408782dd0efe01ec12681df03ea07ac0d881431c56053c048870f0e2a1fdc37386e300ce018c02183e905d60b0a04accbd1bd62fac12f80c5021e381c0fc81b1076e385c1f180030ede02541b740bb84d207ac0fa83410b32092405d803d090e0b3434b84d10615049603181250085095e12b80a10a5a0f2c3178d908797014c31780ea84af14b421883970a9e028401180eb02c2004448f8053079636642258bd1076e095a2a7c3970c7e14b4004805316bd0da630884050d6a112c3bb8369088d15061d080268823104433a453d8ad636f224cc56b16e10e960908d02850316343058f0a81a7269448f84e3025e139424684830192182406940278502009a157cdf5067e36ea140c2af09321aa20d0c0370341009e01382810749149e0fb8dce874b143c1d285270a57385c2b48e128a4f0e943be451b8d6a0edc42344eb8ade37ea202c6b50ae90fc62b78e2a87bf0f7c3cb43a58a1e0e921d4c56b1ba50e9605283a5054f0a9c6e643a5814a00d219dc56f1ba90ca66f785691bd90c862b5856f1b610ba608c810884570ca411582a085732dac004897a854f15a46e440358ad615bc6f14027806a0abc01341979af60cfc6cf402b9c5e0cfc6ef40278f56065c01a833b004e03ac0158671054e002440d817105721e141908968857336b45cb82b91bbd0a9e00482a70f0a0ea44b482bf0c6e1ca473980a11bb619a46e842a78142377a0cbc0350676009c0758197124e0ba2013c33b006a00ac013819707e2009c0048671054e1e1415385a912d10a9e1538ccc867700d4266833b005613ac1a1803507f2000c1d2433b867600d4266433b8ce2009c0158035080a00241f880a30e1216a419d4405880a20a2275c671005600d400886f8890b0dec139442182e21bda0f8c42119e1065e2028cfc806b00ac001812f0baa1bdc12481f1032d00ae3d5802b055e1212015c485006a00aa242c4850a3613ac07586710f45146e24284cd09d7143c01544e7813a028460a44b7836a12b628d8eec890b19c40138485095a319404f8e16895b1214256856b1bc512b6242845f814a080604e8c72805700ac22f402787fe080401383a2890b15bc1fec97d132905ae2b58dd6804f01cc013816a874f13ac2a083fd13650c962b58c6f045f029462641218b8e15bc090852d0e2e04842e38525064904862e3812107260c92092c10d0249048620685b2805f1214090802e844b089411783a689571de4209882488bf) (ReplayFast.packedGroup 6 0xbe01a802a8037006c01586f1005d006e378801a807f01bc018401b8056024401f80a507c2027400d856b0102200400480b281030c94015401b8056006c04e80a5010215bc0088528810300ac0488081013a02942b58e3b0576039c210880c81cf06d419140818056006c04880a503ee15ac0aa8e34807f024400d802b01ce029404e80ff007e31ac00485a9171900fe011803f0b1a020201fc023014a02742b781070576045c4478dfb028638f45c983bb007d045e4478b10820f37fc58a81511c8210445cb40ff814a254c0528023013a15bc447801118e5039e048801b03ee02940a081551c51024601580a5027e006c01580e70efe029404e80ff0ade024207fc3e1014a027408386070ab60c8c02c800d025102466fd81430121039e00d802b0efe008c052860701fa0fc2062c6770a160bea033c56f1b69006e378802b003600be05286d2803700ac03380a500360f84017824d100215ac58680e706f61c9436b8367017711f42ec40b381660dec1398b8e8167146c55d409197260e1c588402f8056006c1f08067014a14fc0178dfd04e600245ca401b80ce029404e801b18d637d47168b0b01221c543188e2681232c2c00486d703b22e32033c02b0036037c07a80bb013a02940118117018a00341f0824d016602442b5806701cf1c54210814c80cf1ba4739839b073e13d45c7807b00c6019a059c24d01661c540a788e9080502ce073866107c21ba4739839b073e13d403388e9172201ec587406780ce01940f280b281cf03fc0ef85d4818b09346358b0b00122e340d9807b00c6031471783d71c5502ee0068117049a00ac00d809d014a14e41f080bb16c22bbc03d86f70baa05c40ef85ed029902ee052877f0efa00aa00dc0df0756006a049c593078d01262c683c68037024c06f802b0036012405d809d014a2e945ff8c01049a00240318b1c8177012441283b3013a02945d28be5157e2ffc1bd824d00121b347784049814a2f4c024856f17f9006e01580bb01ce006c04e80a5024215ac2344151801231da090c24d0ad638ec0318b8e81232aec0318b148037039c12680930056027405281210036123c048856f02870024639401b814a006c5b08aef00f60dec37b8171089d006e052856b0ade006c71b41219b16012427540e781ce029429f80090b522e52073c02b014a36ac024856f1c85024e049801102a1024e090802b06be029405d809301ce15ac71a8869013a004463b40e780560d7c09080a50176024c7238e3f01ce1d3c00885d6824300ac0528121027f15ac6d24121813a0482094c011165104862b78011009231ca08bc0110a7d041e052809d00222b2a049c0930655041634880f788c21af2062c3e703ce187443d409382a6064c2fd85db0e4d010e21686b8808315bc57d402f96260dec6fe402b805600bc677809d014a30840618cfc807f1f6c40e892e805f0684015802f0c0a33d40908011096500be01780030a5a00ac352803e805f14b434c802b874200ac0178dc7008235dc04f8c47001216a45b540418efe0a9a017c02b005e02740528ba301862faa017c041008600ac04e802f0126000404e8007000613b45938095876e0752049c00318b9018e07181b31d2d010e020802b0186010a02cc7970dca1782020c02b014a05ba017c02b008200bc050809d00b2018c30584e10b79012e30581690b3d01260fc88db038e161c10b85f2805f0104015802f0096028404e805900c6138402485a50f8200246318869187d018e0048c1280b300242ee40498252166c024404b813a00246344049822e17dc270813f11b60164082404382a21772020c02b005e0104050809d014a010c02580490ad2008c0528199046a0314027c5930a01012e5c18cbf18c2384c0d980e309c21c840198e8510ca3882024c2bb014a0274050856900922ccc5938b81170e138423a84a300c60fec2d64049857602740d9880d046a05f40618ac88087029404e8c690186386a020c02b014a01046c9809d018630fa020c0a5005601045c080a108122cca020c0a500560104001804100360044050816f0086102465f40438b360ca42b48b07198208c41d985f68083006c04e80a10bba09bc609401b8b2607e42c3801b0e5e08f2015c02b034214b40208dd70a5a1814311404180961814300809f0c0a00446268569189d00ae015804f0a5a181405286ea80570104017804300560aec344852d08ae02945858e2702fa02744068c6b0366255a021c041005e010c302852d014a08d471b40438c0a066402482bb10f215a43908e85052205b4021881902e200040d981b5029a2e6412685b117350126302852d014a1aca020c0410092013e052852d067e2fca024c04900970d0c25940498c0a01245ea8be70c0a13bc1a083f50712104c03e85c509a61482024c52d014a15ea015c52d014a00aa020c0410a5a02940cb833f1c4e15a43bf8e2a80831814020852d007e0294024800304010126001852d0ad22602020c0410022095a020c6050a5a00bc1128041014a012c0248da68097001c277800d0c0a14b4049804b009e01246d4404f8c0a0894020800d0a5a01245b086fd03ae369403d85f10fe10126296826b0091012e302852d080e2c32020c58d0aba0f2418682a1050a131a017c04b005e07d4677809519e618142b48cf4805f012c07b81f51b6e)) (q (ReplayFast.packedGroup 6 0x4c417240c181be001c0b68199040e013430985d305161cc40f9825d0e1a0b9410c8149018105b6103804d00220664079c5d30e62023c10f40df802a037c0b8805702da184c00881990ba60a2c39881f304ba1c3417282190292001c0794171801a1584103801102e20f5c2d781f301d6004410380a3030107ce00381f28303345c68482591685037e00a80110332081c06f818100ae174c398821f85ea09c20c0c20701d6081c008855081bf0044103808e816b164435580b4811f174c398812f05ea1002016c0010c1604b40978547091a120c03e808f07e5005600a824f005a081c0268199043e33b406f80331276000c26a84cb09c212045788763075a05cc0c08dbe843f00541278133858e0d640274015849e00b400a87e3058e081c0018132802b093c0168015055e087c082c59302090abe127802d0fc6093c1638207026701343088199020f116c14585c8802b093c0168015019a1f8a00ac24f005a081c00a402d91aa001c30882b9001a004410382af025605c4116804d020e061c099845d075a00b423f8470857308b4270844708ba133a157c12b058d093e103824f00ae0abc02b8207002205c4135c59111d609aa157c0e919d9093e12780e90fc5093e00880070077061c24985c102661742016c199007600b40eb8b3f049e23f43f08890855b1a6c36d891885370b743338300840f0a6c052800f055a0abc29682068537003c14d82af1219037e02a80de8253135409442af813e15b4157829b013a375a132cdb704ca2bc2156c2b90ae60ab215cc2af0a5a0ae2157c5730ada0a6c04e852d1b910ab600785dd05360aba0c4c189013a0ab20a8c68502a10bee1c98b80859b15cc2b682cd1c250bbe25f867c85cf0b5c0d642e185ae042215cc00f057101b62c981930b4e0e8c03b850300da0e9a125c57104950b4e4968b6485370e4c14d800f059b027c15cc57309490a6e2b982b90535096612c877a858715b462140e581ca110c23d42b98ae615b4296800f0a923184074845b01360bba157c00f084d0ab60508c12855715cc213419387fe0e8c2d3819308910a9605285ea81671d9427380b280eb01d44858c3a80eb029403a415182a207c2150c52d11ce3732148c52d11ce1522144c2e311c9072e0e58d76850b0ed43368775073909ce25f869c84d7124c1444269806e2bd212fcdb90c0a3702124c56d0ae637b2120c35b1be903c62b980a501e108f62cd8330846304d4266422b8ada15cc7044227836623242a642258ae6365a10bc8df17dd08062b6858083eb198c302869283e30aec3ed41eb8ada15cc70941e582c6198a0ecc1630ada05143028da0839735e43028d80838f15b42b98dc8832f14b40cb41b98a5a0aba0d2c3430989056e13c815a81bf0f5406f41a18a5a07c20c9c54b069d063e30983d882e310341d2416f828e115a0b6c607048105ae2068d0282d3009c66e415d8a82006a013c027003505560db88dc82a703243044143872e03a2073c44d1cd90316073814302a63424062801b0aa633720a9c14301ce031467e8397072607c20a1c14300361fac062801b02860e4c66d40b585b602d20a1c0c50ada050c67f41519d5a1ef20a1c0a50ada0e4c6794141897613040c78680827f222c41b41358c26090a095c5930c22156409584230a960f0404c412b88ba0d5c04c412987f63af2090c6150d61039e296801b018a0b4a021c3d70b22137c0958043050a19da062c01b0ce502ee296859d1da219cc66d856d0e0502462b58db080ff2e140b28ed0809322d40178858808304d40d9807e8063166c197402f848e0acc2d1401b8ce2006a015c2a1075e08aa00dc01b005e00ac2b58cf2805f006c0178041006200ac206804900461bc4000864d0ad6342c0e581d4809302740618c1e805f00ac00d840d0082184401740438d5618540628446808300ac00d80a50a2d00c600386f100361a92017c0230061006e00d802b0082039c05d809100020124021802f0efe0ea42b58b7106d235f2048c1b90175010e04880e70085045e21d8cb2820f136c65a40bb81ce02ea017c02f01cf010401180e70c9a00ac00d809d06be000c23940e78056006c04e80a5000615ac63740df8c7632aa020c3a1008202ee00d802b02d6027c001856b1899010600d80bb0efe0294001809d0002310402087ac8177006c01580a5000615bc10040b38f1232c2048c0070035010637e84031b4d006e00d80410dde00aa020c6f1008102060048ab680830204015804107c2006c048837b0ad6375c139809f0932002419240818166006c021c53d00550106040802b0036037c0208043075216241e3404381be0104040802b0036012419d40418036010402180bb1ba21dfc6bc809f189200242d48b6c817716c404040438056006c0598041012214f41d4802b06f6006c04080e713fe0f74004842d0176010a073c02b003615ac3bf80e716de16a46bd40e796e201ec2d4837b1b061bdc248817105cd010604080b3003600ac02080e7020e0cec1bd856f1bb6379c24887550daa176423e8489092e0f4c25d834881cf00ac2b78dc0808301040154081803600ac040856b1afa039c3d640bb8eaa13a436a80ba820f16c419d40ff8bce375a040c77f010102ce37880b281cf35f40da8de08167006c015816b003600ac2b582aa812315ac57c40818036) (ReplayFast.packedGroup 6 0xae0ce802a816b34a40e883b7033e181c04f8c2903e602d40078cd4816b34a421880b483e7236444e40b5876e0d0c01c81b50ad21c746968adf016a07d20cfc0dd0ad234b430281d10b9e12fc2318d2e816b02d4693809f059230a205acd2b1a46349c06e819f03a2028c0738c89097e02d4697419f9a4e07cc3028d251a46349c06e844d1a56028c64480b50006174c6978adf048e11dc3a24193991e028469941798c2606cc3b58245048e0acc220814e827318bc30c852d1a4a2d445728d5d058e164c1d185a708b60ecc25d8c8f057e04e46ab8d5506fe0d1c3ad8ec50182336a09cc1b705f103d607a80a7089a0d2c05287570eba1d6436f8e5b1d361e0c3ca8433032610dc11681791a42335c0d986370a9a053c0cf8047041e0a5409c4179814e000c0bc417b8ce6336a0bcc44d06961d7474d80f502f215ac2e98d29048e23c466f4179889a0d2c3ac879508661e0c3ae8e9b0eae396c36f8ae51a4a336c0d986370a9a053c0cf804702f605e409cc251061210e409c422d814a08b20c9c44d06961d643ca87570dbe02942e7872b03a211f4001827d048e18a4328800f0326184c312427d80060d2c3ab86df045a174c0c9c0391a4234cc5708cd70ade06cc69e8837032606a2116c22101db1cec69940dd8ffe356c2968d69014a0e4c69f40838fae0b14168859b128a14d430c80010d22135c02883cd007a0c5c25480dc805708b41e4858d0aba020c076802b0d3e0cd418283130b7d03b62c683c90bee0e8c076426d9866026c64a41b58f0206d448241c5866e07fc0e241d183a209c46af41d184da0e4c0e84085836e0f141a587570dbe396c49b8837033e1f6c042819506121efa138c52d04db35442b58d60805f174c017873084d324e43248d3684cb103466d41f58c0a00da0d4c265178a09b41348bbf03ea2f0c14b81a904fa09c45e7427d84d22efc1328bc5052e06a4226827d173e07d45e1800f018a028c5d587b706d6091c5dd850d00122c6a14bc265178a027c1648b9e84fb099404f8bc484d300441328269178909c61328bc5089a09cc32c8b1a84d3027c5cf41e583ca149413241e58a5a07920d4c1a9040e2f34134825d17fd06a6138801b179a00445d4809f013a026c5ff8be301022ec430c81a917ad09e6052808084e318e45f8852d17fe09c458f80090d4d09c631c8bf104e218145fb862717d109c635d863917e214b45ff82698036027c0078ba884cb14b42538bc084b7096c00d825d800a1bc212dc25b178e096c296856b1781096e1038057018909660c08d2482b3004c01340ed8792105404c848308ca056206dc48301da036a0cdc0a3033508a604e8d32838b071411482d4824b1c3c38a86e70dc60492127c6f1004d00b6271891f09ca034c064802c83f3143c00d41ed813e30b20e6c7e91a790716298838b05a902ce00780b28307060c12d82790f9106fe05b81f911b61adc0e285f306a206fc13c82e28393026c64b41c5816e07e40e4829681ef25141e680f70cba09f40e24159879211741ae40dd890609ec06e40ef83862284085407380ee07fc1ff812900e605640e685ad04f603ba0e6c24f0c4207340f685f2849f22e4278821a816f02dc00d42499aae06ec5a842399a7606ec5a6422b80062b9a026c2070099089e04f8d52843f02946a942199a7a029405083cb1acd085e04d82fe841b029457041f3813e30a20edc0a5032d07460528d34835f026c64741ab8146201a0cdc09b1861066604d8c92831f027469b4181840e339c02b8d9c80ef07fc291807682e31f0c6a9416d8dda028432241339aa604be2b58d6280fb108c131846700fa0f34499411f877e1db46aa4113825e30b2046cd5b03ee3572035cedd03a20f442d289ff0a0a047c089808d00d504c604f8ac4825f000c571410789ae165417e818f035a06bc76c81fd003103de24085088173184c46f828d058a1c7c2ca82fd01ee0fbc228408182c601b43a480150ada01b4040852d001203fa040c0b9010205cc00a820d00da15b405c8b71044e2f7a040c01500da181401b852d06be09a457b82a50022099431380808173005410380c500da15c41068cf480db0e4c00ac1c7025e15cc00a80b9013e05c40b6806d03c215c4309852f026101b604f85710862015c0cc81070a92015c099855500da085a099c59300ae1564099817303560acc3984133826601b6001806c8267000c55e4107840e03cc5d140b9802a04bc2b9856d017204cc70940b98ada384c0cc80cd0c32015c1038107058d005600a8573017204ba0b8c56d0592318205cc0b901d207ac04f816d801212920b5c56d160902e630980e90ada08e406086e30eb639cc11581b30a860cf445283b706960e6c02388f5093a13cc2078513015e29f43a5853b1d721d9c05c838302e620320a4c1b3101d04c60cd807e825f15cc00a8207018a33bc0988cfd025e013404f8c2100060024036857102d504be10380c519f60524051809f1906308416d812f1062199c3cc8d05097619f45a04149840e027c6108149059234120a4c207013e308468384bf089a1a740048b408263081c2b98cef018a03a402a8c830136033461040e18f761162060c7290e2a06cc3a88636802b15cc1cc8249002a250c00882cc80ff01fc5c34015802a03043f1801105550306060824881bf076c12280e10c5a)))) (q (q (q (ReplayFast.packedGroup 6 0xac296808d00160744296802b0132355c1dc803908620adc124807311aa0374129878f01161c540df86e31cc20f2a04cc07301321864402409980e600ac2968d33013a02360088c2e811706ec27b4073805614b40398c2f0452002c074407380e601de25d85c080e714b40158d4300e62d4400581d1037a1a72039c02b0a5a0b44015852d01aa0b6a025c1cf169900c613084788057002c074856b0c2234e4011819c8017002c2b58031005602cc03b84e104d9007e028800100e5002e01880b3005614b4617801f1a86012c00584bb063608a2025c031016600ac31781bf0a5a166c15987d7043634cc15e8c8f09c217dc1588108803f022c095802a801702cc018802b0a5a30bc2cd800b01ba012c27081ae801702cc018802b0a5a30bc00f8d570c5e06fc33684550faa1f2c3ad874d069610fc17e800b19b5022e05981f5005501f62648d30806300ac01880b9005601dc270800300620144094808b00fa0ecc06d8098811700ac03b84e1016600444d0407d81da02cc015807709c201f4645802302e101f607680b30012000c0188051005601dc27084bb0a5a06a4008862f037e007c2cd808b0faa01f4280854b07de023404c80c508521794351866f057a34ec570837b027d03b6015807709c202cc296819281171d6c0508d331a620ad457040778b361af4015403180560334015852d0166166c280802304a234ca015c0ed016600ac5a9800901da02cc618819901da02cc0458d47186201dc69b82d9037e166c0158b53001605a400f8d6505ce00c40d884ad01b9022e07680b3005600345a9407781da02cc32480ed01661064015c0ed016600ac618801f1aca01dc1dd80111a8d01de07680b3005630c411580ed016601dc0d480f702d2007c6b281bb106e1b7c38888271ac501de07680b30b3601dc6b3808b0ade354a07bc0ed016600ac05bc00f186100ae07680b3031e03b4059809b0406324a00fc02b01da02cc00f8d530c0a1442015c0ed016604bc00fc40b016e02cc31781bf005614b42cd80fd0aaa01bc0f981290b5a1af424085450a96098c25484bb088a18cc25780e5069a1a8c08b8533059e17cc14c82e301ee007a08bc59b076616dc25c81ad0eae0acc3e8866e81fb184407e40b7816600ac08b40b38b3602cc05b40ed81da10c401380b384fe060c059427f866609fc0c240ed81da0a3416b80a307260bfc64743018c0a1d22146c28d01db02943a4860501d90a36309828c85ff15ac64a42fd96a20eec6ab42f580122b1209fc59d169a08e457083bb027e21ba11dc0d501b906fe0df8d5d0a5a08ea0e6c0270399080622f861e83b3076410042418a5a0902172c1f712790b2e05080808527081c0e8406d846601b2121c05d018908ee6b58d5d014a0e4c6a041ed8d820e720dfc56b1ae5066e0cd81bf005218d20dfc0c50337003c15541898a5a351c1c988708307246c165838482e315bc0278c98823f33641b582d71a9e07b46a580090b6a2d3c4ba80dd037623843428e9c822f1d7c30186051a8503ee296833f1a6d02ce2cd808d0a0202ca05ec1170142147a046c08d0306166c05e862f037e03ec011803481f7023405e852d0306003c0c440bd811a02ce0c180b2811b081c04680bd02e215ac05e82070f22358a05ec207017a3254046811f013630cc05c80a11a7102f604682070ad6323c007893e811b081c2968605001e066c4098c9480a709cc1db8d5d01f6014c3b78e850ea60cf41a5808d089a354c4688d5519b615fc0a6854d048e0934692867f1a65014e0298c8f07361b441ee8d53017a07ca07dcd5d076e0e5c6ab823b073a050425d8d25036e090c3cf87a10dc61b1c02387db021a03ec1598109191d090e1cb81411a4a06dc1db839b073a12ec3de85ab0d06172c33b8d588477355c6ae83b70ede1ddc74187530f361b1c19e834b093a08ec69281b70fb6264c49b85ab03be0c242e68211083617bc2bb81571ab21e943d785910bd21ccc3a383dd03d2197c1c1423b876e1dbc3a9833d0f36355c6ae8d550aee16ac0d8810f05b2064a0a0c1d1076e050411d8d5311c2183c6ae423b8c2205060e883b70072050411d81d51aa505060e883b7073a2a14149811f0486354c47081411ab9090e1db839b07ba163c05e8d5d10be323c01182431a6508ee1ce84bb0da223846478d5d021e0b742c18109060a08ec3ce893c810700244a3405b81d2016c6ab8707058d016e0048c2f01d218bc6ae805b1a860b1c04185791a4a12dc06e405b91aa016c06e42db81ba002c66d805b85b6094c02d42db85b600346a142db801230bc0008ae508aa1c2c6aa42d185a234ca15bc1690a5a336a0bcc28b02f10056103801519c507de17282db079e0adc3a481f708c50b9616d83cf05ca014c15b873a80a70f3c0298d3285cb0b6c02b820709b90b6e474855f02b90b3620680c5005a05a215bc58b056d088e3f3836d085e088a141c00f004d014e10f805311a2336a029c2831a8602946a9862f123e014c0e8844b1a4a0b342868b5105a300244cd42cd849a07dc06e42c5800e004456242b9814a34e2157c52d18620aae1c98938854b0fdc1cb852d09260d1414bc56f186d0a5629680ec84fb057461542518ade34f2122c1d101023642116c56b1865083e0408d3283eb14b40f9c549023d067e3af8d42833b14b41488ebf023d) (ReplayFast.packedGroup 6 0xc6144033813a012c02c8ac507021c8474288f701ba2354019807915c612ec270808f06a60742025c09d000608b201ecc1b00062b5a00bc15d003a10c400b8573007a0b340258cd4807b15cc0ae809d003a00f4039cc2900122d2c03980111a4501ce04a83ab03a100f62b9801702ba008c04e804b0c5e0744059803d0ade19ec0b08072807b18bc0e881f7123e138c6168d4b007a032409d825a816718bc0e8891f09c6054c152404b8136057432b809b02ba023c0d187211d0a1ca43ad809d0172012c0598c2c8097023c0d187211d0a027446a80dd11ee18c402540b982ba002405980b900222d3a05cc15d11ee03742368186816706f435c409b849e023c0d187211d0a1c8c38c852d013605ac572409b813a14b404d80b3018a047461040b382e604040b3409b8a5a336c617800916a206cc4138d54811f0aec04786f1037d023e15d809d040e14b42b98b0918d2341c004817302922e2a03ec25d0f6a0a4c00780e9040e235403e81d5076a23ca035c01d0a5a083c6bb405b803a14b466a857319cd014666c806d19c90106119808100820c645ab404d803a14b421882b71a4a016c6a1804116a1007e296800709d9007600582070a5a15cc00e804d011e026c0598595066e14540ff855905ee01ac05c8057003e371413a878d07fe014473f81dc803f02cc0058573003a013404d8207003e03a205cc00b040e33bc00f8cfa8167002c026852d058e18aa04dc52d03ca2f6a047c04d001615c42b985550c320a82035c397009a002c29680e9038d0076005801d001601742968943038d0136005801d80460a42006c00d0016202c2a4400d803a002c006852d0ae2080200ec00d001601ac00e80f10c5500760058163003a166c026826f0d7a184426a83150d5a070c047832d069a0b7a047c00b02c60c0c026828880d721f400e402b813a03fa006c00b02c607cc005802b001a15c4296809a8057002c0b18303003a01ac2cd84bd05ae03bc524401d8016058c015880b060602cc015880b0b36002c1038163003a12f4524808f0479007600e802b0a5a003404dc09b013e3332047c0b903820d34105402b803a00ac059808f0406330205cc00b02c60c0c059859b040e12f4524823d1e0e0704133820a8167002c0b18749013a003204cc1bb016202bc0a787dd0f71023e04d800c8063027c006c00b049600740068c7307261472015c573001500762b8800a801b002c296824a80170074006800b005600c4047877f08be004c2b784b307f9023e005877f0a5a00c404e801d08e500c6006800b000a00ac00e877f0de208042b480fe8057002c00682871166061200ec00f001b0574005c02b017200ac006860d001600c400781aa80170034306802b003a002c16b84b50b6a023a005c02b00161332047c09f052d00ae00e802b025d0036015800d025e0072006c00d003a028c17f400d813200340478013016502e6052873b003902ce01c801d06be099406280070389026600680b301323362059c09f0132003c61640998016074404780dd0cfa12ec25f81bf053607dc08782dd0761023e04f801d011b15ac025407396b2002461b405985ea2ad2025c28f186500360a3800b099a00341b582dd021e07dc0a3801d0ade0ec410c403d985a00245a7400d803a002c0e88147001a0f741f081a9014603ac00e856f005614c40ff87370399003600e800b03a203740df803d0096051c05180eb003a15ac052800d1a72163c09a400d814a027c0a3800b03a201cc0a3800d00b206a4008808f04f9016600581d10e6e34ec02c8b4c809712fc226837b0d720f4c3ab83650c8500f600581d1037e12fc06e803d0096039c33e8ae900022d5a039c11f10e1012e0058147099a1cdc0528072807b002c0e881bf097e03740a3801d0b1e00f40d483e1014602941cf876f0ee603ac3a98783009604d4039cae1000e34c2025c65b06c63b7a01ec58f0016074425f8147003a028c052856f009619f4075803d005604d40e6404b813e0b14089403d8a2a0cdc16b804a803b002c046801d01d6028c04c401d813201cc0cd80730132002c0e8803d006e02cc05c8011001206240d280db01da043c0df80a511c22b8469d8239003903b60598073017200240088189007a03b200ecb4d0ede39ec7418e85003a0112076c1b1001607440d28073006e05bc570871d1a71036e04c808d0016074425d84bf037e043c16e82e905c902e601e8939013102ce01e809903ee06fc49c80110012002c039818903a2026425f8037016639e40528ae106fe34e2059c873013100f6379803d0b1e3aba01ec00b03a201cc01e818905ae0dac0df80b3076a02640d280090bf902ce00581d1013212fc039809f0b9e03742da82ae807b001c008800d06d606fc04c808d0016074405c803d016623843b78e8501b630d40bb846e81b7027c04c40b98022003432580988167001c008800d0016074404c83b90bfa00f604c82d70b1e22141738a490262042c0d881c303be0c7c04f803d055209ec0d48f0700f6091c09285df0299026600581d1011a01cc1c980fa811b01cc0158147011a066c05b408d813e00ac04e83931a6d01ce0158d53128e00446a1800b03a200245a883b700062b94039875306223552039c00b0ede0502029c44d00a500ae296802b00e6235404682db16a10236039801300e6)) (q (ReplayFast.packedGroup 6 0x943088035072e169c1d1812b0d2204142bc84bb099613841d984230896039435180430002037400b83a1007e004c1a58d30800300d401280430af20414095800100260052021c025006a006c021803c807f0e8400d87570fa219ac34281c91869005604083a1003a14b403580151b0630ec0438d74806b009400080090076124c0c381610b76069a019c01b003a34ac691801f1695009600980250a5a0b1c15340258ade14b40f985250ad6004c6f1401f8ade007c01a806d046606dc01283bb0066006c2b580450896114c22a88c103a600fc4c987db05660c2442c80470dbe1b8c3ab879f068e178c2d583750d0a1a2c10985b902ad011e18481b70c3624dc023821105d6044437d87330e8207a4160805d00be0184330868501ae1b6c4228215108500d600f8025006615bc2b5804508a6115401f8993006a1f6a01fc1b707761ca439086e30f3624dc02385e30b5606543458584806b15ac2b7801f036e00941dd8033061200fc36f86e30eae1e7c1a385e30b560dd4342868b042600d40ab403f8612077c012804508aa114c2b5856f0ae6007c0db83bb006624dc023821105d6044437d86ff0e660bc40f48195125e16ac3cf80130a32012c02a8d3d04e2024c01f405594060572025cafb15ea024c56940458ad615bc00f81b7004a0eec019834b078a1d5c36f8e5b0f2624dc02389930fb6178c0ca82f306121a1401ac0350f4900fe0408c8a803f007c2e0803f09c203a201fc033003a14942b98c88804b00cc00e8025007e32a40228da300de013c0334045804a0eec0c3844b06961d5c3b8803f003a00cc6548045007225840918638807f0eec0c3844b06961d5c3b88025006600e400e803f072e22944b083df097615cc025809100fa07e2025c60b003a32240fd81a8807f182c0128033003a15ac6d08ca5007e0c82022c01d097613844528da2804b0eec21881b7004a01143b4804706f60ddc1ba83790dba1b8437186e70e521e7c4c987db0bc616ac75a82ed061213e4109815502ae1e943d787b10f4e1ea417887330e721b3c12a843d1dae116434781f10102194c0f4836101620264055817f04ee0a7439e8137027a0192022c025077600cc21880450bc61e7c3d0875b0d8e0d1c3ed837705d6012a022c2f3036e0eec02c8937008a015432a405985e60eec36f875700b1011617983bb008a01661a3805586ee012e05784fb01c1011617984fb07761d6c0aa856b032a1ebc08a80af022100960db83bb00660d2c1e287550eae1d743ad87610dbe396c3c98e9b126e150c02389930fb6178c10e841d05e613fc184804503e20554040856b032a021475b87a50f5e1ec43d480250e72045412a8ed700c2044405680a904ee23c40bf873f0ca6126c2508366808b0bcc19c87d9006b1d0400982c080670e8402282cb006a00cc0df4045803600742b98013008a0e84690856f1a5a010c0744045806a00740098d850ae614940df40358cc200d401ec619003a250c145849301bd00d6218801f057e00d40db83bb0fb61c8c39487210dce1b8c3ad879b0a8601140238e61082e025c1a3834b0bc63ad42d5841b09f60ddc342821d08b21e2c3c38ed502be0bc43a5808902ae0f9409381e700d100d600f801b002602041d08d3a803f004c00e801f02ba1f7a00fc01d040e0e84690401b803e03a4140801b006a007a00dc01f0c32006c00e80cd11f20a2c27e40358abe1934163401f806a0e8400f4035802600f4296801d002a00d466b855f0c9a094201ac61102ba234c01a403d8ae6051c0ae856b002634e200fc01300d5006e09088d100360e8400f8661003a14b401e80d90046096201ec6150175007e00d83a10a5a05ea00dc01f00ae006c1d08033830e1704317844b09761a740e8401f8742015c296819e8037006c1d0801f03ee198400e852d0ae609645a0806d0012046a011c0130101007e00d81f707422cec004868c8037006c31780e880370e8400d801300ae00245a6401b80ae0e840fb862f01d6004c4a0401783a218bc0df4013802e003c00b8207013a14b4009825d185d004e04e80170026081c01982968027005c103809d003a004c12e8c288027006c2e084e3003e005c03e84bb040e008c119801300660a4c0df80dd05760a1432688f28067097400b4013802e0974103809d002630b200fc3ab0037005c0078233017a15ac00b809d014214b40078c12802f008c050852d002e03ac00d801f0742323a00fc52d0ae2013c660401b802e02840ae80eb004615cc0b840178a5a005c04e803d184200cc2e084e318d20aec00f801b094a30ba00fc52d0b82138462e84e309760a8c01d8b2706a6007a01ec03d023a031201ec0110c22002401980170a5a030c0c385c1089611b425d84e109c6000c04d803d16f637c40ba8df2807b14b401e8b5117162e245bf81e3049a063403f403d8d3a383c0ba8e108067005c04e801d0a5a30fc0048b5f0022361c00e852d030e170422584bb09c21a746c840178ae6005c0ae809d003a01ca00bc3ab002e05742b981df013a00f401981a903a20f8402585c10976138c1cf81bf0eee1b1c071404b813a0232019c09d00660374069824d037e018c046403d818a306c01e80550a62002400881d107ba2cec2428cd8806704b430582090a620b5426c8394802f15cc00b815d013a007401e803315be) (ReplayFast.packedGroup 6 0x31bc2b9835f002e19c4015400380020a0c0008007000a081c007808100da000c01b80090022015c052833f161638bc0b9849e802301b40408207014a0682004c001000600140078081040e001c00480a5067e2e32001c005001e02042b880070c0a004400180010c0a029443a86ae80070004040820703c2090c0a48173014a000c5884011800a001c302800f0ae2000404080a500122e4a007c013000a003c1cb81d8801f001c1c98005040e00540098007032e003c052857106be189c0e5400f8026003c0048b5c801f004c002820703b6001a002c00100260044053800f1a4e006400288a28033004c00780070c0a34b42b48144801f001c00c800f00020c040528236801f001c00a8019001e007400f8003004206a40a381d101f608341db81b3003620da010c1b3004207441db89150c6e0acc2588667021a12ec0f6402180720fe4111401f800200640b6401d80020064053800910e6158a007c00f0039006e1db86df1d061d5c3b7801a803b006466b8001014a05a200dc34b086a229200ac0150022006c69880198726001a00ac011000e004c00c8571002a09e429b40158026004400d8081002a35d200dc011000e004c05280198002351c6c582070ae2020419f82408027001c008800b040e15c400c801304820e5c1c981b88027002c2b880110026181400d4013801615c40088013014a0e4c12f4013803a1654005801300ae081c00880a5014603ac0048003003e12fc0148595001604d45788b6917b205cc03d8e5f1caa0f741b9839f0db2008200fc1351b85007600585710022006e05283931b8100660048001000e002c103835f0032006c302801d171a0cfc17d8b6e803b001c00d801900021814005856d0c4e389a00dc0190002031c00540198016001c10380a3003618142ca80eb003a0b5c52482e703fa08fc0f780190206046478380d701a20b841b880ce803b1814052800b0ada374c3138b708037029400383930e91004e0058571040e004406280290012202c67c8b470c4e3432003c0130ada15cc0038dc9014a004c2b685730002384a009c017002615ac00382b8802700040058d25000e087c10740078592004c00580a7000e0044002801d0442006c0bc805080370004110801d0022001c00980dd0036002c05381d1000a184c1db801f02d21464060401f803a001c00981d1076e088406e800b014603d4075401d8022001c00980dd003615ac147401b800207446a18d5300a6006a009c001000e004405385710ae601b4009801d05920b6400f8def01f217d471182ef1c49007e0008573014e004403680130c2612d426180010ada15cc0f58ded1c1219f4710401d814e0044003857300da004c2b8801d00122e1a009c0131b2100760008573040e16540838135099a2e02003c007003a003c66d800b1a4a05e40048b50800f088400e801f0ce605e4003401f8ad60a3c00ec0010ae615b4709806d072e07642b685730406208a00dc08316a1005e0008132800f002c0034015814e00441cb80170009004e009800505920b0a009c00500260b0c0048015002f15cc1c98d86802b00542b983931b350056103844d002a2cf402b8b67017e05945b1857105a5005622682730ae6189c0c040058002001461e82831a4500160098015000a30a200ac0010012003c01388a7169602d46924013800231040098d27040a009a009c0010e5900160008027188615ac61f83eb02b5000600285730742004c000806a800b0e8400a8005003600742b58d291ada004c0178d38802b0e842968015000300044a140058002031400089430026081c1d082948003000400b83a1000a081c02d4001800a15cc00b80250b8e007429680131aee000407480d508b6085c61f40018a5a005c000801d16be007c0118d870776004c6bb8619000a006c10389350302015c0eb8d9b0d0a12b40458425187e091c22582ad116a074c32083908047007400b852d002635dc002820700ae235400880f2803f001400d801d0a5a089400bc023000b0e8400d80050a5a1ff2002c01d074200142968007914e3492002c3a1002e00140008025000e007c016826b037d00b61d08b3b072e235406e815101d20a5200fc3a1002e007c01240078742005c0128007003f04ac0e8400782860e840008017000a0e5c00f80eb01422d340a58d3902fa001c570401f802e0e840128143003e00b40df401f8742235406e852d10d21cec1074017800200140198013006a005c00e83a1005e014200bc001006600f40db8013006a186400283a1004a007429684310776007c02682b7048a005c06085a708b61b8c25d803b1cc20afc61782f9047500f60008013006a186401983a1000a009400d801d169e2cec02081b503a2169c1d183ff09960ecc1ed842b009217e4225844501ae01c2019c3a1003a14b40198d2480770e842968b2f191a007c64740058026001401d4035874200d4698403b807a1594012804f07ae004401d403d874200fc0e8862f008600f46984043804a0e8401f81d10746006c00085a709960f6c21484e109760ffc2c98017003a14b41be85e50bd2037435181df008604e46994043874200cc2b5818b192900fe00083a1003614b401f8d5715d22d5c6a5837b00ee39e201fc3a1000200fc0a18d30807f0e5c074803587422d3400f806a802b004c69940018742))) (q (q (ReplayFast.packedGroup 3 0x1e0038d3680270014004c001002a004c0138008802b081c00a8017000630ba00bc001040e089c00ac6710029004e0098011010100260048d52802700040098d9300060a7a009c0130006005404f80a30e6e304a00ac00100060ff2009c0010026371c00a80011c0e080c65e80010006064200ac0010016081c0098dc7072e000c07c8c5f0b2a04d406540138016058c0074011813a000400180a5046a31ba007c001000a000c2ee8007000215c41198003001e1814100400f840e000c12b40098006251a003c003014a00043244005800a15ac2b980030f6600142b58003000e19c41174007813e001600080030ad6) (ReplayFast.packedGroup 2 0x400680270c2d00360058001004e003c040400b802e003400a800b02c6003c2b680030bcd003600a800d0b2a000c018400d801a002c00a82070461003600280090c0a000c00640158002002c0b180150ada003c6eb40178002000c00a8074800f005c0008015000d005e00a80031271005600283930011)) (q (ReplayFast.packedGroup 1 0x34103800f00260e4c0008268802700040ac400f801e12cc009400f801a000c0078207000a0aac004400f80260e4c00082071a6e027405b400d8006) (ReplayFast.packedGroup 0 0x880010102002a000c00702ba051c00280090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28420 : (runProg 6 (evenMask 217) (s28420,get4 s28420 0) p28420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h116 h123
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s28420 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4875,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1193,Z6316,Z1193,Z1193⟩,⟨Z2020,Z7157,Z2020,Z2020⟩,⟨(R Z2888 u116 116),(R Z7754 u116 116),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z359,Z5414,Z359,Z359⟩,⟨(R u123 Z1395 123),(R Z6580 u116 116),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u123 Z2218 123),Z7400,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3157⟩,⟨⟨Z660,Z5648,Z660,Z660⟩,⟨(R u96 Z1558 96),Z6848,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z7534,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨Z1015,Z5832,Z1015,Z1015⟩,⟨Z1839,Z7002,Z1839,Z1839⟩,⟨Z2645,Z7639,Z2645,Z2645⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5100,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z6392,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z7206,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,(R Z7784 u116 116),Z2962,Z2962⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5462,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1444 96),(R Z6660 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z7425,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3210⟩,⟨⟨Z721,Z5727,Z721,Z721⟩,⟨(R u96 Z1607 96),Z6903,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z7567,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3517⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5868,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z7042,Z1899,Z1899⟩,⟨Z2749,(R Z7661 u116 116),Z2749,Z2749⟩,Z3817⟩⟩,⟨⟨⟨Z267,Z5267,Z267,Z267⟩,⟨(R (R Z1304 u73 73) u81 81),Z6448,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2121,Z7231,Z2121,Z2121⟩,⟨(R u123 Z3035 123),Z7826,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u66 Z499 66),Z5499,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1489,(R Z6742 u116 116),Z1489,Z1489⟩,⟨Z2313,Z7457,Z2313,Z2313⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5759,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z6950,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7587,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3589⟩,⟨⟨Z1124,Z6020,Z1124,Z1124⟩,⟨Z1951,Z7098,Z1951,Z1951⟩,⟨Z2784,Z7693,Z2784,Z2784⟩,Z3860⟩⟩,⟨⟨⟨Z310,Z5374,Z310,Z310⟩,⟨Z1342,(R Z6512 u116 116),Z1342,Z1342⟩,⟨Z2166,(R Z7259 u116 116),Z2166,Z2166⟩,Z3105⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5579,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1514,Z6807,Z1514,Z1514⟩,⟨Z2339,Z7497,Z2339,Z2339⟩,Z3376⟩,⟨⟨(R Z931 u81 81),Z5788,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u51 Z1771 51),Z6975,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2556 113),(R Z7606 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3644⟩,⟨⟨Z1160,Z6100,Z1160,Z1160⟩,⟨Z1990,Z7124,Z1990,Z1990⟩,⟨Z2829,(R Z7718 u116 116),Z2829,Z2829⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4957,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1198,(R Z6328 u116 116),Z1198,Z1198⟩,⟨Z2025,Z7167,Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R Z7770 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z378,Z5422,Z378,Z378⟩,⟨(R u123 Z1401 123),Z6600,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u123 (R u75 Z2225 75) 123),Z7411,(R u123 (R u75 Z2225 75) 123),(R u123 (R u75 Z2225 75) 123)⟩,Z3167⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5662,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z6855,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z7539,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨Z1021,Z5847,Z1021,Z1021⟩,⟨Z1846,Z7006,Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z7644,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5156,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1241 96),Z6404,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z7215,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7798,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z460 9),Z5473,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1451 96),Z6680,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z7431,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z745 u11 11),Z5733,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1642 32),Z6910,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z7572 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3524⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5872,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),Z7050,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7669,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5307,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1314,Z6460,Z1314,Z1314⟩,⟨(R (R Z2135 u73 73) u97 97),Z7240,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z7834 u116 116),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨(R u66 Z503 66),Z5504,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1499,Z6755,Z1499,Z1499⟩,⟨Z2318,(R Z7468 u116 116),Z2318,Z2318⟩,Z3331⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5767,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6956,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7591 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩,⟨⟨Z1128,Z6048,Z1128,Z1128⟩,⟨Z1956,Z7102,Z1956,Z1956⟩,⟨(R u51 Z2792 51),(R Z7699 u116 116),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5381,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1355,Z6532,Z1355,Z1355⟩,⟨Z2170,Z7264,Z2170,Z2170⟩,Z3121⟩,⟨⟨Z591,Z5613,Z591,Z591⟩,⟨Z1518,Z6813,Z1518,Z1518⟩,⟨Z2343,Z7505,Z2343,Z2343⟩,Z3388⟩,⟨⟨Z967,Z5801,Z967,Z967⟩,⟨Z1796,Z6982,Z1796,Z1796⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7615,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3656⟩,⟨⟨Z1173,Z6156,Z1173,Z1173⟩,⟨Z1997,Z7134,Z1997,Z1997⟩,⟨(R Z2836 u115 115),Z7733,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5025,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u32 Z1209 32),Z6348,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z7192,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7775,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z400,Z5432,Z400,Z400⟩,⟨(R u123 (R u75 Z1406 75) 123),Z6620,(R u123 (R u75 Z1406 75) 123),(R u123 (R u75 Z1406 75) 123)⟩,⟨(R u75 Z2230 75),Z7415,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3182⟩,⟨⟨Z694,Z5697,Z694,Z694⟩,⟨(R u32 Z1582 32),Z6865,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z7547,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3491⟩,⟨⟨(R Z1038 u116 116),Z5852,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1866,Z7017,Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7652,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z5186,Z184,Z184⟩,⟨Z1250,Z6416,Z1250,Z1250⟩,⟨Z2083,Z7220,Z2083,Z2083⟩,⟨Z2987,(R Z7803 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z469 9),Z5479,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1458 96),Z6708,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z7437,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z767 75),Z5747,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1647 96),Z6935,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z7578,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3533⟩,⟨⟨Z1095,Z5964,Z1095,Z1095⟩,⟨(R (R Z1923 u69 69) u97 97),Z7079,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2771,(R Z7674 u116 116),Z2771,Z2771⟩,Z3832⟩⟩,⟨⟨⟨Z289,Z5325,Z289,Z289⟩,⟨Z1325,Z6480,Z1325,Z1325⟩,⟨Z2146,Z7245,Z2146,Z2146⟩,Z3052⟩,⟨⟨(R u75 Z544 75),Z5517,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1503,Z6780,Z1503,Z1503⟩,⟨Z2329,(R Z7475 u116 116),Z2329,Z2329⟩,Z3339⟩,⟨⟨Z920,Z5779,Z920,Z920⟩,⟨(R u66 Z1751 66),Z6962,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2487 112),Z7597,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨Z1140,Z6064,Z1140,Z1140⟩,⟨Z1960,Z7109,Z1960,Z1960⟩,⟨Z2796,Z7705,Z2796,Z2796⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5393,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1359,Z6552,Z1359,Z1359⟩,⟨Z2183,Z7273,Z2183,Z2183⟩,Z3145⟩,⟨⟨(R u75 Z601 75),Z5621,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1534 32),Z6829,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,Z7515,Z2347,Z2347⟩,Z3399⟩,⟨⟨Z989,Z5811,Z989,Z989⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6986 u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7620 u116 116),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3665⟩,⟨⟨Z1180,(R Z6212 u116 116),Z1180,Z1180⟩,⟨Z2007,Z7142,Z2007,Z2007⟩,⟨Z2841,Z7738,Z2841,Z2841⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨Z158,Z5053,Z158,Z158⟩,⟨(R u32 Z1218 32),Z6368,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z7198,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),Z7779,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z405,Z5453,Z405,Z405⟩,⟨(R u32 Z1431 32),Z6640,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 (R u75 Z2235 75) 123),Z7419,(R u123 (R u75 Z2235 75) 123),(R u123 (R u75 Z2235 75) 123)⟩,Z3193⟩,⟨⟨Z703,Z5707,Z703,Z703⟩,⟨(R u96 Z1602 96),(R Z6871 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7552 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨Z1042,Z5864,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7022 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2725 113),Z7656,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z5192,Z247,Z247⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6428 u116 116),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7224,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2994,(R Z7820 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z478,Z5487,Z478,Z478⟩,⟨Z1483,Z6722,Z1483,Z1483⟩,⟨Z2292,Z7452,Z2292,Z2292⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5752,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z6945,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),(R Z7582 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3572⟩,⟨⟨Z1112,Z5996,Z1112,Z1112⟩,⟨Z1934,Z7091,Z1934,Z1934⟩,⟨Z2780,Z7689,Z2780,Z2780⟩,Z3848⟩⟩,⟨⟨⟨Z293,Z5368,Z293,Z293⟩,⟨Z1337,Z6498,Z1337,Z1337⟩,⟨Z2159,Z7250,Z2159,Z2159⟩,(R Z3077 u59 59)⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5538,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1510,Z6795,Z1510,Z1510⟩,⟨Z2334,Z7491,Z2334,Z2334⟩,Z3359⟩,⟨⟨Z924,Z5784,Z924,Z924⟩,⟨(R u66 Z1756 66),Z6967,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7601,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3637⟩,⟨⟨Z1145,(R Z6080 u116 116),Z1145,Z1145⟩,⟨Z1974,Z7118,Z1974,Z1974⟩,⟨Z2807,Z7713,Z2807,Z2807⟩,Z3873⟩⟩,⟨⟨⟨Z353,Z5410,Z353,Z353⟩,⟨Z1388,Z6572,Z1388,Z1388⟩,⟨Z2187,(R Z7278 u116 116),Z2187,Z2187⟩,Z3153⟩,⟨⟨Z622,Z5634,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z6833 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z7527,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z1001,Z5815,Z1001,Z1001⟩,⟨Z1821,Z6991,Z1821,Z1821⟩,⟨(R u51 Z2635 51),Z7635,(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3672⟩,⟨⟨Z1187,Z6232,Z1187,Z1187⟩,⟨Z2016,(R Z7152 u116 116),Z2016,Z2016⟩,⟨Z2869,Z7749,Z2869,Z2869⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4900,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1195,Z6320,Z1195,Z1195⟩,⟨Z2022,(R Z7158 u116 116),Z2022,Z2022⟩,⟨(R Z2891 u116 116),(R Z7755 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z360,Z5415,Z360,Z360⟩,⟨(R u123 (R u75 Z1396 75) 123),Z6584,(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,⟨(R u75 Z2219 75),Z7402,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3158⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5649,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z6849,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z7535,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3458⟩,⟨⟨Z1016,Z5833,Z1016,Z1016⟩,⟨Z1843,(R Z7003 u116 116),Z1843,Z1843⟩,⟨Z2646,Z7640,Z2646,Z2646⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5101,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z6398,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z7208,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7791,Z2965,Z2965⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5463,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1445 96),(R Z6664 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z7427,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3211⟩,⟨⟨Z723,Z5728,Z723,Z723⟩,⟨(R u32 Z1628 32),Z6904,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),Z7568,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3519⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5869,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1900,Z7044,Z1900,Z1900⟩,⟨Z2750,Z7664,Z2750,Z2750⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5283,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6450,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7232 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u123 Z3041 123),Z7827,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u66 Z500 66),Z5501,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1490,Z6750,Z1490,Z1490⟩,⟨Z2314,Z7460,Z2314,Z2314⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5760,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z6952,Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z7588,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3594⟩,⟨⟨Z1125,Z6036,Z1125,Z1125⟩,⟨Z1953,Z7099,Z1953,Z1953⟩,⟨Z2785,Z7696,Z2785,Z2785⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5375,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1343,Z6516,Z1343,Z1343⟩,⟨Z2167,Z7260,Z2167,Z2167⟩,Z3108⟩,⟨⟨Z565,Z5582,Z565,Z565⟩,⟨Z1515,Z6808,Z1515,Z1515⟩,⟨Z2340,Z7501,Z2340,Z2340⟩,Z3378⟩,⟨⟨Z936,Z5792,Z936,Z936⟩,⟨(R u51 Z1773 51),Z6977,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2557 113),(R Z7612 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨Z1161,Z6112,Z1161,Z1161⟩,⟨Z1993,Z7125,Z1993,Z1993⟩,⟨Z2833,(R Z7719 u116 116),Z2833,Z2833⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4964,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1199,Z6332,Z1199,Z1199⟩,⟨Z2027,Z7188,Z2027,Z2027⟩,⟨(R u113 Z2927 113),Z7771,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z379,Z5423,Z379,Z379⟩,⟨(R u123 (R u75 Z1402 75) 123),Z6604,(R u123 (R u75 Z1402 75) 123),(R u123 (R u75 Z1402 75) 123)⟩,⟨(R u123 Z2227 123),Z7412,(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3176⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5671,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z6856,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R Z7540 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3467⟩,⟨⟨Z1023,Z5848,Z1023,Z1023⟩,⟨Z1848,Z7008,Z1848,Z1848⟩,⟨(R u113 Z2712 113),Z7645,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5164,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u96 Z1242 96),Z6406,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7216,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7799,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z463 9),Z5476,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1452 96),Z6688,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z7434,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u123 Z3248 123)⟩,⟨⟨(R Z747 u11 11),Z5743,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1643 96),(R Z6911 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z7573,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3525⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5938,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7069,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7670,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5309,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1315,Z6468,Z1315,Z1315⟩,⟨Z2136,Z7241,Z2136,Z2136⟩,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨Z504,Z5505,Z504,Z504⟩,⟨Z1500,Z6757,Z1500,Z1500⟩,⟨Z2326,Z7469,Z2326,Z2326⟩,Z3333⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5769,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6959,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7592,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨Z1129,Z6052,Z1129,Z1129⟩,⟨Z1957,Z7103,Z1957,Z1957⟩,⟨(R u51 Z2793 51),Z7700,(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z3865⟩⟩,⟨⟨⟨Z336,Z5386,Z336,Z336⟩,⟨Z1356,Z6536,Z1356,Z1356⟩,⟨Z2171,Z7265,Z2171,Z2171⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R u75 Z593 75),Z5614,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1522 32),Z6818,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,Z7508,Z2344,Z2344⟩,Z3393⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5807,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6983,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7617,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3658⟩,⟨⟨Z1175,Z6160,Z1175,Z1175⟩,⟨Z1999,Z7138,Z1999,Z1999⟩,⟨(R Z2838 u115 115),Z7734,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5027,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u32 Z1210 32),Z6356,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z7193,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z7776 u116 116),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z401,Z5436,Z401,Z401⟩,⟨(R u32 Z1420 32),Z6628,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 (R u75 Z2231 75) 123),Z7416,(R u123 (R u75 Z2231 75) 123),(R u123 (R u75 Z2231 75) 123)⟩,Z3184⟩,⟨⟨Z695,Z5701,Z695,Z695⟩,⟨(R u96 Z1599 96),Z6866,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z7548,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨(R Z1039 u116 116),Z5859,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1869 u116 116),Z7018,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2719 113),Z7653,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩⟩,⟨⟨⟨Z185,Z5187,Z185,Z185⟩,⟨Z1254,Z6420,Z1254,Z1254⟩,⟨(R u9 Z2087 9),(R Z7221 u116 116),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2989,(R Z7805 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z471,Z5480,Z471,Z471⟩,⟨Z1466,Z6714,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z7438 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z768 75),Z5748,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1648 96),Z6937,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z7579,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3536⟩,⟨⟨Z1101,Z5972,Z1101,Z1101⟩,⟨Z1924,Z7082,Z1924,Z1924⟩,⟨Z2772,(R Z7675 u116 116),Z2772,Z2772⟩,Z3842⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5342,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1327,Z6484,Z1327,Z1327⟩,⟨Z2153,Z7247,Z2153,Z2153⟩,(R Z3073 u59 59)⟩,⟨⟨(R u75 Z545 75),Z5520,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1506,Z6782,Z1506,Z1506⟩,⟨Z2330,(R Z7476 u116 116),Z2330,Z2330⟩,Z3341⟩,⟨⟨(R u66 Z921 66),Z5780,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u66 Z1753 66),Z6964,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u113 Z2507 113),Z7598,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨Z1142,Z6068,Z1142,Z1142⟩,⟨Z1969,Z7111,Z1969,Z1969⟩,⟨Z2797,(R Z7706 u116 116),Z2797,Z2797⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5394,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1360,Z6556,Z1360,Z1360⟩,⟨Z2184,Z7274,Z2184,Z2184⟩,Z3146⟩,⟨⟨Z617,Z5623,Z617,Z617⟩,⟨(R u32 Z1535 32),Z6830,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7516 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z992,Z5812,Z992,Z992⟩,⟨Z1818,Z6987,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7622 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3666⟩,⟨⟨Z1181,Z6216,Z1181,Z1181⟩,⟨Z2013,Z7145,Z2013,Z2013⟩,⟨Z2844,Z7740,Z2844,Z2844⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨Z159,Z5055,Z159,Z159⟩,⟨(R u32 Z1219 32),(R Z6380 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z7202,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7781,Z2946,Z2946⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5455,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1432 32),Z6644,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z7422,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3205⟩,⟨⟨Z704,Z5712,Z704,Z704⟩,⟨(R u96 Z1603 96),Z6888,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z7553 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3510⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5865,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7024 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z7657,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3810⟩⟩,⟨⟨⟨Z261,Z5221,Z261,Z261⟩,⟨Z1281,Z6432,Z1281,Z1281⟩,⟨Z2110,Z7227,Z2110,Z2110⟩,⟨Z2995,(R Z7822 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u66 Z496 66),Z5491,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1484,Z6724,Z1484,Z1484⟩,⟨Z2295,Z7453,Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5753,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z6946,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7583,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3578⟩,⟨⟨Z1114,(R Z6008 u116 116),Z1114,Z1114⟩,⟨Z1943,Z7095,Z1943,Z1943⟩,⟨Z2781,Z7690,Z2781,Z2781⟩,Z3849⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5371,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1338,Z6500,Z1338,Z1338⟩,⟨Z2162,(R Z7251 u116 116),Z2162,Z2162⟩,Z3078⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5540,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1511,Z6799,Z1511,Z1511⟩,⟨Z2335,Z7492,Z2335,Z2335⟩,Z3372⟩,⟨⟨(R u66 Z925 66),Z5785,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R u66 Z1757 66),Z6968,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u113 Z2553 113),Z7602,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩,⟨⟨Z1146,Z6084,Z1146,Z1146⟩,⟨Z1976,Z7119,Z1976,Z1976⟩,⟨Z2823,Z7714,Z2823,Z2823⟩,Z3874⟩⟩,⟨⟨⟨Z354,Z5411,Z354,Z354⟩,⟨(R u75 Z1389 75),Z6574,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2188,(R Z7279 u116 116),Z2188,Z2188⟩,Z3154⟩,⟨⟨Z628,Z5635,Z628,Z628⟩,⟨(R u96 Z1549 96),Z6835,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z7531,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3451⟩,⟨⟨Z1003,Z5816,Z1003,Z1003⟩,⟨Z1822,Z6992,Z1822,Z1822⟩,⟨(R u51 Z2636 51),Z7636,(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3677⟩,⟨⟨Z1188,Z6296,Z1188,Z1188⟩,⟨Z2017,Z7153,Z2017,Z2017⟩,⟨Z2870,Z7750,Z2870,Z2870⟩,Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4903,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1196,Z6322,Z1196,Z1196⟩,⟨Z2023,(R Z7159 u116 116),Z2023,Z2023⟩,⟨(R Z2892 u116 116),(R Z7756 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z365,Z5416,Z365,Z365⟩,⟨(R u75 Z1398 75),Z6588,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u123 Z2223 123),Z7404,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3163⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5652,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),(R Z6850 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z7536,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z1017,Z5845,Z1017,Z1017⟩,⟨Z1844,Z7004,Z1844,Z1844⟩,⟨Z2647,Z7642,Z2647,Z2647⟩,Z3708⟩⟩,⟨⟨⟨(R u66 Z178 66),Z5137,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u96 Z1236 96),Z6400,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R Z7209 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7793,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5464,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1446 96),(R Z6672 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z7428 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3225⟩,⟨⟨Z724,Z5730,Z724,Z724⟩,⟨(R u32 Z1629 32),Z6906,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),Z7569,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3521⟩,⟨⟨Z1070,Z5870,Z1070,Z1070⟩,⟨Z1905,Z7046,Z1905,Z1905⟩,⟨Z2754,(R Z7667 u116 116),Z2754,Z2754⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5290,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6452,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7238,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u123 Z3044 123),Z7829,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z501,Z5502,Z501,Z501⟩,⟨Z1497,Z6751,Z1497,Z1497⟩,⟨Z2315,Z7461,Z2315,Z2315⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5764,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z6954,Z1723,Z1723⟩,⟨(R u112 Z2477 112),Z7589,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3595⟩,⟨⟨Z1126,Z6044,Z1126,Z1126⟩,⟨Z1954,Z7100,Z1954,Z1954⟩,⟨Z2786,Z7697,Z2786,Z2786⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5377,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1353,Z6520,Z1353,Z1353⟩,⟨Z2168,Z7261,Z2168,Z2168⟩,Z3109⟩,⟨⟨(R Z588 u11 11),Z5597,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1516,Z6809,Z1516,Z1516⟩,⟨Z2341,Z7502,Z2341,Z2341⟩,Z3380⟩,⟨⟨(R u51 Z943 51),Z5799,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u51 Z1782 51),Z6978,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2558 113),Z7613,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨Z1162,Z6126,Z1162,Z1162⟩,⟨Z1994,Z7130,Z1994,Z1994⟩,⟨(R Z2834 u115 115),(R Z7720 u116 116),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5001,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1200,Z6336,Z1200,Z1200⟩,⟨Z2028,Z7189,Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z7772,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,Z5427,Z380,Z380⟩,⟨(R u75 Z1403 75),(R Z6608 u116 116),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2228 75),Z7413,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3179⟩,⟨⟨Z671,Z5679,Z671,Z671⟩,⟨(R u32 Z1578 32),(R Z6863 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z7542,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3488⟩,⟨⟨Z1036,Z5849,Z1036,Z1036⟩,⟨Z1853,Z7009,Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7648,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5176,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1244 96),Z6408,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z7217,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z7800,Z2978,Z2978⟩⟩,⟨⟨(R u9 Z465 9),Z5477,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1456 96),Z6692,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z7435,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3261⟩,⟨⟨(R Z749 u11 11),Z5744,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1644 96),Z6914,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z7574,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3528⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5942,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7073,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7672,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5318,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1316,(R Z6472 u116 116),Z1316,Z1316⟩,⟨Z2144,(R Z7242 u116 116),Z2144,Z2144⟩,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R u66 Z505 66),Z5506,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1501,(R Z6758 u116 116),Z1501,Z1501⟩,⟨Z2327,Z7470,Z2327,Z2327⟩,Z3335⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5770,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z6960,Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z7593,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨Z1130,Z6056,Z1130,Z1130⟩,⟨Z1958,Z7104,Z1958,Z1958⟩,⟨(R u51 Z2794 51),Z7701,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3866⟩⟩,⟨⟨⟨Z346,Z5388,Z346,Z346⟩,⟨Z1357,Z6544,Z1357,Z1357⟩,⟨Z2172,(R Z7266 u116 116),Z2172,Z2172⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u75 Z595 75),Z5615,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1523 32),Z6820,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,Z7512,Z2345,Z2345⟩,Z3394⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5808,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6984,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7618 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3660⟩,⟨⟨Z1177,Z6196,Z1177,Z1177⟩,⟨Z2004,(R Z7139 u116 116),Z2004,Z2004⟩,⟨(R Z2839 u115 115),(R Z7735 u116 116),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5028,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u32 Z1215 32),Z6360,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z7195,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z7777,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z403,Z5440,Z403,Z403⟩,⟨(R u32 Z1424 32),(R Z6632 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u123 Z2232 123),(R Z7417 u116 116),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3190⟩,⟨⟨Z697,Z5704,Z697,Z697⟩,⟨(R u96 Z1600 96),Z6868,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z7549,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨(R Z1040 u116 116),Z5862,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1870 u116 116),Z7019,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2720 113),(R Z7654 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩⟩,⟨⟨⟨Z186,Z5189,Z186,Z186⟩,⟨(R u9 Z1257 9),Z6422,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u9 Z2090 9),Z7222,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2991,(R Z7818 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z472,Z5484,Z472,Z472⟩,⟨Z1475,Z6718,Z1475,Z1475⟩,⟨(R u112 Z2286 112),Z7440,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z774,Z5750,Z774,Z774⟩,⟨(R u96 Z1649 96),Z6939,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z7580,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3559⟩,⟨⟨Z1102,Z5984,Z1102,Z1102⟩,⟨Z1930,Z7088,Z1930,Z1930⟩,⟨Z2773,Z7682,Z2773,Z2773⟩,Z3845⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5345,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1333,Z6492,Z1333,Z1333⟩,⟨Z2156,Z7248,Z2156,Z2156⟩,(R Z3074 u59 59)⟩,⟨⟨(R u75 Z548 75),Z5534,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1508,Z6786,Z1508,Z1508⟩,⟨Z2332,Z7489,Z2332,Z2332⟩,Z3352⟩,⟨⟨Z922,Z5781,Z922,Z922⟩,⟨(R u66 Z1754 66),(R Z6965 u116 116),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2508 113),(R Z7599 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨Z1143,Z6074,Z1143,Z1143⟩,⟨Z1971,Z7114,Z1971,Z1971⟩,⟨(R u51 Z2804 51),Z7708,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3871⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5401,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1385 u11 11) u59 59),Z6560,(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,⟨Z2185,Z7275,Z2185,Z2185⟩,Z3147⟩,⟨⟨Z618,Z5624,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6831,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z7518,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z993,Z5813,Z993,Z993⟩,⟨Z1819,Z6988,Z1819,Z1819⟩,⟨(R u51 Z2633 51),Z7633,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3668⟩,⟨⟨Z1185,Z6220,Z1185,Z1185⟩,⟨Z2014,(R Z7146 u116 116),Z2014,Z2014⟩,⟨Z2865,Z7741,Z2865,Z2865⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨Z160,Z5056,Z160,Z160⟩,⟨(R u32 Z1221 32),Z6384,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z7204,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R Z7782 u116 116),Z2958,Z2958⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5459,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1437,Z6652,Z1437,Z1437⟩,⟨(R u48 Z2253 48),Z7423,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3206⟩,⟨⟨Z706,Z5720,Z706,Z706⟩,⟨(R u96 Z1604 96),Z6894,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z7554 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3512⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5866,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7039,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2734,Z7659,Z2734,Z2734⟩,Z3813⟩⟩,⟨⟨⟨Z262,Z5257,Z262,Z262⟩,⟨Z1293,Z6436,Z1293,Z1293⟩,⟨Z2112,Z7228,Z2112,Z2112⟩,⟨Z2998,Z7823,Z2998,Z2998⟩⟩,⟨⟨Z497,Z5492,Z497,Z497⟩,⟨Z1485,Z6739,Z1485,Z1485⟩,⟨Z2308,Z7454,Z2308,Z2308⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5757,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z6947,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z7584,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3585⟩,⟨⟨Z1121,Z6012,Z1121,Z1121⟩,⟨Z1944,Z7096,Z1944,Z1944⟩,⟨Z2782,(R Z7691 u116 116),Z2782,Z2782⟩,Z3854⟩⟩,⟨⟨⟨Z300,Z5372,Z300,Z300⟩,⟨Z1340,Z6504,Z1340,Z1340⟩,⟨Z2164,Z7257,Z2164,Z2164⟩,(R u123 Z3088 123)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5541,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1512,Z6803,Z1512,Z1512⟩,⟨Z2336,Z7494,Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u66 Z926 66),Z5786,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1759 u97 97),Z6971,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),Z7604,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩,⟨⟨Z1147,Z6088,Z1147,Z1147⟩,⟨Z1977,Z7121,Z1977,Z1977⟩,⟨Z2827,Z7715,Z2827,Z2827⟩,Z3875⟩⟩,⟨⟨⟨Z356,Z5412,Z356,Z356⟩,⟨(R u123 Z1390 123),Z6575,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2189,(R Z7280 u116 116),Z2189,Z2189⟩,Z3155⟩,⟨⟨Z648,Z5636,Z648,Z648⟩,⟨(R u96 Z1556 96),Z6836,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z7532,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨Z1005,Z5830,Z1005,Z1005⟩,⟨Z1828,Z6994,Z1828,Z1828⟩,⟨(R u51 Z2637 51),(R Z7637 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3680⟩,⟨⟨Z1189,Z6304,Z1189,Z1189⟩,⟨Z2018,Z7154,Z2018,Z2018⟩,⟨Z2876,Z7751,Z2876,Z2876⟩,Z4872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4920,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1197,Z6324,Z1197,Z1197⟩,⟨Z2024,(R Z7160 u116 116),Z2024,Z2024⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7769,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z377,Z5417,Z377,Z377⟩,⟨(R u75 Z1400 75),Z6592,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2224 75),Z7407,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3166⟩,⟨⟨(R Z667 u73 73),Z5661,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z6852,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z7538,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨Z1018,Z5846,Z1018,Z1018⟩,⟨Z1845,Z7005,Z1845,Z1845⟩,⟨Z2648,Z7643,Z2648,Z2648⟩,Z3712⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5147,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1238 96),Z6402,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z7211,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7797 u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z459,Z5471,Z459,Z459⟩,⟨(R u96 Z1450 96),Z6676,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z7430,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3226⟩,⟨⟨Z739,Z5731,Z739,Z739⟩,⟨(R u32 Z1636 32),Z6908,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z7571,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3522⟩,⟨⟨Z1077,Z5871,Z1077,Z1077⟩,⟨Z1911,(R Z7047 u116 116),Z1911,Z1911⟩,⟨(R (R Z2755 u50 50) u53 53),Z7668,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5306,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1307,Z6456,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),Z7239,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u123 (R Z3046 u115 115) 123),Z7831,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨(R u66 Z502 66),Z5503,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1498,Z6753,Z1498,Z1498⟩,⟨Z2317,(R Z7462 u116 116),Z2317,Z2317⟩,Z3328⟩,⟨⟨Z883,Z5765,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6955,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7590,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨Z1127,Z6046,Z1127,Z1127⟩,⟨Z1955,(R Z7101 u116 116),Z1955,Z1955⟩,⟨Z2787,Z7698,Z2787,Z2787⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5380,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1354,Z6524,Z1354,Z1354⟩,⟨Z2169,Z7262,Z2169,Z2169⟩,Z3115⟩,⟨⟨(R Z590 u11 11),Z5608,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1517,Z6811,Z1517,Z1517⟩,⟨Z2342,Z7503,Z2342,Z2342⟩,Z3384⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5800,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6981,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2574 u116 116),Z7614,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3654⟩,⟨⟨Z1164,(R Z6148 u116 116),Z1164,Z1164⟩,⟨Z1996,Z7133,Z1996,Z1996⟩,⟨(R Z2835 u115 115),Z7727,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5020,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u32 Z1206 32),Z6340,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z7191,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7773,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z383,Z5430,Z383,Z383⟩,⟨(R u123 Z1404 123),Z6612,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 Z2229 123),Z7414,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3181⟩,⟨⟨Z676,Z5692,Z676,Z676⟩,⟨(R u32 Z1581 32),Z6864,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z7546 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3489⟩,⟨⟨(R Z1037 u116 116),Z5850,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1865 u116 116),(R Z7016 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2714 113),Z7651,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5177,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1245 96),Z6412,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z7218,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2986,Z7802,Z2986,Z2986⟩⟩,⟨⟨(R u9 Z466 9),Z5478,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1457 96),Z6700,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7436,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3264⟩,⟨⟨(R u75 Z761 75),Z5746,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1645 96),Z6933,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z7577,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3531⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5956,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7078,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2770,(R Z7673 u116 116),Z2770,Z2770⟩,Z3831⟩⟩,⟨⟨⟨Z287,Z5322,Z287,Z287⟩,⟨Z1317,Z6476,Z1317,Z1317⟩,⟨Z2145,Z7244,Z2145,Z2145⟩,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨(R Z508 u73 73),Z5508,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1502,Z6761,Z1502,Z1502⟩,⟨Z2328,(R Z7474 u116 116),Z2328,Z2328⟩,Z3337⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5771,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z6961,Z1750,Z1750⟩,⟨(R u112 Z2484 112),Z7596,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨Z1131,Z6062,Z1131,Z1131⟩,⟨Z1959,Z7106,Z1959,Z1959⟩,⟨Z2795,Z7702,Z2795,Z2795⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5389,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1358,(R Z6548 u116 116),Z1358,Z1358⟩,⟨Z2182,(R Z7272 u116 116),Z2182,Z2182⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u75 Z600 75),Z5618,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z6822,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2346,Z7513,Z2346,Z2346⟩,Z3397⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5809,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6985,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7619 u116 116),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3661⟩,⟨⟨Z1178,Z6208,Z1178,Z1178⟩,⟨Z2006,Z7141,Z2006,Z2006⟩,⟨Z2840,Z7737,Z2840,Z2840⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨Z141,Z5040,Z141,Z141⟩,⟨(R u32 Z1216 32),Z6364,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z7196 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2937 113),Z7778,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z404,Z5441,Z404,Z404⟩,⟨(R u32 Z1426 32),Z6636,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 (R u75 Z2234 75) 123),Z7418,(R u123 (R u75 Z2234 75) 123),(R u123 (R u75 Z2234 75) 123)⟩,Z3191⟩,⟨⟨Z702,Z5706,Z702,Z702⟩,⟨(R u96 Z1601 96),(R Z6869 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z7551,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3496⟩,⟨⟨(R Z1041 u116 116),Z5863,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1871,Z7021,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7655,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩⟩,⟨⟨⟨Z187,Z5191,Z187,Z187⟩,⟨(R u9 Z1260 9),Z6424,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u9 Z2096 9),Z7223,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2993,(R Z7819 u116 116),Z2993,Z2993⟩⟩,⟨⟨Z475,Z5486,Z475,Z475⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u112 Z2287 112),Z7446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6942,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z7581,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3564⟩,⟨⟨Z1105,Z5992,Z1105,Z1105⟩,⟨Z1931,(R Z7089 u116 116),Z1931,Z1931⟩,⟨Z2779,Z7688,Z2779,Z2779⟩,Z3847⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5362,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1336,Z6496,Z1336,Z1336⟩,⟨Z2158,Z7249,Z2158,Z2158⟩,(R Z3075 u59 59)⟩,⟨⟨(R u75 Z557 75),Z5537,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1509,Z6793,Z1509,Z1509⟩,⟨Z2333,Z7490,Z2333,Z2333⟩,Z3357⟩,⟨⟨(R u66 Z923 66),Z5782,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1755,Z6966,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7600,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z1144,Z6076,Z1144,Z1144⟩,⟨Z1972,Z7115,Z1972,Z1972⟩,⟨(R u51 Z2805 51),(R Z7712 u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3872⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5409,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1386 u11 11) u59 59),Z6568,(R (R Z1386 u11 11) u59 59),(R (R Z1386 u11 11) u59 59)⟩,⟨Z2186,Z7277,Z2186,Z2186⟩,Z3152⟩,⟨⟨Z621,Z5628,Z621,Z621⟩,⟨(R u96 Z1547 96),Z6832,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z7524,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨Z999,Z5814,Z999,Z999⟩,⟨Z1820,Z6989,Z1820,Z1820⟩,⟨(R u51 Z2634 51),Z7634,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3670⟩,⟨⟨Z1186,Z6224,Z1186,Z1186⟩,⟨Z2015,Z7149,Z2015,Z2015⟩,⟨Z2866,(R Z7748 u116 116),Z2866,Z2866⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨Z161,Z5087,Z161,Z161⟩,⟨(R u96 Z1229 96),Z6388,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z7205,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R Z7783 u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5460,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1440 96),(R Z6656 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z7424,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3207⟩,⟨⟨Z720,Z5723,Z720,Z720⟩,⟨(R u96 Z1606 96),Z6898,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z7563,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5867,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7040,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2748,Z7660,Z2748,Z2748⟩,Z3816⟩⟩,⟨⟨⟨Z263,Z5266,Z263,Z263⟩,⟨(R (R Z1301 u73 73) u81 81),Z6440,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2115,Z7229,Z2115,Z2115⟩,⟨(R u123 Z3029 123),Z7824,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z498,Z5493,Z498,Z498⟩,⟨Z1486,Z6741,Z1486,Z1486⟩,⟨Z2312,(R Z7455 u116 116),Z2312,Z2312⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5758,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z6948,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z7585,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3586⟩,⟨⟨Z1122,Z6016,Z1122,Z1122⟩,⟨Z1950,Z7097,Z1950,Z1950⟩,⟨Z2783,Z7692,Z2783,Z2783⟩,Z3859⟩⟩,⟨⟨⟨Z308,Z5373,Z308,Z308⟩,⟨Z1341,Z6508,Z1341,Z1341⟩,⟨Z2165,Z7258,Z2165,Z2165⟩,(R Z3104 u116 116)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5577,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1513,Z6806,Z1513,Z1513⟩,⟨Z2338,(R Z7495 u116 116),Z2338,Z2338⟩,Z3375⟩,⟨⟨Z927,Z5787,Z927,Z927⟩,⟨Z1765,Z6973,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z7605,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨Z1148,Z6092,Z1148,Z1148⟩,⟨Z1989,(R Z7122 u116 116),Z1989,Z1989⟩,⟨Z2828,Z7717,Z2828,Z2828⟩,Z3877⟩⟩,⟨⟨⟨Z357,Z5413,Z357,Z357⟩,⟨(R u75 Z1394 75),Z6576,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2217,Z7398,Z2217,Z2217⟩,Z3156⟩,⟨⟨Z654,Z5637,Z654,Z654⟩,⟨(R u96 Z1557 96),Z6841,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z7533 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨Z1012,Z5831,Z1012,Z1012⟩,⟨Z1834,Z7001,Z1834,Z1834⟩,⟨(R u51 Z2638 51),Z7638,(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3697⟩,⟨⟨Z1190,Z6308,Z1190,Z1190⟩,⟨Z2019,Z7155,Z2019,Z2019⟩,⟨(R Z2887 u116 116),Z7753,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28420 ok28420)
