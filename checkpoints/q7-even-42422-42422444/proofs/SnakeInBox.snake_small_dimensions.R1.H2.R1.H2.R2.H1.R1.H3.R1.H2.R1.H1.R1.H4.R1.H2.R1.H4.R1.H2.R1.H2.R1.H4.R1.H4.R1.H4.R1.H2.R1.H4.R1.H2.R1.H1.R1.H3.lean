import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s35679 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3359067) (lf 7453367404769078444074) (lf 1171593)) (node (lf 8707709974640019669132) (lf 9371783757939645825076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271330887) (lf 1157536166317735978) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135039063399170220) (lf 909817289648668692) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 44533509398537) (lf 7600842263873569800208) (lf 9002920943954426413126) (lf 44533509398537)) (node (lf 65424633258007) (lf 9372026966613175435342) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 1157562557281550418) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1099008059235991572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073901723) (lf 9297996768450533867548) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 1157507577135939598) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 76969169551372) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 9003074039953478221846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 161631296618535) (lf 7600842279266732589100) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570236615) (lf 1157536164975558678) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 7453223274187839537166) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 9002776810074652622884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728896521) (lf 3375473) (lf 9003074050948594499626) (lf 1188989886728896521)) (node (lf 131404458746023) (lf 8855392018564662329398) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 111061479538738) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374734) (lf 1107976775717404692) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 417815) (lf 7600770210677578252312) (lf 9224471044914414518380) (lf 417815)) (node (lf 8120639543) (lf 141303082745889) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1126035157578367094) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259286072) (lf 9224065673668950442006) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736230924) (lf 6862963501421172195358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 945844441963970574) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 765688905822715916) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 9224110711864247484442) (lf 2105473) (lf 2105473))) (node (node (lf 11879653543) (lf 9150548925446248644652) (lf 11879653543) (lf 11879653543)) (node (lf 7969930299079227113608) (lf 88521021210650) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1982698) (lf 1071934784022134798) (lf 1982698) (lf 1982698)) (node (lf 3375405) (lf 9076680879959936892964) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 1071965570347876402) (lf 112711552868493)) (node (lf 11879702701) (lf 8855364999165921312826) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1157536168062566468) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 129749620244500) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 6715326497336932417564) (lf 3691241495) (lf 3691241495)) (node (lf 67624059232283) (lf 1071945231127920648) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 945830694041583624) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140459) (lf 7453232285785140805654) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550798350) (lf 9150404802561591132190) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 141298384551956) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 765690004797292558) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 1098962979258777626) (lf 3482023) (lf 3482023))) (node (node (lf 1053944579064430763) (lf 9371765740242601426990) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388921869) (lf 1157533966891794468) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 693636807732150292) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 9076861023945032040484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1216014783430770703) (lf 3506559) (lf 1108015258624950322) (lf 1216014783430770703)) (node (lf 64324987412501) (lf 9372081006510169096264) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970954121427) (lf 1157540566511796298) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664576213) (lf 1071965570347876372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576584) (lf 9297933718055750565916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 882794047046451212) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 882780298319118344) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 7453367393773962166294) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270353) (lf 8043708244528061857822) (lf 270353) (lf 270353)) (node (lf 5167980613) (lf 134151224066068) (lf 5167980613) (lf 5167980613)) (node (lf 14967038159) (lf 7453160223793056235534) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 9224434971037418749978) (lf 3408145) (lf 3408145))) (node (node (lf 97318390292621) (lf 9371873826633658515502) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 891803996489564198) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 765696601867108372) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 1125991174495420454) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1237135) (lf 3408225) (lf 9002893906963499352106) (lf 1237135)) (node (lf 61026049810471) (lf 9372080995515052818484) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 1071950180607967274) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 1098968476816801812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849055752) (lf 9371765723749927010320) (lf 9076861042636729712710) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 9298140915524447191126) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 1157560360003092588) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672215) (lf 1108016358136594452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250954395) (lf 9371864809538799108124) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992669) (lf 747686058359308302) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 945832893064839180) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243663455) (lf 9076897045045469675542) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11745435815) (lf 7896026213243641315372) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614661) (lf 1157554856673509398) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 9224110705267177717774) (lf 1826977) (lf 1826977)) (node (lf 3227943) (lf 945846087204618276) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490135177) (lf 3482023) (lf 9076897056040585953322) (lf 13490135177)) (node (lf 8781442908838841073806) (lf 9298122883533751631926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 115457378631730) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712696787118) (lf 891806189405683732) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 679987) (lf 7600842268271616311320) (lf 679987) (lf 679987)) (node (lf 8120639529) (lf 1157503178686709768) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 639585915219591176) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130777) (lf 7231862349700968775702) (lf 16712130777) (lf 16712130777))) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 1157555955648282638) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 909804095509250060) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 9002758790178584969242) (lf 1056881) (lf 1056881))) (node (node (lf 12416524453) (lf 9371927868729675431980) (lf 12416524453) (lf 12416524453)) (node (lf 181425459003467) (lf 1157554856941944858) (lf 181425459003467) (lf 181425459003467)) (node (lf 958533) (lf 7453367389375915655182) (lf 958533) (lf 958533)) (node (lf 3195187) (lf 8707755005684329529380) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112161729937549) (lf 3375485) (lf 945866977925742642) (lf 112161729937549)) (node (lf 11879686313) (lf 8043744288718243676218) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1157560357318737988) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 137447141163028) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671562903) (lf 7600770212876601507868) (lf 10671562903) (lf 10671562903)) (node (lf 32439015923739) (lf 1157562552315494408) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 1107960283042840584) (lf 5973385241) (lf 5973385241)) (node (lf 140204578857179) (lf 7453250300183650320406) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 122606218076311) (lf 7600896314765679738910) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548473) (lf 8657453076) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 909805195020632078) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 7748515301152875118618) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 1071946882073083940) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846282987) (lf 82466727706644) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 9224471005331995918372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113810124972175) (lf 5829873768000938803216) (lf 1126034055449444402) (lf 113810124972175)) (node (lf 134702591025317) (lf 9371927886321861476428) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538446547) (lf 1098989370558283850) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028021) (lf 945866977925742612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 1157536164304470028) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195851) (lf 1062924286098292744) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727329366109) (lf 9002893895968383074326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319057) (lf 8043744273325080887326) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 738678859641421846) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 9076473702282449567758) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 7305658340891777351716) (lf 3522833) (lf 3522833))) (node (node (lf 103915460059277) (lf 9371909855430677545006) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1157540564095877158) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 909811792090447892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 7748524314949199642662) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1630359) (lf 3514795) (lf 8707755008982864412714) (lf 1630359)) (node (lf 97318524510351) (lf 9371846809433940754486) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 1157560355573907498) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740299874350) (lf 91262820859924) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850316) (lf 9371873810140984098832) (lf 9002956974950468698186) (lf 7674638256168252850316)) (node (lf 855785096552431766) (lf 9372081014206750490710) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 1157559260625666158) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 6051225692985136201750) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 33537051025429) (lf 8855419025868775440412) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 88520215904270) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 1107962482066096140) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634616894) (lf 738675004639838234) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1384489) (lf 9297996777246626889772) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1157559254720086038) (lf 14027399367) (lf 14027399367)) (node (lf 1810593) (lf 7231889366900686536718) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 1107975676205875236) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294652559497) (lf 3277175) (lf 1062957271447273522) (lf 900812294652559497)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 130852689133618) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323012656) (lf 1071950177184858132) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 8043618169236979400728) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 765700456466169864) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 693629111150739464) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8707601875600417259542) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 8043564129339985739806) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 1157562552718147598) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 1098955282677383180) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 8707628899397204787226) (lf 2105585) (lf 2105585))) (node (node (lf 6789194545579406164104) (lf 6863008546213539004462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314784459) (lf 1157562553523453978) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081577) (lf 9002893891570336563214) (lf 16712081577) (lf 16712081577)) (node (lf 3359031) (lf 9002920925262728740900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171471) (lf 3473789) (lf 1107996566926999602) (lf 1171471)) (node (lf 16174686377) (lf 9150566947541339553850) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1157540566243360838) (lf 14027399313) (lf 14027399313)) (node (lf 8389599349) (lf 1062957271447273492) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782210711) (lf 8855148809891132719132) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 141296639574028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 7748326140072920563720) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134042) (lf 891795194289471510) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8191075032088930599054) (lf 8855274911780210950174) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 108862456250388) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 1098956382188765198) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 9076680874462378754074) (lf 3178765) (lf 3178765))) (node (node (lf 59926403964965) (lf 7896125293534955274286) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 1125990077601628196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 945838390622994452) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 882796790993535014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13892968591) (lf 8043483056850111528976) (lf 8707773037675025088580) (lf 13892968591)) (node (lf 134153036562613) (lf 8043744299713359953998) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158293) (lf 1157562556744679498) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 1107996566926999572) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50031738724379) (lf 9371765730346996776988) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 1157555955514064908) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1125974681821003784) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 8707773012386257649686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3557138469) (lf 9371927861033094037534) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 765700457405693974) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 7231817309306648477710) (lf 778329) (lf 778329)) (node (lf 3490073) (lf 9002758795676143108132) (lf 3490073) (lf 3490073))) (node (node (lf 130304007577765) (lf 9298239972726016966702) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1157559255793827878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 1098962979258581012) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359055) (lf 909820588183666730) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 22541666230281) (lf 3260783) (lf 8707809052178392956970) (lf 22541666230281)) (node (lf 131403384971431) (lf 8855364996966898057270) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439694991) (lf 107760797122610) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735759) (lf 945847186716147732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 221205) (lf 6862891440528599253016) (lf 9003083094431732973676) (lf 221205)) (node (lf 9076653869361651826838) (lf 9372081028500401651824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1108019659557224564) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117028513516011702) (lf 7231817313704694988822) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 51131384569883) (lf 9372026939125384740892) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228309023) (lf 891801246435426318) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 9224065668171392303116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099734106334) (lf 8707601877799440515098) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920724719606218129416) (lf 7896134299634698403884) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455598217) (lf 1157562553255018518) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 891790796242960398) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 7748515306650433257508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217707533) (lf 3449251) (lf 1126007667169984562) (lf 42334217707533)) (node (lf 7583703085) (lf 8855355991966666555450) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 141303753916466) (lf 5436448785) (lf 5436448785)) (node (lf 16175194289) (lf 107756703334420) (lf 16175194289) (lf 16175194289))) (node (node (lf 3691192343) (lf 6198817663272125448220) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 1157533965012746248) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 74770146295816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 9224110709665224228886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696838159) (lf 6863008537417445982238) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 141297579147284) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 8707809035685718540300) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 909811792090644506) (lf 3318163) (lf 3318163))) (node (node (lf 163831125229611) (lf 8043600166933097791534) (lf 163831125229611) (lf 163831125229611)) (node (lf 128656686547147) (lf 1157518573728776228) (lf 128656686547147) (lf 128656686547147)) (node (lf 16644964520) (lf 9002920913168100835342) (lf 16644964520) (lf 16644964520)) (node (lf 3473723) (lf 8781596025174830497828) (lf 3473723) (lf 3473723)))) (node (node (node (lf 43433863667727) (lf 3383707) (lf 1098993765584617522) (lf 43433863667727)) (node (lf 1378133375436881971) (lf 9372026955618059157562) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 1157559257941311558) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566517) (lf 1126007667169984532) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210772) (lf 6862945485923151052828) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610987) (lf 1157516373094875148) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 747672308289945608) (lf 16711885013) (lf 16711885013)) (node (lf 9298289549712696230074) (lf 1071939182068645910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 8043681222930297585694) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 141301337702420) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 6051207674188580175886) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 8781596019677272358938) (lf 3244303) (lf 3244303))) (node (node (lf 90671650296583557193433100) (lf 8043708253324154880046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849541) (lf 91270270042150) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 1107967979624251412) (lf 7584194637) (lf 7584194637)) (node (lf 3293511) (lf 1062940778772709414) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 8781713136357328388164) (lf 9346855575561)) (node (lf 1499191) (lf 9371909873022863589454) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1098993768604794962) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1098993765584617492) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 7896044218846057807900) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1125988426924900364) (lf 8389107741) (lf 8389107741)) (node (lf 104576584816600607743361050) (lf 675616911396077580) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139104664527069) (lf 8707809041183276679190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12080971941) (lf 8043618178033072422952) (lf 12080971941) (lf 12080971941)) (node (lf 118211393167559) (lf 1157532866440626198) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 6125057700878335901710) (lf 729169) (lf 729169)) (node (lf 3440925) (lf 7305676355290286866468) (lf 3440925) (lf 3440925))) (node (node (lf 6936768500368374268044) (lf 9372080992216517935150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 141298653085738) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 765702099425329172) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3539285) (lf 1098971775351799850) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1237129) (lf 3539291) (lf 7748515309948968140842) (lf 1237129)) (node (lf 8707709976289488437388) (lf 9371864822732938641460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 1157540564364312618) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 945846087204503572) (lf 1957999) (lf 1957999))) (node (node (lf 82208726765350394861289480) (lf 8855220860888101011472) (lf 9002956972751445442630) (lf 82208726765350394861289480)) (node (lf 65424633159703) (lf 9372062995410194464846) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 1157555961956515948) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 1108015258624950292) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 102265185861787) (lf 9371783744745506291740) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685058221) (lf 725164211931660302) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 882782497342128140) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872510601273245884) (lf 9076861016248450646038) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 161631833489447) (lf 8855220876281263800364) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 945844442500841494) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 7748371179367729233934) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 882795691481907236) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989886728962057) (lf 3408241) (lf 9076861027243566923818) (lf 1188989886728962057)) (node (lf 131404458745999) (lf 9371900852629469298742) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 141300800766002) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144046262788374702) (lf 1125991174495322132) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 679959) (lf 8043492068447412797464) (lf 679959) (lf 679959)) (node (lf 3825639449) (lf 137449759055994) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1157562559697469558) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710125068344) (lf 6125057705276382412822) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121506572230797) (lf 7527046288075924013086) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1157540562485264398) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 7748398199865981878284) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 747682203894595610) (lf 1056895) (lf 1056895))) (node (node (lf 12416524455) (lf 9298122878036193493036) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 141297579343898) (lf 1663051) (lf 1663051)) (node (lf 958573) (lf 1098956382189010958) (lf 958573) (lf 958573)) (node (lf 3391789) (lf 9224254832549881741348) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 1098987168514752562) (lf 112711552966797)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1157554859760517188) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 130849266090004) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838725143) (lf 6862900449926877265948) (lf 5838725143) (lf 5838725143)) (node (lf 34638576115755) (lf 1157559253780561928) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 1062924286098046984) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 8707610882799672016918) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 86441664369572614550765582) (lf 9371765731446508404766) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 93469293232148) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 78068681179150) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 1107970178647736346) (lf 3514795) (lf 3514795))) (node (node (lf 128654538801323) (lf 7600896323561772761134) (lf 128654538801323) (lf 128654538801323)) (node (lf 51132458688581) (lf 909817295487451172) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 738672804676943892) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 9224434976534976888868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10671497359) (lf 3539327) (lf 1126029657402867762) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 8855365009061525962828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119861130461395) (lf 1157554860163170378) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664576181) (lf 1098987168514752532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878685320454280) (lf 6715398554930970476572) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9224227824150619963546) (lf 1157532865769537548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 891787497708077064) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 7748515298953851863062) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319071) (lf 8855364983772758523934) (lf 1319071) (lf 1319071)) (node (lf 5704884293) (lf 141303619682324) (lf 5704884293) (lf 5704884293)) (node (lf 17114587351) (lf 8707538820807587446798) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 6272640672762163413028) (lf 3440913) (lf 3440913))) (node (node (lf 103915460059301) (lf 8855392014166615818286) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 1157533967026012198) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 84665750994964) (lf 8389501005) (lf 8389501005)) (node (lf 3244363) (lf 7305793449980110340134) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1368207) (lf 3440993) (lf 9076680883258471776298) (lf 1368207)) (node (lf 34637770743823) (lf 8043618185729653817398) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 1157555957527330858) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 1107975676205760532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 8043618164838932889616) (lf 9224434995226674561094) (lf 79724190736521)) (node (lf 135802505322663) (lf 9371927891819419615318) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716114) (lf 1126029660020228204) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 1126030756914511892) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250970779) (lf 8043708243428550230044) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091053) (lf 1157516373229092878) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1062926485121302540) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243663423) (lf 9224470997635414523926) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12282306727) (lf 9371765739143089799212) (lf 12282306727) (lf 12282306727)) (node (lf 119310502125765) (lf 1071945232067444758) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 747675606824828942) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 1062939679261081636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490266249) (lf 3506545) (lf 891820483057057842) (lf 13490266249)) (node (lf 8781505959783715651726) (lf 9371909859828724056118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 141301337702450) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 909820588183601172) (lf 1974385) (lf 1974385))) (node (node (lf 1946361877) (lf 7896026202248525037592) (lf 1946361877) (lf 1946361877)) (node (lf 8120639513) (lf 141296371138568) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 6051171642093026263048) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130745) (lf 7305649325995941199894) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 6715398556030482104350) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1157559254183215118) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 945832893065084940) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 765696602404110362) (lf 2105599) (lf 2105599))) (node (node (lf 11342749833) (lf 9372026947921477763116) (lf 11342749833) (lf 11342749833)) (node (lf 181425459019851) (lf 1071945232335880218) (lf 181425459019851) (lf 181425459019851)) (node (lf 958501) (lf 7748515294555805351950) (lf 958501) (lf 958501)) (node (lf 3277107) (lf 8781541981979301953572) (lf 3277107) (lf 3277107)))) (node (node (node (lf 918828892453732493) (lf 3391869) (lf 1062960569982206002) (lf 918828892453732493)) (node (lf 11879686289) (lf 9298122885732774887482) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1157562556342026308) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 891820483057057812) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 7822131141761518780444) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949035) (lf 725157614727577612) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901705) (lf 1125974681820758024) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791643) (lf 8707628897198181531670) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 105014032031887) (lf 7822257243650597011486) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 17247387668) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 945833992576466958) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 8707745992987516633114) (lf 3211529) (lf 3211529))) (node (node (lf 59926672416811) (lf 9297996778346138517550) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132458688525) (lf 1157555957124677668) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 882787994900283412) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 9224480012531250675748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 113811198713999) (lf 6420169578360718196752) (lf 7453376426261984362564) (lf 113811198713999)) (node (lf 134702859460773) (lf 9372026965513663807564) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1157559258209747018) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 1062960569982205972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 1157540562351046668) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1071931485487251464) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658419804) (lf 9076680872263355498518) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 13691846853) (lf 1157515274254319638) (lf 13691846853) (lf 13691846853)) (node (lf 17114587295) (lf 9224047654872394416142) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 7453232293481722200100) (lf 3408153) (lf 3408153))) (node (node (lf 130304812884139) (lf 8855419035764380090414) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 1157554857747251238) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 945840589646282772) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391821) (lf 8707755006783841157158) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1630375) (lf 3539297) (lf 9002902914162754109482) (lf 1630375)) (node (lf 131403519221931) (lf 9371864823832450269238) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717255) (lf 1157562554597195818) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735787) (lf 882796790993436692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 9372026932528314974224) (lf 9003074068540780544074) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 9298239996915272777818) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 1157560360137310318) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 6125012669280108625942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 9150566931048665137180) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 141296774037518) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 1125976880844013580) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 7231862351899992031258) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 22542605918217) (lf 9371783753541599313964) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 1107974029086474262) (lf 14564270279) (lf 14564270279)) (node (lf 1777873) (lf 8707628892800135020558) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 1125990074983792676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3375481) (lf 1071964470836232242) (lf 1155085)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 141303216980018) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 1098971775351734292) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801155093) (lf 9371864807339775852568) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1157518571849728008) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 738665108095533064) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 8781388851895389683734) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 8855220868584682405918) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 88520752545812) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1125976880844259340) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 9002776804577094483994) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 7600878309163263246382) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 747687708901818404) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 8707754993589701623822) (lf 16174882985) (lf 16174882985)) (node (lf 3506487) (lf 9076707901557701165092) (lf 3506487) (lf 3506487)))) (node (node (node (lf 25840603766799) (lf 3506557) (lf 1126010965704917042) (lf 25840603766799)) (node (lf 16174686353) (lf 9298140900131284402234) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 1157554859894734918) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 1071964470836232212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 9150296715071022415900) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 1157507577001721868) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 6125057697579801018376) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134010) (lf 909809593067388950) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104918) (lf 9150422816960100646942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 141300532297748) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 1107963581577723918) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 9224254827052323602458) (lf 3293453) (lf 3293453))) (node (node (lf 33538124898317) (lf 9371864819434403758126) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 1157562554194542628) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 1062931982679457812) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 891803990382493734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113811198828687) (lf 6862900443329807499280) (lf 9002920942854914785348) (lf 113811198828687)) (node (lf 134152768102564) (lf 8855401038958056620110) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135043605) (lf 1062964971585765458) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004367540) (lf 1126010965704917012) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3959676955) (lf 7527109337371195686940) (lf 3959676955) (lf 3959676955)) (node (lf 8389107765) (lf 1098966829160628236) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 8707754990291166740488) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 9002920917566147346454) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 179225630408775) (lf 1157518572789252118) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 7748326143371455447054) (lf 778321) (lf 778321)) (node (lf 3522841) (lf 9224119724561060380708) (lf 3522841) (lf 3522841))) (node (node (lf 103915460010125) (lf 9372026949020989390894) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 1157560355305472038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 1107970178647539732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293523) (lf 945849385739501610) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 40133852274697) (lf 3285391) (lf 8781596028473365381162) (lf 40133852274697)) (node (lf 105015105904783) (lf 9150512902146787754038) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 141300398063666) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 1062940778772611092) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 417813) (lf 8043483061248158040088) (lf 9076870070726705397868) (lf 417813)) (node (lf 1107989974220062870) (lf 9372081032898448162936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151126) (lf 1157560360539963508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050661371592886) (lf 7748326147769501958166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237020685) (lf 9372080982320913285148) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 1157533965415399438) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 738667308058443788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 8781388854094412939290) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121824421) (lf 8855364991469339918380) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 747686059164614682) (lf 14564270277) (lf 14564270277)) (node (lf 1712289) (lf 909805195020877838) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 8707745998485074772004) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42334217805837) (lf 3473785) (lf 909835981346619442) (lf 42334217805837)) (node (lf 3288670225) (lf 9298077849736501100602) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 137449758998578) (lf 7583965257) (lf 7583965257)) (node (lf 16175177937) (lf 108856349179924) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238650343447) (lf 6346391615862070296604) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 909815644542287880) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 882780298318872584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702428837122097210) (lf 6272640665065582018582) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52228882882575) (lf 7896026205547059920926) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 90170758299668) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 675618010907705358) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 945840589646479386) (lf 3350935) (lf 3350935))) (node (node (lf 102816082665643) (lf 8855256906177794457646) (lf 102816082665643) (lf 102816082665643)) (node (lf 128657491853515) (lf 90170758414372) (lf 128657491853515) (lf 128657491853515)) (node (lf 16107765928) (lf 8707809036785230168078) (lf 16107765928) (lf 16107765928)) (node (lf 3350935) (lf 9002956954059747770404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1215997190170869775) (lf 3408255) (lf 1108000964973576242) (lf 1215997190170869775)) (node (lf 1482805) (lf 9298276008120105762874) (lf 1482805) (lf 1482805)) (node (lf 133605092925651) (lf 1157560357452955718) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 909835981346619412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210760) (lf 8043537106642709839900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 765700456734605324) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368537) (lf 8707610875103090622472) (lf 14564368537) (lf 14564368537)) (node (lf 9372076526007534436538) (lf 1098960780235522070) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270367) (lf 7600977379558972555294) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 129753177489428) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 6272568603073497448462) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 9002956948562189631514) (lf 3293455) (lf 3293455))) (node (node (lf 90673421238059478307651596) (lf 8855364992568851546158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 141298384650278) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194605) (lf 1125982378402168852) (lf 7584194605) (lf 7584194605)) (node (lf 3342663) (lf 1071947978161668134) (lf 3342663) (lf 3342663)))) (node (node (node (lf 26939175854093) (lf 7527046280379342618640) (lf 9003074065242245660740) (lf 26939175854093)) (node (lf 34638307680295) (lf 9298140911126400680014) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771155) (lf 1157559258746617938) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 1108000964973576212) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 88520215658510) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 693631310173995020) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527037) (lf 8781596017478249103382) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12081004709) (lf 9372026945722454507560) (lf 12081004709) (lf 12081004709)) (node (lf 13893181639) (lf 891801246972297238) (lf 13893181639) (lf 13893181639)) (node (lf 1056857) (lf 738668407570071566) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 7453250307880231714852) (lf 3490077) (lf 3490077))) (node (node (lf 8707709976289488486564) (lf 9371765743541136310324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556295) (lf 891806195512819754) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399415980) (lf 90163309215764) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359063) (lf 1107978974740758570) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1368201) (lf 3318163) (lf 8707746001783609655338) (lf 1368201)) (node (lf 1433647) (lf 9150512901047276126260) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1062942981353209898) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 1062939679260966932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072140) (lf 7896026197850478526480) (lf 8781713137456840015942) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 9372081009808703979598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1099008062255956076) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 1126029657402867732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119857371906203) (lf 8043681221830785957916) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058205) (lf 738678859104550926) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 891789696731086860) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 9224434968838395494422) (lf 2089087) (lf 2089087))) (node (node (lf 161631833538599) (lf 9297942734051098345516) (lf 161631833538599) (lf 161631833538599)) (node (lf 40136939708425) (lf 1157540563022135318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 8707601871202370748430) (lf 1827025) (lf 1827025)) (node (lf 3162407) (lf 891802890870865956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342585993) (lf 3441009) (lf 9224434979833511772202) (lf 11342585993)) (node (lf 7010555477762724118670) (lf 8855401025763917086774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297862) (lf 115454224252961) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913600174) (lf 93461844148244) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 417819) (lf 7895981166252251250712) (lf 417819) (lf 417819)) (node (lf 8120639541) (lf 725156514947497992) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 630578715964833800) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 6272631657866327261206) (lf 16712130805) (lf 16712130805))) (node (node (lf 990879889489084556) (lf 7600833264370896437278) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325087) (lf 1157554856136638478) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 882782497342373900) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 7231871359099246788634) (lf 1056893) (lf 1056893))) (node (node (lf 11342766217) (lf 9371909854331165917228) (lf 11342766217) (lf 11342766217)) (node (lf 50033081294923) (lf 891801247240732698) (lf 50033081294923) (lf 50033081294923)) (node (lf 892997) (lf 1107963581577969678) (lf 892997) (lf 892997)) (node (lf 3457325) (lf 7453376408669798318116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 94568470151309) (lf 3277179) (lf 1107994367903711282) (lf 94568470151309)) (node (lf 11879702673) (lf 9371873833230728282170) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1157555959272161348) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 134148203626516) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 7379409283991684235292) (lf 5838921751) (lf 5838921751)) (node (lf 67624193450035) (lf 1107974028146950152) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 1071931485487005704) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 765694403380854806) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 87421577519247) (lf 7379535385880762466334) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564833) (lf 3355713556) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 882783596853755918) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 1125984577425653786) (lf 3547567) (lf 3547567))) (node (node (lf 128655344107691) (lf 7896044228741662457902) (lf 128655344107691) (lf 128655344107691)) (node (lf 59928551710789) (lf 1157536165915082788) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 747680004065902612) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 9003083054849314373668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11745239183) (lf 6420151563962208682000) (lf 1099009158747635762) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 9298086866831360507980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133055269994707) (lf 1071967772794011722) (lf 133055269994707) (lf 133055269994707)) (node (lf 134706483601589) (lf 1107994367903711252) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 7600842270470639566876) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 891801246301208588) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 67626206978075) (lf 909801896485994504) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 8707745990788493377558) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319069) (lf 9371873817837565493278) (lf 1319069) (lf 1319069)) (node (lf 1459212463857270853) (lf 137449758998548) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 8781325797102559870990) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 747687701452734500) (lf 3457297) (lf 3457297))) (node (node (lf 95119232770189) (lf 9371900848231422787630) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 909818394999078950) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 882790193923571732) (lf 8389500973) (lf 8389500973)) (node (lf 3260747) (lf 8707745999584586399782) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1630351) (lf 3473761) (lf 9224254835848416624682) (lf 1630351)) (node (lf 61026049810447) (lf 9297996782744185028662) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967751) (lf 1098971778372239402) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253550) (lf 1125990074983677972) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 114908697059469) (lf 8043681215233716191248) (lf 9003083073541012045894) (lf 114908697059469)) (node (lf 135802505322647) (lf 9150666042126304673878) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269854716100) (lf 1157562559026380908) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775308983) (lf 1108019656671526932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 765700456868823054) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 1071933684510261260) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 6125057707475405668378) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282355879) (lf 8043618180232095678508) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1157555956185153558) (lf 13490512069) (lf 13490512069)) (node (lf 1810641) (lf 7231871352502177021966) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 1071946878650040356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3539313) (lf 909834881834975282) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 9150666024534118629430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 129753177489458) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323242032) (lf 945849385739436052) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 3556974613) (lf 8855256894083166552088) (lf 3556974613) (lf 3556974613)) (node (lf 12416639157) (lf 738678858701897736) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 639585917232857096) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114393) (lf 7453223278585886048278) (lf 16712114393) (lf 16712114393))) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 1157560353694859278) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1062926485121548300) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7231889373497756303386) (lf 2105597) (lf 2105597))) (node (node (lf 11879653513) (lf 9372080991117006307372) (lf 11879653513) (lf 11879653513)) (node (lf 120410416455883) (lf 1157555956453589018) (lf 120410416455883) (lf 120410416455883)) (node (lf 565285) (lf 8707745986390446866446) (lf 565285) (lf 565285)) (node (lf 3391797) (lf 9002902910864219226148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112161730035853) (lf 3416479) (lf 1071967769371164722) (lf 112161730035853)) (node (lf 16174686381) (lf 9371909862027747311674) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 909835987185123398) (lf 14027432081) (lf 14027432081)) (node (lf 1126035163149394130) (lf 909834881834975252) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118209782161559) (lf 7895918118056491204636) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924949019) (lf 1157503178955145228) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 675614714251886600) (lf 5973286937) (lf 5973286937)) (node (lf 138005018534075) (lf 9002776802378071228438) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122608365592731) (lf 7896044219945569435678) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548449) (lf 107762944606228) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 1062927584632930318) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 8781532969282489057306) (lf 3293449) (lf 3293449))) (node (node (lf 33538124898341) (lf 9371783754641110941742) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 1157559255659610148) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 891795194289242132) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 765703199473877030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11745353871) (lf 6862891436130552741904) (lf 8707755023276515573828) (lf 11745353871)) (node (lf 103366442524836) (lf 9372062994310682837068) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135158341) (lf 1107996569813041226) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 1071967769371164692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3959660571) (lf 6863008536317934354460) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1157554856002420748) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 1098953083654127624) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658419772) (lf 9224254824853300346902) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3020234789) (lf 9150566932148176764958) (lf 3020234789) (lf 3020234789)) (node (lf 14228717765) (lf 747686058896179222) (lf 14228717765) (lf 14228717765)) (node (lf 9371950412022486253726) (lf 6051225688587089690638) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424537) (lf 7748380198661611896868) (lf 3424537) (lf 3424537))) (node (node (lf 130303739125901) (lf 9150566940944269787182) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 1071947981584711718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 1062934181702746132) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 882798990016790570) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 891803995751956616) (lf 3211631) (lf 8707773023381373927466) (lf 891803995751956616)) (node (lf 131403519221927) (lf 7896134305132256542774) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 107756703334433) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 891803990382395412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 9076861044835752968266) (lf 7674638256168252833928)) (node (lf 1107989974287310998) (lf 9372026973210245202010) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 1126030759531855982) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371822294) (lf 6272586621870053474326) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 882794047180668942) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 675616913275142156) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889967) (lf 7305649328194964455450) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 31338833174537) (lf 7600977387255553949740) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 1157560354231730198) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 9002776797980024717326) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 7305793448880598712356) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 1098986069003108402) (lf 24740957921293)) (node (lf 3288703017) (lf 8043681238323460374586) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 134151224066098) (lf 5436465169) (lf 5436465169)) (node (lf 16175194349) (lf 1107978974740693012) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 9372026936926361485336) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 88519813251080) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 747672307484491784) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979451) (lf 9002749780780306956310) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 141297310679060) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 7748515293456293724172) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 882790193923768346) (lf 3219847) (lf 3219847))) (node (node (lf 163830319906859) (lf 7822239238048180518958) (lf 163830319906859) (lf 163830319906859)) (node (lf 1053962173398221003) (lf 1157516374705487908) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 9002902898769591320590) (lf 16711753897) (lf 16711753897)) (node (lf 3522871) (lf 9224281854147646013476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 43432789811215) (lf 3539325) (lf 1062964968028782642) (lf 43432789811215)) (node (lf 3691421747) (lf 9371927876426256826426) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1071965573770756166) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1098986069003108372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419859607) (lf 9297870667660967264284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001394393259) (lf 1157515273583230988) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885015) (lf 738665109035188232) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 945838390623223830) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 8191210140627843104910) (lf 9297996769550045495326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 111061479538708) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 1125977980355641358) (lf 6375989279) (lf 6375989279)) (node (lf 3326221) (lf 7748524308352129875994) (lf 3326221) (lf 3326221))) (node (node (lf 59926403964941) (lf 7822347324439237607470) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 765703206922960934) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1071939182068416532) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 909818389160411174) (lf 3227975) (lf 3227975)))) (node (node (node (lf 927837191354318991) (lf 7600770206279531741200) (lf 8707809066472044118084) (lf 927837191354318991)) (node (lf 134153036538020) (lf 9150548944137946316878) (lf 134153036538020) (lf 134153036538020)) (node (lf 102762974726248130400632852) (lf 1157554860700041298) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 1062964968028782612) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6107160603) (lf 7600896313666168111132) (lf 6107160603) (lf 6107160603)) (node (lf 4094009373) (lf 1157559254048997388) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 8707809033486695284744) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245805) (lf 9076707893861119770646) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98967590600869) (lf 9372080983420424912926) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167279687) (lf 88520752775190) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 8707556835206096961550) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 765702099962249252) (lf 3375389) (lf 3375389))) (node (node (lf 130304812884133) (lf 9298276001523035996206) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 1157562554328760358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1125984577425457172) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 1062942977795964970) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 40134926016521) (lf 3309935) (lf 9002956957358282653738) (lf 40134926016521)) (node (lf 131404458746027) (lf 9298086854736732602422) (lf 131404458746027) (lf 131404458746027)) (node (lf 131406606491847) (lf 108862456250418) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191861423) (lf 1071947978161569812) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 679957) (lf 6420178589958019465240) (lf 9224444023316650246252) (lf 679957)) (node (lf 3825655849) (lf 88520216551438) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038389123694614) (lf 1126034058066739316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144050111280234678) (lf 8707556839604143472662) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 85837127663781805736280084) (lf 6862945487022662680606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 909815644944941070) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 7748371178268217606156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 9002749782979330211866) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168335525) (lf 9371873825534146887724) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 1157516374034399258) (lf 13490495625) (lf 13490495625)) (node (lf 9445732885817342951584) (lf 945833992576712718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 8781532974780047196196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1207006484530069517) (lf 3506553) (lf 945864778902454322) (lf 1207006484530069517)) (node (lf 7583703081) (lf 9371864826031473524794) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 141304022384690) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 111055640870932) (lf 16175177905) (lf 16175177905))) (node (node (lf 47830836387863) (lf 6420178592157042720796) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 1157540562082611208) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 891787497707831304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936633724986) (lf 747680004871340054) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664234464075638292494) (lf 8043600158137004769310) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 96718788214909369626001440) (lf 141298250317844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 738668406630416398) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 1062934181702942746) (lf 3416479) (lf 3416479))) (node (node (lf 129205167038635) (lf 9150404811357684154414) (lf 129205167038635) (lf 129205167038635)) (node (lf 128657491869899) (lf 1157532867380150308) (lf 128657491869899) (lf 128657491869899)) (node (lf 16644636840) (lf 8781713106670514438158) (lf 16644636840) (lf 16644636840)) (node (lf 3375425) (lf 9076743930354720194596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1216014782356914191) (lf 3441023) (lf 1071986461069115442) (lf 1216014782356914191)) (node (lf 29140480991253) (lf 9372062984415078187066) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361361107) (lf 1157562556476244038) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 945864778902454292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84628054252200188107194376) (lf 6862963500321660567580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855787295844155546) (lf 1157518572118163468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885001) (lf 765686706799460360) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 1107967979624480790) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 8043699237328807100446) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 141303082745876) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 675618012786769934) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 9224317877447106904090) (lf 3326223) (lf 3326223))) (node (node (lf 90673421238059478307602444) (lf 9150512897748741242926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 882796797234806822) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 738675003700232212) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 1098969576328544294) (lf 3424585) (lf 3424585)))) (node (node (node (lf 26939175854089) (lf 7895981161854204739600) (lf 9076861041537218084932) (lf 26939175854089)) (node (lf 30239992635415) (lf 9371927887421373104206) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1157560358258262098) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 1126015363751493652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194837147) (lf 8855274910680699322396) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 141296773791758) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 747674506507747340) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 9076743922658138800150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1157533965952270358) (lf 14430052551) (lf 14430052551)) (node (lf 729121) (lf 7231862345302922264590) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 7748398213060121411620) (lf 3359007) (lf 3359007))) (node (node (lf 8707655931444491223180) (lf 7822257255745224917044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 1157533967294447658) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218401956012) (lf 882795691481792532) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3424599) (lf 1125993373518676010) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1630345) (lf 3375457) (lf 8781532978078582079530) (lf 1630345)) (node (lf 25841409253391) (lf 9372026952319524274228) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 1157554858015686698) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 1071946878649925652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849072136) (lf 9150404794865009737744) (lf 9003074066341757288518) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 9372026969911710318676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1157559260491448428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538391) (lf 1099009158747635732) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952629915) (lf 8043699236229295472668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091061) (lf 1157515273717448718) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 909804095509004300) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 9003083047152732979222) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100617059377319) (lf 9371729710346070769708) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039078920) (lf 1062938032812687382) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 9002749776382260445198) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 909817289648783396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490069641) (lf 3457393) (lf 9003083058147849257002) (lf 13490069641)) (node (lf 8781505959783715651750) (lf 9150548930943806783542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191291231262545068174) (lf 115459526115378) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788145326) (lf 882798990016725012) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 679963) (lf 6715398552731947221016) (lf 679963) (lf 679963)) (node (lf 3825541145) (lf 1157502079175065608) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 630578717978099720) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554777) (lf 738672805616582678) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224602) (lf 7895981169550786134046) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 1071945231530573838) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 891789696731332620) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 7748380193164053757978) (lf 1056889) (lf 1056889))) (node (node (lf 11879653541) (lf 9298140892434703007788) (lf 11879653541) (lf 11879653541)) (node (lf 181424653697099) (lf 1157533966220705818) (lf 181424653697099) (lf 181424653697099)) (node (lf 892965) (lf 1125977980355887118) (lf 892965) (lf 892965)) (node (lf 3506477) (lf 7748524313849688014884) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112160656195725) (lf 3309947) (lf 1126008766681628722) (lf 112160656195725)) (node (lf 16174686383) (lf 8043735281518988918842) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 1157559257807093828) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 135247849472020) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447049751) (lf 7526983236581629083676) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 1125988426656464904) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 1098953083653881864) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 7231889371298733047830) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031895) (lf 7527109338470707314718) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105535) (lf 10804936724) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 891790796242714638) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 7305793443383040573466) (lf 3383707) (lf 3383707))) (node (node (lf 128655344124075) (lf 8043618181331607306286) (lf 128655344124075) (lf 128655344124075)) (node (lf 42336231399437) (lf 1157554857613033508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 765694402843820052) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 9076897052742051069988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13892722831) (lf 7600743184681767469072) (lf 1108019656671526962) (lf 13892722831)) (node (lf 93091568025198314593222676) (lf 9371873843126332932172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133055538430163) (lf 1157555959674814538) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028053) (lf 1126008766681628692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080612379) (lf 8043564128240474112028) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998013082) (lf 1157533965281181708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909905947) (lf 945830694041829384) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727731888189) (lf 8781532967083465801750) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1319065) (lf 8043735266125826129950) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 141304022384660) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 9002686725987477143566) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 7231871364596804927524) (lf 3490065) (lf 3490065))) (node (node (lf 130303739125925) (lf 9150548926545760272430) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1157536166049300518) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 891797393312530452) (lf 7315497005) (lf 7315497005)) (node (lf 3293515) (lf 8781532975879558823974) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1368215) (lf 3490145) (lf 7748524317148222898218) (lf 1368215)) (node (lf 61026049777679) (lf 9371783759039157452854) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1157559256062263338) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648379043718479918) (lf 765703198936973332) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674566190327676371080) (lf 9371864802941729341456) (lf 8707809069770579001418) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 9372026971011221946454) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1099009161767583854) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1126034055449444372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 1157518572252381198) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 1098955282677137420) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747966) (lf 6272631660065350516762) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 100067236446375) (lf 8855274919476792344620) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 1098966829831716886) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 765690005334343694) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 1098968476816916516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 945863679390810162) (lf 110512261243017)) (node (lf 8781505959233624260750) (lf 9372026953419035902006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 141303082745906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 1062942977795899412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 29139004497941) (lf 9371765728147973521432) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 1157516372826439688) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 675614712372822024) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 7748371183765775745046) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 7600842271570151194654) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 1125988427059118094) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 1071933684510507020) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 7748398207562563272730) (lf 2105593) (lf 2105593))) (node (node (lf 12416524425) (lf 7600869301964008489006) (lf 12416524425) (lf 12416524425)) (node (lf 129206509478091) (lf 1157560354500165658) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 8781532962685419290638) (lf 16712081609) (lf 16712081609)) (node (lf 3424565) (lf 8707773020082839044132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918828892453732493) (lf 3441021) (lf 1098989367538040882) (lf 918828892453732493)) (node (lf 11879653521) (lf 8855419042361449857082) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 1157536168196784198) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 945863679390810132) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 8043492070646436053020) (lf 14429708439) (lf 14429708439)) (node (lf 67623924883483) (lf 88520081440780) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 693629112761401352) (lf 8120901657) (lf 8120901657)) (node (lf 138004481663163) (lf 882787994900512790) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7010483411371519295630) (lf 8043618172535514284062) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 141300398063636) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 1071934784021889038) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 9002893898167406329882) (lf 3326217) (lf 3326217))) (node (node (lf 24741897609229) (lf 7600977388355065577518) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1157560355171254308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 909809593067159572) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 7231889380094826070054) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13892837519) (lf 7600761199080276983824) (lf 9002902928456405270596) (lf 13892837519)) (node (lf 1098981675520925860) (lf 9372081008709192351820) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 1157560357721391178) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 1098989367538040852) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107144219) (lf 8043600157037493141532) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 1071945231396356108) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 1107960283043086344) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 9002902903167637831702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3557105701) (lf 9298140884738121613342) (lf 3557105701) (lf 3557105701)) (node (lf 14228750533) (lf 1157516373765963798) (lf 14228750533) (lf 14228750533)) (node (lf 778333) (lf 693632411296284686) (lf 778333) (lf 778333)) (node (lf 3473689) (lf 8707610890496253411364) (lf 3473689) (lf 3473689))) (node (node (lf 97318390243469) (lf 9371927869829187059758) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1157555957258895398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1071941381091704852) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490125) (lf 891806189405749290) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1122313) (lf 3244399) (lf 9002920928561263624234) (lf 1122313)) (node (lf 96218744414351) (lf 8043708257722201391158) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491851) (lf 107762944606258) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192090799) (lf 909818389160312852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 188437) (lf 5829873772398985314328) (lf 9076897073632771997770) (lf 188437)) (node (lf 1107986675685179542) (lf 9372063014101892137072) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907479) (lf 1157562559160598638) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371822262) (lf 693636809342795798) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 51129237069837) (lf 9371927859933582409756) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 1157532865903755278) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 693631311784656908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889919) (lf 7748371185964799000602) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10920724719606218145800) (lf 9371864818334892130348) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 1125988427595989014) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 882783596854001678) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 7453367401470543560740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42333143965709) (lf 3424633) (lf 1107993268392067122) (lf 42333143965709)) (node (lf 3288702993) (lf 8043699252721969889338) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 141303619682354) (lf 7583965261) (lf 7583965261)) (node (lf 16175194321) (lf 1125993373518610452) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080579607) (lf 9372080980121890029592) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 141296371384328) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 765686706262409224) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 9076536757075279380502) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431771) (lf 8043591150937750011934) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 88521021014036) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 8707754992490189996044) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 891797393312727066) (lf 3252619) (lf 3252619))) (node (node (lf 163831125213227) (lf 7896026214343152943150) (lf 163831125213227) (lf 163831125213227)) (node (lf 119860593524939) (lf 765702107411333156) (lf 119860593524939) (lf 119860593524939)) (node (lf 16644964552) (lf 8707773007988211138574) (lf 16644964552) (lf 16644964552)) (node (lf 3391803) (lf 8707809048879858073636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 43433863553039) (lf 3359103) (lf 1071972167417741362) (lf 43433863553039)) (node (lf 3959873587) (lf 9298239979323086733370) (lf 3959873587) (lf 3959873587)) (node (lf 1522266157846528083) (lf 1157555959406379078) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121131061) (lf 1107993268392067092) (lf 8121131061) (lf 8121131061))) (node (node (lf 13745439023113) (lf 9371657643955939688476) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 747686058225090572) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 9224110701968642834440) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 1062931982679687190) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 9371783745845017919518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 115459526115348) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 5682272792713718054926) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 8707809043382299934746) (lf 3211535) (lf 3211535))) (node (node (lf 59926403915789) (lf 7896134300734210031662) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1157518573862993958) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 1098960780235292692) (lf 8389533805) (lf 8389533805)) (node (lf 3260743) (lf 945847186716246054) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187857) (lf 8043492064049366286352) (lf 9002956971651933814852) (lf 1187857)) (node (lf 1098981675520925860) (lf 9298122896727891165262) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400518164) (lf 1157555960211685458) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982617780) (lf 1071972167417741332) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738740763) (lf 7822257242551085383708) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 1157560353560641548) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 639588114242846732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 9224281846451064619030) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11544101029) (lf 9371765736944066543656) (lf 11544101029) (lf 11544101029)) (node (lf 179226167328839) (lf 141297310908438) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 9002704740385986658318) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 7231889378995314442276) (lf 3391773) (lf 3391773))) (node (node (lf 130303739076749) (lf 9372062977818008420398) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 93469293297706) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 747687700647411732) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424597) (lf 1071950177184923690) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 40134926082057) (lf 3342703) (lf 8781713122063677227050) (lf 40134926082057)) (node (lf 131403384971407) (lf 9371873831031705026614) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439662223) (lf 141300532297778) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 1098969576328445972) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 221207) (lf 6862900447727854010392) (lf 9076897092324469669996) (lf 221207)) (node (lf 3825655833) (lf 10805583892) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1157562559563251828) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 9076491721079005593622) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 8043537107742221467678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 1157536164438687758) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 747674507313201164) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 9076536759274302636058) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342766245) (lf 8855401020266358947884) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 1157518573057687578) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 1062927584633176078) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 9002893903664964468772) (lf 3326251) (lf 3326251)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 1062958370958917682) (lf 95118293082253)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 1157533969039278148) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107209818288) (lf 115454224252948) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447000599) (lf 6641539521041959993372) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1157554855733985288) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 909801896485748744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140467) (lf 7231871356900223533078) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86441664369572614550798358) (lf 8855256897381701435422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 91270269943828) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 747675606019375118) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1071941381091901466) (lf 3449251) (lf 3449251))) (node (node (lf 102266259734699) (lf 9297978763947629002798) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679437) (lf 891802896977936420) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 9003074035555431710734) (lf 136355549610152) (lf 136355549610152)) (node (lf 3408193) (lf 9003074047650059616292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1216014783430656015) (lf 3473791) (lf 1099008059235991602) (lf 1216014783430656015)) (node (lf 64324987412517) (lf 9372026963314640552008) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 945866983227408458) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 1062958370958917652) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972878685320454294) (lf 8043555121041219354652) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004373065261226) (lf 88520081686540) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564270233) (lf 9002776794681489833992) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 1125982378402398230) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 9371864810638310735902) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 141303216979988) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 7231799294908138962958) (lf 14967070879) (lf 14967070879)) (node (lf 3375377) (lf 9003074042152501477402) (lf 3375377) (lf 3375377))) (node (node (lf 97318390292645) (lf 9298086850338686091310) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629963) (lf 1157532867514368038) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 747682203089190932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 1107976775717503014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 44531361882121) (lf 6715398548333900709904) (lf 9224434994127162933316) (lf 44531361882121)) (node (lf 65424633258023) (lf 9298239990318203011150) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 1126015366369067090) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 1071986461069115412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 725162012908371982) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 765688905285664780) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 8781713111068560949270) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087980348211239) (lf 7527055302971760164908) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14430101703) (lf 909815645481811990) (lf 14430101703) (lf 14430101703)) (node (lf 106390194915959185433296928) (lf 7305649321597894688782) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 8707628904894762926116) (lf 3408159) (lf 3408159))) (node (node (lf 8707709976289488486540) (lf 8043618184630142189620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 909820594022334506) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930401964) (lf 891802890870751252) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539287) (lf 7305793452179133595690) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p35679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283e86787310e5a43c42fd872b0e5e28c45198355069e0d1c8d885a10c96456c4fd865515ea46fc5074af5a1e21cc439685fb06b20d5488181ed15ea00ac8d7800b036146c632285a08ee71d143b950f1869e46e41aa872f0b3e1cb487891b0a3731cac3978a310e5a28cc32891b8a37b1714398872f0e5a16642dc85b702e6462430051b9a37205ac2ea872b0e6228bc3968a330e4200cc0fb898b04720bdc0ee87a30f4a1cf43a0882310a21bcc2bb8632a37346f42e2859f0baa1cac3978731145e1cb451987210b32163c1ad834f025223c429882f90de6212c39e8823237219bc86791890c02284c0b9843712ee08f431951bd8b3e1cac3978a310e5a28cc4fd86710caa46f48dc51c182e616e2507c2df141d46fe64f8c0f059630da8dec0330baa1cac3978a310e6228bc3968a330e4216542c791b102d607dc4c5860104720bdc0ee83eb0f4a12343a08a2310a2194c29486f2a3631cac3978a310e5a28cc1aa834f04ee27ec32a8bcd23622d8a8ddcc0715da073c5e351b996c61cac1a7858f06b604a447891b7015622ba8dbc59506b60d5406f800301c546d62c7835b069e04a28d9c12911e146c612e8c36a35f2cac395859906b60d64561809300f22222455c64b115546b66038c8304122faa8d2cc5d07f6325a39cd1a523461ce463151a38e621cb42e085f8a2fb0b7c0854739a34a468c39c51178e621cbc395917d0c41210601087850e9321043a448ab8e5a1cac368851321451ce6398872f0e560d641aa834f068e1884313859f0b82469c5c491ab18a60ff4592800b000201945f58abf0f5e22ac64486950d2e123c13c81850f1a1ce43ec837507060e141b58c42915716542c38355068e19e424c8283097e0a644558185110a006c3c7c78f222e0dd28d5c359068e004c0068224a3530b2c61751a786b20d1c007800904492d7e5af809d18ed46965af809b1865468e8cf87310e56320c8d0c5cd0c41467e398872d0b8e17e28cec72b0ace16728cdc24902e606c2470d19b05de0bac470519b91ba0bdc480518f8892463a8bbc5870e5645da8ccc3470b0e05528cbc165024d45be2bf916f101546562bf871110ae201a8c9c05700aa22728c8c6430b41463e1b383a0a31b135c2455129840e44a28bcc4430ab6461c8bc859d075a2b8e26b836e95c32b84571835ca317191c14a518986ce14ec1f751878a6614d41b74b3d967a2cec1ae5185875a109a8c1c6470d2d46064508053115145fe3df833ca2fb167c34a5179888645e42ce5169a2d20cf28bdc69b0d2e19241be84baa2f30e2c2135177884e10b42e58622a2eb171c1f951738e8a204a8b8c187052145be350916d8e7e20da8b5c84d0fe9203e3a1880f0afd1fbe1bd80148f4f14b42f481dd07a21e9c40887eea2d31ef442bc85910ad459e42687aca2cb0b347f651638b8617fa8b0c5c30bf92f465e88bd306b91ebe0b3914d0b2a0d723bcc12104ce1de441c87aea2bf191c2d0515d8ba216828adc173060609ba0a7c163029d2d062e185a0967f2cfc5a0835ca2b33fd42d18ff8a2af2fe45fb835ca2ab3f748a9c5a31fb12f565ea8bd706b945467e485a31f85453e71785a31c65439e1d390e7036d45360b380e08eaf1d5c42187e0908f2014423514b80c2452689f87d4a28f42bc3f051458ba616828a1c5cd0b4145060308789227f20bc3ac513d8ba60ef289dc5c90b411cde3ac87370f12060289cc84d0eed44de3948631226b0cf441388290f8544ce4268822a2630e341c0512f83ca01123fdc8590ff51fc641088590fe144b687383a8a2571e1c0da51298f0e1e7a53fc7310e5a1cac542860714fd449e104820f161d44961ac83470b96174c11351238b320d6c1ac8041012143de32490f6a24320143ec479f840e06e239dc73b0f3d447e1d5911da1ce06e286dd0db06e5446e39d878ea2331e3c1bb91178e761f6a88ac8430ead444e398872f0b6e16e41c1819106e60604888c7d9100a1e3285bd0b706e5443e3e98735221b1f841d5510b8e621cac31047e3905e1f8a884c5ad1799441e2458a22a1fb1cc439690fca20b0f741b751038e621cb48814a198c16181c50c47f3900a1fca881c1e70bf528b6398872f0e5628c45168605143544061c685b6a1ff08240da50fd87b617e287dc20f030943e664983fb18b543de397872b06aa0d1c34a869709660a42851d0a3174602645a547a9a15e1ea287ac27d172943ce397872d06aa0d3c878c26d0ce11d4642087508f57206c3d550ef804e024a876c68113ed43ae33f8a82a1d3168c62c4c6b8b4631aa866d0e50755432e398872d219a432a873c79d21cb20143f350e38b46303a870c3fb21bf0eac86ec37721b7430c3f050d990821f2a86bc5a518894356397872b095e1a52862c7310e5e4312869c1c9036943460c88180a19f1cc439785b6a18b43140c050cd8e621cb42f085e913e131062d28c40a19726142ee8982a193082485387878f2e1cd43c3818093df1cc439589eb13de18141d550c783a22f2a862c1910b71430e42187d28f3320bc3cc50c18e6a1e1c0c250bf8b3e42f62588468a177168c64150b998f6168c63a50b7870616da85ac209214e42ce0c290b18f2e42be4218786a15b0fec1bb50ab971a08245b950a98e621cac10c8622a14f08240dc50a5815202845f4828f1709428e04d80a51671) (ReplayFast.packedGroup 6 0x428a4a1c7310e5e16e2478c0e311651fb639587ed14061cd43968a6f0e6229ac2cc835b06b205cc0d58997012a0cec44748af8e621cbc0cf85b88fdb1cd4397872b14da1cb4537873106aa0d1c12d86550fda321c3388c2f0c8216e4644819f11131f345f547ed8e561cb453787310bae29aa3e6c2930f9709fc11e47358f961cd439687310c021cbc8e0843a8f971cd439687310c021cac3978a6d14de280c3e586550876079c8d18179033e3244607872b06b20d1c1138bf10412274a21dc72d0e6210ec30047cb8e621cbc39686710b3e17e23c2c777109a1daa39ac72f0e5629b43968a6f0f0a195439a8a028f0b1cb4398860103da00cc2ea872b14d61c842cc858706b20d1c2fc91a30b8617143c28909007e223c0b0823f087e18cc41587430ece0214028822b0856274c02b8a668f0b1cac3968a6f0e42163c2c3834f068e057429882f90de6214c3a1877b023e0394171851d147a03c4534474b8e82209a39ac72d0e6218040fb873386aa0d3c2bbc64f04ed10ee1ac834f233e07e219dc10d0392177c01a804f15d90ce60b58276847b433c19d835f0e561cc4517843b142610dc3968a330bba14b43978a310e420d541a7857700660f443f587ed0e7a1d0441188510c660ce411c823d0de6262c4bb864f0caa27ec316c17304ed15de395843b142615dc00b859906b60d6404a862d11110cee2bb80170b2a16641d0872b0e6228bc3968a330876284c2ee8577002e0cec2c3835b06b20d541a78347001a00441be81570f5e2e245158943017a22ba21dc7310e5e16e421d833b11e2321c399833b0e561cbc39685950b0e288c33786410c8a322463a873518860e3462984b9092228aa39ac46f16b91cce19d843b03220efc2bb8017070616542358367231e310c1b287cb0f9a1ccc39a87850e9615dc1c1833b0e560034009837b00422c945f58a1f00ae05fa478c72b0e5e28c43968a330b2a163c3278653144614a61b3848c887715dc00b833b0e561cc4517872d146616642ca858f0bbe46cc4c58af5111210ec1fb8033008623c45088a231586470c2944ac38aee005c395872f146216541ad8355099e46e2294c72d0e5628cc17c85310e6228bc21f823f02c21cbc518872106b614a2508c72d0e5628cc17c85310e6228bc21f823f02c21cbc518872106b6194c26385298d4620d441b873d0e7e1ddc3b1880b023e02142bf80e5026a01448cc894288771cac3988a2f0e5a28cc2ef898b236615dc00b872f14621c842ca858f06b60d541a7835f06ce288c32984c70a521a8c41a873d0fea11dc07188af016210ea316c72b0e6228bc3968a330bba0cec5768037236a23c22bbc33b0e561cbc5188731145e1cb451985990b2a163c1ad83550c5a177c2ee898b142646cc56190f107ee00cc0208043111223c40b0823f0a620be42bb87610e7a1ddc08f81211422133c45791af238f000c06f51b38e561cbc518859506b60d5415591c923712b0e395872f1462288c263872d1466194c3988a2f0c5a177450985df13160cec3908359069e1a8c41b873f0ec646cc57a8ac3111208fc33b85772382080a8d9c72b0e5e28c451184c70e5a28cc32987210d4620dc39f87630e6228bc31685dd1426177c4c5833b0b32163c8d98577073a0fda2bbc033008222240b085768c5b0cec395872f14621cc4517872d14661c8455f8395073a46cc31688250e7e20dc8e491c71446194c26386a2a38f1cac3978a3106762afc8e48395073a1cc451791b30c5a209439f87911886471c26788af005e25dc2d68198a39743643e851c985520aac4bb802f115d471e19d8abf072a0e743958731145e46cc31688250e7e20dc3978a310e4216542c791c58d46470e327848c8c5b0cec3958731145e1c842cc858f0b0e18cc3168437086610fc3018a13143e22241fb808b085946ce11e823f12ee00b444451af8b2a0d6c1aa80e2a1e30cec3958731145e1cb45198367142617741ce8abe9423039419d872b0e5e28c43988a2f0e5a28cc39085990b2a163c1ad834f091a049c32788f10d46283c08788370bbe177439f898b14261d8c1fb8041111208fc2bbc43f01110cee878872b0e5e28c4398872d0b2a163c2fc85770676131c2658a2314220d9c2445107847e10fc31950f385e61bca19dc5770e621cb487885f90bf61cac2c7835b069e43cc19d843b91e2010c094433b8baa1cac3978a310e6228bc3968a330e4216541ad83550a620be43798a0f10960cec15482ab0e7a25dc457882301c618cc017843b142143ce395872f14621cb451985950b1e193c3299106941f0be429886a30de620d42bcc84d109515de398872d21e217e42fd85d50e561cbc5188a2f14661c842c7835b069e283c4bb82a9047a470c2bc86a3106a20dc39e873f109620943198577087e1bcc44482f9008246ca2bcc57902d61cc439690f10bf21cac3978a310b2a163c26184c7099628ac5118a1108b60d9c879848c8af3470c3958731145e283c4bb823d0e5e28c415485d50e4216541ad8355235e1a8c2bc84cf0c6622bc41280e30e7e005c3c88198a3871cb4395872f1462194451951b981c622ba57ac59906b60d6457a51af8e561cc4517823d0e5e28c4154872d21e217e42fd85d50e4216641ad8359106e20ec39f8741104a1e4c3198199087e005c4448af5808202523e7c8050f9d)) (q (ReplayFast.packedGroup 6 0x2143b182c30e7e0c6417942f78e561cbc3988a97236e22d415584cf02be00cc3908355068e08c4042876305861cfc18b82f3906e08f435086790531020e133800b00a2250c3958731236e22d4449813901f61cbc54b82ab099e057c019872d15321c842ca806f00e225cc4f9831b04620b0c04280830ae610e406b803f0286463c3be8a870e8e194c41986a285871cac3978731152e0aac267815f0e5a2a6439083550ec61d9439f8741106e1f0c351833d0caa0bdc503919b1355099e3958731236e22d44498943027216542cc83a10b0e0d641aa83470f6a099c213917707ba0624112804903ca06c2133c9430e561cc4449872f152e46dc45a84cf02be00cc3968a990e422a040ec89f30c4e015c1188b291636021420083fb0eca2c7c3a083dd101a00fc296857e83b31cc43958359068e062411291a1045904e6398872b0e5e161c1ad8347002200340ab8973158616dc547837b017a2a0402a8b0081f71cac39888930e5e2a5c8db88b50556133c0af872103b203ec21c8435087a00fc5408a5f06f6099c4bd801901ba2aac3b88003000a04e2133c7310e560dec3968a990e5e2a5c2cc85950b0e00ac3da83a1231e01c41ee8a87084a194c31189fb16c50766395872f0e622a5c8db88b50556133c0af8721046208ec11b89f312f626ac0c4826701ba2aac3b88003000e04e63a18b35107a2bd433c86a081f71cac39888930e5e2a5c8db88b50556133c019872d153216542c7835906aa2f1c00b801b0032297c4bd90a90362099c4d58049008a03ec32786530a522a1a07dc34f0b1e0d6c093872d0e561cc454c82f702d61cbc54b91b7116a0aac267815f00661c843518835106e04e45a5873d0e7e25cc3d187c101f6076419e82c314b1099e00b835506b21cac398801912f642a40d8816b0e5e2a5c15584cf0e5a2a6439082f32336281c32a873504cd42a6398872b0b0e0d6c1a3800b001e062457e815713e6014c4b942f38e5a1cac3988a990b1e0d6c1aa834f05f20bcc1778919140e2964093919b01f6002c0c4897315fa014c4f94bc782be0374044876d10721d8a09cc15f106e20f439f87430ec61f043b88085067a04e406c4af58e621cac2ca858706aa0d1c25f8299151e02fc11e4ac38e621cac2cc835b06b20dfc003837d1502024c52f8893003601545544abf86fa16da3dac72b0e6216641ac835b0126224c2ca8587086a10f421c8a8114be00fc21383dd07411d163a287b490b308345f747b190b21ec2550c35b06aa165406f4a6d90221dc2535cbe317fa082462b443785f20482218c7310e5610dc2188a8094d31954879456f986e2fc41aa83470ade2e42533c5b7005616e22b7c2910add28f6398872f0e5a19bc2cf85fa94631db441c880a945f1d043b240c98b2a161c1ad8355068e03248a6800102ad200e3a2880282831df40a04a2b9042288e42c877c91e31cbc39588f0943f2e246178355068e0a5464482810479284e397872b0d2d280e397872b06aa0d1c14882930c8223c625b86948f431cc4396872b0f4223c454c49fb8b3e19ba444cc2f19120d541a3888893a70254449499798920f14637495f8e5e1cb43958a9b0cfe2a42484c57f0d4645b440548f18bc226b2459c9f90c122a123d0c7310e561e82447c35906aa0d3c1a38005001e1eba3f6cc3921ea2fca3d6c7310e5e16fa3d0c5dd0bd226aa3bcc7310e5e16642ca83a10b6d1da617081c68e6b1a8c3d6884d106900fe398872b14d61cb453785d70e6a30bc01f8bc70e561da4501825d16b91da61aa834f04d91d861ce836a834b1cc439781a50b710cee01f87350e621cac535872d14de0d3c1ac8203132e098c447833b236a24222b7c27d0479098e1ac859906b6025411cc001012107763a28768807f250c3978731007e16da09ec72f0e5a16542c786710cee191424440fd8472177c17b81dd0c6644cc3d1403f8fda00cc0b5872b0e5a29bc3988a6b007e005c016888f02c208fc21f80890ec21cf43d180fd140605cc4cb85df05ee077207ec72b007e00bc459802d111e1cbc536872d14de195407e403f8fda1cd4395872f14da1cb4537873114d616642ca835b06b20d5401f8655140605cc4cb85df157e038c5ae88b301ae01245c48009012500fe3f6803302d61cbc3958a6d0e5a29bc2ca835b06aa098c447803f1212013429882f902e6280c152813d015e23c209ec15d0ef100fe2cc835906b6024c02887ed006605ac39a872b0e5a29bc3988a6b0e4216542c78355069e00fc4cb82390bbe0bdc5508abf03ba1e843d287470e821df442880e316ba049c37988b301ae03942b78b89027a05144af42638fda01dc13181730091098e395859506b60d5450188f101fb1cbc3958a6d054a1cb453782f30e6229ac11f816100ee1fb40b587210b1e0d6c1a784cf13f602bc484812700920794509873d0f5a212c13180fd058b0cf43e0873f106e1a8a07ec72b0e5a29bc39089d312be03ec07e8a3d14d20b1429186ee93a71cac1aa834706360c644e9823d0312469c1484a138e5e1cac53682a514231c8441a86a293f71cbc3958a6d099e0a943968a6f05e61cc4535843f047e05843f6803302d61c842c3835b068e099c3d6873d0ec21dac3df808501b20cf402880b50272055c4af498b8b9a42a23f6c72b0b1e0d6c1a789430fda04a4484497785b6) (ReplayFast.packedGroup 6 0x9c05a80830e621cac2ca835b06aa037c568807b11690f4601380b50e621cac2ca835b06aa0d3c06f88b5015e02c45038a8704e219942d0407d89c6009c05a872d0e561cc42ca858706b60d541a385cf0da2191c3258295097a08f454780bf019500ee01380b50e621cb4395858706b60d541a3815312e600ec54a80eb071e22d405d823d00fa2ec42e7918b0da101f6396872b0e622a641a783470d621adc1708a5880f71cac3978731152e0aac267872d15320be4298815d01061c842cc835b06b204743bb873d0ed6202406e857f002e01fc4e9403b804e02d439587310b2a0d6c1aa80cb00f61cac39883470b0e009c05a835b02a625cc39685950b1e02f405d8a8f047a00ec1e88a8708b2146c25e85cf0d221b4a01dc72b0e6201ec03e803b150e0f460588b3880f71cac39883470b0e009c05a835b02a625cc0748a5900fa01ea1c7c027016a2a82066c03b0197037c45a403b8e561cc41a38587004e02d41ad815312e6165405e80bb151e08f422c803b097901f61a783470ba6173c171407b8e561cc41a38587004e02d41ad815312e6009c096808300f62b340878afc80f702d4398872b06b20d541a783470002003400587af116a02f405d8af5151e08f401dc6910b41009e396872b0e622a6417c85310e5e2a5c3908355069e01ec39e884b004e00ec2ea8a690de615dc503403b807601ec39e80830e621cac2cc858f07ee01f4569800301960334543836714bd01f603e872b0e62020c1a78359004e080c4d5859906b600d40eb889316d6000c04a407d8e561cc4013807b0e7a212c3968a9905f214c43978a970e4229a43798733140d00ee01380830e621cac1ac834f007e01f410189ab0f4200ec576407d804e020c21d402780f61cf442587eb0e5a1cac3988a9905f214c43978a970e4216642ca858f0b0e01f426184cb0baa1bcc3278653150e14a401f85f923461714246835f071e1094218802707a114a6398872b0e5a2a643978a9705f201ec39e884b0a621c8426585d50de6194c543864f098616542c785288997130c03e807b0e7a1fd4396872b0e622a6429880830e5e2a5c2cc85950b1e0d6c1aa84cb07ee0d7c1b38a870ca6131c23b80b1238e22d2265c4c300fa00fc265807d0106000c56944cb8e621cac013c037004e224a261c07d03561eb203ec07b0e7a1ddc396872b0e622a64298815d01061cbc54b859906b60d6404a88930986193c32a8a07099610dc01a89ab02e61eb4395873100f61cf4065807d150d132e398872b01962a1c2cc835906b6020c04a88930fd61cb454c85310b2a163c1aa84cb01c6123445a835f06ce00fc01b84390e820f42261c7310e5601ec39e80cb150e212c3bb872d15320be429887210de61754261807d09951d063d08aa702e600644bd44cb8e561cc41ad83550b2a038c45a80af140e16641ac8083012a224c52f87ad019a05cc01a89aa89871cac398859906b20d6c041809511261cb454c853102ba163c21b803706760fdc1b38a5f0e561cc42cc835906b6020c04a88930b2a0d540718aab003622d2065c72b0e6216641ac835b01060254449884b0fea1ddc3968a9905f214c40ae872f152e1c842c78653098e1bcc2ea80cb086e11dc01b835f07ee0cea065c7310e5616541ad83550162032a066c72b0e6216641ac835b01060254449859506aa2a9c00d80cb81c622d203ec72b0e6216641ac835b01060254449807b0e7a1ddc3968a9905f214c40ae807d06ce00fc01b811f01ca428a03ec72b0e6216641ac835b01060254449807b0e7a212c3968a990a621cbc54b87210b2a163c1d085b900fa00d401b89ab067605cc1fb8a070baa29a203ec01115a501ee396872b0e622a6417c815d01061cbc54b87210b3216542c7835b06b21dac41a807b140e46dc45a84cf0556036c06c80170162025454388930032006c4bd8a5f00fa05ac0b989ab006a471411b835f06ce00fc21c87a680fb1c841aa834f04ee193c351407b8f7e1dfc3b5872d0e561cc454c82f902ba020c3978a970e4216641ad8359054a1d0445a87650ae2130c2658a8f14be2a8406580cd12e608f418c833d02860144048889300fa1cc4395859506aa0cdc11d807b12f6050c01789730196453203ec72b0e621cbc54b87650996297c2618a8f0ae21dac3a088b5054a1efc3bf872d15320be40ae80830e422b4c06580cd12e608f418c833d028608ec03e897b005e2a9a3b2c72b0e621cbc54b82a50e5a2a6432a8a108e871c843514741854a057426780af01b11cd60af8531015e10da200c8290f250c5e1aa834f115e09b217bc72f0e5a1204322866e85e720e43b642c384da04f2133c7c1067905060d885b881071cac3988083024e0034004800b00ca019c4f98a810c4e05045be8b6f171a42ac1fd8b810ba6070c02083b882831cac3988083236e22d4093806312e6002c0048355068e02ec148823c824f1cbc398859906b60d640498027004a16fa041c7310e5e250c041802b0b6d03ee398872b0b3245dc3134083a19e250c07d872b0e62224c3978a97236e22d415584cf02be1cb454c87210b1e0d6c1aa834f04ce0144004800b01062a0421a82f713e601b44b9855505860cdc11b89ab2336281c32a80af0d46246441981270e8e03940a042c38e561cbc3988a97236e22d415584cf02be00cc3908355068e))) (q (q (ReplayFast.packedGroup 6 0xe842dc81890362089427c85770c5a444c557807915b118b655c807915cd15de0f2852987ba012227ccb1b22262c2a09cc72b0e5a098c44a873106b20d1c542813909f2003c294822d2342469a294c72d0e562a1439889f90c4e015c59444f98e5a1cac54284f90272098c44a873106b616542c38355068e03840ab88b712ea01545548b290032189c0ec897c89f304e401384330e561cb41318895047e0584390835b0b0e0d1c00b800302ae25d402a8631010e20ac265c8110ecd098e1ad859906b243ba09cc72d0e56009c39785950b0e0d641a386030c1227e4116888f031a003c00988b7146645ec09c411b8e5a1cac3978a9b004e1c8432791b7116e057c15584cf0d4620dc41c8763104a046c0198263024e225411f843f0c620224301801b003229844be84c7150a076426544c78b32161c1bd842c84c7046c019872d0e561cbc54d864f236e22dc1558721099e1a8c41b8839104a1d8c0af802700a204ec44a806500ce27e4542823308661824318413b847e10fc042411b8e5a1cac3978a9b0c9e46dc45b82ab0e42133c351883710721d8c0af802706b616542c78355069e04a448d8263112a08fc21f84c702360144006800b010a021c01a8037003600644d68a6f14c225f48cd918f0ced046e013872b0e5a098c44a823f0e421cbc54d864f236e22dc15584cf0d4620dc41c8825087e18c430185990b0e0d641a3811b02760044007842d045a22ca265c60913f104ee09d807915fa035c580413b95a2035c569411b8e561cb41318895098e009c21f834f0b1e0d6c094891b0e5e2a6c32791b7116e0aac39084cf0d4620f44088771106e20e4405815f0b0e0d1c5548aa71556036c08d80b50afe055c09d8974898f009c11f87210e5a1cac3978a9b0c9e46dc45b82ab099e1a8c41b8839104a10fc31886030ec6057c1ad85990b0e0d641a38017000e00140018001010e055c216822d12ea2a1402c89f8898702f425f8a90892f1cbc3958694827312fc09c443b8362250a218c7310e5e16642c3842707a30dec2db41398e5a1cac4af813915210e3e408877a867730e40548c7c847319042d04139817e2e5208fc1bd0b4101a60348917120603dc46b406980d2255c0758a54821b1cb439586430ba21b4a066c36707ed020e04180cd059a0b3c5fc40cd98260b2461e40c981ee2ec2041cb9f17620b2c5d1407d8e621cb42e385fa80f744d4319406981e203a44b8403b871a0db2013c7310e56163c1ad834f0106009c0948918804f020c39587310b320d6c1ac8355069e0d1c01380b500d202543d78893116a00ec01f8037154e035c568403b8e561cbc3988a9706b20d1c1a78355004e02d403487af116a16641ad8083012a224c01d872d153201ec03e86530caa2a1c503918914be1eb400d8aa7006a18b44d5407d8b32020c01d858f07e61754395872f0e622a5c1ac8347069e0d5401380b500d21ebc45a82ab099e1cb454c8721141d01ee2cc80830076163c1f783f30baa1cac3978731152e0d641a3834f06aa009c05a80690f5e22d415584cf06b60254449872d15320be4298815d0e4216542c3864f05ee1bcc425873d101220d434f8679097a2a3c24a849715d62af403f857e80d300ec396872b0e622a64041872f152e1c842cc858f071e22d426782ab00d2193c03d833b07e61754507407b82ba1cb43958731153214c417c801700f62a1c03e80c9023e020c2cc835b06b200dc11c889280d31cb43958731153214c417c801700f62a1c03e838f116a1cbc54b84cf055601a40578a0701970d541a7827081931cac398801700f62a1c1c788b50e5a2a6429882f900fa1cbc54b84cf055601a40578a0706aa0d3c064864f04e103263bb873d106a1cac398838f116a1cbc54b84cf05561d0a034c15d00d101f601d8027016a1cc439585950b1e161c1ad8355068e03940a9897301d203ac52c8a950a3a1b3c066407b8076009c05a872d0e561cc454c82f90a621cbc54b87210b2a163c2c3835b06aa0d1c32984c700f603940a9897301d62a5428e85190d621154377884f0e7e1fdc23a80b1019501ee395872f0e622a5c3968a99004e02d417c85310b2a0d6c1aa80cb098e057415580b100d303743c2811c807701ec01d87310e5601a454a8511004e02d4398872b0b2a161c1ad8355068e00040038157097625cc54780bd019501ee398872b007601a454a8511004e01ec0518abc80f71cc4395803b01ca01ec3978a9706b20d1c1a78355004e02d43d788b50556133c0348a950a2214543968a9905f214c40ae872101ae04743bb873d106a1a8c350864f0cf2193203dc72b0e620d641a3834f06aa009c05a87af116a16641ad8083012a224c01d8069152a14442ca8587027212ec0648a8f017a25ca034c7310e5601ec2a38a8f004e02d42ca85870a922a041a3835b0a9a25cc0ab8415097611543968a990a6200ec07283a30ae60144034889300e627cc118807d0e8e200427c86b109c60434084834f05be174c1e8407d804e02d4396872b0e622a6417c853102ba0d641aa834f068e1d7c3ba8087023a005c06b87af116901ee271803b021a042403e807a8193161c05a834706b6055c398872f0e561654064800d001622d425d869515e90f462c38027016a0d1c1ad803b021a04140ab806f077901ee01d80e5069e0d1c16f85d307a2) (ReplayFast.packedGroup 6 0x10944fc8a110c120fec58f8c6f042e1c1c44747bf847a325c398872f0b32161c2128c71143246944a047ad8f5a1f04396872b0f7d2a46619827f19251ebe3e087ae931701e402f48958b56168c5e0910318a520be397872b0b2a161c1aa8347052212ec34d4759912a166439587310b9a18842c38623043e109c1fc898b0e5e2a445858be3153214442db838306e61f544178759152a08140dd810b0256018254cc98b15222a5e5f480a917b52a56398872d0b4217ec3228a9397d6168c5f84a918e561cc42e686210c4608141fc9113183e026c5a94a8b8e5a1cac16d8a730dad22564c588950e561cc42e68623040a18841fc911315152a3e397872b0d2e1a54546c279091e200a545cc1f014a2e9a3aec7bb0eb92a268a081848eb720143ad4a8789320dda542d0c7181529d66088c93041a29d24bdc97b17e92a0e5f9820f1925286e397872b143643ac11e4a1b8cf61a0450d4a7598de328c4418c10928329d44014887928201544434a818a220ef253bca77136529f632989e494ef1cbc39589e10cfa277253ac67b143520c6396872b0a1e1b4240dc81b1061211640d884494e71454851495792ae29e250aca15192529be028834706b208b42c38599085a165425c88b716be100c3a34a4198ba29046514a6194c22fca4ccc7310e5a29cc53b85df133129a65f1840317dd28465268a1118ad2996398872d13b6177c4ef485990b2081c1078c0a90b321645eb4a63840e434a530cbe309222fa252fc37714b3430c3cb4a558e0e1b7c0144a4d87fe100c627493b97c60a0c5be4885910a014c49d4a4b87fa200a520c491190128ce2c3859900a210b464b8c5718ce2854518c3fd13f1285662b849118ed28461fe8c6691af235c5984a098e621cb40138a930d6a293a503c3770c1e205c3ea49fb8c0e181440149f98e5a1cac53b8a790d6629c23fac72d0e561fd43e08a4d0d66292a4f9cc7709262e324f4c96506ed279e4af87d4902f20bc40b49d98ca231624ebcbcf0b5a31224e9c029135b175c01349ab93562f024d3c9a7176926ae2d68c3e934f16b45ef4995979616b462247f58e5a1cac3fa8a489307168c63d497d97de30cc13e8b8c92f730f413e8b9892eb02a463b4973986602845c64971987202845ca48b7868e0d541498c5718ba316c5f188b7183d25963ea89638e0e257e41788170c21246e61c80a5175d246664984991719240e481891b18b5240e48c89028e8f1cc4395874713ad255e50a867d14e924ce398872f151a19f4512491b98a212545be4919892212645c2489387f2081431347ed91262dbc3f6828117b5245e59180a91625240e63e84931729235e1a3835505262ca45858b2d162622de38387ca916b051408548b38c121cc43958a410c0e291244acb9d014a2f6a449c7ed04fe0a0c5bb47cd98220d641a38355069e2f543e69156911f31bc627872b0b2a161c0048b81097e12644f448838e5a1cac4f089df109f1ad4425c6b3223d20de3838610904f31742ca8587097e2e6424c8281142919fe397872b0cfd1d1e53c860714e519fe3a3867f0cfa19ec4db467f8e561cbc3a3823d0cfe27a2412c7e10c2220564218814900744640c24801993631f417b8c488feb2a2435a8a8a8f831ae435b80288f7f1eb453e86b514f51ed664183fb18a51ebe304872b14fe1ad453e47ad8e5a1cac51f8a450d66290a3c1c60511060154499477d930618144c0477795b207545f540c98e5626742cc83a30b1e0fcc39889951336260430387a080b30d64028834704560e8c2c78587069e0b8c28e80c900b2270c51f820d0f0501661d1858f0b0e14741ad805123320ffc3c1894f00b2271a064c3a30b1e161c28e835b00a24664396872b0efa08341ff877713c2277c4ec86b501911e9e1e681d50f091e8e57881d519051e8657883cd19051e4e35986b914751e3e4c686b5134d1e1689681b68c13182c30480268f072eb427a8c968efb2eb41678c968ef7015402b89308eef1cc4395896512c6181c49747718e5e1cac014865115051db601f87310e5a298c30289950bbe29923b5c15d01620a9c06e46618cc21682048c24b01211d9e3078765874e1d7e872881c8e8f26f487689e68e87114c1298092861b0c3438047418882461239fc4490a6a1672318c7290c611cf6119862e8e6719b429e86fe8d231cb415b86690d5d04a60b281288cef0be437846658b0216141f9457789a61584221859c89ef04fc27b88030f0504860b080370a5e04822b7c15d05ea00d4090411b8556133c2bf8a3101b100a60148001005200343bc802902361cb4395835b0b2a0d541a780010016002407088b704e215bc2bb8a0904c22ddc06b8ab68c671e3c0c145778e561cb41ad8355005200242ca800101c222dc00584c70e5e2a6c2c38347052228cc2bb80bf152212ec87b84be8aef133c155815f0e4203645bb8b6f0ee209fc408883d0d4113e60fc83ef0c01131e1c690ce8987192424b42a98b8e440a131c2a9033104e632490d48053433c398872d0e5616642c38263112a04e41fc837b084e00a427c9176805304e4263860306f6009c395872d04c6225421f823f02c21cbc54d872106b616542c38347002e000c015802902ae25f445b89750552133c3188827105220ec3b786a101b619e426144f9840a098c398872f0b3216541ac8355068e)) (q (ReplayFast.packedGroup 6 0xd640de833b085a038458d8c5718ba316c3838029034a1de404982f718b21b7c62985c70bf243f41f58a110c5a2242070c1bd001e1efc2e98355068e0a5407047bf837a1efc08685870b321d6419d842d07720d644578a6f069e0d1c54082e1038a080c1ee8779834a1de23dfc1bd06aa0d1c3df800f05291efe0de800f01c306f42c385990eb20cec21687310e5e0d6c2ca8347097e055c2788a95108e328c6378b951282038427183ab0fc21da642187d3216d03861ad859506aa225405f80c7034a038445044f18b0e16642168c9316522844423433b801606f63ac88b7021a1d642cc858706b20d3c1a381bd0ba60cec216822d15021da219dc1bd0ba6043419d83bd13f204340de87bf0676174c54084f1068e0d54149823d145a246c33d88470c0a24ca19dc347037a174c086834f067614441708071038d0cee2ca8587067606f408685d307761cc4397859508c616dc000918e8f7f1d645f789730e621cbc2db85b9070606443b8c6330012246210bc8470c1219fa0dec10d0eb21cc4397872d0b32161c1ac8355068e10944bb859f0b6e16e41c1819105261efc0de84e3104e08b446b8a1113e60dcc3ec88050f1a085c4238a770e0e116410787710cde2fc210bcbf3150606020dec7590f7e0d1c1aa82930e5e1cc44bb85b90b6e16642c38425021a16541ac834f042e235c50888950f5a1fb40de800303620e8417b827102f525de2cc87590b0e10940868359068e209c11688d714221efc4f789f90eb216642c38425068e0d54413829311ae28444bb49f39926319c50d90de93df0d1c1aa82930e5a1cac44a897312ee123c1bb87d310861f844f98c6f150627844f786b313bd27ce53b8707041e1dc48d88bf092ef211c5f98a83222525ce5488bee912b1cb411e8a1d0d66285a3dfc34706aa0a4c3df48278b321d642c384250b2a002425f8827001225ca10bc5990eb2161c2128595042e0cec413c34706aa0a4c00489710fda211c11e83fb0e0e31c2278c0090fd9085e1a3835505261d642c3810d0b2a2fbc54882170677002425f42178e5e1cb423480090c8a24646488a270ca228a2086c2170ba2457c10b810d0ba222548c88c58821b085c2e88827115e1d642cc8587021a2a84278842d077229bc19d8403160e169c592433b821a085c2e885870b321d64278842d077a209c19d8aa70ba21cc439781c7122f061c2dc433b89e2161c2cc8759085a165425c8847067513c60058826821b209c45785950b0e12e410b85d10eb21cc439785990b1e10940058aa1152a13c428c82db021a071c2dc8187108e245a278c759104e085c2e8800b15422a542cc8587084a1cb439586d705b6003c2784917993616ac5e748278b2a161c25c82170ba21d642cc8355068e0a4c4138c57183e316c5f1827f214608f45458425108e28b4302867b1265209e413821714e61744396872b12ee1b5a447c65117e1209e10b85d1068e1ac43ac87310e5e0d6453c90a305b6071c11685b70b7200241c1819112061fb43194217842e31440548c1e842f1cbc39585950b0e209c2cf888f122e209c2e982171481245e2c388270e5e167c3958595122e223e34a869701a612ea413c7590b32161c413888f001610b44f983b9001e29bc45787310e5e1cac2ca858706b20d541a7834709761a6c2dc81a50ef245c41ee8203038527ce447800f0b1e161c28b85990eb2209c447800b085a1cc4397872b0b2a0d541a384bb0d3616dc2dc8383032245c44f98c9719022e6454a84930e8d27ce397872b0b2a161c25d869b0b3210b44f98a950e8e0dcc3ec88050f1a2aac615849316ed27ce6338b2913e628c2447c82713f608e43ac85990b0e0d641aa8347111e10b411683b90386250c8ad8a7b140a100c59585a3164a16ac2d4910307b635f2502ca970e5e444c1078a7f1656194432c8a0494f720bc4a182390eb20d641aa8c91000606c488190ba93f71d644478a7b192e2fd45988a9513f529ee3ac8359111e163c2c385170b321094413882f0e621cbc1aa8b5f152a08e42dc80030362440c53d80a917d227ec5914aab84f2060c852488f904e002441748278eb216642c38355068e245c2168a41042e003c14a888f192e30f46518b310806209a447c759115e161c2cc842d077229bc5558903111d2aae5e585a71905085e10b8a33990202a461e42178eb228cc2c785870a2e165425c8217001e240a537c7310e5e16642ca83db0b6e06941d04a338b1e161c28b85950972324c5198b2894831d6448b8b5f11ae29bc2018a6113f7083c8894917801616542c384b90eb21cc41aa834716be0a4c48b8bf5187a328c520827f047a27ec51249178eb22d7c004834706aa0a4c3f6891704791efe5fa8c3d194609fc3df4aa998de12446304a7b8e5a30ac61b8c23185e13bc36f8a7a954f1b342d04a718ba2255a278c5870b1e14642ca84b906aa0d1c14a8903108e29c463e8c6f09e22eba550c75916bd29e62cc87590b0e10942ca8355068e2fbc5f98be717ea0fec2e88293108e12e44abc64b0b41211e50d872f0e56255a3f3c6bd108e1f9a4a0c72b14f21c1c4a08c6e9537171c0f681c495332cb424c8b00952b28441fd8b1e93f3117c2d0494193f20ddc271910e911f16542c384b90eb21664005842d111e245e383833a911f1cac53c8403122d085e2cc87590b0e) (q (ReplayFast.packedGroup 6 0xe8410481810f1a1e24890879906ea123c86986010bf60d9c2cf849708ca2aa24cec74b10bd266e2e1919089f31cc439685990b1e0d641a784f88efb266c3be898693371824398872b1336181c4ce4fbb8b8a0f8c1dc4fb98eb2171407087310e5e1cb42cc859506b20d3c2db85fb0bf216e41d083e3035607e27d6c7310e5617043114fa78b821882755c5c50771361e30f871e9aff14cc28e4d79861207fa15cc2470c7d00be01782b901c52c5e26b84d107012c5658a8b170b393166325851308cd31461c185ba987b02746f24c1f87f60e9a5fec2092255179e10483fb0bcd2fe6194829497b7159c2124bd787fe08342f34bb18dde15e48bf4baf902e1f8c3cc83ff041a2a0c0da4bada28e0e9a5d3c46b08c92e8e2898a6e916f072445b4b9f860609041ae47f18fe218c25cec3cd078a349206fc2b509b6037a5a5c24d0c7d2ce604d8e4e966b026c684478b90361e2a31cc6390b712cc68b686a2965745a43874b2383522b461348178942f02a47e94091889a0242283c0a9013a38421d2c1d500790a6e1d2829b0b4e2cc428385a5142e179c1fd83ff1f2a00346be4a17841208347b3800b1af9141e2d18679142e179c1fd83ff15a235fc7d680090a0d2b46325800d1656361c3c6838d090243945684a178c9608241068b23142e002c0078d870a0f12042834a179ee2285c24083bf06dd2cc659885e707f60ffc7d3800d1b052cc6104820d1eda002c6c14b2b964628c45354b23802600346bc4a7f94fe1fa250bcf691ee20fec24083a708ca1f842478a1695070e9c2f0860e8bcf2a0c2ec85e70c1e06d4589c73b103d2a9e1fd8aa721592c1e325846708ca127c54a45078c96119c232836d0a0e0e6c25f4b018db61b44180870295fb0ac43574af58b4a3e62575c3fd10210a6e2d385a50b460a6c3258ac31f3a3f1424084670a263c6c04c8e0695a73e0c04d8dfc956f026c704429b874a169c55b429785360d0414b481190220dca568c46706d22b3627183bf07512b0e2e48956954f2a9c1d54abd89020db227bc54d09ed2ade7dc85c92322168c7dd4aab89020dba553c4e3091e29ba550c2bb0d5d06be0d786ae952f0e0c1b54a9589fa141c2ce4a8b871a0daa53cc48108c929be3258468945b0fec1d387e1142f430c85643a5874a169c00789fa842b111431f41a186860d4410a81a1052a063a4fdc09d0146370a41cc5c9232120be0828165024616723f9c09d1c7112563ad879c88af028c76843a5905e28b44fd85a71072082424a8a79074a115c3cb879d215e43941d383fb07fe35fc51880091d55115e10481b50bb61d9c1fd8a16874b08241df85e70bb206d43cb879d102a1fcc30783a514de115a53cc49514f129ee1ce836c94f3124450b44958412125453c8a7b15070e9c3b387e90bb629fe39d81b494f70ffc0518a6a94f30efc2f385d9036a1e5c3ce88150fe6183c1d2845708d61b5e1c683688dab1b5c2cf86d4892b1254008809d1b8520e62d3883894e708340da4a7188820daa537c46b06dd29ae0068a4180223562518c283030928b62e491910b4e168c0548f8e905f169c2d2882e944f1e0419e4a1d89c60eaa50dc2070309285e0548f84941f42cc0da4a05813a34024fdc5a701523d924fcc5a31ee127ce1b6836b09a214ec2ce44d589aa1aba4f7c579104525de2d28f6692831e640da4933840e06d248dc09d1c8522de0c8817691430ff486e83a6912b11340494891906a15e4377484d87d20dba421c079007920e60548f8c905f02a47c147538ea61e72414c2050369209e17e81fe9027203c4304811874e0e0c1df836a901b0f341d3478387fa0dda305c74b100d13de0ad84f682bf182c3c140598366016208dc15f0235202e3928a0e8e730fe439c48098c062a5207ec72501f920168c991808f7743dc417476b89921daa39ec7290e791c4e49980268cef1c9433b443781c229aa0aec15d086d1a8e39386a28d431c9c350411d82ba0472388c7230e211c3e39187128ddb1c8c387469f8e4e1a7a0b0c7250dd902260b08088810b058404240dd82be037206cc15f01b1036e0af80da8ddf1c9437746f38e4a1bca375c7250dd51bc639286f08c5f1ca4317478190221e023aac7bb0ea91d3e3dd874e8ea720143a9474d900a1d323d2c8290f491ff641c87fc8fef20e43fb47dd90721f723f5c84d0fd51ede42687b68aff204c2bf4807901a15fa3ecc80b0afd1f4e404857e8f8b201c2bf433d8f8a0cf23e1c7c3067904fe0ad813e810f0584043414382b6050a3a0c55b0e811cce3968732861b1cb4186409182d2024209dc16102751f2639491068f8f135c8c747bf8566466a3dec44923111e46159915a812b05a404a408f82d2023a049c169012504960b2812482af058c0ab415382c6054a31fc7310c7d038e0b380e281bf059c06f47598b8a43f2381c72d0e051c7e395871e8d5f1cbc357415182c605420aac16302a91c76395871c8e371cac38d47198e561c62380c72d0e011bfe39686fe8dfb1cb437e474382d21d0a316c0e117f910be41c879088530cf42bf91730f8d0d6e3de833c86770cf43e487c6845f124427790de845310bc2c28428821b08a41a1822e81c31cbc070872b021a192434b87310676062c2dc433b81c243dc08641bd8c921682070c10d14e204343ac87310e5a1cac1ad85990b0e) (ReplayFast.packedGroup 6 0x1fb23dfc01300551dc64578bcc892f0d5405c802b14260d1c478829102fa04e424b90a51855125e05480a316ed116e30289f0827b1f040db40b98056004c05c813d092e00ac2cc85950b1e161c21d8bdf041e003458a437f8c820dfc22d8c48896f16ac5de437f8c8619046258707189102e60158013027a00ac397872b0b2a163c05c802913ee0dfc09c8641087612da1bfc13d00560dfc05c813d0056131c22d44b7988e121c53e445b97be0d541a382930f96306a05cc13d092e1cc4397872d0b2a163c1aa83470172190c3258647052610ec5ef8c1b1892121c623827f12ea26f432989be8877131c01543ad85b6071a05cc02b06aa0d1c05c8011052102e609e802b017210ec25b83ad098e312a21dc02b027a1cbc395867f0d360dfa1d6c497027a00ac383837f898e312205cc13d092e1cb4398859f0bf200ac397872b0b1e161c1bf81390c821a6c21d877112f602e44f886b308b627ac60d83db0a2d02e64bd87310e5e1cb430283ad0172277a1d6c6050e5e163c2c386b30ca227b44ee83ad0a2d1dc661b8b9104fa2fc222dc0a9170a09f45f4443b8e621cbc4dd8605017226ca1bfc7310e5e1cb42ca85870fda26f44df89710e0e19fc62584bd08b60bdc7e28974827b125c398872d0b3e17ec2fc802b1f5a16642ca858706aa0d1c0068011000e004c8918157229a04f43258139052a1fb446b823d02be10ec3b889b308560eb41bf84628ee308f4008859506aa001c8a6800d0b0e0d1c0ab80130e62083c50c860716de0dfc3b88a2488770d1c1aa82950fda08f4325873108b6117421d8885041e181c5b78771915a02f449f443b847a1cb44df89b90cfe1acc651413d8056004c003800d027a0d7c24b87310e5a167c2fd872f0b2a163c243888f08760f443df443b86b20d543b881e70875223e09e888e92eb288430389b4911f223c63d846f16c5223e236847316b120861ca89c28f7f1cc439589e513c618144ea43958e621cac1ca89cc8f5f31f43838c808ee30d641aa834f068e449c53a8bd48e8f304c3838c10872b18144e442c386aa0d3c161413d8e5a1cc42cf835f0bf600ac3978013128616dc1ca87bf02791cf600981b0892f3eb424b8c670eb2311461985a9192219144ba46e78b5a22bc5e5423384661cf4410882b105a215c19d880f0dce1c3a24bcfad0e5a1cc42cf85f90bf6125c1f581f71329125e1d187310e5a167c2fc802b0b32163c26383ee81730de42db402b9f5a1cc43978fb90b6e16e41c181910056315c05c8bef034a2ca424b85a109f225cc3b844f98c922d7a24bc0b906b21cbc39885b906aa16dc7dc874709f20e740d8802b1f5a2fbc0c883830e56167c2e187af02f646f424b82790d2e2a4224bcc570c66123c24b846514291ebe64b8c5717de03846058191039230cc16581b70f2e430c85783750306123c24b8a908e8f00ac7d68fb918ae02e45f781a516521cbc39885b90b6e000454c41a581c2284485140b99f5a00ac4578bcb0ef206947dc872f0e6216e42db80e10e5a0d641a780b903f20fac2fc859f00161cbc39585950b0e062c0078697097e13c205cc7310e5a18043e38a3d0b563242015c7310e5e16dc1c18fb90b323eb42c3842501c21cb41ac834f0056269c05c88af03f218043be83bf0e8e1d261fd86088e8f18b45e081cf15cd182686d83a681731cc439785b71f72269c27c839d005616e40c883830b323eb42c3842501c21d1c30489ab111e1ebc104837315661f443ed87492236008c0c180b900122dca3d7c7310e5a0d641aa834f068e2f5456c8aaf06e61f443ea87490f321f8c01083a707560efc01c84e30bf206dc2e187af17e9223e4d58fad0e621cbc2db83830b72064401589a71f7213e41ce860901c216642c384250e5a0d641aa834f068e277c4ee911317aa220c5fa85c32322223a4d5cfad0e621cbc2db83830b72064401589a71f7213e41ce86090b32161c212872d086e26ac4ef89dd0b8646444ec46098e621cb430483fb0c5a2f8c55c8ae703021e343c4874d21ca1e6401081b50372072401c85fb0752170c3e091a48e8f00ac3a38a6187fe0fec58d47479f72038401585991f5a161c212859506aa0d1c57485c30b42192c32384b905261d1c4238a6118b6449c8894ae981c20d641aa834f068e26ac5748b0f17aa428e42c911295d329d4441911317e929d61068209161526ae31684371106317227cc72f0e6216e42db80e10b3216541d081ab09f1269e39787310b7216dc7dc80e114ea2a640d58001073a269c8938ae913553f163298c9e934f1cc439785b70b7229d454c839d0356269a54cc7310e5a16642ca835906aa0e840d883eb03ee180253ac02b0e5e1cc42dc85991f5a161c7dc84250e5a1de41f585f90b3e170c0058a750c5a2c6c62e8a4d041a220a53ac5990b0e1094070872f0e5616541fd818b001e1a5c25f8747108e29d454c402b9f720384600802b041a082458f800b17cd2aa63a787da805703847dc8aa9005607246008c4f0e5e1cc42db838315d22f9c005880906e629640da4ae98e5e1cc42dc835906aa05f488981b100022022015cfb915522f140708c010e5e1cc42dc85b70b323eb42c384250e5a1654300877d039e2ba41f5802b07411df6398872b0ef92aa60708c01189e1cbc39885b9032216dc1c1872d0b32165445781ab17ce))))) (q (q (q (ReplayFast.packedGroup 6 0x9c20adc7310e5e1cb43958721124e21f44d289a31342267c452898902b60c7c2ab843f047e133c1559137017608cc3728b988efb16642c38425086e1df4455cbef114f229c4be8632914f123c4dd89188f4304e42cc8587036a1e5c85787a1084a1df4427c18117dd1e8639589870e5a261401587310c46189c2e483f90eb2213c8658c8c819306cc09c802b0e621cac2cc858f06b2032400991ab000e024c263843107da189c3be8049165221643d0897e8e7b1cc4397835906aa1cf4005800102811cf6398872f01921cf42dc40c983661cc43978359068e032407d8225031216e2064c5990b0e109c09c802b06b20d1c4d3822b1652320c50881270192229c0244139827222bc5e2802b0b4e318a09cc8ab027208145f387310e5e038462785b90b6e06441c181810f1a44841ba88f1234e2e0209ccbe70e621cbc3958139115603846278c01041216e42db8c6703220e0c31186270b3e0fe41b987db2236060c13c869718de09fc61143ad8ba20eb24ddc72f0e560d541a382910d3504e65f381390e621cbc4558c4f0b7216dc0c8838303021e34890837511e200245c048f1891e124c24c8c61098631ba455c02b18c6131c620413997ce00ac63187310e5a0d641a78347163e04e46008225040e22ac63882df18460b2c4e485d7139522ae47888ab138523c66118be7163e04e4600820706b20d1c11285990b0e0d542cf85c918ce10ac4dd8293052223c46278a4d151d26ee397872b1376460c63749bb8e6209fc53b823d0c0a26ea09ccc23027231c48ae864b137d04e661180e117ce0d541a389c3027231bc149827f1379270e61189bf815231824dec23d0056318c070813918de1c1c63385cd0b42191463549b994a603a448a49b583aa1d624d5c35906aa0d3c1a389ab079a2b841e289ab8056310c1e38aec934f16642c38359068e10ac115877c8e7b0d641aa80070e79265664481d1179d116e01487310e5a116c4ef497b804e177401449758a220eea49cc49500c122ce4a68939017e227a410c8b31041250e1ee83b8927f17842ef8a3a915b16642c7802b07da0efc1ac83470456161c21587310e5e22b4532820d098e16dc31688d78706224a456c5990b1e00ac1f683bf06b20d1c115858708560d541a7877d03f622b43ac84c7115e18b40d28bd4915b22bc42c48a7877e302c594875910b222bc2d38bca8edb00ac2cc858f06b20d3c0ff83f3019229943b68af1041a2b723b6c3cd03aa1db4605489387fa1822441c1e502ed212e42c8b28906346ec4188bb903aa2b52418c1d103ae2b723f6c707192104f609e87478e621cac0da88930755097e13f880280fb44741d3402b80561cc43968359069e0d1c03e84c701c2097c2fd85f907d607e44578227044a01c4418425f80fa00ac1ac84c701c20d1c2e087ec80fb01f401582050e621cbc2cc859506b20d1c2dc85b704be1de41d08227035620c41fc87470b5a2ed48898bc08e8f1de461f911317bd097e03e8359068e1d1c4578355069e004412f85ad16d6025c59e425f96f2025c5a7407d8b8e097c398872d0b32163c03e85f903da0fba418c7310e563e9a3e5c2db15351efe2e085a08eb329fc1d3474780561cc43958359068e089c11285c10842188239cc74718150aa6398872b06b20d1c11382250836188212fcfb90b8a00ac1ac83470586097c154873884bf1efc12f44b78c9620c212fc25f0eb212da3dfc5a904bd0b0e398872b0826188212fc7590586311c0158359068e1efc7dc8413082a097a3dfc5c50056442c3df8fb884bf097c11542c38b8a00ac1ac83470586442c3e580e10fdb08ac3e6c00b044d1f2e2e282c3221600ac3dfc359068e0034009822c85871d64161802b06b20d1c7dc8413082a08aa39cc8af044d0b0e15482c28dcf17142d0425f85524422015c02b0b8a097a05cc20f030100ae05c802b092f171c2d0443b8b8e07b40e1402b8056170c12fc0b90b4100ae12f843b189600ac2d68bd28057097c01580b90b42170c609843b1896125c397872d0b2a163c2d48c9f0cde433c4a188af03562d9c2448011005e2fd45018ac902722e643f6820901ae229a24bc25f01723eb45a08c9681a30d3c1a380d122f9097e015801304be3eb424b88591652003401544979f5a097c605843b188a02e4015849719261ce43e081b90f2e00448578b8d0dce28c45f747399f5a097c2ea8c0b0f961efc39c83bf18ce0ea43f288450d7a0b2c61947cb805616647d685870e561efc3e589e08f7f3eb412f8c67181610ec62287bf005616642c388830f97003421547bf9f5a319c05c802b0baa125c3e680110f7e3eb4649872f0e5a0d541a389f50cfa1f2a3e6cc930e5e1cb41aa83470d6627d433e80110f9726fc37382988f7f1ad439c81b9077e44b224bc13911e231dc0518b8c805b00b404943958af21f4a12fc6b10056097c1ca874700261f321cac347069e0d541ac825f22ae00ac09c80a91805097e358834f068e0b7c21d87cb092e275c12f872d115a30e463782cb0f7e0e5442589ca911f43343ce47bf841222bc5f9425f84be22b462487bf111d22b605c802b06aa0d1c50988f1115e0a4212fc4970e560d541a78c390f7e2f3c1658c9b04de097c500488f8b52326a3e5c02b0cf21c1c44780130f95223e1aa834700260a4a3dfc02b0f7e280c3e5c23d0022) (ReplayFast.packedGroup 6 0xa4c11382170bb70ebc2d040c980b200ac3958359069e16841d880c9135112e62ed85a513a605fc2ca85870e0e20046248455098e12e22edc5db186e02a463d90f70b4e1dc22edc72f0e561a5c1a383550bb6034c14845db8e5e1cb418bc3170ce1163e02c85d30b962a1217bc0590b960b0a0bfc02b191a05fc0158c8d0b4a312c17b8a3289e30f743b044c38aae0c7c8ca41278b4a049a22dc6cf020510c6323915c847b241c4ae80e9146d08ce289810483b322ec49480f11241069602a80530eb1062e2e882db038905fe2d18c9e82b702845c441418b52131c621413999121c1c444403f92f600fa093c5a3188d03ee0158b5d013630ba041c2cf037101be2d38bc080b304e401587310e5e0d641aa834f068e0164037808301c218b46038bd5001616e44578431024e2c3c0c481fb07fa03ec3b68c0b115a0122041c7310e5e004c0088083157e26ea041c7310e5e2afc398872f0b7201bc0098bf306aa0d1c0088299001a2c2c09c87310e5610c442381d907fe189c5f7406f80b204e401587310e5e1cac2cc858f02fa16e42db808300220034263837b06fa049c0ec83ed1376189c0378b2d1912324c4cb820f07fe273a037c355068e05f44dd82990e621cac313858702ae211c33f8217171a2ca4141806f1109020e398872f0b6e0e0c2dc819102fa0164070862d010600245b9813d0f76304209ec499050618ca041c0590c5a038439787310b7205f42cc8587084e076458780fb034901be11e872f07fe221c33d8c111926173488540598e621cac0d9814100de46ac0068059010610c4313405980de050402c802b17d6131c2d28bde80b301640e481b50f2e42bc862406f828201640d98359068e05fc0378205044e01c4885859f039206d43cb90af03660d3c1ac802b03f61cc4397872d0b7206440b9867103022a4a037c17f001205040d9834f06b200ac02c81fb039204e4398872f0e5a1cac09e818b02b6188c313859f00de019c11987d508b616e40b9867121d1116e398872f216d10de1c18372846706cc1ac834f005601640ff81c90272163c3cc87e3036e1d1c1d382bf09c60efc0859197008d056e0c58139027a1cc4397872d0e5616642c3842502b610dc2dc85b703220e0c11983730faa1e643f181b707560afc27187c10daa2fd2119c209114d056e398872d02b6277a0c5c1390e621cbc39583f90c4e16e42db81910706062c5f184372255062e1fd88aa827b00ac398872b18a604f41fc86270f6904f6398872f0b6e0e0c0158beb03661cac8898373235a1f5431185c90f321f8c09e8c8c82ff050402c81c9027206cc01587310e5e16642c38359068e089421380fb010606d43cb90c3215e16e42db81910706213c22d8a6102b60dcc629415b8eb217744ed414183660d3c1ac802b00b2032645781fa80b3016445780590026003c0ad80c90e621cbc39585950b0e16e40c58189028212fc25d86490d2d050607d85990b0e109c397872b0d36032c10b84f0819700ac4ca405980b2123c0d9815b06b20d1c11280c900561cc439585990b1e0d540658011000e26ec0498299098e10c41f686270092020c33f8232819706cc0ad8359068e0894064802b0b32161c21380fb0106032c6298b1b14222992065c1b302b60d641a3822501f616642c3842700b2123c09c872f0e56032c34a864709f2202457440cb82b606cc1ac8347044a03ec0418059091e04e41aa829302fd0166065817703220162065c7310e5e299c0a04083836629d442540598366056c1ac8347044a032409c802b0e621cbc39585990b1e016400380930b6e131c218837d07da189c02489ab0f461ddc10489d080b305dc0d581b302b60d641a3822501f616642c384270e621cbc395858f069e16dc1c180590106032c34d8695098609e4323863305be145c3fa8c5c81971cc439785b7070606cc1ac8347044a03ec09c802b019609e40c186330f12314c58d8baf18ad032e0d98359068e089407d813909e208240bf408380562fac5858a69133101662cc85950e621cbc1ac85b70742056c00a81b3068e08940bd858700b212e417b80ca80b3033c06980fb0b32161c21381b302721cbc395858f069e0d1c34b84b30c8e145c16f810b00b2020c4108b2882b70324398872f0e5616542c3800b001a0024000814102ee06440ad85b70706176c25f84bb0c921a5c13c887c8bb700ac1aa834713760a644b887130e4219f42ed8bea8e430d541a389bb05321c4c015872d18a624ec2ef8a288cfb00ac31982830bb62e220a0c7310e5e0d641aa8140846700ac64481d515ed05fe398872b0cfe2fcc62d911307f2189c87c415b80120034005848f1376240c2cc80010b2a1cc439785b707420bdc065817a819306cc398872f0b3216541ac8355069e0d1c39e817702f60644064800b001a002400085b70742056c102822700e201b40da910b0f2e167c857817f091e445c119417f8b2a0d548a6872f0e56161c0bf8697097e249c4d289a1114a262405d867d172905fe13c817f0e41056e2cc80c9000200342ca87310e5e1cf40bb85b707420e0c1aa8009229a002c0c8817b0e561e843be86030c46189c2cf85c900de019c0ad86970d2a09e4247887d8e4218cc5be809716a51c861ac8355069e0d1c5b78097167d056e2ca858706aa0d3c1a384bf0532056c119c90305ee)) (q (ReplayFast.packedGroup 6 0x15de26980e085ab0ffc1d540ff85aa0712025c1ed1536012c17f80ff232d157e2b281568a530eac3ab806087a317341e844f98ba60712263c19f0b7912e62d38bba896f0b7c08144338bf617f418385410dfd0f4610c81c682a315940a843b389a20ebe2b08058874b143c1dd4153878a0e9a080c3250abe04040a9437f8612465a1aec5750af615f435a831517610d66259864908c90a9615286550d3d0d561ed8eaa869f138415e80e284a7094c04a43498b420d1e2f686170c7d0c5e31f82f78e021724173d1910e050b960ea83a50ea606d2161c663060e16842e487008553143c32584668543086421d428787d60daa13ac1c306460712139c63504de0cc4310426f8c6a18920e5c5350a76119a0bfc04d008e092c04941438c6a17f2013c027173d050601389f28273009c4174127804e2c1a07dc02715290386013873e8197009c2bb406f804e45e202cc0270b3900fe013835c80570b9419f82e6805309d41a48272804f00ac013803f0052190c02c80a9186d01662d180fa8057009c01f80290c8601642e784b7005642e201fc03f004e457432180e1005610cc643403f804e457432185a3028100b634086108053016401385cf0e5a1cac1a783470da21b4c28a82dc804f04e4013802d180602a4014402d807e009c09c806f0c8a438a013c0cb02720d3c1ac802b00b200fc2cf87310e56009c31182a9115e07ec885841b0e5e16dc2dc802d05861de42948830819700fc398872f0b6e0e0c02c859f02721cac0138623055222bc102910b07f20b0c0da87972186032c1b98bc08197169c037c17f00de04e401581ca80df016401f859f02721cc439580270c460aa409385a7019622bc03740cb80b200fc2cf81390e621cac0138623055222bc5dc406f824e00fc2cf802700b20b0c037803f0b3e1cc439580270c46081488583f90e5e032a093c03f0b3e1cc439580270c46081402c910b07f20b0c09c802b0e5e301c62980cb83721da43cb402982720d641aa834f068e455a013c0cb0052009c2eb803f024e032c0158641143e003c444412782720d3c1a382df019600a4013802b024e175c643412782fe032c0148143024e00ac09c86df039746a4603414380560bdc6414127819600a4013813900561cac1ac834f068e049c6438c0f0bbe264c0fd88af044e2fc410489cc824f1cbc39580cb14ba194401440cb8056049c61780a90195049e09c803f03960d3c1a382df0c8205fc13781430d6a0164015873106b20d3c09385e50bc6263c51c83dd03fd09be2eb8143807e072c09c81430c82168c8df414382fe09bc3858709069e0d1c09c81cb05be032c22a80590e621cbc396835914ae181c30289cb1486089c115817d00a210540398955122e1cb43978a5b0cf21cac2ca85870d36283425d82a1016a0a1c0a187810f6509be01f84f90397032c0bf80a9062d032e01f817f005609bc0e586450c920dfc0658c830e0e32221bfc7ed1935032e1378139007e072c324873902fe0c5c16586df01950c5e18b8c3281970d3c1a38139007e072c16f864904de1cc4396835906aa295c06588af044e0a4c4e58a0d0c0e25ca065c34f068e04e401f81cb05be09bc324873902fe00ac396835903f626440e880cb0e0e2f2a0e5c26f005600fc63a83d1039509be01f817f005600a413786410c9231ec36f8c7484df00a4013802b04de175c63a426f805204e401f817f00561cbc3958355069e0d1c32282df13a6301c6178c8711120b2c4578a5d04de195450042f78dbe324209cc3af02fe00ac07082f7007e0dfc64181390c8205060158c870282038209cc02b02710dfe1d783b308aa00fc25c864d0b1e038426385a506fd163e07082f7098e435a25cc03f0c820384219c4c7024d0ece07082f7007e05fc1d98c33185619143248c3714aa30e21d9c0e1001a0eca1e8c64113050ece1d780e105ee016401f859f0e621cbc1ac834f068e08b40e382e107660f4454043b381362d621d7c01301c10c5e3838c3883971ebc63b415b937225ba016c59906b200b2068c0eb120100fe02c914500b200fc064c5cb0b4100fe064802b007e320c603817f06b20d3c1a38c2f05be0b2c4108227005600fc603817f185e0b2c1a7834705be1cbc396872b01a21a5c6448707005229743288317190d0346398872f122d0326015803f1906301c02c834f068e30bc16f85a1076603241068b25014202945c488b51751032602c85a107660fe401f802b014a2ea4603817f05961cbc39581b90f2e205441b8c890d2a1a5c068815a807f16840bf803f069e0d1c16f81cb00b200ac398872f0e5a0d642e58c3318160b2c06486df192219c41d7898f080b47040fd43af8bae032601f80590b96302c0bf8c3305960d3c1a382df039600ac3968359132207fc396817f05961cc452b80c900b2172c1ee90d6842f267431841cb80b21cc439685a10b96163c6198c0b0596072c10b8a57127e0ebc1d887ad14a61524457872d0e62295c21980590b960e8c89289cb10b21fc4202421780b21cc42ef85e9004e28e435983b1141100fe2d0817f007e085c35989ac842f00a40bf803f0f820164398872d069e0d1c16f8a570c0a290c1d780c98bb228ea01fc5a302fe1cbc39584b90d2a00fc61c80a90b4a200201fc72b0e5e1a54301805906b20d541a38707004e00a401f85df0192) (q (ReplayFast.packedGroup 6 0x1b0411c8926858f058c0b288cf062605a443888a30b361b7417782c712260aac267835b0daa126c11b8231047e237c47389110c362d2a24dc4cf05561c940b2835302b20d3419d883f0d46193c32a827111d50d6e0b28163010216241a28c8b06b61c6c034816302ca233c2ab872502d221c40ac849b122208fc21f833b085220fc37486a28937058c0b288cf0aae1c940b4887102b2166c1ab863f0c061c3c42e886110c645b419d86a304621ba4473880f0c3a10d4485435b8e4a05940b488710102058c0ac859b0cf21a84419883f10ae0cec11b8231047e237c47389111696186c30186ed00d10b1e36e88a3058e1b54040816502d221c40b188cf06b62b1c00d8019120a16d446d435b8002000c597812d172d0b1e36e85970b120d4c1a282c70e3e1c6c35785c90c861b62163c2ef0e4a1b740b18165119e0c4c0b48871114602040ac859b06ae059c33c86850d161a2447780d501760a7c5cb87150db218fc2e8891116e208fc164835b0f620a12040c58902c605941a281670d6224e438d871d058e1a14345868901aa020424d82cf11461b94074890f11de031c37046e582c6059c06a893d12d202fc370d14316e1126e0b1816701aa16441a686b10e02253c5298a491416031c5c386df0d4a2e3a040c6b10b120d1438d86790e3a16441a6870102c605640b384e509e613b435b86e301a21c9404080eb113222cc4a684c501b71f643fe849a81031c940b1816701aa05a40ac8165118621b447688f901760a7c18c84c509362e1c3ff87fb0dca1dcc1ad87c50102036a35bc16302ca1ada163c9390b220d34358870102c6059416386e10d6f03dc07886b711a91b863588589068a1c6c33c871d02d2059444f86e1113203ac436843f086a23f430c88f48dc31b8437148e382d2058c439823f12a1227e0b1816512a603ac47f40d182c60594068489982d2058c439843f086a254430c89488dc7058c0b28167113203ac44f46e189da13940ac893e8aa304ec08780d8858f1ac42c4834512721c6c33c871d0b220d34380816302ca24ec16682c1058e1b842a88693922603a44b64551914619e40b4815902ca1c9c15584cf0d4220cc41d883f0f621d2c19d86e3127e25ec07485550aa204c4438890b121e0a14118861f0d26238a4bdc60302d2058c43b87a1046225ac30d89308dc7180c0b481630dc603a443b87a1086a25ac30c89608dc7180c0b4816510e21e8421a89110c32242a370c2cf0b220d34358870102c605944b889150dc21b8c6428c0512e7173411c497181d214c44b748a382c605940b388a301d2226a49fc7270556133c8b7493b8c0605a40b1815902ca059c4a7888b14a623ec4588a510e4a14c415584cf0d4220ec41e874b0f42293c30c8a3f0aaa10d4407493982c6059449c8068810f021c51787c2927316441a686b10e021ad43598163129e059407388fa8d6b058c0b286b90d6a056a359c16302ca1acc068c0d112a91e4e0b181650f2608f229cc2410405136e29c837e856b0ad426d80e29253083430749278e3620e438f424b8086185a04ac24b01292486241848500b124661ed83ba922f173410f81c68a530ffc107852892070c0c13648f1927206e245dc3bb08820ef245ac3d512e922be2e186430dea1b62456c53507e515ae2b5871a91572a04288821b8b3e11a2108c21b042200fa453c3dd076d22962e386329113173c58043b387160db20e5c4410c96072c3258a6f0766119a443c47906d92216251846290fb172c1de485986aa156c1dd47398c86457216cc5d3067e0b6439c872c909f0e342dd484b833e16ea423c59b0b220fb44174831952e0dca417c16902ca011a410c7150c411f360b4816306ae0d143e68074901312442498b92900344841b947f5a24210da3f8c5ad17851fb635286708eeb1694639411d823a04fc51187748f830bcc13347bb85f21bba3dac6a50b791ece0b48167032200640188aa48f5f07dc0bd413d870a04f23d6c5b9056e197c138420197ca0a0c5bf41fd83fa0d2c10047a3855a05e23d0c23f087e18c2293c4390a4e1f623c0c56b02ad07ce33585b683df07bc0f9803e8e670c1c399477d8b96106c1dc477988a2024a3bbc4470ab610b23b8c3e303ee01223b6c05f227e1f541b947578eae1db41ff840320751db682683fd20810556199856b02a91da629b87008377077c0dd47579b4236641fd8d9a8ea7067c15b81788377078c0cf81bb031e0c840bc82ad007d1cfe0f2873e8e8f079c2fe473f8386071413a862c8e7b07940f383f68e73174c398c331064e071a397c4dd09b20db2396c6d50db6190c381467b8ba617940bd8177038a0bec33d472b8ace0cb438d47218ace1c4e193871a8e17174c34dc69b07711c262ac805909a613441b6469f819615841b684d100b11a6e1b783bb06d6135c2ad8533088601622bbc5590aed18b60f288830bc618b40bd4681872a1bba319c1c5038605dc0bd85e505f618ca316c2fb0c5919fe2e681c28cfb0b6c084467b8ba613e40e18633864618b6121803e8c2f150c09445e98a7e04a22f2c17b056605da2f1c1e511060acc0bd45d980f200822cec177060605e22ccc19f02ed16562e381e303890fd6220842a87e30fd42c683f08b1f078c897830502f5161e2b3871c81af159c6c3402381ae008a2bec50f14dd0bf60e382fd0385) (ReplayFast.packedGroup 6 0x21cc1ab83450b6a247400c82a701121d8c265842f1056065c318817d0c06181c302892d129201c411640cd82c605a443981651186166c2c88033006e03344a3415d82c605a4439843f087a25442d78944826f021c0b181650226230c292816910e61b8c0ac880f0fa615fc4298795227245ac0ee8773026e25442d885af123a251411d82a70dc104de043816302ca044c461852502d221cc3718081069a166c2c8862b047e04dc327870301a219dc2ee85df128e07640ae894b042e24d415187350dc200cc0668944842f058c0b4887306a60d3410b80330112006413b81731239085e1a6859b0b220d5c10183f702e60d9c2dd415d82c605a4439816511860d341ab80b10cb6057449a8033040605ac0b9891d00320a9c0cc413782c60594461834d0b221eec4aa87030cce252c0588477026316945ad412f842e1c3a089c0f5010f058c0b28087129e044c527812f063e0c6c0348347138d04be0b2808711f6058c4a7859b06ae044c527863f023626e417c85310c06059c458826714a2133c15582c702d2222c0408159025e01a42ab870f10c2218c407833b086a08c451f861d138d04be2cd83570c7e05a44458163129e05641a38619138e28fc1188555086a10a2096c8910d45046e1a6859105ed044e0b380871162099c52884cf05560b1c0b288fb02d2222c0b1894f02b20d342c88357047e10fc08d89b90e021c0c321811301b20bc417a8111022a27fc4c68bc7003225e40b9915d03f5044e0b1894f02ca0c7c1ad806881b304bc21f823f08520cf40898117099629b409d812d01b104be11f812e823708fc26782ab05f2046c097c137026a04c419e84cb14da154208dc2f90a6210fc11f84cf055610a42bf8133025e077409d810f0235099e163808702ce22c40b288fb02d2222c0b1894f0102165c1a98159069a16442ba8267054e0a7c1518979141627fc2d8868b149e01a421f855705ce1c0c35785b5137219e451a8531099a130a173c1671162059447d8163129e0564327866b0cd2291c4dc852b09921a02163c08702c6253c0408165069a16443918725154601a44dc86c105cd099e043857b0aea0b1c0b388b102ca23ec0b4888b02c6253c0408159069a16441ab833d22fe099c2658a6d093615e42178a350a9e25e400c876b148e0bcc38189b90b5e14c433b8199149e05ac21f85df0112263401982028a9f021c2bd8575058e153a2bdc163129e059418f831900d21a2c505457582ca021c47d8163129e0d342c882f105f227fc37289b88a9f059c458816511f605a44458159067a126c2da8a34893729b426584cd0dc10bce3278667137214c437742c782d2222c11d823f12f216c45274087810205a40b1815902ca228c16380e905da21dc04385710af615d426484c5099a133c4b3896912b225b4179833500d2126c2a7833b047608fc48f85b312d5153e0b182a70b6a247a24dc59706a6058c43188550e2219e4357864f0cce1bb219ac5970b120d4c1a28689124e1aba179c16302ca0c3c18a893d0d1601a2043c163058e03a40b4887705da228c040835302b205941a682f3123e006411d82a7066a01a4043896b0e5210fc202830f127a1a2c4b6849b178e02240578763126e45b421786a304c6193c19c449b854e08ec00c816302ca0d341ab8033006a043c0ec80dd04061dbc0b5840104c51016153823b00320cf424d84cb0db5021e0b4816310ee05642cd83570c7e18641a3896100ea24c421a877b06222a74043433591460a9c0b4816301d221dc11d801905da05642cd83570e460c5424d833b067a043c43184cb011215cc21f870f12d6180c31f42f382c60b1c074816910ee228c040815902ca0d342c8840505e60cd414f82ab054624f44b689370b6225ac21f868b00d21a4433c868d12d2153c3888861101e25c4372c6690e051a460b1816501d21a2c034816910ee10fc176859702b21a4457e897112de1b543278ca10dde2144429874b101e1c343d0468b8b2e16241a2868b124e2bf2179c2c701d2058c040816505e60c441878315126224f40348187068e25ac3d8896f0dca1f041a9834505251f0638a85d78bae322a372c58906ae0d1437247b1869a1644380879186b61c0a372c71f0e3a089c32385538ba21b621a3c59b06ae186c31f42f3858e03a4202816902c621dc040815902ca0d342cd859106ae0bcc11b8231047e0764498896b068e18fc2d986030c3a186c4ac896100d21cb421e85530e021c3c4b8881285e70b1c074840502d2058c43b82ed11460564133833d05e6132c37089590dca16d44b646ed8dde25ba372c2c701d2058c451816910ee056420282ed04ce0bcc19e84cb0dc225642d9896b0676215441f834d0b221b9438186e98c9e1a8a372c2c705da03a4040816302ca25c44b786770dde19542ef864f126e1e440ec46e1803610f436ec0dd0db7043c044440582c61ca4393896b0b6225b2163c8a302d2058c0ac8165069a1644467887106260b1c48a8703080a19a433388eb121a0ba415180b309922a7c24d88db0b62244411f826705e6037400d85b51209126e00c823b0f820372202c165058e245445189130556133c0b289130e4e16441a687010e06190c3278163119e0c4c0b4887102b2166c1ab88390d4618fc41f8911047e0cec17582e911be23ac1ad86db0ba210121adc589068a)))) (q (q (ReplayFast.packedGroup 6 0x24dc07488ea8623058c0b28692861f065c1878a510cae27fa187c16302ca227c32b893501d623a217bc0a518690bce01982e78c8e2d0206bc6d90daa191c06b42c3a1a205da152c5b30bf90a7e35f85a084cf1c6c131c5c10c6a188a12fc649095e11a2118c41b10f9065e0b18165020e065c5d041dd8e0e1a0a0cbc16302ca041c09b415d8b8a04ee1f183ba826f026c59b412f890204b632284668067058c0b2810700662cdc04d8ba0823706ac0bb41138d4a16da066c6a50b71021e248825e810b081c3ac408187fe08343ac403382d2058c0b28081010e021407b80f110d20334468823f087e044c0198603023601a418a812e823700cc301811302ca021c04280f702d2058c0788869019a234421f872902b20d342c881370f4220ac40785230a3e235446587010e061b04330403382260594043808501ee05a40b180f110d20334468843f047e1ca40b388970102165c1a9834d0b36164408d870311aa148c177803300d21b5418a8c8b192a177430288c7119204b426484c5099a133c46588cd118a234c1b386af0d0e176c1f6412d82c6059c0b288970b2e05643e2842910ae0a7c15587111182234c33c8afc80670594043808501ee058c078812d117e16441a6870311aa0bbc291811302d221a406688d1087e08fc3948167112e02042c481590b360d5c1a2871f0e3a04dc32386d90fa6201c2e785d10af228bc37885dd0bbe231c0ec83f303f600cc0b98089003222e2096c08502c6021c07b80f102ca16441a6870311aa0bbc291811302d221a406688d1087e08fc3948167112e16240ac8345054604b438f8679026e1f64214916d061e0a94460868b11a504de0b2816302ce225c26284cf119a0cd4469412d810e021407b816302ca03c42c8834d0e06235406688d101021b542eb411b82260594043808501ee05a40b180f110d20334468843f047e1ca40b3889701020564327811b11aa148c17786ef10a6203c26484c5099e232c46688d30cd60cd445f806905460d7208dc64f02260594043808501ee05a40b180f110d20334468843f0e52059c44b8159023619a433688d311960aac267851f1211046e2c8834d0e02044c0b28087010a03dc0b4816301e221a406688d1047e1ca40b38897010205642cd8357068a22fc17482a3023601a439683150b9e174419e833b0996218c3878607117a08ac028813b00660fcc0ff88c70072076208dc591069a1c0432186c10b41044e043808501ee05940b180f10b120d142a3854b09d6139c2a488cd00d223240cb8165010e021407880f702c60d342c8811305de0ba446a88bf05861c0a089c085010e03dc078816302ca152c03485491192187c45e83110c06059c44b8547119a0cd446982ab02d221a406688d1087e08fc0ac9136819b021c04280f101ee058c0b2859b06ae18fc066854b0a9201a430c88c8819b021c04280f701e2044c066816302ca166c1ab863f0236235417785230e4a05a44348167112e02042cb835302b2203c3ec88530f2a1f74377864f025a231400d838706be04dc46985b10d5e00c456387150da904de327816302ca165c2c88653091a232a096c64f02c605942cd83570c7e046c46a816910d2059c44b8353069a16bc2d988d31172195400c823b04c60ce445f411382c6059c0b28897099a133c46285af11a503360428163010e03dc07881650b360d5c31f811b11aa0bbc392860302d221a40b38897010205642b98435087a2324462815d0c3a16bc03488bd11a60c5411882ab16550216043808102d2058c0ac8165069a166c2c883570dc6044c461887304ce04dc44f82ab010a15cc21f843512a2252431f815d0c3a0c5c3018069125a034418e823105f22caa042c0870dc604dc44f84cf0556099c0b181650226230c292816910e602040ac859b06ae0214034854b101e15fc43081dd0ee6033431f86030e1e0cdc37082e7128a00642d9891c819b021c3718137113e133c0ac816302ca044c461852504ce0214034854b101e20ac41e82ab02d221cc4a886a30b461f22042c0870dc604dc44f816302ca044c46185250b1205641a2812d010a1c7c33c893e810b099c04386e3026e227c267816302ca044c461852502b204b42bf877303ba203c41e82ab02d221cc17b894905e60d1c08d892d0d46034411880570ca61b84042894b019a2512179c1630226180c13380870dc604dc44f84cf02ca230c2928159025a203c41582f285ef180c13380870dc604dc44f84cf02c6059408988c30a4a0564096880f10560574179c95111c618c2173c77303ba1b72163c68f0b41065e38f871d0d1e065c10bc5cf0b41065e2c4859b084a12bc62f412d8226058c0438549129205744718547129a1b8c09b889f099e0aac0b4887302ca230c2c4834d0b3616441a2812d0e3e1c7433c868f0d4220f424d894506f22f6c2e782390e061b62096c11311c6058c4a880870dc604dc44f84cf05560594461852502d221cc040860302361e84068882b10460be42658579025a19dc32786530caa17742ef894b126a251c10b81d882bb166c1ab86190c7d04de13381630226021c0b2815d032e04dc2a3854b129a0cd4034426782c6044c0408165069a16443918725154601a43c88954832f058c0898165010e1b8c26484c5099a252c4a68945066a01a406685af11c6058c4a8815d02d2) (ReplayFast.packedGroup 6 0xcc01a88af0c9e17542c48159068a01fc46384390a421a8c41d883d0e96203c3e4854b11a201a431a871c80ff058c0b38165112e234c15584cf0c9e1a8c0b2816902c621a42ea8835107615e43a580af11aa17c43e488d08073006401980350c9e065c2ea816902ca1b8c44f84cf055600e4436807f011223cc3518835107615e43a587c911fa17c406880af8a461baa044c16302ca230c2a6816910da1b8c15584cf0e4e056421c8521121101fe0b181650072230c2a6816910da065c3718019113e0aac2678727006a193c0ac84e500fe23cc21c890880ff065c272816302ca00e4461854d02d221b43718019113e133c39380350c9e00cc2ea815900fe20d441e8579101e10fc47e85f10bea034447086f280ff065c3718019113e0aac26786e9006900e60cb86e30032227c15584cf0e4e00cc2ea816902c60564075852510e601fc068803909ea13b404489470be2254421f860b0f91022621c80370fa61fac1e7403982c605a44398033006a22bc32781970baa0594351883b0e961f244a885f10be6013c4a381d900722be203fc1970dc6006444f82ab099e00cc01a864f0baa202a00cc033006a22bc0cb816302ca006404486e3016603ac11e806900fe1acc057894b01622d92057c1630cd624d40578b6480ff058c0b28197006622bc04480b301d608f4034854b0e4605a443985250dc6193c0ac86670cd2252c49a84c901620a8c03f40b3832e02243718033115e193c2ea816902c605640b2886d118608f42a680690e46045c333866911ee23a428f84c9054602cc03fcb6509ea13cc5aa84750b8a04ec3fc916b159e1dcc3e9807f01b9045e0b1816511860c7c2a6816910da1b8c0b380d10d66148c375884910a2215c3a587110e1e19e430187c911fa16c42d782f311b1022601988af0c9e065c2ea816902c605940b380f101ee21a444b823d00d21ae42a583150112235417781611092214442b874b0e221c3c33c86030f9223442d885af05e622e2044c16302ce059444b86670cd2232c45f80b316c900660198035115e065c2ea858902d2058c0b283450112228c00c81150e52048438d8069062a0a9c438823f0f92045c41688230af209dc17782e904ca2452153c729032e228c32780330baa05a40b1815901d20bb443b823f0f9220b4411833b0af20a8c49b866902b625c437942778c9e05640b281610676245415182658cd223aa08bc16302ca065c01988af047a01a446783131146193c0ac82c10d6a0b343338669121a23ac15180b322fe459c1324019811200cc01a88af0d4a006208ac16302ca2444074896a8033058c0b281970b120d1438d8069114600cc0b481670c6a16c42d78031022a09dc00c801f111904560b1816511b603a448f4089806600d4457819702c6059411e80690112293c35282f68113058c4a78165032e00cc01a88af047a01a42ab87230af605a44458167116223ec2ea8159047e10fc3e4882b105a132c08a89790b6a28d400d84cd0112045c407411580320a9c044811506750bde0b4888b02ce22c401986350b6216bc4bc82f38062006413bcac7158a1c1c560423d8b120d1411dc71d0e3606662e0823882431a9401ac353069a16441ab834505e61bfc09085ab061e056c328865901fa00d45e8819904ee27fa0ccc197059a2eea07ec1970622294201ac121069a164417986ff061e056c32c87250b56065c019816902c605640b2816705ee01a411e88fb1162222c2bd89ff05f203f44bc85b5035600d451a801b158d03f611d8019054e1f0c2008198806b05a4445816511f6056c2da85b102e628d4527878f087a00d407e423d82c605940cb803305e60d342c886ff05ee01a435a823c85ef0d4c2cb86af0b120d1417b423d86a6165c3578679069a164417986ff061e056c3928197006616240b18165068a0c5c38e823d00d1056e0cb816302ca056a11ec315032e228c01985d502d2058c0ac82ef047a03a44b8867710ee212442888570e961c443e485710ae625ac20285b1123d08f60cb80330baa05a40b1816510e2233c2ab871110b6217c2bc874b0de21f242968911047a16c418dc5f502ed0c3e090834d0b220bcc37f8197006617542cb858906a6058c0b28345061e1adc07880f711aa0bbc29186510de2234c42486af10ae19e418b871d00d2152c18a8710861f04841a6859105e61bfc0cb859706a60344328889f0d5e0c3c04c8b64862f17042d08649187602a463f430f832e00cc2c4816302ca0d14359806905ef1c7434287be82430bcc64e834d0b221bfc0cb80330baa16240b4816302ca0d1409085c50b8e17046348c0d0e3a13d4167806911f6222c52982f90a621bcc428874b0f92293c2f685eb0f1e013c01a8af282430bcc64e834d0b221bfc0cb80330b12058c0b28345186a0b3409086030c6a0bdc27986b318f201a40de871a85ef00cc2ea816902ca23ec4458a53149e0be429886f3047e10fc4f7862e824332740cb8c35059a0d342c886ff006617542c4816902c605941a281670e3a323c03487070d66326447d88b11116294c2d082f90a621bcc324885110a61d2c1c787c9149e0bdc2b78121131a17d43c942f78b2e0d4c1a68591016202bc138848b13f90bce0cb82f706a6165c17986af069a09c40cb816302ca0c3c18b80f101ee22fc32b88d2862f058c0b283110cae)) (q (ReplayFast.packedGroup 6 0x1b260d581788d8b079c0e285fd0bf60f7c03445df8bbe182a35fc6f522c51aee13f8a1a8d6f18d42db46b58b563fe2359c5ab1ddd1a8e2e884a28a63173c29846a18dea17ea298c6430a611a4e13881788c17430c85783730c160602348c3bd0d92188221ac5cf08690e962e783a48d1f079c0c5468b8b4a4042344c28314351a1e2e985c51fe919de22586768d0316f433bc2510c7d19d62e582388ce719043f6466d8b8a08e2334c5a52041181e2e981ed0c0d199e32086a50cdd196e2d2903e85430a840ae46598b5a16a478e45f38b8e17ca317c5a50c5d19562d48f8e8ca7171c0f582d3038919462d485ad1f1d18c62d48e448c5f16a482f462d8c5a170c2e290528c5b418c2e7904a83bb1e2c0ee424f849e024a311c5630e3115ae2e2856a8c3318d42dd45318dea14c2305c19118a1181e1f185fe8c0b07b454d815d07c61b1c2ff46018b523dc2298c6750ce20aac29845f383da0f8c2fe45f18b523f1a2f5c5fd0bbf18ac30745dd8b5238222edd0af21f5175e13f90fa8b6b169473545b18b6618022c3c519003115fe2e382388af7079c0bb45798b523f222bac5370bf115ce2d48e788ae30eec00c83df00b10b3616690248adf08340dc456b880e104402c83df0a060eea2a8c5a51ba5153e2d48dbe8a9716a474045498b4a16a47804277868a16441a682e104ed151e1ef850302b11516219817a8a631364244452d84122502295c5630e3910a621486948a4f206c0ee45258a7e05fa291c5cf0779147e2c685850892146c1db44f38c8213ca27ac5cf22bd13ce35286728247048c0bf44ed841206d445b818089d707940bd44e78d4a1a52272c5d1038d137e27a83a881ef1a940bd867301ee19c2267c3910c7d133601f821109970b5c0df44c98b9a1cfa262c3270e3d130e2a083f689471cfc0f283368937173c4ab448d859209f485a4477841e018223ac2fb04e110fe1418e46883f07440da440f883e103c02c443d8a2a057221cc1c9105110d628a83ba885f0ffc3b3433b877a0cec1dd422586520892214c699065a161a140c28103b9101675e800b1ab910061fe90de879f0b2c0dc43af83aa06da1d2c51507790e561068403140d0e3e89f8060870f40347a982c920710dfe1c2837286c7124c1bb435d89220dda1adc0450092150c8cb41e183c207121a4c55b1afd0d1e1518059080e0ee219ec3bd0772156429a851a867710441514339808a225402642a187c60a847dd433782ca05a40224317860a0c0c18b834b060a0c0c049804485d3134424642a18ab60a84174858d08590cd618182fb09f10cce36f86ba8643123c34c431d86621a5a18bc04d089a0112188c321007d0a8e1eb82a2861f0e141ba430d86fe0122184c3bd11760eba17cc5810b061232179c46505e611a217bc32f02ad0bd6122809285e714cc24642f18142026c69d42ef82061472174c55b0542012c223842c858b02746a142c1859e429a155c5330a760eea153c4a308c903760f480dc85470f8402c42778a360062139c247069109be191862c81b3110406c42658c8a29e2129c2af0f45092e1ed8858847f17248af423d8b8a246211bc5c91041076e1cd888683b3079c45241978b8a22d20c3c5c104dd05862e0827282b7173c1d241598ba60eea09dc30904950486199856a82330ccc3c0411788a6094a08ac5d3038d00be26f802e8223151418640ff89c603f6247846881ef0c2c29e870081e318d42dc40dd8ba203fa06cc44306d50346201820f100502ce1a18351052102c624c8374815f083c87d86110113205c3c4407f8a6e1bfa03dc241044901a618086c50dfd013e0fb81768073090c1948187044900d62ae871c80671c0c5a086fe8033065c019816902c605640b28167006a193c4578019007203f4393807f009e253c458888b047a133c034855700f60bd4178811902220be44c689ff14a619b42fb8a47146e0d8c29387f708ed01ee01c8163009e253c0b28197006600d4457823d00d20c7c00c80fd02ce22c415584cf02d2222c393864f02b201ec4c68237058901ee01c804f02b2065c0b1894f02d2222c03f81671162006407e8727055605940198035115e08f4034831f099e036452785570c9e17542f985f502b628dc29886f308720e52027c07f003200e407e8033006a193c0cb85d51146133c155804f1016056a027c1970072056401985d5003203f403f82ed11460aac0b4816301d221dc0b28035115e08f4034831500f6045439385f10be625740ec804f006e08dc57c87c3059e1e940ed407b8e4e08fc21f807a80ff006401c80fd0e4e00cc01a88af0c9e065c0b4816302b205940b388fb10e2226c46784cf055608f4034855700fe0bac17782e911be245447585f70cda241c4868b310a4d01fe044816302ca00e44678197006600d4457823d00d2155c47d8313003203f40b3889b0556133c0b488710e4e193c2ea8159015e08dc11f807f11be04540ad85f502c2241c2bc84390a5a1f4a057c72702b20b12044c16302ca065c0198035115e00e411e806911f6233c189801901fa059c44d82ab099e1c9c327815905821ad4162807f82ca05a443888fb032e00cc11b823f11be17cc08a4039806600d445781970b12058c0b28345007201fc35c823b00d101fe0cb803901e2058c0b3816501ee225c00c88d30556133c393816910d2) (q (ReplayFast.packedGroup 6 0x273c100c5f50c49020605d8131039216241a9816902ca0d342cd8357068a109411387cd08b607dc0408bff18122f545868adb0bde083c4728881006e0bba040c13108b607dc2c4859b017610943e68357068a089c0e4816902ca1a4c040820118aa2fb45938aef07fa081c366420181020d5c1a2822702d205942f7820116122b2c10486cd91ca00dc440420186ae0d14113816902ca059c10081b511ca22a44408797006e430c8578ad715ca10de0c084370f651a4e2c4859b084a05940b38c4d17ca319458e8403041e239445480ab16a9116e2c4859b017610943e68357068a089c0e4816902c605941a6816703fe011c1df82ef010231345f28c65163a100c1078933115222044978797016e430c5bf83730006006c55d40818f1e2c640408c5485df0d5c1a282270b12166c212835302d20d340b38bff18122f545fd8b0d0bde1e4c1078893000622a4440801b156102ee22d82e305de192c89d845b017630c40528baa85c716241a68591068a0b8a2c3c0971685145e04b8b5488b702ec2c4835302d2058c2cd834508b6014403d851718122fb4618842b040e00441488b8b04fa26cc43f80551255145e119848d0b9216843d0834d06ae10840ff445b8466116a246c589069a16441a282df0a2e006222dc00d08b50bbe2c4834d0b220d142c340bb817608cc177834d06ae07fc21080ba88b72c440548b20884316240b181650b22041428b86cd16810bbe05d823305de1e8409c42ef8b12164428b84208467058c0b2834d068a08cc25b40bb817600440068b0d16122c44581848d15fd0b8e171851d003102ee14c85890b36180c028842b0176191c17784af027316842c4816302ca0d342c883570b8607fc09c845b0a310bbe3238381069a0d5c5a0838d108e07fa05dc5890b36180c028842b0262165c1a9834d002202ec5a585ed0b420a64321864b097a0e042d98692853316240b18165069a16441a282df05de00620afc4e305a902ee1a285890c061c7c100859b00a210ac1ab822706a6058c0b3829902be22a449789b301762e4c5b6827f16e908061a9834d06ae0d1439e415f86a60d1414c816902c60ffc0af8c6d0402270239ec20d041e2f52098c357069a07e4098882e8bdf0fec1ff8b1883f7223c0da413182620d5c1a681f903f60fac60b809b1699161e16e85868ae3100460e453195f62d542008b508a37100c1bb413186be166c2c881310e7a16b459d809b17750df600c810505b904c604285910b360d7c1f7834d06ae07fc2f785f5026214c42cb851b07420dec1be80110f2a22ac3ba451b86be16442cd83ef0b2e0d4c2d085b70d5e1924323851a8a630d5c1a681f903fe0d7c29881790f5a1682298c173236214c428dc5970b12058c0b2834d0b3616441a282df0ae2040c28d4131810a0d341ab81ff026217bc00191b10f291e961038180826316a45b08003012e2e3a042c08503ee058c0b2834d068a04c43d28019084208cc16e44218032165c2c48163069a166c1a284208f4b07dc1af88470f4714443bac775026f029409b4775968e02645d041318eea027409847958f2a0fb4599479587da02745c143ed8146025c5ab4085810a0d341ab81fb07c61fc2042c35f03920efc2c4859b0b220e8c1f683ef03ee07b42f785f5010a004c2d68bb7177e002c3ca8b05084e0ff43ac82050c491e862c4816302ca0d342c8834502721b3432582df05dd1b362c4816302ca164428c85170d9a040a09cc5970b12058c1a6859b068a006409c82dc884304e417140858b22166c1af83a307de0fb42fa85ef03da07dc0e483bf068a1e84210807b0c4a0fe42d68bb3176e021458244218b22166c1af83a307de0fb40f681f7039205a40b18421000201d41028009001a16b45d98bb7155a2efc5b481b5070a1e5c86190af06ea03140c24421877e166c2c8835f07460fb41f781f703da1e8421083f9077e00042d68aad177e0e1430447a1874616240b481630b360d5c1a282270f4201d400684248f4307242d68795976e2f240408b048f271e4c62a8b1901022fea3c9c35302c60d341ab834502ce1e3c6048bd5161a2dc41ff820f114222a405e892e8f1f1e3c5938b090f2308241fd87588f1f0ff40408759040e2fb23c0c53b09151dee26c86ae8ee7137457e46fd8dfa1da423f87008edf0b3c1658f108ed711041f783f10a8217ea3b1c1e5037d1d2e1248d788e7f14fc245473589662e8a394c305025117a618285e888ff11fc0964311855a0c42388c20903011af641b87070d790876299855d00b1084e10e82128c3b0aac38842b9888a187415c47278ba6070a15ac003056a035235ec6bd108a2062392c5f516951c8e3f0861b902a20da0c6c74b0f7106263528641001606340c48697019a186c198824704551c660cf81788e2b18d42fe85f9061614f437f471189a20c22387c53309a2156402c45778aee0db2338c8bb233a0ef2158c2ad056219c22bbc36f0aee119a386c3dd06d51c0e803820f1f9d0d1e12083468de7081c1078ff68de3083c4c5451f8886147a139c44f04e518162e286048497171412546ef857e042a1a3c10b065e08b219dc3470a1a0cea376c39301c11bae03084e3057e04ac08543478676140c1a346e98b4a3ea2109c213007d1b9637a86d08dc7067c02746e1889e2d2a36ec44f09a60e8236dc5cf2321) (ReplayFast.packedGroup 6 0x1c220d2c0190c6505a600c826e82cf006434f4165803219ea0b1c0190e15050600c869a804f0064013413980320502093c019024d03ee00c80fa81c3006407040cb8032032a037c01900dd016600c8058807f006401f411f803204dc08f9130826f0e241e9836a823f1c3c1de411d87b61b5a04ac041012903a60bb836b0bea16ea073c7330b61034e24888a0817f12bc5d140ab87fa0e9a042c64b08c102061ed85c50bf1015e8728c1e80a7123c34e401981560062022c2190cfd007e0e781b4803719148a2401980322ccc00c809b16e9006609b801b00322d1c3ba809d0a22309a00dc01b0032007c56f816902ca0cdc0f68c2d225e12e200fc019003e0024588401f826e138c00c8c210b1205a40b1859b02ce01440088c1d084e0ff404283ab01aa1f8413c800f0006430c8578bd9156a060c03c801f06e5006e00d8052807b01e40e78878803f007c4334037806e1e7a00dc775046600643ba80bf0102305c610801b17ee05a40b2859b091a00f4004817b008a2b7c0738057115a170c1a9834d232209c202bc17702d20dac0698c2d03aa015c43d40e782ee0efc1e6836b185a034e2e182a4807b1dd405f848d0032020460b8c2100362fdc00c8bbb0b2e05a40b28591008a2b7c0e7803d077e0f3461685c306de17fc37a848a807b138c00c83a90fbe1d4401e800900af138c1d487e90e7606d43ef875102c62c4442181a5156a015c49180070e82249205fc5110a2a039a040c01901021dd2042c48f003200442b840818b22166c040835f07de308400d8adf17ee138c0b1816502060a6415f86c704021e9c2ff8c2c810305a40b28337010a011a00cc0110032026c5a84019801203a4008813702ce058c00c80d5091e1e8c271811e8033003c04080e90022166c00c859700060e842c48353068a034c149864905e608e435281130d2a184c38e408181d2082c09b401981d204741c180110b120d4c0b181650b220d140b3800902720064240813709c6116422e80d504f2003c1498227228610c48a280810a3a0dcc08187d50fae0afc3f187ab075602fc12c41378eea058c0b28104803303a40b18165069a0d1409b801908ce192c08282e0826f03a41a68345026e098416e8c5905bd098609b80e906b20044004835302c60d341a28167001e0a4c06a848f08be09848ae82e084c3138c288811e826f058c0b28103026d089e11987748417144c09b4201869a0d1436782de8273026c57d413187b60daa08ec11d026d047e04d8530823b0d5c074823302c605940828511001e0024081834506da0dac22e9143045a047c0b481650b3616440229175038503be39b805e81db064c0c040e98152026c5ab40e781ce058c0b2834d068a12da073c58904ed031e34b86130b6d01561e682071369006e00d8055047e0a6200dc0e700360154098800502d205941a6859b06ae0d14074822b033e02ec063829902722d040ff863f008e16e4425868d0f8e1192074c00b0035039e009801a818f1924323848c80ab006c0058054817f30845aa826118d102f61ff820d106d015600d800f0036004c1a2829903920d5c05e8205045617244ab805507da2bfc5bf8b7117060ff40da880914bd02f61a28353052a04c400d80bb833e063a05bc0f103fd02ae0508097168d02060408c4d0bde3152040c3fd0806319203dc933006f42c450d401b8036002401b405596f6025c5a84037806e014c02a807b0b0e2dc203dc16302ca040c15f84e303920d341ab8785077e20bc0ff82330841015602980810b1216441718ac30a31014e0b18165069a0d141be40378036002402a401b806e2c7400d8be5040e07240da8037163a006c5f28207017631341a2807b02d2058c0b38797218642bc50d818104f206440298abb00aa03542478375003e007443240558a2e2dfa029c16902c6059c018838300060dd45bf80bf018e227201bc0bb0b12166c213834500f602041a6835700aa02ec040834500f616242cd8427003600dc0e480ab09c61e1415f805302c6059408140ab82c6059408280539606026457d4037839205a40b2805307fa2f8449982070f3a439401b886b016e02ac1d440b7869a0d5c02ac3bf105e080201bc9330f3a439410383fd02c6059402a88bd01560ea41df8037105e2b92055c4e302c6059407781051749014e0e4816302ca02ac02980b721ce1d6415f820701da02f205bc05302ce058c40281c9077e20bc01b8ad715ca24cc1038797218642bc21b405382c605944728053119102ae0e4816902c605940b3888110ea219c437820704162f8407483bf0a5e20bc56b83c717ba0dac1c183730faa1e643f181b7075602ac05b80e705da153408e40e982c6059487382bf01d202f60818b9a803702ec2c4859b084e0d1403d808106a605a40b18165069a0d5c0b38bff17aa2fec58683fd003621d44338227008e0efc44988a1074e0e0c24780bd0fc22dc485780d504f2060c0c8801f00622ac2113c34d06ae08060c381fe8037089c1fe816302ca0d341ab8167100a014c464801b03fe2b6c2e080370402256a00dc3fd02d205940b38047077e224c45083a70706006c3f08ab1215e00c4001819116e202fc0c1422787fa05a40b1816502ce22a4440892f044e011c1df88931142006c05e8ab100062dc2113c16911020594472834d06ae07fc56d85c1006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c2db45f78806297c2b7455587fa08ba269c27f059600da25dc52109ed1006132812f091e1002144c01d00bd02460f481be8083010404842738aaa04fa118c30b0bee14e20d1c4d30975050e0d186ab0b72167c2cc828904e6131a080c5c102850256118877d0836245c10f81010cfe025403a485f87fe083488f485d91760eec1ef805890b7106402c48598b4a3ac2250c5a51c09118623d84a108c1215e7d085a51f811c0e20b8058892b125402f46778b7a19dc2db46818d0216da239c70308e63632381c703040e08347f3432d89f6016201ac6a509ce1a641968034885f083c21744a5894a0e0242ac5b30352069c01f485389ae08723c2c3f107e614ec53d46c58d4a03342de844f074118ce1a18632806714dc019464f8ba61b12238c64f08e10cbe289832e89c3104c2704295855a0a52398c1e30e611de61ff87788e2b170438a4747814e1e12273c64109cd1bee2e387468d23172c348418f8d4a1904337830709e506260c4818e8ac71a642b186968b6709ac37d867281cf0a1c1f581f7009e1ebc2d9916101cd214610383fd175a0602073c17706de039c1b5484190820602424c36b096a044c35285850d01211e2d38f4a84eb174c4a14245821a091413a822c907f15842b18628907b02946f847a18ac2158c310445388a61e82239c4731b5d20ee72982091c4d11ce1048d9088e311b42388473205d20d62d48cec9067106c1d248319f2202a47de482f8696465a416cedb04fe3c22415cefd04fe3b52414c5a71fe9209604e8e3a9047026c0548e7a904303ec53744c58ac6131240dc5350ab201623d8c4af070108063d8850900b1059e0b183d307b208040b3913c82630f6c5718130853f1b0414f48198ba606f2409c411080e016426c873c8e4b112c392461b8ade083430d8796901f1924234480b8ec229ec1ce811b0d9206ac020880981be00c2403c5d30945009602780250ee105a654d816908751e1e10387871265201612680cc8ffb143445347fb83560e7407447f98a2225d41db859f0822101c233846902ae134429f80588fef09fc0c147f1871a16dc26c803a8fdb126414180d08fd7112426e83a08fbf34a42e285a51a591ae635c86108fbb026468b455f8c921efa197c2db075a042c036832f0abd1f662c38dc88fa708241078d5a8f9b10840ba446d9c7e39142368e388f8b16142c984ba8f87173c1da47c1877e20c23ddc3d300b11ee62d58cde84a31a9408985bd04a206c2372c6430b861b923dbc5050b0a160454083b70b8a0fda3d9c24b0422102c1aa452b8d321a5c193852a8f6311a423387a98952136e23e8058808f011c26d804889c3172c1c084e1077112d61b6811308960842253c6410d4a1a6425384b500b115a620583b885ef15a403982f68f4f112c09c440d883a1032223c53b00b101ae223806a8f472aa41bf440189c61002319c633065e040a144c19d0512063a3d0c44d0bf91d0e2e08fbb07c607dc3b8841b0e8617f23cac27f01a10a5614a833f04e11e4e2d48d668f1f169474e47858132027c6e84779904a0b523bac7b705a118fe41c863e85470bec151473183be1cc401f475189ba1aba267c5bd099e16e2119c38d095e19241c0803b046611a23a0c3fd06e51cf6324846708ca13ec25080588e6f14441ee83d307b211e402c87330acb15942b488aa8e67042c08282ff0c2d0bd6539840314b20dca035c06b05e91c8e1ff83c7074d1c7e2f282130cfd1c3e1ed8ee28e1701e41e682e48e131d6c02f4157820a055c08446ed8c4a1b1c31040cf819e042a36bc3c5112519f628a867c85032a1c24c87d710360a02367c2450ef114762e7851c8857156c21546cd85c200ac19181c28d8f0cc438d46c388fa0dba34fc5a71ebd1a6e6f885a31bd91a4e2d590428993170437c84c88d1b134c02c423b864e08ea192c39b06d9055e192815689c314ec2248058812b113404a42bd89c20af4357467b8c9212ac234403380661b0c03f46718ad20fd2319c2fb064600fa30ec6351f4d17c61aa823d00de04c22f7c47900b1035e2e983a5075a145416d80d68b930ee403783ba8b63172c1ee81408b37029404c8dfa837f0d2c19f81c5037e173411645978806083c077459189ba110c02c45898be23e82297c52f1f1d161e13e827f1bb115de0e887588ae3026c6ec440d881a01622b5c39b00b114c604d8e048a5f16a47c1451d8a020eea28cc5a51c71145e2d68fec899b026c73c44c98c6a17e225cc5ad1fa112de2d68e12886f10dc7bf448d92ee3dba22fd031078e412a22dc45b1a660b2468c445b859e0b2c68b44378b4a3dda212c5ad20e110861a5835104e108ce2ad853308f208cc02c806f14e1103e70d809b1fb10b7e08282ff05bd0fb61ff872307550ea613f81850f5209621bec39706d50d26232834908d10d5e2d68c3c86a719141a6c48100310d163258b4086770dac1f38138866f16947db4311840e23c2184c5a51ebd0bce2d68f2c8033006423242ef86de0db41df88d685db44640c04019803215da109c01904250b8e00c861c85bb006433842a580320c2210ec01904390a8e00c831085330064376429380320cea13bc0190ad509be00c84cc84c3006426442338032103a113c0190545084600c892083df00640f741d980320762105c019042106ee00c81ba839700640e542018032) (ReplayFast.packedGroup 6 0x3c320d1c5ad1e2d04e634c8563001e1f140d181388a4f149c3eb463f8392040231ec491061d113e30c877301e10abe3238b41047e0334424844f049a18fa128c63509c2079c21940c78c821a9411c82510b7a0d0415782b30ac61a5c0638673053e1c722d9c403041e0bb22a0c5b310aa00fc31e80cc87df15041f7444d8c9216840cf814302f216741acc35304e1037e3248359051e203c365869c80631b2453d80df03561d841ce87fb101619942f7844d00611b2e2ae8d7f0d96168210ec21d04721b2c27346c5800a067c1a986c48dbb067c2dc86dd098d21ee79c809b1bd121e685683fb13cd130e1dd88bb098521de32583f707e6120416ec4790b9e0b7444444478882111a43ac3fd223d21ce2668871813a4162266c0a9099921be0508dd68d1b16b481a45598ab21a32436c2cb0bed1f6604d8d4e85bf0b7c0854587a06e0284775443f8b0e10fc3ec486b9f0a21a62d6902a90cf09f40c14865814a3a620c1d1190305218e2d68f1e90c33b242698ef690b7169c67946ab88861aaa413c5ad205920862d68f34903716ac7a0477f8b56391239ec64908ce0b8c40742cd8e7a1dfc1668f308eff0b2c1648f608e7b3fd483182cf1e791c0e0e787868d2b3df475290bd1ef11896324869510a6203a2fec4832209160e1a5822c888b192439e850508cd086e10d897488171024381438b888a0d52065c48104ca032c1b4407f8b8a020411e807f0bf90c2e205885a80ff0c2c03f438987160e22280c51112ea0edc85f877e876b16042c1848a8693167c312420188fa1ea4410820106920e021c5c47907160da21c4c389026e0ed4208850087130de42cf846506d60e2440984688bdf14ec2f745358a6a14ec231481388f20cb23fcc42103ff0c0c0ff42f988d2118c32282f88853192440984288f771cbc348447582f6179423a478f87ba1cca26dc24d0b7d101e26884da86f31e3c254849f07aa101c1bc87a906d11e3e254849f07aa1e3c1c4836a8f1f12a424f83d5065a0eda1dac137065a0ed2075c0eb1a72073c7db40eb83aa03ac68e42498492209a3c5c0cb0e19020e38882092162020a3bfc4150ff11dd602c870f88fa213236fc58d0b261b7a376c1d10f0d1b7e245836c8aa717442a984c50da10db61c4836c8d230e34340462184121a0a1efc1fd0a7213921eac3d90f7509de1ea85c504ee0ee21eac5c507be0f5440d82a48a9b40e438390328a031b0c02c439987ca0e641b544fd8c8a1efa270c1e702f5121e325847d09fa119a209c1db01f60c4e1f2837c81f7192c02c80fb095a11a2175c207141e286c01b8a8905d61e3418990e507560e9c2a68521027e13dc3bf80a90ee9038600880e08767169478c433d8b4e3cc2184c5ad058f02a478842178b4a3e2a070c0e10146085c07080a9023e0a662d28ed6852716947fa411f90c20a4c08f80e1058e029c796411f858e038422a811f0826172c19e82991f76250c13080a3090e3b92163c4130b9621f41dc850310c20ecc10b83f7089611243108309058e0e021d9c293082621847dd83b31dca3b1c13084878b4e3aa2149c2930767028c070429389c20ecc20985cb077221f414983b30826172c00989431f76038408f800d090e02746e544878a3e121c2d28ec31ac6134c76b44e18826172c1d989431f76038428084e08a3f169478245018146029c3c744e18146029c74c429990c20a62252c4550d2111662d48dd68767038405180a900263af407080a901460ecc10384130b960ee41df8007199a345403c82e5042e3b5a1d9c00d1ab90a660708455023e104c2e583810a3e21f41dc8535042e0fda0ebc5a71a7103ae0eb81d11a45038607580e10022085c2d28ef901424152149c4130b961434149829909490e4e2d290548613047c20985cb0c4a188443186c682a316a418440e18826172c43e83b90a0a03842c982990f150386209887d0a0a172c1dc811f065a038422587b10dd903ae1d9870f02a22184075415188262c5c43e850508b21382075c11f0826172c075858502a21ec428083b882a3104c2e58449077103ae3c580eb07260cb2075c4130022172c5408e99023e3bb40068463227a0ed409684a9093e054401583870a463ba402c8ee50dbe150c2a08955120203ac529432d8a0a0cb23c5c4130b960e0424f887d10360ee2387c3b300222184771452387be0f5402c43b390c20eca280c44b0dd90e1e1c38501059e0b2c79a4501a2ca3cb21d9c097014238e211bc70f1df1047e11b811f0826126c1d2821710c908de209801109360e94348411f8b4a219c20985230a02142c008849b0b960ee411b8059023e1e2c1d98ee28f1702743c54867812e1e2a341c2830d0628c23c5c5a50826004424d83a510c21a4472746838f161a0a11bc5930896112411b84bd070121967ab80991ce91d1e2d285a30b4e3e7a348c09d0e8e028c6e04685813a3902243c5a51e050aae7f68d97040e3f4208fc413162e172c24d811f055620e424342178826061c30e863510c61a143638691042d1a16209861d10c6172c43e83b90f7e0a6434286b690c7104c2ae887c90c30e341b685cb0826047a3d9c26b007d1e061ed8131047a0dbc8c387b30915165e03c85968efb0db43c0836a8d570aac26b80588c1b159c38d439f8e0e183210ec64908ca11a411c84e7006a1a9423d8613043a)) (q (ReplayFast.packedGroup 6 0x19f601e84930cfa000c21a83dd087a004446b801110b6064c0548d990dda40fa46bc5ad1ffd19f621a867d0086062a36acf3701c23cfa01ec03d0152177e04e8dfa807b00f4252c00908ad02560048094888308242204457815202741aec0a31b9100f604e80a9007a173c22b8493074a10d428a80d707f20f6c8af882906ba22b2249c8b9112d115e05488b908ae035c4104457813a02a401e849308ae0f7c27a84350a2a0e941fc835d840e1ccc723812b22960d72249c0a90a2d115e05488b91041110613e8493100508c62d58d7681af145421a82db075a062c11880d706621b521efc5ad1b2d047e2d68d70807b02a4272835f02fa12941d2843508820f6c1ec85df07be07f422b811f021a001c04780a31aba34547628ccd0de600f21efc515086a0eb40c582d907bd177e21a83db00221fd2252c4a5117200442ef44e58152139246ac12b0e6513962d687f287bf08c406b41c589ca0714120822d067e0f7a469c5a31f1d23462d688ce83070a0c24c81828a3b0644388450b8b9e14741dc83bd0a16089a28ec4190616089c28e48cf8b4e41d2466c5a920b1232e2d685a71dc923262d688c78b4e40c2417c17f105e024a462c5ad1a05230e2d6902e918316b42d3907c917f169472048bd8b4e38ba45cc0a5014e026424d8e3e916b16ac83b48b38b4e4062458c0a50132350a456c5a71b3d229604c8e38914716ac80e489b958636ba381c1930e0522562d390049117169c73a487d8806083c4c0486399d61efc6744855814a1a7e053869e8ad740cc0508ee68777081c20f41598b9e0f740ac406f87ba250c1dd806f06d515a62d585a7210d05662b481590a3a0dac285856a908f0f6c3b047e78b5a1f9a3fac5a7207d1f9e2d3906c8faf169c6dd47c5814a026404f8dc88ee716b42d5906e8e4316ac82c46c18b4e415234fc0991c7d1a6682a8ce70cff064c37646738b56420a32cc21f0cfd18ee107883686db09941b6812e861313bc1fd8209075607ec18487e08a5b08241fd852c8bbf02746f3452da15a0bb43ea816d0a590f4613f82ea870f0c6427b41398c8204e21abc219030e098c39083d082731a9409c42c7877e1822156c0a91121037e06f889b1119037e44b889506a6037a148c6350bf50976050829f1b81037e12e835701bd097616380df8522037c79a81f38136379206fc1f30b5a037a0a9cf3d0f7e3cfa06fc1530ce612cc06f41f3911a177c34c8773111a21ec32c8f470fae07cc24b86450f8907ce0f984fd0f8907ce7a88f5300560e1c79a8f4d0e0e0fec156828109c63a643e28f511ea63d343838645025a11fc234847b1bca12b4311825d00b22914500863b088607ca34cc88b0cb316b444645df8b5a3d22156c7e70755054e0a988a50bbe054c78686591e4e0ab445145df82a621521d9c6490d810c862d38f3c82a7225c0a941a387f6177c886415382a6196443d81a3111a0c847ae8f3b108e19041d9887c89e7001c1c680c687671efc24b8f591e5e082405083cf1d361e5c00885df1ea90c86446889b055b19242408abd0cce0e5c13284670a6e1562136c5ab1e65068e43d8647086208fc5a081a307660c84136869e853f025c04d8e9684db191c3528481031e199c279826d053e0ab434b43219e5e3d647ab83211ea90ece003823319a23cbc7ac8f57032607445fe41a38c8e2d04218823f1e2e3c3c78d8f190466082478a85df07f61e5c3f083a721fe0efc541836b0fea20720a9c153034630f2184d0af02da1c420d1c30902a7054c32c81a31e923c4c3eb887b0c921c5c3df8f2d1e9a08241c38f3503721e5c2ef88631e8d068e1d986590d32068c38bc649092d1a660a986590b5a1a62360c4af006a097a34ccf171e1e21ec3248f210f7e3c6c10486991e2a0fec1588797079e3c4234cc0110ce5054e0a98c3d0612054a2efc20907f60ac20a9c29102a60d143eb834502a23c4a0a9c1530523068c7a441538cb221ec1a28ac305221f5c0a9421d89660874234432184120fec20f8797056320542ef41538d4a191c7898f191e363c541e2815304f20c845164291a2be1a943238011095e139c34c87170d820ac414848a5813a377a451c5ab1e51196632c8897813a02a46f14659911a225c32c489f813637c244ec09b1961225e44b889b8b5637c444cc09b1e81225e1a988959e76224604d8dea8fe3213c88087f11541223e1fd822e80d3171c1f5870f03da2a6c03485fe911b3c4404d8ddc8d3f16ac34f41af8c3206bc35b487d8b4e3d5a423c5ab1eb50db6271848f21c1049e1b681268e3b1c743fb46598cb230f432c884710f6222c7a38f251e923d447a98f131e6a09fc2d585a71e9e3d2c32284970f7e3cb443e8f4c91173cd4431c01101423a62310c7070c4119662d686588e57061c39582628cb30b1c43186590b5a3c5c2d285a91e323c7443fc645092d19664238658876716b41d9487d8412222a339c87f1d211966339865910f616b478b8f211e1e191443e87bf076521f678d820910fa21fc74880111e2a222e0c283fb110f258c3c4487f81423c4243ec27f1e21054e41c915d1e363c3c1fd8153041243043f048559e1a16b479248478ee60d5c16347d78b5a211a3e2c5ab1e9d1dce3b98f131e920d1442347738b5a1dca31fc3bf0c7d1dce78b834507651c760c886188d97169479e46738b5a) (ReplayFast.packedGroup 6 0x233a15cc02d0b5a07ee04d8e2683a32e8c56181c589661b9200fc02d0136007a067c2db0a26033c5d1401f918a00b401e839901be05f400f80a9014209040e281d103f509060be8e2b03d239a200fc2070152028400f8797215e1aec2d68e4f1cae1cd46e542379c9600446e541fb9c5238b46e384b1174507160e281e98a262b0c1a341d19c4e38b41e38ba31586123c5168e30838b16b4727418d9c5200446e3418b8b861afc35083bf0c561d9a062c8af159a1afa029c1c50d8100ce2d38890805b00b434485a710722242016c689046e00f41cc80df02fa00cc1b88757018a0eb40c58347048208b41948331115a144c27181c520ae00b4870864700a5031645686b10de607140f4818d077607442bb8797141e07ec1e490c3222a1e0c03080c5070d0636358905520ba2e8c247818d0f0507a67fb8ff51fe6192c5d1815f091e064c4508cdd077e0f143b08fec838b169c34240338d1200f41cc80df02fa10542e882db075a062c0e28347048207a4289822d06820cc401981b1904a40f2019c007232200cc0d886d30c8e133c3a884d50b760ae41c044158d1222b411b8689007a10543fa86ed1192049c00386988ddb3fcc7fa81270c7f16947f644158c7e225420a862b109e004400386ed0326169c674484f9fee3fd421783bf078a2a2c7f64415905210543468011109e0644376c6ed1167028c76b441582fa13cc00385ad0829225681f904117ae3fba448c5ab20bd18fe414863f11130274723463f85361a121d3c3fd0c6a081c30587970fc206d431f83a68d1b16ac346485b8b56368a1a3c2db075a0d1c0c5402d89c6144c16a802d20b51a262e18689068a464439046e5915e131437246899336113e04e877e865f030c54442d18b4e16ac84c42b18b4e16ac8104237807a0e6406f82370a262e8c24782b11fe20b6c067c0cf065d0ac66cd864b0d62081c16882b12076366c2ea87bf209a1d5c0c6837685a30d14008825f20963b4c828885b0d1108de01e81cd846e412201cc039089d06363ea913f0f32205c201856f14e624a402f8611062a07343e4818d05a1216e85883ba9067169c72f482b8b4e39fa3ebc5a51b3d11061ff83a68733110445840fb8c960e64243801908f203ea396cdb90b4636da381c0a5013e357234bcd5f0cff16946b1467da2220dfa260c5a520b9110605288551586215433e84410132192c26081931c86057e05c85b30f1a123c872815f08d1130626080991971110601e84408cfb029442a803d0cfa10f4093809f013208062d68dca824f192c119838d024e120423c87f10402112c545467d802210f230fcef504663b82302c5ab1dd114562d38ee70f7e3b92285cac31c61139e5618e608983000c3e2402d805a1f82249c7bf1fed110604c8e3c887b026471d441f8cb640aa1f0c2931fd90f5e2d18d9e86c716ac73c43378d4a139c546869681b7130406d42d98b4640fa07cc5a3211903d61c1874081e7081c07c911500c203cc07a911e81f31e5c3f080f90f3d00b610783fd218642bc40a8783005a43ea158c5a7209508de04e8e3c83af100c10782b0839f169c77c41cb9cea169472740f981f20eaa0acc5ad1b5103ae2d385ab2125035e13c90fa810f16ac827406f8b5641ea021c0991a7900f624d808700de142c021803d01ae03761cd870c80df010c01e80870b9e01bc06bcf9911723c5c21e8336810f00f4021808701ae00240508eae810f00f402188b91e2e0e941fc8515086a035c0438d83040e13d47de827f11aa2a2206bc043007a3e22043c043007a3df404380d70c0a3edc0ac8af481af00f40218f7d007a010c04386051f6e173c0378af4812b000404a4087807a010c06b88b91e2d010e2d680870a2a0e9421a81cb01ba010c01e80090b4e028411b4087893622e401e88910087037401e8087074a10d428a88330396415c0218ff30b5a40bc11e83dd01d62ff40c9800119cd010e28a8435074a010c06b40dd893600f445c80dd039e10d421e83dd11a1073e2d685cf00de3d2206ec03d0b5a03741d284350a2a072c0e78dab07b61f5a0e7c03d0b5a037428a83a5086a072c0e78d3507b6075a0e7c03d0b5a037406b82d9039e14541d28435039602841b183db0e06169c77c800319e90d8e36d88b485b314541d284350396400c1ed88b2839f14541d284350396173c7f9902f1b3a34ac1ed915f039e416c34c807b00060a0c41540dd917200f4043849b1121021e45c803d09363cea01ec03d09260e9421a843d0a2a0fe41ee82d9083e021c41980090086187c7bb8f831f3a11047544087883e0dc416c803d092610d41eb83e107ba0e941fc8515087a173c0be80dd06c63ddc6be8f83040e021c7d08647047e08e421685671111187e0518858883f0b644fd803d09260b6421a83dd06c600447ca4363815200f424982d9087a085a16cc03d092610d41ee83a507f2145421e82d906c620cc00485ad0086225446385a71dca110483c404385b60eb40c580730086041a1b1c43507ba0e941fc843d02fa037430f85ad0cfa02a476782ab20620d8c52c841e8cfb028c763461f82fa037421a83dd087a000c2d68895015210566cb8ce10cfe40c216cc03d092610d41ee843d074a0b6420a87e685b319f422b41e18b5a225206ec43507c2145421e83a50b9e037416d83ad05b20784396861f0459))) (q (q (ReplayFast.packedGroup 6 0x135600885ad0142357a217c225085e1354008864506a6028475986990da51356008835309a910be112842f089e00448d885cd0a52028475c84d31d4914a60508eb6885f089432287bf0022113c2d385a10b9a10bc0508ecb09a63c12217c011014215c21c0c3ff041e221c2eb4225844a08cc1c0852e81830b5429487e10182176a1c0c225002208cc0508604844b004430a8627044a0e0422783a30c0a0e343d387f1151644c4143862b077e19c41fa855b085e1ccc3128dd48c4f185411280a10c4e1d1e42d8d7a8c4f113c29783a3071a1e9c3f88a8b22620a1c31583bf0ce20fd42ad842f0e66390c312c09901bd18561128635100a1854302c6250b5a1812312ceb50b523aa230ac2250c6a2014050852f8d1a14ba2d7c2991d9d112e76b85a31db5103600880b28703359c2d58d58844b0e04119806e816719242d084af000e097c232853301661fbc20686150d5216da059c25f0c9212bc23291430f620e4442986250d3a16bc05982250c4d0e063a3806f042b0e343d387bb0fe22a2c1c0844b04291ea604f80de8e8f01bc20ec7f10076107431b87a8883b1fc431b841c80df1d1c45c806f1f3522e62d485ad1f7d1f163e28de2916b3b6c04b8e448e431c8476248af877e1102451c2cb10bd226e7e888978136384a44ac013016a0eea448c59f0945219e76b80971c811b7600286dc88530384214478588961e1207bc64101ed07a61af81e88d8b004c36247bb8b261eea03fc3db00fd13ce00984f2843b192410e485d87a60dba3d4c4790f511e3e288878e909f171442e429f81320a7a419c0a7112d086e288821a904b0f6436144618c9211823a1c0250e85007e0b5801e8c0318047b343bb89fe0eea3d3c23306a61fc4254838d0f4e2a2a10ac7f10d2208541a886ae900b08cc1a987f0883b44c4545841d0bde00ea401cfd10feb16947ec47cb814235622bcc5791f451ee62d3907e8e73029404f8ece8e6b16a47fc4721812e3892376d0090b46401236ccebb012e383a369cea91d4a125c42c46d18b5a3f9235fc5a91e0d1aee7d185a51f851ace7ce861b1f41113e008844e8d43029406f46999d723adc6ac82cb07fe186a344c0a10136370a227c013089e13fe050809b1b8911fe27f847e889f0044227467d8f8a037a2e8c0bd162629ca296cedd012e391a267cedf012e3922238cecf08df025c71c446d8f7e2322227c0130775109668a80971a010eee75e80971c210c461ff82ea858f0fe416342b9890229ea14dc5a52059007e15c801f019e0a6c39c83bb062110563da86e101990bb62d3842485370ae400f8739019e113c390427d8fe640ba0f4c46d08e211bc82c401f857210545d1848f0a26007c01e81e9099e049c000812f15860024296829b0ba2026c13e819305da02846ea427d995e331413e82da8ba3174404b86b28ba302846e6429b807a0ae42968ba3091e0a6c2e8863303260bb4339c0971db118ce04b8ccc8ba332e4721819305db08241fd82ec85370a6c2bbc0971da114b604384e5813616ac73744cf803e133c00484d58b5a026c0508dca899f133c00f44a58012129214dce3b017e0d14723829b1c81133e00483990b5a129604b8ece873316b471c4347812e38f20f4c2b9082a2e8c2478513003e00f41a38399000204bc56181e90d6a1ee40c98009094a219c04d83fb1c6112962d58ecc8733007c28b80090142026c6e343478572105422a803d0732049c2d58346873316b41cc4415882a007c25284c58142026c0048dd08977026c66044b1813638b2252c0a9082b007c1dd83c99c7e002404b8ed48777129400f43ad9fe6027471242bf89ca0afc27288c2873316ac2d3900913364012198c83920650b6e1fd820910050afe2d68b38857300f406f801f00121f1212bc09b207509062d58e8681f703ec73541e98b56169c80b899b2029073e07f83aa836b123c18741ad87f619f4388418d8da2131436c40c58b4e16b483c402d835a201200fc03d003e031401680a901360e6406f85ab1a96144c0978d50818b00b401e839901be1ac4062818d04ae02a4050809b06610636062802d007a0e6406f80a9013606340da864722ba2d0445e41b582fa39ec0f48e34831b05f413f8241031a2e8c0f48ac3091e0344718418d831a081410783ad203620e4451418d87fa09fc0c28a890f1a04ac8728e2d05b6287408540c5803e00b41cc818d007a02a40628127036a028404d8e7b05ce00440e741b58d6209fc050809b1cd20bac1ff85ab00223bec41c8e78818b02a4062809b1cca191c5a08832818b081c358827f0d7602843c6878921ca1e642d3809b057206d4175879f03920ffc2d582bf1cc620e40629084868f403c8098237890231620c6c01f005a00f41cc80df015208dc093818d0e720c4604d8362831b028404d818c846f056406787390ce5056604d8e28803f00b401e839901be007c1888159046e16b40548dab1746123c0548dab0a5a226a188c01f0b5a364400f802d007a0e6406f80cf015236aa13dc633004d007e016803d07321ac400f8347046e095e10383fd01520284175827b04ae01f488f84bb062108de01685ad0142026c11b43879b9a12cc73243478b5a026c72643319cd2373c5d18ac30006123c7368cbf032616ca15cce6b068a39a200fc03d0732037c00f802d0b5a0ae43e580cf0152) (ReplayFast.packedGroup 6 0x17ea10ac615017e085405085a90b4a413c27e904a842b02fc10a46158ef21a0c30a80d9017e169400881d91de11de634187a8885710ac3a5c5a90b4a424a341c615017e085405085a90b4a413c43f904a8c2b19fc05f86150ce300447694615817e1164222867f0f2619c430a84d300223bd41d9867d8b523bca30ac0bf0c2919c60088ec88a9316a48274459802602fc44a80111d81111605f8011068a19fc2a4442ba0e2168c839441da12e168c84a423380221a0c2698ec8842b028481640d988b20e2422c8233083a11641c6801104661e9c1a98a8b2262085406c8671050e10ac399867c88531d2c756438981c20e241ed877906f30de41c4857d07b204dc21487b106ce11123e5c0e107120f6c3bcc353042910761a9841c872313ec21487b1162e0e423b5c5a32095116605f845901c21de2341c0e10c2b004477b44d5813e3c4222cc4d508b240cc2d68f8c88b3135422c86150f9635ea30ac4d5002611643b588051f263d9430a820f013e3c44288825f1f221c1c341852f091e1914234480589aa1f2c22c439187220cb23e5c52f11921eee2e291b089ab004c22c876b09aa1eec0508a6a8f771eec40280a1014a209c288825f00223adc26987cb1d49209e0088e90900b02840088ea28f7702840088eb889ab13542d6880500261164413851104be00440508ebf1dd616ac26987bb00363ba2413c01101422192402c76b0b5a02840088eec8cab16947c585c50b42191432a47ef8ea216e23e9c0111d9d1f2e8a286450c091eee0088ec68ef31eec7c380a10ef11eee05f8827014216b43d4c0bf0f270044770477980223ab23b5c49b08b11d2e0508f8688b3004405f84590cff02fc1a346319f2e153e2d28fae868f02841a345499dc2169477844599dc216b4756444f8b463f92197c353083a0852060ce090b46381205fc0c10a9e02fc008844f1abe0cbc173867e889f08cc05f432f817e00442a780c1089e05f42d4832f1acd02fe00880bf0182153c22c83451ac51166060854f0b46359c1a98630817f152405f845900220304322844f0a9e35746b28d691ad609fc24b8d5b0fa61a5e85983ce8a9302fc1a980110d2d02fe0608459089e153c05f85490e9600446b287a70fe22a2c89881d90c560efc1fc87d30ecd1d2e060854f0ed5152622c82150a911a5e060854f0d2d18c62d28d5e88b3153c060874b158600441198d5f08b218c23a5c74b0f7e191420e80c10a9e1d2c3df86450ed700443c98d5e8e97153c060874b06a6004434b474b8182107420647059aa21bee2d18d4c8da71e343ce84ec8a9f03042a745af818624aa2a7c0a1012e350a2a4c0c1081b10346d685a31b6110362d2854e818303041a2840d06a6152400885af0136374c35fc5a51b95152605a80a1012e390428fc5a508e1103606083a3024e103400885490449103606083a3024e028431340d79cfe168c74340c1889e05f428f832f0182147c00880d71db616a41198ece81af1034060851f0c9212bc22786bf0da6083c12f84e305aa1de43f08705215e035c34e46d3802208cc77346bf8182147c32480110d7e15242d484971e163b34165825f09c6217a35fc0c10022103435f451f80221034060844f017e147c76e8edf1db20ffc1078837103a207c3ad90e52236017c22080b9077e0644369804f1a2a01e40038ccc8da73b5c14c85a31d9e2aac76d451f818202fc227851f01361bea28fc51f081a030422786d30c8a0d347738eeb07023bb2369c51f081a030410a82248a3f1034060844f0a3e1d2c04d8645092e1b4a3a5c5a91e0e3c2c1c08f088a3f147c2d28eff07023c0a22cc44f02fa0cba206c40d08b102ce227817d016518c632480110f7e152222cc0c108b218c432287bf06a600442d7463188b203040088edb0b52107476746278c5e189a22cc0c1089e116432291430022026c3694459818202fc227809b08b218c400886fb83b21b4e6e38ddb09a63762318c0110c611a6672885a31ca918c620e822488b3026c060801108b1152e0f381690ed61bea21fc5a50a95089677485a31dc903060508225089e10fc04b825f09c60304721446f8b52419221fc225016a113c05080971c86083c237843f21f511be1ff8789102e18442968707099d089605a8225014218c4237823308de192411287bf0142189a34ac1790e9605ea237c695044a028420e846e8d2b089405080b50c630d4c2384627a06a168c81843118e7624ca112c0a1012e08943df88be844b025c3228630817f113c112801f017e35ec2278225003e02fc0508a40817f113c112801f07460c4405f801101be189c0528ea68c4f0e8c05f87a888ef0ffc23b4311889e089400f86270c2a0c440088eb68c2b00447534311889e089430a8627003e192c35883a308aa0dc413f8699014a037c28990bd0d2a0c447594699844a0e8c06786a08c4f007c05085da8c4b02847c84615958608922edc0971bf515c64608856894312846fe455b8b4a408a217c73b0f3d0cbe00880b307650896197822507660cbc206c44f02fa1032197c225085e0cbc6bd85ad06a6365a197c44f085e156c112801106a615c42d68f911f263e347538707065d15c681b8ecf20661534197c28307fe083c19786828ab710bc11286450f7e156c7c585a506a63e0a2adc6450f7e0d4c464442f885e089400887cb06a6)) (q (ReplayFast.packedGroup 6 0x135675b86bd1ab10ede36a83b70a52135475345298142029474844d18a22119c23484d1097e15843db43b78c76126c2ef86eb0caa18ec36a85df005618142948649005618ec2ef86d50c0a14442d0846708d2171426885710cf601bc288847f0d4a0c2c02c83b7089219da302c6ed0b3e191430246ed8b421714376460595020fe414086048ddb028442c46eb8b5216947e487bb1f851b5636a8f870cd21b562ef80090c76166c2888125093616bc36386bd1c16026c7c846bd8d7a186a363cd7b013634f235ec2cb0ca9074e0e98a2685c70b8c234469d8cd23e1a32bc2cb0136382c69e861b8806186a30fcf1d0c8a16943738f188b37166c44645af8b5e3e4a113c67b044d177e0158ad2880f0e8434042db870a01e4201820d0ed90af61cb840684ab138c092402b80563e3430f802b805609547ba41a39c12025c75a41258966203a056c2651f6100ae34e85df04aa37ec0928f65005619240d184e3012e11a42598ea6805709547b282090bbe37ec1b680291f1e0fec01583711f220b6c7538009045204344d78657015a277415e88a8824b37ec04b81248d3b09540158f868d071f6c3f48aea865f1e643f1832e8bbf09542ef8f8885b7126414182da8bbf09542ef467fa292017a175c403041a27a212ac52b0d1200ac350802b0c4619fc00780b506e20db40048229021a00a407283fb013634f46fb820d135e095414282ea8cff00ac33446719f6a134c7d94669813638022b5c20d00f2017c196d13f222a1f543f08aea805700ac1ed856b0b06056c196456b8056188c298c32d0a3b0f6c0ad432d81960f6c11e807f07160cb4409828f87360da2015c28f0056188c2808548875f0b2c1d7428f805614c401585a3156d07f62c9839b02731ab4340402b9f16147401583dd0b463e3c5558f89014604960078ea6821f0a3c09c402b9bf63e2c7ba81fd1a3607542d18f8f0db63e4c2b586b11a3637ec7ba8501104a00ac3b78f11024a043c46e463b8c46160e2ef8f888a3b14742c185490a3a1404311c09b0152380a2c1cdfb0b0614042b5451d8a3a18867c6861f8136381a28ec51d1eca185604d8df68c1f3e3c2b7c5a31f15147601e856f0a3a16be04d8e0c8a3b15bc2a485430ade0b2c2c383db0b8a082401e897506aa08f4125807f07f2138c281862b07161af430780591062207c1cd86a9223614742de4587813603022b7cf8f1bf6168c7c5856f0b070264788456f87b617146fd89750ad702747c44549813602946ee45439eea14ae04d8df88a03144409744f59f82168c7e344af8b463e02254c6a50a55127e24c8620893b100c10789e888b3207c222c4030c75010e0218d6c81970f6c41280ca8883026443d40cb81960d5221bc5a31d610ee62e2830b0a460ee21f4c30b076d048e1f4812288230ffc4c5440d81520e421fbc2d3025204121f7c09b1c310ece31a83ef02010e4601b80a101360e260088dd086f339dc0cc8e7a865f0b541ff820d0dd615ba195c5d7228e1102167c44121ca1b4a152c54920590a762d485ad1f610a5e4528f34850b082434b4037801a00da13bc2171f05097e2d29062844b16947e84215830e1b1c30e4155814a21ea0a8c64b1746144c62c85c305d21bdc0c6414f839205da09ac5a91db504ce0a5810a81b31cd47f640bf8b5216b47c040b383c210da04fc6ed0b5219a201bc011006e02cc04f837909ea192407083b30dce103204fc0b30f96027c01b80bf1ade02846ab40bf826a085204fc703006f02cc1c48011013e02cc01b80bf0ba6038406c8013026604d408c81e72362054209ac0b30ba603642888501150222ec251841102ae150c0ec83f6826702cc070856b016600dc40c8587016600dc2e980d9026607648d88224826704cc38380b3006e004c04f85d301423f4479a820f14622a043c483f912bd04ce05f8eed014240e204fc011006e036405980e1017e0394009811903ce1ce404f80a5053104662e9872709f20c8c2c186cc806f02cc08c80370266192400882151d3216942d085c51d3904ce01b8013023202fc00882151d3e3a8474b8e9509a63a4a01bc0b301c2004c0868119017e11541b880e50056055433c84af0c9200440a780a51d7a3b1476c8edf0de60b0416789c5125a00dc3cb8135026642bc24e80b90ffe0a743a2828482ab00440aa42338132390a0aac155017e039401580b301c2004c0868119052e029475e8ec51dbe1bcc16789b10b52169441687bb1dad055608c80a50fa5046605f80b302321924257825f072211920a7c155029e0cac34e4119816a085408c809f01423d0a08cc3710166038405f8013016a085414b810d04ee027c0508f2304660a0c37981190b5e26da13bc0bf0166038431180b5042a0dc40098297021a027c05082339e8a3c8c36a82830de61c1c4e04215816603642888501042a22ac23484110c8a055c09d85e502f60c1413842158166140428880d9093e12a413b822702ae150c152859f08ce17a434a40bf893602ce05980bf0cfe00446b041279746144c37240b3817e004433f8ed30cfe02cc008835f017e187c0598679042a19fc00880bf024e21840098ec0842b03640ec832e824f049c059c61501b202fc34180b322860764322874a8167085430a8233002202fc0598ef48467085430a8459088a02fc11986708d0708543d443ef87de) (q (ReplayFast.packedGroup 6 0x3c2d588b485c30bb42d6839b0b4e102417682e10b6e0d5c23b84fd06da1f6223bc09b1a99102617682e101be0d5c2d385ad0812026c6a444098c8a14042d085c51b590e6e04d8d4486af0bb404d80a91a950bb617085b706ae0bb420085ad0142026c0078dca873321fc72842ed85c20d5c32280df0b6e0bb42d6839b081202841cc44098936144406485a108d2171424784fb10da03121cdc5a70a020994240848f18b2026c7398e6b059613f42fb8e6c8733003c77042ed85c20d5c32280df0b4e16b41cc839b05da125c800439ba28a16842e290048733140404d8e2b10fe39aa0c7c6a50c8a19bc0c786fc86af028404d80a9067b003c6e8432186aa0f6c11e824b0812140c02c82f3873611da170c5ab0136003c437426d9baa37642af8dd2823f026c0548cc081bf047c2db826d01be0bcc41088331e76191419e82e106410cf60648f3e85c3180c1b8851d05c10cc6201820d092a29ca179c11f103609b608f826d05e602641cc430d866240e2179c3530d3d09b608f80990efd08c6417830d02fd047e13680a501be02a46b982310b4e35d4065811e84db1a842db82ad014a09b41798645019216b404d849b1bea0b2c6f785f7091e09946f242f3814a16ac44f426d814a0ab41ab826d05e6032c19e426d814a0d5c13646eb8b9646c2372c40306fd0ab605282ac8dab029444e425d814a097232ac0a91ced0d5e2db809b0caa0dc405280df0ba616ac2d385ad1be237b41ab8de48cab029404d80a90caa37aa2dbc0130b6e38ec04b800f1da11b3e2d490428b6f004c2db42e38c8a0b8c09646bd8902441210dc3dd0a22086c387878b114d16de007862486af08e42d0835704960d54216885d072e0e2c32e85b68d6718d421646a9806e09f2162c2c51b391a7604e8cb88d1316946de467b86a61f9a0eec1dd1c0d19de04d86578152397232ac0cf0936037a312c0a101363732310c5a51a49187e2d58dd68c2f028404d8dda8c0b026c71945f3813639522f5c3fb106d05162d585a72141040e0a281028bbf46c434645d7958600722d7c0370a7b007429e4561872240ba2a6c09d1c89150e2d2902a8a7b07747d545398b4a40ba0f4c99b03d1149e2a690368a4316ac74745058b4e3a1227dc5ad0f7112ae22b83611daa026c6e844998fde16ea23bc48306d10fde2d585a71e010df62c986a907361a021b0c097014238fa0eec603053906160ee818486971d9441b42bd85ce0542150d18d06dd01ce0398732853b007431d8283806e37fc04d8f84850300dc1414247909a199c0c7870083470fdc08540c3890204bc0c787690ccd0076310863b00560af400e404386c2307a00ec01d0056135402181a31af6030c68d824719aa000c233424787f60e141bf86d711261f547c583bf102e171c21d81ed040a17aa061c723078e1f8444988a1222a0e1466a80051eca11dc06180031d4d068e26a801d0c7600ac1a585af03461b1c38b8498834716a4007887f0345010e0218f87003a195431d404389aa18ec01584ab008610ec54d8323050208b412385f306fa3ed2140c02b003a18ec1b882a10539010e25584d50c7600ac02185af06fa00ac26a863b06e20a042cd437d9b023dac044837c808712ac26a801d0c7600ac2d78043053b21fc14e4043803a18ec021802a8503171c3298a810a2225d40cb8617020a159421640438b8e010c14080a50b52187a140c5a90b8e0edc43f8fc7001e0a0475a404387f2100c540804289ef0bf408a44ab803a153c31d802b0ba612862d291b111710a0e2e9828287cf0e141e1c3c70e910df638b8fb286970d7c04d84a0803b0074015863b057b033c2cd401d86960074569863b00560db438b83c28033192400c8479057a203c284877506770f9c1be42bd89560af419d401d869613541fd83d10d8e119c2d7800309323e4466a8f65041e111440e881f22421d6c88d874100be007405c4499813637dc0448e0a87a3003c23343c38182026c30743b78a221cf21a5c69d0c7600ac1b885d309aa0a0c2cd42e181960d2a153c4fb0a0a0a9c1dc428f847a092c1ed84fb077211e414742838a222a044ba88bb085a15942b0878f05f109162e9815d03da0f8c21d82450095080e24c82830a4e2a1a08cc0790e11045608c8539040604541a182e0871f0fac14381ed08761b3c024434b86aa092c18ac07f071610b217ec5d3067e0d2c11682fc82a3049c0a842c98fb60dfa015c02b0c4102262eb8089088900ae0158542854f11ec153402b88ce00ac31d83b709aa02d41e882c909ee00ac31d83b707a2135405a82c90b36083435883fb08aa03945d1848f0bee438451690ad10f20c541e1838e89ef16941a28d8485931ac41fd84551f0635f4106853d14de123c2fb90e1145a42b443c8315059214841c7c7d509ee0e3a29ec3a309c6144c42f82c901bd0f461db84d50c7600ac00783fb0bbe000c05a83fb07a2049427183ab0fc2430c1bf8cab19ae228c66a43d187f60f443638657041a14f21e8cd891f263f2c7b980f307a1177e7c18fa31afa0b2c35985db84aa217a29eccd51f2225941bf44d58012119e34485db1d4d10a604d8e0a85d3170c3258a6f08ce1b940c6853d05d10ede36a84290daa177c31d83b709a914a652c837e89ab166c288849b0dd6135439e85c510b2028432a44d589aa189435e80a11af5) (ReplayFast.packedGroup 6 0x266c2b94615870a008430a8457015202740e686691a011856054809d10660e942d281e91c810e961c283a5086a0fe41df837f23960d92010c2d3015a18546958ce7070a008420dd049078e224c1d6cd9d01cb002416e40219a56339c2d290550b524164318827305ba19b40109057041216bc0048d9c804303941c28c29184a0eb41fc841b06fe367401087da875b17141d683bc8c2b02b4169809b0c2a39f40508dd10b5216942668e750cda39ec26984ac815b02a4169809d1a0232e41c280a31b9202b471e8669878e224c33040ad9a0232e40518dc9014e02b4330c0091a8518f641986238c4618c671f80991e75188e04d80a51bd518566848cc11cd20e141e380a1112612c66e884ad8012352a1d6c50d042902b61c280a3168a2d241038021015a1f6c201863d0b52390c72386751c890b4e1d68117815212c203ac121022e01d206ac4ad02920352109c2070159070e10981c2837f078c16981be89eb079c08d420b8416070e0e384f50385184e6ca902720521fb476646118c6a1512219c4332065182e0fb87af0867170431a8432882340b42eb8fec80cf10447dd80670ee1180636983fb1001015e02b86d28bff3fb48038d910f2a402a2fcc6cf205517761038a4a8baf1b4c89090e5154d16ee30c875101e116be20180ac8a9307bc0bb44118e863eec3b8877702b9010e1fd86d322424394021837287ff01e410386d307fe1c2207cc41101f24212208c2090da61d6c2a48db319e6104469b454997ae15222cdc5a320a913b639d911b09d9109e8ac855720ca168c82e4187830e15d4189842688531a0c88d873b08521e922c8d0910b46423a161d11b0e76298c161456d891e03521bac37506e6123c1fc856c8b13084c314456f8ade4042267c4cf207d161e3b5904e8b0720fc25f457983be069c3e64575830e159c1314571a2361a0a2b7d03f1b66422c26990888ac3446c3d245578da60fec89090e5102109260bd81790d2a0924084426f910607940d3826e8a93168c6da45238426173438f81c709eb077c16b803e89bb172c0a044cf8b46410a243c5a31de510a645b8932882705ec0bc81c903221e1a09cc59302710fae01b8560870f00dc1c34361806e1b7a18cc487082500d63208034852f07cc14b41238b1a048a17fc617099d0a7e12e829e84e7028c1b042359eda074e0058052832b14ec43b406980d21b1a02dc5c705fd008603c82070e9e1d7488d873b0042017c02d8a1b126608d40ca831903a609ca1abc207079d0bfe1f58a9b03da0dbc02685ff0a7e0bfc37f406980d2188c0348582817f105c31a85cb01e2186426e85910a4615d442740ad86fe01e433f4069850602b400e8069017e172c2a4866108cd03d6065807e815b007403485cb017e168456186451f1e15bc03fc63500fd01a605680f500d23ebc00e85a31f6207ae322914280d303d403484f5017d03d62eb80690cd201a40298615017e02b4034801d0abe100401b81eb085101a602980bf015a01a47c384010c1d01a600e8ac31f0e3d9400e855f0802173413b80691bf6346c31a80971d4e166c0018cd500f203d419bc205038e061c1ab826281eb0ff402f80ef227e06443ea80f50b7509de8a1801c815b02fc029833704ee192400e87bf0aae3ebc0508ead0b4612cc05645578c9200743df84f58802161a246c481048d09de00e8ac304ee15c42ab848d080213d426991508ae309dc7b7835313f109de30a85d704ee155e3388f7a84ef09dc295433780a60cdc05f448d9efe10042574337866e3e2c1a988d2866f3d947c38f7504ef0e9c00e40bf85062b4c05f86450bba14ba0f5c3a30b9a18d413b83bf020217e40f5855684ef02ac44987e1070642bc38e40bf803a09dc8a18f77066e191405f4337816600742ea87bf1efd09de2d7803704ee3e5402985790dd109de0298571047e014c2bc857104ee01bc33a863084ef15e42b8864907fa123410382770d7601bc2d083cf066e1e5c309860a8af3157c2b8cac30af2162413b857109a61aea2c4c48d0af315e432587be8af317048d8852f0c0215e426985888aaf1bfc2c0858d063f109c10a413f841a0e5402f80610c221f242ab831f145604fa1e8c5a70b563a0201cc0390e55085e27e821680a7014c1e845dd81361772330c511150225d445d84170e6e0f644428058846708cc79f432fa27e0cba306c62b022516de0548b3887bf0ff440641f3814a07ca1c5c393205d0b865028d2a85bb115c1c5429f853e1f12162c47d0a1e0b7206fc3bf0155014e16280df05c2014c1ef84fd10b5140e1f5871506dd0f7e170805311590b1617080530589037e170805307be140c06f82e100a636842db836d10b5140e170805307be0b840298d9d01be16dc1d183710eae140c6d3822f1b4a16ac3068da28a07014c17085ab0b4e368c4cd8d9e81bf0b8402980df07bd014e02982e10b5a0bb60078470821f17142ef40538b6e0b8417680df00a61004281860d06e2043c1c5460d86e2043c22b45039336140c71f8097001e3b52281c00f0a0517de34e8ce680a716dc06f82ed0802014a281c4cf0146155476e438b86c23b52190c3831091037e17683530b6e037c17082ed00a60e2c19081cc871707341b885c504960d54216885d07161984040405385c2014a204c68520a90e6e48d905686af0b5c30642ed85c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e473d8e69066219d473b42af855e05da1a6c3d5064b084419242eb824e00840be82eb069a40c413e847109360eb4816434d83a20a12175c127004205f414b834d206240ac7f6903904fa11c432283ad205a144400491b108d204946cb85cb091e40dc1759032875b349400483899fda0aac3858d96869b02a404d80a1050a394472c8d031c96372c72783af0f3a43941a68e4d070f144400481251a8a134c72b434d87be06360048d44824f049c0c6835305a606c41a58051085217c40e6434b85ba0eb404e8660831b049c010834b0c86170c37a827d08e20a5c2898ba3024a1efc0c6434b824e00847f6902b207209f423886450012365c3df82c1206640dc2768458824f266c09341d18142026c05481f31c96372c72785130012126c5d181251a8a393424781d11cad0be62e283db0281049e0108127050b045c04d83531c4d049e01081270c8a1efc1a680a1013639647298dcb0582395c13f8284824f008433b80a9013602847278dd10012352c2f884291cd102fe65c8037013a339a010c021017e049c17c85a90b4a0d2c04e8e41133639121a5c03720b2266c82a42f99c760d7c2d2903f0b86027404c903d1e6e2b0c171c1bd02a1049e05f8127015200dc04d85a51cea16a44cd84cc824f008409380bf00420b8c24d867685c719dc04d80a50142189472d8de700120f1c5d18d47070e0cac27340bf804202fc1718d011a4e00dc04e8d2a85c7049c01b818b81522cd2093c09b1a0902fe05f8021024e062c153903b208e38ec1e385a92086027404b85a5207a3b4481f86450f7e410410482c1208a0d2c0048756858312cc01a418b881a19dc04d80a10c4a399c2d28e5f03163984142827f0b5239941c380351cc5062e2af8e6509a600246a34127824e062c153c0370427004416e418b9c76027481e85a5207e17148d886ce824f10340934159806e09cc0548388824f19dc04d8e67014237340528de70a2200240928d470243134c73240bf80420b4c01b81591fdd01f605f842c80430484109812100fa0084093849b054e33941e38ac319d608242f3879107f633a40e4818b10690a9e04d80a5014232fc6588caf078e2e8c004848f114232a2093c615024301f401081210cd2126c1538d010b4a16a46968d310b862b0c8af81270fb90a9e04d80a105c6341c67c8ba30a260494004848f1a2233dc0e8c27f0bb9048603e80210242126c1c285a503a22b0c11983c3088238f20e8c5a9070a1ac41af8ba318b2123c235830f0fa243641b283c708be18b48278ac322be049a090c3850b4a126c04d80a5014216a4090887b078e2b0c3a48dee82430e145d18c590a26123c235830f0fa243641b283c71cd6373c0e88e6e815b00246e3407d804202b409082130c2a01f46788ce5078e16942d48ced0c8a218c10483fb0e920d2c3b383830c1a33ba03ec09b199632fc16583c70b5216946638cc30c8a1efc662820907f601f2090c0ad0042048416082a685c7026c0528cfa85830b046998d290b4a16a46968d310c8a1efc697820907f60dfc16487d50e761f8c40b81b90d720eaa160c09b1a26341c2d28d0b0b52343c32287bf1a1a08241fd8529079d0a9e3348121854e0e1405680210b4a048417182c10b52026443d8f41078e19143a481528583392471e8de3078e137c2d487e90e760b02171c09b0b4a0e141af80a510f637b41e387490c1237bc1fc863502c218742e0855f0e3615743d082f8824316941538385015a008417181210b52025c2d783c711261d2433886450cfe1efc343ced70012367a33fced900123682338cedb0012368a2d7d04b209e3b4c32287bf209a08242d780091b35048671e8e41078e1d243048e4307f2058430e855f02421c6c28482de85c716941c2809b014216a417183c711261d2433886450cfe1efc6e980091a9919fe6ea80091a9d19c62d484938cfe375a171ce6f1cd6373c32287bf1cda08242d780091a910a9e1c280ad00420a9c7f882930b520f1c7fc87490c8a124a153c385013602847158dc7078e224c0048d40806b191401a84688427329404d8ca6815b02b41098021054e16a42d28ced0f7633a2153c6d50a22026c0508ccb195e00240928ca909a63322109c0ad0042084c1538d010b5234c43ee83a30a221f7c17142a7813602940508cfb0b5216940c24213815a00842d2867104260a7c2d4868701323cf47a085c50c8a054c10485af1ade0a9c17146879c8a1eec7204685916235ba109c5a50a2216a4343809704260b8c2e286851dae082400485af1b3d084e2d4862f1db617140048a811b460fe410946879c8a39042e282e28d0b17142e5905c858339247228e411bc60b0432287bf1c8519c62d285a90136029405081851bea37c46f682cb0cda19146f987bf04fe42d46f741858a2219c413f818523623a3c6eb84d30cff00246a841858b3e17142e584691d0a39fc2478209030919c6288867123620edc74646718b3e17142348e830966374a334cd210c63026c67f461599ba12ee04d8cb6815b02b4010441b81323caa1d2c09b014a3782056c5a5015a1a1c2d491b11ff102b604d85a91c5e1eec7194021804202b425d8ce683d302a434e4021804218541c281e9074a026c20d8d2a874b09cc1c28d091cd237441e38893095907a6318809b01323cec2d283a503d24152318c5a51cea) (ReplayFast.packedGroup 6 0x3cc0848429075a39ca084c1211ccd03ce050809b015201b401084b1057201f205bc051004101b6010800701e601b401080f302320284052809b0152061405b8197013604220cbc197093621ec6e785a50a2639ac0928150832f0f1c2eb8def1baa2e8c004848f1142353a0c2cac30101046604d86770c4a341432580090936351c72d83c70b4a0b3c72f87bf1cc10426686849b0086341a07cc99b00f903ce05f80f3013602840478e4b1cb2372c0048e4d0596351410384d310ea095472b40f3804203cc07c80030c2d03e616585a5014a026c01080a102361b240e4825b036e1e6c2d487ab04b209fc07c81090232061412e8df1058237ca08cce711cde08746e7410980fa01443758e7081f3010c001826c81e7000c312405180a201f205fc021016f0284054809b0103000c6e8407d8356046c364859d0ff209c415b80f080a306ac08d86a50b3a18e405b402180a201f405f805100fa338c0108ce1197233740f48ce70132025c1a98ccf199a0024656842919ca0be4124407d80a212ec03e8051004202040798353023200dc04d80a1197a32fc6578429001232a2079c03700d901f602884bb0042014403e8081006e026c0508353197a32bc0848009197e10a4654408180a2047a03ec09b197501ee1a9811880a3014401b8213081a014603d805100fa03cc07c811901020b9416940818f02020207cc07d00a203e41698ff11c4a34847f7872101323cac0048ba31b1e123c03c83fd0f061f5489f805f15861bca07cc0f300fa014403d813101f2065c0e88587068e0c6476941d1958607420cbcac3032d03e6098864b20761104004913b063203e20e8c4290aae36820cbc2df0aae390c0c3c0090ce504c60e681b108520d2a079c07d00a2008471c8d2501e640b404e849b205d03ce7f6902b02fa03446cb838907fa40c407985c31e6a09f41d382e281a30024238407d80a201ec010806d00fa034408c80810152026c18f84cc8233192c28e82c5055102061ed813106de122c1da858d230e1bdc3e186b30101034603e8051093602b605484c480fb0084028806d00fa02a404d80a1015a0b4c1d28d411c52371c2898ba3024a123c71a827f01a2142a056c0ad1cb639a45618118815b02b421481191586352a056ce5d1a8e34141ff84e680fb0084028806d0136028405680090142026c05486251b9e37442ab8ac31ba901b604d81d11c4d014603d802100da042403e82f900a20b4c71282490835014602882e504921a1420987f902ee06443c39129059a075422d405180a200241a582f904920a7a03ec17d04fa3494238829700120aac6cb80790c4e14442e28197077a25d41fc873301de15940c8807c8213008404d80a1011e061c16983a5015a209428885f10211061e010808f014a026c0c385f10d3600840478187013617c417f80a902fa0054189831f04932094288810984921fe4394847502110c7e2d18e748627026c2668e8f0a22134c0928e8c85ff026c382427387aa398a0c3c0a10136002415782f905fd023e050809b015207cc7138e4f1cb20e1c6e5406d80f6008403682d3011e3fb47128d211fde1c847f880991e5600246c7807907fa0cb48ac831f0de6017a047c09b01420e947138cff1c5238cc6e38e2b0012350403c83fd065a168c02f8e2f041e0c7c718406d80f600840c3827300da0bac047858705b210a41eb408f80f6061c036802104e605f422c81cd068e38f46948d9b1da60264189820700f221ec047831f021a08a43ab888088b301ec0c3806d004209cc235809908b23cdc2148d6e88d738ec2148d4288b301ec0c3806d004209cc04e809708b23574214844088b301ec0c3802104e601b422c8557085236841a5831f8abe0c4c18f445980f6061c036802104e640f46cc8d2707fe0c4c820855f063f00bc01c80d5063d0bae82790430852368a036c02104e60f7c16f806d00120baa21ec5a31c810bae2d1886685bf0d1c0048ed280db01b4111c009053d01c621e8f3680db01441a580090882155c038809700da390a038c00900a20d2c76c806d8abe002418981db05d601c4111806d0c3a08542ae82de85d7170417544418aee38ea1efce45069f025c0c54273a05634942389035205a00242d18d9720620ffc1d39032830f01ec010809b014209cc0c3834f06620f541ef85a31cd50f7e21486fa87ab168c72f434f855e002417fc5a31ba5061e04d80a905fe0d3c08c81871aaa10a47394119875e39b46838d4904121b4c2018118875f155c2148d4e830f061c7348d490abe0eb62698e70830f10a46a5855f1aa609fc34b8205030d0d3e72e8d471cb6399c68284d307fe39942af8e60866339bc6a884291cc50bfe2ea80a1013602a400482ff0c4a373c6e8855704da375433c827f0b821a5c102831303b60bae2ba858300b214d436142af8012375a139c0a1013639346818e4b1cb2372c0048d45040e0d5c03c83fd0929062e0048eda824f02647a0402f869e1adc01780f080f701ec01b840d042501ee09382eb06a60b4c13982e50152026c0c583ad1ba239d400481d51a9601ec3c3827f03220abc73d42e583620d2c1038429039a0b841a58079075e027472081d505ca0cc41df84dd1c850ebe1a5905503aa0b9419883bf09ba415a1d6c35304e602a404d8677031639f46e88e75001207546a584d30852)) (q (ReplayFast.packedGroup 6 0x2b0c0ad88bb098606542a9808480fb0064048862702ce058c0aa85a300f90556288873708c5036604d905881230244439809b012209e40ec80188123026c00c80d900cb07940be817b08ea178c3b182710b1e019404840d9803203640ec862681b300640ec803701b2410c698904f20be0f340aa906507f6307c3a480970fc23b6c88a90af0012368c001820f01720a24676415581b2413c69880190b9a417c1e68037208606940e4834f1b461a0c04b87550896210c0a0c00319d9036600c80d901bb079c27084750bca165413840d9806e0b6406c85a3209634b482e83fb012e3b5c0048d9f00060cb4107898b19d1036656180190b9a094401b82d90032161c2d1914301b200c467440d99a5a025c76b80091b3e0ff419682ef00f2017423e845d013204ac0d18f3c80fb026479e4019803201f40128021005a036406e8e45026b16a471c40dd803201f40128021012e037401680030269037600c807d004a008406c802d00990366012809e81af0df41c6877c80fb01f401680d70032036412a83dd220a028406e833b0ec2061439f800902fd036606c825481af026c03ec627003201f40aa83dd220a16c40a0821d076a09342c688a7032e035c003821281af035c216419780fa00641ee910502aa08740a0824d114e16341da85b106e20394216415580fa189c00c80d987ba4414412821b01b2040e19d87610461036623c821b104a0f7418588a710260234023407d80e2189a026c00308e100660268019049e026c026801901b1013600c807d01ce453c04d807d01ce456400cc07d009a00640cb87af009e07dc21082b304e20c1408181ab0671040e3d7804f056609c417d8305054a02840aa80a510f6040c33e41559dc2040c0aa4197803201342154149813602a4734401980fa039c00c81d100f900660268273003202a42c8401984e6013403e817d006e1c3c0cb80a510f61cb40ed833b0032104c103801500b2107412d83a902921424377419784e6013400480a1032d09ce2c3804d809a01f4154827301ce0b1604d84cd01520ad62d48e4e84e70aa4139804d05520ad416282cd0142061400883d506610b3604d82a8858b10a415542b5809a02b415442ab815202da154c04d00fa0aa402781ab0f5e013c1598271062e1ebc02782b304e20bec18282dd020618f2154c04d055221c413cc5a3013a415206bc00d099d0136026834504f2035c139c09b04a9035e0268037055609cc2ab8ac301ad0aae04d82798c4e013401b8ac3084e133a026c03700fa09e43d7804f03ee039c159819104e2182c18282ab013603cc10487110f121e641e7804d1ccd0aae01b80e70f5e013c1598271060a182c0fb82ab0bf2013602b83bf00990aae237843284f309e404d8255013600dc0508185001209cc214870484f309e4154ce410b46391213cc2790c4d0a866cb827f80123b3a13cc037099e00dc21480970d0e168c0c582ea81f7002476b407d80fa00b47fc8021013e16a47f6407d80fa00b4010904f013e16a4816407d80fa03e6003802080fb09e407d8021005a03e403e826d2086027c13f426d8aae015c1e3841104f903e6010802d1a4e027c07c826c84f303ec010802d04f2033404f807d01b617e213fc5a92055036e10484550baa0fec02b80430da613b41e583c1207238e460c8c1504fe44843ad90e5012e207c04c85eb05aa04fc1b984e901b501f60168021013e0a8403e9032854316a403e906484ff00046cb4279804200b4693809f00fa09b6692825d808634ba12cc09b039903ee038802d0c4d01c604f802080ab0ff402a406780e2026c07d4025804a019a0d4c1a902e9093e71985a91c4d019e0338771009e07dc2e2800d08a6093a12ac43f0d3109361d89187043b0a841b54213a20a04dc1ee870d231a003429241fb8b52398a0f4c5731c9d07561b0800d071a00ec545877d076a14ec3978b1707e61adc1fa41d18006202a0cbc4871de106166e985a31bad04860e485c10c21046613c82b48063000c01841178f7e3942084c5b90b7a18dc1d040f39ca616a474340cd805a0084040c00305b9014608d81ab0102014205fc66d00a102de04d80a1096100b601080070059027e3fd81ab02361b241ce8a7b0ff207fc33584da80db06ac20a811a805b01b401683a480a306ac08d8051082901060d5811b0d920e743b08a7b00822022016c09f005a0d7c036809b050a453a04fc0210ff600b60368021016e000c05f809f0356046c364859d03fe00b412687ad09a20b4a05fc06d03f6008400080030c4a16a42e28021000601b408b83b70f7601f430940b780da02dc04f80bf0b4a0a1205fc09b1c5d02de0368021017e00040fd806d0c6216a4010806d0c0a191404d80a11c56371c6a087bf078e0874718832b1c6902060de85ed019901b60108007016e01b404080f300f60ab2079c08100da008405080a9013603ca07dc0a51bcd0206010806d014202dc04d81090152000404082b90662046421485a301f6373a08cc0031a75042605080031b9902de0368021016e02a404d80a50c460ae403680210ff61a6a05bc06d004202a404d80a1000202dc079c0010be2020415c8248816f026c0368021016e03cc090811902110486050809b0852000c6e741198142026c6e68e671cc2396c33b82cb0bb503ce6a383af1a9102de05b809b00da) (q (ReplayFast.packedGroup 6 0x1c4479b832f0f11037600c83530a850196028806503ca046c028806502d20374071809d0696339c82a83850dad038e00c805100ca178c275826b1106069c01f80dd032209840f2816901ca1d5c089827d0c7a0b741cd81fd0996051c2d980e3065215b2089cd971b3a369c19d80a7045e028c6b78da51aba048c14684a681bb01440328883032209844488169022603743eb815f0981044e00c88830322098444880dd06a640cc0af8d9681bb0064275826b0bc609bc111406580a2019406e811b03ee044c149811b03ee000404e90551b3a0f1409a4113823607dc14980190002191408d81c9012e044c499814f8e76036206ec06501ba0b4c04e813199ce0e14300839b01ca367436b83a720a9037603280510032191406e8cdd070a04c476280091b1e1b5c7fa804f0f7e06440af8ff6826333741c280190c8a0a4c02787bf03223fdc01183fb0f45037600c864500ca014404b8131001203742ea804f0f7e06443ab814f035a0b242b08da0829f32b40af886281bb006432280dd0fad04c600c8645199a0e143008ed90f7e0a62094c0dd0227000c6ae406580ca3fb413e80190c8a025c15080dd840e0372032c05d00c9037616180d987fa1f6c3f481cf0f05019609882d280ab3fcc2ab905680a3014402a825680af006481585a5133640fa02ac05100aa026c0d8405581360194028805500ae006432287bf1a4e41041e384971fde008416780011b31015e04d902a80ab0194028809b083d014604d805500a2036402b40db84d206a206cc25910fe006202bc05120960194028829a80ab0144010809700063b4a028c09b00aa0764066802101b2036c06e83c700ca01542ea80190c8a014408981510132054c02b8f2a8227008406c80db01ba0f1c08d81c9003201440898c1f00ae1f847fe87211ff6205400484451b1d044e7fb80010eae3684379875881bb097469040d980ca015400c80d91336079c2e0863502020ecc2a585850892044c10a40d980aa036406640db80ca09f4032805501ba40cc0ec8d2500423fb413680da81bb015406cc4fd0031015604d809d00ca006402a80d9012e0374818905508be3b5c0f5905d0e920e140018ce881bb019429c806507e2015404b814f01ba2e742d2801908fe19140be903308e20a841fd800902be083c0df82290322273c094817915a209ec0bb414f829e0e2a048c5cd164602440df81c282ab2c8c048414f83d6006202ac0650042036402a8ff508be00046cf813587fa21441038191029e1d6206ec5a5052d015603280d901ba015431f40dd812e169415040d98c4234b2032c09d013601c4032801903b20d4c82a40d7a0aa10046cf406581360192048c65903c6148a03ec66b0b7d019602e81b10baa006403e806500ba01c412c809d19ce035c82b83fb01220d2a06bc019164605f404b80991daa3cec00481bf0a4501f60d586c90ec229ec1ce866b0f0a16fa032c2e100bb0d4c00cc17d0032017403280d900fa035c12a40d981c2036206bc05d00ca038400c816302ca0be439280d6810b0984721407b84c239da032c01900ca0214054807b00ba00dc03e81e880f701ec02e408580ba01f4722813500f700dc0ea405d80ba019400c405d80ba01f406e807b1c8a133403e805d04aa01f4722801903ce1c9c042817f107901ee02e807b01ba065a079c0031ba501ee02e80dd003201f407982b503b201ea079c07d00ba037415a805d01ba00642e9807d037a09540f380850e4e13e40bf82050d9a0cd418081750bf6064431581810f12205c2d480f31cb20e7c72b40dd803201f406e8e45099a058c0b381551079037617c807d01ba168c0cac0a91c81037600c816305f2059c03e85a31cea39040aa80a51bd9017606e807d0032068c06e807d00ba391401884cc81bb017403e8019032a39542d280dc832b017403e8019032a037606e8e80832b017403e8d0f198e398c7378e45003205f42ea83cd014206140048d5107fa01e434180a5065a017c3aa8df1041e210c0df8e8703921c7a02ec05d00fa00640d1819500ba01f405485a30ff639020cac05d00fa00640ca81a389ea09520cac05d0b4601f43fd80311ce901760ca805c832f01f40548134832b02a403e80190b460764720415b9ca20f9c73f40679c9e07cc0678e5880bb017403e801902f611d42f2827100ce16541ea8475003205ec2f282710b2a05dc0c8807d0b4639fc6618d0b1c82165c6a680a10012374a033c05d02f61794138830702fa05dc0c8847500fa00642e68917038206fc102829100ce06043c6875b0b4639ac6618d0b1a9a0ff44c5405d80fa00640f382550032079c03e805d0b4639ac6618d0b1cfe397c72083fb0142374c0048d4d01230cb4378405d8032079c03e843d2286168c7358cc31a1639d472f80a11ba600246a680a507fa0cb403c82ef1bda017423e845d0256068a03ec0190122174c251807c81b3079c006872709f20c8c11682430f99035e01b80d70fe101f604e807d01b20064048815b03ce0214393817f013222620adc15b013618ba0adc09b02b505fe2e980730501056e0488019206a059c0b18155024d01f603e80190af202440f3872702fa13e41918085045a0be42d4815a80e714444ba80731501056e04d84a4810b032431a864e80fb01f404d859a80fb026c03e407b8ba606f4325850f00f6) (ReplayFast.packedGroup 6 0x8435e8057068600940be806d00ca126c0c880f7058200fc0b980b90a2200b4024810b00c6005201dc0070075010e01a8021004a024201fd0392066020c79a403b87ba44143868137090a0dec10887fd046100b62888461044d008601a803b0042079c0b24021805a0084040801900761eec01a403b8076013401f8043014203ca026c03b006a006401085d3007e010c05491b11ce900fe01d88bf007d010e2d2803f807600d400c80550ba6013401f8035003201540b1804307a601f202ac03f007600b404f8e38807f00ec01f80350042174c00c804d9c7202a48d88e4e807f00d401085d3007e006201dc09b0075010e0b281e302c60f641e985d316461cc402e403b808600dc01d804d0d5100ee00c8035000e038409b80210ba6168401d865d0d21013604e83928087010c0268054808700d402185d323620062026c019006a010c2e9803fa36205940b1813b03c6077c591803f00ce013431e406787a60d3202ec5d30b12105c192840a80a31904353847b0cdd0136286814d05ae041a021c0210102006401a8021017e19140388043009a0264365404d80061342021c04d004100d601a80431c7a017401a80431c7a052401a80431cb6014471e8067005a039c726804f035632fc1c2819103ee38ac00c86450f7e39b4104871110821e3403b91210f9e012418783bf091e2e9c1b24067806a010c72d8e3d00a200642e381e70afe036c73880a5029221ec06786530416070c7398d49011239b2021c01900a2019c3d781f70086033401a808502d2266c0278191016e00dc05380a91cf9029e0718654810b0a9c021c085014e00d4028806701ce05a406e80d30caa19dc02182d281bb01440fb80190f5e03362e082910cc61efa042c051068a00d402880190c8a1efc053806703ee046c027819101ce05a406680a1010a03747148e6101c70b2c86440dd8032037400482c101c638d471883811a81038e02182cb2252353a06ecdc700863752042c0851c9503367338e591c6e3a2c0d68cca814f00d4028806703ee046c00c8057009e064407381691c76389471c8cb9035a0e147218101058e0582042c1231c4d019e02881d901f201440ec802d00a2076401a8e3b1a02014400c8e250042027c08d8e3903920f1c3c88e430b8246c4066405d806e0522028c03500a20174726803500a216d202ec03500a238f400c83530291014601a8051010a017403380a71ca2006472f80e31c5e07941308883023639fc0c880dd19860fec741837f22221fda071c0431cfe02846e980910032191456180091d0a35340a7835680cf0174028803501c6019a05bc037015238b2033c05d006a02dc02e8051006a044c02e808500a200d422a81290b4a006402b833f1646389c13080dd03e609bc03341298bce169400c8e531072048e00c86451cb20b2c0508dcb0012351421780d8814f00dc048405d80a200d40ac805c80f702846e8405d810a014401a801900ba029c06e86770d4600d405482ab00f639f40448e7a814f195c1af8019055610a4142408580a200d40428037012202140538051006a038e01b8112814f038c042c051006a02140538d0b1cbe00b40488e51078e0064322914302b639fc661806d00023a0c1958d4c814f0214053803500a2044e2d280d38152393a053c085006a029c05bc5a51c95029e0288035014d019e72980671cae02246a240a7803219140169143014e169405084551ca6019c72b8dcb01120632053c0190c8a450c21882c101421afa042c051006a00640428353012302a473a408580a2017433b805d00a200d4054802d003205f468483cd010a39ec05b82ad0656024473b408592e6044c73b4051806a390428c803500a200dc71f801106b901460538051006a38ec02e8e3f01a638943518085111e3922069c46b00120d72053c0351c8e0a9c02880350032029c06e8e24814f00d471d80190c8201442ab8e43047e091c352833b00ae12341088e3f0ac60a341ae4051806a006405380511c75029e01a81231c8e390468083cd003201c41a98e3f0922034c51680a71a86390c0aa8de2824700640288035003201c44b98e431c8234041e68e3b02270c843a440e380a2006201ac09b0069037613084eb0d46224402b83430d4a02e406e8762806b0a9c01a4055813a0e2a028c03700760e340088a8b0906199425a84bd088e44c201ac05504ae026c02880e300aa00d412c80e7205a05a47f8804f0322006432281ab0f7e3394826813d0e223b4c3c6800922421d5c1bf403580aa096400c805520a2014407180e7205a05a47f8804f0322157c82687110f1a44840d5834519ca06d401a40e38136015412c80552096017414d40dd86520c7205cc641054612a202ac09b00a9019620a817680af2c8c0f7854902f6069c3d9405580ca015402b801901323cdc11b81b080ab014403286a300aa025c04e809901720b4c3908fed1e562b0c289812505d20a4a05cc0190c8602e40408001025102e605c813104f902e635880191586175c119830d1db2144c5d181c50981015600c86430d4644ec04e835300a901f608d81ab0d9229ec1ce8b4b00f9019604d806500a2037402881e504c2220c0c880e3208236643ab80b9041e03bc3c6807721ca22bc02440e38012110206ec1b11fde006432284410012366406e903f009e1efc0c890410132)))) (q (q (ReplayFast.packedGroup 6 0xc4017803901aa3c8a02ec353014e0e8c1b7836b0b463f64073805c816b02d45618fda816b02d48729121006e3f4c1fd87c1183d02d670883bb016a3f3401b8fd30f3a20745618fdb07f602647918ba30012123c0318a2d072a29cc19685e1027d033e0108fd2819b007c05b40cb8b52113a061c5810a66055a05fc5ab011502e62d180a6816f16ac05340af8b52029a056c00900c5029e70f809b1fb9027e8a1865d0d6d024e7ea809b1c2d02462d28fea811f141c046c3ef1fad022e00e8f68810b16dc13e40838b261abc263407d833e1504145818880ef079c2e3854480e30aac1a5406f806e36f46d98dad00360db46db406d801e0bc46a180971ab901ae6a8809b1b45019e0cf857a80cb14441a9823d04360922031cd3f0136362a030c149039901763de8714808b074c02282190376071a026c327009900f600a803c80b3168432385a1033e190c07887530b75015e53d839d0d6e13640d74055833e05e43df80e901e21d4c32f875080a30054295404d8aea099a01dc1370075012e26980208093169c368404386aa092c28e80cb051e0c5201fc43b0c0e0f8c0ae8fbb0a6e012c122808b00d500ee1258211023900d600a80b2805b0de473a4021854e006600c85ad002a00847c240298c6632e2010c0190b5a008400c8015003a085c011c0150c75008600a86510033005400c80690042008c13e85a7021e40c2011c0190042365c00a8069003e40e4815902d0b4e40c41d380352066008c184902e804719140af80d902da0c42010c02103620d4c010801500321a4c0344021802a006403485a7004217c4720809d0132415479e85010065008600a801900d2008401d8207036605f4011802906a607341fe83a7021a08a41cd89af005a05b42b887a4805b06cc00a82f510fa0e0c4818303050e0d440fc402980320084011801500d200ec10381b302fa00a4016810d04521d5c4d7403b82de05c43c3402d8b560e9c8274023802a01a42d3904b1c82027406b8032804300646a180210046005403485a71b3e032c42d40218032350c6cc8d9b0042008e04e8d9c804300846cf80230c8a0db43df8da0804700543a34021802a169c034401981ca0064010864506a640ac00a8f83003e40e481b80232066127c13f4023802a11b47c14021804200546fd809700123a9a00cc019003e005411f853c803300640168023058211c201ac0150a5d00b601182b9025e0994240818f002a05f40638667072e1be42ac40238032005429e80218b560f7a00cc0210032066446380151f05006632487bf0032008632487bf018600cc00a860e803301bc00ac023002a00dc0218019006a008400a802d0076008c36d804c805b008c00a80370159008e1538015804600d4010880705a600d424d802d009200d40108023100e00943458019006a00844038023005a012401f86eb004a00542d28d93204a022480f4015805a01240be8019006a008400a8050809305f400c80350042005401f86eb0d7a008c4038fff201617fc6c890070112123c2be900c802b1bac012806d002900fe00c803500421af40118807004a0f82016c02d004600d4010880705a500b60118019004200d440386bd001200b402483a5007d014601a8021100e008c012855a807f00d4010880700461c82016c02500021bac35e80570686019424d80f7017205cc01f402380a2008c01680438b4a026c0214051804600b401a8021004a16942044023806a126c02a8023006a01440168021100e009402c85a50add016601a8021004a0164001805d00c21b4c2d2809b22421b946614061806a008401285a508ed017600c80350dd6008401285a5013639fa02cc019006a1bac322805905e21b4c14f91210a2203f428d4059806a008401280590b4a4274269909a80b300d401080250d11015601a849b0042008c01a8051005a009432d8019006a1bac02c8021004a015400187d70da6169489086e519d1015601a8021004a01542964059806a008401284c080a30144056805101c9015614c80350042009424f825e80a3008c016835f0032008401a8009053e0126012800900021bac32280570a220124096846902f611ec33584bf0b0a101a024c47f0a22052c082812d027611ec1f44023805a0d7c00c802100ae0d0c01a802502fa19d411c806d00ca173c07b817300460ce408886670a7e005424484d70271005611c85cf05820052011c02d006a006433a8021004a015c1af806d0472173c1a180f7017201940b9803f015a00d40108025005a196c0108035003219d40128065032201b426087110f1a16943a68ce91c820e1401180fa807f08e42e786a50cea0cfc01f835b011a1a041d0858b0e02014201fc511026500b6016803f00aa16dc33b8021003200d41ee9105090a040c278805706860cec0498049039208443fe85670a1a0534386838306ea1f543cc89330555015601f80ad0059013601a8021100e023a01fc019006a008435e802d100e126c047402d805a03940d8827d0032008402b8343006a0f74882870d0bfa0cec24284f104620e0c02c80930ffa01241fc81c906e61f543cc8933069500b601a802100321af432286eb205640cc104802d206e00fc6cb84130fda100c3698ecf22421d6c24d837700c2149c247812b015e0464232403f806a008400c86bd01a100b600c80350dd6) (ReplayFast.packedGroup 6 0x5c00a801d007616ac04d8099012e41647a080f91db5011604e803a807f174c38683dd04ea44142e484190d5500ee00b801503ba00ec2d38195002e00540ee803b007e16b40548e38807f011401d805b0146211c00b817d007e00540ee80671c8634046e48cb90326165c3304067815200ea02dc00101d200ec02bc01108ad0116022800100c100ee0228001002e00540ee8e690ba600ec11c8362807701140008e69002e00540ee801f1cfa39dc73d8e3f0b56169c2d68e791cea393c01d8e5d00ae02242584057803e39f410185a70b5a0fe473a83551c9d01160008017002a077402280571cee016c00b8e7b003e39f472e83fb0406374471f80890959016e1c88e3e80af005c00a81dd008a015c02d80a91c8e223c0518e3b0022372202dc017003e02a4724405780ae39842068e4280af01147448017002a077400f8e8b0aaa353c05180091ba901160228017002a07741208045002e00540ee857f1055011600b801503ba016c05185ab0b4e01140018dd70afe374a022c017002a0774022805700b616ac27783fb01520eac3f090c306e60e0c00a817d018e391202dc001002e00540ee85ab1cf2190424b888a80af005c00a81dd0b56005c00a81dd00ae169c02d8e630afe397a02dc5ad0b4e19e400b80150186004427980a31bad015e0008017002a397473c857f09e6072a022c017002a077400f8521002e00540ee801f0afe1412000c017002a07742d58017000200540ee85ad1caa169c1cc4001802e00540ee8353048201141a98017006e00540ee801f00ae00043b083bf00ce016c38b80f080cf005c00a817d05020bf4021811480b7007c2d58e8f1cc639bc0358e8d01561d7c2224057808a0d4c01b8017002a077400f85ab016a03646638e631a1e39bc38b819307f6165c746806b03060aba022c353002e00540ee801f00b602d200bc0170106026c05080a9067a022c04180a1013601dc00b8067033e011400785990b3a05e46e5805706b1022e00b807700ce020c050809b001e1542041c01700ee019c041808b05ba219c1a9851e8117003c00b4083802e003c00b807701060b74324849710ce16942268470810701dc00b8067033e034c10c807502ed0116022801680ef074c00b407580ae067c24c86e101062d2a02bc0390ea61b842634017802e015c2838e1880af027400b80f2809b02447f14041868a1c5c0268262802f022c0f5801701a2022c05385ab01962b0c03b8f66802f010400b808b0b9a0d4c05385a30b5606f402b80fb0202196410f80fd017e0d2403a86288203015c1a980a70b56168c045806900ee103a07ec057011617340de8353014e168c48b8659043e108c38980fd03ce103a07ec0a70b56168c1318f6e80af2b0c045404181a2022c2e681bd008207ac32c80a70b4616ac07e8f6719a6015c7b740fd83ce000466d404181fa03ec32280a70b4616ac03481e70196010466d40fd811603ec3258645014e168c2d58069023601dc66d40fba286022a068c08b0b52034205fc1e503da3dba045c08b01fa02fc0538353112d022e07e85a501f600dc2d681d9011503f601b80fd011602fc0538353097103f605f80a706a63f440ec87f4817f00dc05f85a301fa07647ec40fd8136076470d40fb8136386a07cc009050103de04b8ec281e7026c7eb4039833a00e2020c003008101f6033807c81e30d4c1e840458b9a0112021c037008503a633b81b081c7005404940e19c46026c7f040db80b634c206cc03706a602d403f804281af0d4c71940d183d6029a061ce571ca215fc72a4051802a01447ba40c19daa00dc76840b587a2030203bc63500ed023e38a87c70d6e186415d877a80b30d4c05b4013818602a400983710186023c2e180b503a61b8c06b800500b2464406685a90fe503368328d31209e33b41f39034816b030c06d85068027036c04785c3016a004c7e89191015d004e06d80b5011e170c8c880cd002640aa066c5a90026410a061c0db011e170c06180b50b420d1432188cd205d030e06880c306e2036406d808f0b863f5c817800500b21b8c06b8ce720ae34ac1f390488187036434785c30186168402c915f0c8603340cf80dd81a603562ce80d481af067c002808f086a0c6c06b40c381b6030a06cc0db03a6030c0e980d901b6023c25c40db802a007c06cc0d10c75006600a80191ee903360f8819b0f99030e06680a9015e030c1f740cd811e225a05ac0b5006e266c04782c4816b033405a40d7833e212c3f585b8819b170c8c880cd03a6079c0fa81f10b86067c02c82e701a60356005817904560d0413840d3833e02ec007829502f103460478ac3057903362cc81d2816b0d1405a40c38b8646c2047c0cd011e007c061863a819b023c0e980cd1336029a066c5ab011e074c0618069046a028c0048ea28187023c0e9808f06a600dc56180cd0a79023e1a2808e816b285c7f4408f816a005404740b581ce2d04321800b0b32067c00781f502f203a405a836f0bea1eb205ac3670bd2030c10e405f802a017c00a8e1080bf1694709805f0152386202fc01500bb0d4c05c40398ea616e2018c3fb0ad500be1dd80ad006e3f4c0178fdb07f63f341d1820d065a2f5c02f8fd901ce347c018807919b100be1a980a722a60eec00483bb016a01741f2855f06a600dc7e983a300c60bbc70885ef0132)) (q (ReplayFast.packedGroup 6 0x7c406e40318026004400a84fe8027004400a809b006e004c0078e148027010c02080110136004c271851300620114007801501c6038470e82cb10be02b2022c01500020112018c011002a026c0008031008b003c70740318082004c2898043002200f4271800f002a038c07080a70596002403183fd07561f943f488450e760ccc0db8121081d004e02180410022005404d8001006e049400780e31c42383c02f840f00260384165805919fa011470983530006002465a806300620bbc0478e1c80b3005400980e10002383c0048003009e1ebc03182b3062e186c138803d1c39011600a801301c2000470780451c3a012601e80ae808b186c056404381360104008800100ca00dc0218e4b0b4a397c3dd81fa8087010402180010022019400a809b008a003c70940458082144402181250012126c000801100ca026c2d485a5008a38bc74282551a9a3a0c16586450192186c73f4045802a1eec00780a680870104000801100ca028404d8dcb0b5216946eb87bb1ba50106052809b014237040088015001e377a008c09b03a6010400885ad00b1010602081d30142026c00080451bee16ac2d680a706a61914021804900121efc23940458082081c02080510142026c00085ad0b4e01141a98645022e20ea022c5ab0925010604d8041008a32cc2d585ad198e0d4c65d4045808a0d4c00180a1013608046e140458142026c001861f1b850106022809b00a203b400f87890f3216b402c8041037101662d580011c4e000406b405189aa01a2022c1d3013637dc0e9809b00b212da020c2cb00820384007861680830b2c04d8015008219141a980371cce396400085ad0b4a00ac3df8fc28083005474785ab1c1900f600e800f002a0d4c44d86450f7e169400a840e803b0a7c01e804108ce005400e83ba808305ac1a98041014200842d681d31fa1010e0e98ebe8083180c32283530b5a145201ec6450f7e00f41a98001016500f600a829f00021b6400ecac309fa19141a98037003a00f409684650a121b7435684be807b067c0028353006e11ec08480338cd61c6200ec19f0d8a063c26b87b48037000401b80cf1fdd004600080511ec500060218011010e007400085ad0be5000600b80110036019c01983fd00de00f40438001003a007c04d8dd700763a040018503198e01046874011802201bc043835320be005c00e801f008a419406d80011db6006c033803307fa00f40018ced0083064c03c80ef040a01040e34045802e007400f808700220d4c83480011db600cc033820f008a19248338445103e446c0768140808b00f42d04011807a011400840338066021c03580438c8a0d4c01e9143002100f600e85a70b9a020c01e85cd0b8e021c0008017003a007c82f82c11dad00f62e685c70b3e00cc0338017003a007c00d803d00de367c82e90630086418201ec0330b8e021c00e803d00de427c1a988c080df169c00e403d803a01bc2d3803c80df171c00b801d003e01bc27d8353028901be2e685c7003a006c00b838105a20d4c062403d8b9a171c043801d00d616b40374033801200cc043800100fe00f404483530136375a044c08700023ba40f58010807b171c000801d11960d4c1fb4033810e000400e8033007a0d4c0c5403d807a0042019c01d008a087c48b8353008200ca043c5ab0039019e033801d006e16ac2d68e4b006e0d4c73140678136019a03fc5ad0039019e01b801d00ce0d4c4344067806e1a4c00e405ba28600ea01ec5c71191000601e80970001011600b801503d614ba01ec0970b9a028400e91b10efd007600e8645002e005413b803c803b0114050805b002e0054034803d003a245c10f8eb5008210da02dc017002a00240344045802e00540228f8306a63e3c034803d003a245c10f85a300823e2a022c017002a01a401e801d043e245c0208017002a00f400e85cd094100f600b80150505006e00b8015008a016c00d8069012a007200dc05b002e00f400d8067010e0d4c03f8032810f006c02d85d30bbd019e006805a8037016c00d805b002e019c01e801501360362033c5ad0b5617ca02dc05b0b5a019c02d808720e20d4c07540878b4e016a033c87f00b6021c272805b808a005c00a8069003a087c48b805b06a63ec42d180411f5d016e0228017002a00740348917043e3e5c0208017002a153a022c017002a00dc0228fa50b5616b4840835320d501160068017002a025403485d3007a011401b80f523621dca022c017002a0254034803f806e19ec2b44011802216b401f803b013640ca01fc03b013a00442d68083205e06f4006803f2056004400b801f207240b41fd903704063b3c3468645008600246cb4043841e0fb407f849c807f004402285ad07d5004600b80150539003600b8015053a00ec041803f001a16ac438400d801a0044021805b00ce01de1ed82f280cf00fc15f405b8a8e0c2c1dc850d2279010e31e803f801a1eec006804301061a32008c03b0106004404e88c3050216b414b40118be2003602d803b002200fc2d3800d013640fa01fc017002a003429e40118076005c00a806900ee005c01d805b007e019c140809b002a01a42d3903f20aa00444594083813600ea02dc0170076005400e805b00ef026c4644067802e00f400a817d09ed016e01d809b00b60d4c0228017002a1b0400e405b808a) (q (ReplayFast.packedGroup 6 0xb2006c00f0026000400a809b1cf9001e006800100e20024009800f000600040058015013639f4165879f0f2e169c2d58679000e39e473a801103ae0de200ac0a9001d004e005801f0011003e00580210005002e0058012801b000408f85f680130024005c00f000212aa004c0510012002c00a85068017000400a8e1880130054000809d01e5000e00088550036000c00485ab0b4e002c2a680030012006c2d585a700160064320809d00b5002e000801920b215fc82a40098152002404d800106c6006a004c019000625cc041400380060024444800300090026000800320b6000404d8e7a8007000400e802300063cec04080010016006400b80151f1216ac82c82a700220094824800d0b4e002482a40258002339c6ce8019002e00547c480251a560e3c360402580020ff400c8017002a3e240c9801f0b2e169c03c905720aa03bc2e68336801700041e440038002008c00c8017003a006c00f809b0076000c2d58e790b4e002c73a40038002006401d8017003e352c8a1864d000633040c987f70b4e1e3473a874d21ca0e3c0048d091cd217641c883830022027c06f836880070004001807a80470074054801b0046000400c800d002e007c2d391450c9a02740048e408047015c00c80170152006c00f80110046009404e8d430aaa3922012c00100c1008e00080e48037000400d8018803b000404280190b5a000400dc023002d006600082d28027141c000808c80230004074400b922e087c2ba823b04c5002603b835507b6132420540059046000600485a700120004009800b00220d4c0f080430009004600280130002010c810400b8b560022002c0050026009a004c019000a00240348015004a00140048069002a00741a9800900d2001400a80a70b46001400a801a801300440058009002a00a400085a51eee0d4c25740298012000400980150022010c7bf401180260004005801106a60ac2008c0010026002c01a80088017010c004c0110026002c1a980050052386c00480328053001405c4027802200a2005c02f000b002c002801100a600ac013400580a611340e9819f000a05e2013c0130c4d0016007800b03a60014008802b0842004c000859903fe009c0188626804f074c00c8039017608842cc8027056e131c1c180370022115401e803f0182025c71d403f802200ac01f8041002600048ac403f802205f40098797218602c41b9858707fa101201ec0110a5900e60e9802b001e0a52015c03d0031007600980ca803300640088013003a0014014cfd900ba089200ec01d0032004466c800f0051007600c8011002600743fa802b070a00e4008801303a6166400581c90b4a417417a8d9e803b0064008801d06a60bb47e8401d8022004c3138013007e00740e9403f80320044009915480730064008801300023fd47e681d3003a18fa00cc0110026000401b802110520062019c01301ed00be0098802805700ac009803703a60074008841e805700dc009802b00660054017403386a6004c01b804c805700ac00a8013006e00be01f853c8057004c01b80b91fd5006e00980111fb1004e009801b002600bc01b802b002221aa015c001006e004c01580111fdd00ae01b801300220d1401987bb207600ac27e9041208a411c00580550b3100ce0088013006e00bc2fc402b806e004c008802f20561b3c32485a1028601f2009c011008e00bc009802b03a600cc81984fd007100ce0178047002600ac0e985a90066419401cc19f0c6a157c01c4033805e011c009802b03a6175401b864509fa390c002819f10c6013c37383851a5e41341e38609030e1d5a015c037000200647b28fd100923f6a012c03d014d004e023803700020064009802519b2000c1dd4025805e011c01b80010032004c7e883450c0600ac2d480a701c20164019806305b61b9468f87d50776009440b82c101c602f47ef4033808e00dc000801900120eea009c0470002180c015802f006617140098025008a46c406982970a222a044ba8733001e0bda022c0050b52011c0008603005600cc01280130b8a0164022806d236233b416d8d30808b46c40698073008900ce02380010c0600ac02c802f006640b4002819f19ca013c69482db001601b2019c033005e0bb2019c0470002180c01586e30066003c21240338b52180c1e183c7070628b42478005008e0004015802f019a1914263803308c901660238037000200640178f751f9a3fb42d48ff90c8a13f4002819f0dce3fdc66e804f1fe20e141e18d20808f00bc00080470022008428b404782d6074c01780110971010e0088020805f010c0008353005e004402380b6808700bc0b581d2805f00bc0e9844d00be016401781d301ce0d4c000819f0b32010c05d81f101a9017e02c802f03a60d4c1298bf901a50166007802e80ab07242e8806c805f14c4017401b8022006a017c001006e00bc0088018805f024c0088001005e3d92023c0210d6901162d481271c8900e601c8498808700040cf844d0b3205e402a81a103fd010605d84390b3100c6000806507ba20941b5823108a2110c02388a6803b0d4c22680750b31004e32486e6802300dc00986250026010c050809b1b9e00c400980110142026c0208dcb0b5216946eb8dd3003a00140cf8dd5195e013c1c283c319f101060008353030a16640cf844d00aa) (ReplayFast.packedGroup 1 0x7001e001400780130002000c00580a9013601c40258e7c800f0024007800b000600040038193002a19e42d385ab001a0b2c04d84cd2192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35679 : (runProg 6 (evenMask 217) (s35679,get4 s35679 0) p35679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h89 h115 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s35679 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3733,Z7644,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1146,Z5607,Z1146,Z1146⟩,⟨Z1994,Z6464,Z1994,Z1994⟩,⟨(R Z2786 u114 114),(R Z7207 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z372,Z4818,Z7773,Z372⟩,⟨Z1376,Z5834,Z1376,Z1376⟩,⟨Z2170,Z6652,Z2170,Z2170⟩,⟨Z3018,(R Z7284 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z660,Z5146,Z660,Z660⟩,⟨(R u96 Z1549 96),Z6108,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R (R Z6906 u74 74) u89 89),Z2329,Z2329⟩,⟨Z3208,Z7389,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5423,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6264,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z7087,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,Z7509,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3826,Z7679,(R (R Z164 u2 2) u3 3)⟩,⟨Z1192,Z5689,Z1192,Z1192⟩,⟨Z2022,(R Z6502 u89 89),Z2022,Z2022⟩,⟨(R Z2834 u115 115),(R Z7225 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4929,Z7847,(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1420 32),Z5934,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6710,Z2218,Z2218⟩,⟨(R Z3077 u52 52),Z7306,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z697,Z5211,Z697,Z697⟩,⟨(R u96 Z1599 96),Z6142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R Z6971 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7410,Z3264,Z3264⟩⟩,⟨⟨(R u116 Z1022 116),Z5496,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1866,(R Z6306 u89 89),Z1866,Z1866⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7124 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3527,Z7529,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z289,Z3866,(R Z7701 u89 89),Z289⟩,⟨(R u96 Z1229 96),Z5728,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z6540,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R (R Z7243 u74 74) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u9 Z524 9),Z5061,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1476,Z6014,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6757 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3133,Z7324,Z3133,Z3133⟩⟩,⟨⟨Z748,Z5255,Z748,Z748⟩,⟨(R u96 Z1644 96),(R Z6184 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R Z7041 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R Z7441 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z1090 u81 81),Z5531,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1928,Z6368,Z1928,Z1928⟩,⟨(R u113 Z2708 113),(R Z7173 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3616,Z7559,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3885,(R Z7725 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,⟨(R Z2130 u97 97),Z6604,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2978,(R Z7261 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z616,Z5100,Z616,Z616⟩,⟨(R Z1515 u89 89),Z6062,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),(R Z6829 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3164,Z7354,Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5287,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 Z1724 50),(R Z6222 u74 74),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2432 112),Z7060,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,Z7482,Z3393,Z3393⟩⟩,⟨⟨Z1124,Z5565,Z1124,Z1124⟩,⟨Z1959,Z6414,Z1959,Z1959⟩,⟨Z2750,(R Z7190 u74 74),Z2750,Z2750⟩,⟨Z3663,(R Z7587 u89 89),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3759,Z7649,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1161,Z5652,Z1161,Z1161⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨Z2797,(R Z7212 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z379,Z4848,Z7789,Z379⟩,⟨Z1395,Z5855,Z1395,Z1395⟩,⟨(R Z2184 u74 74),Z6684,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3031,(R Z7288 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5164,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z6118,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,(R Z6910 u74 74),Z2334,Z2334⟩,⟨Z3225,Z7395,Z3225,Z3225⟩⟩,⟨⟨(R u67 Z968 67),Z5448,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1845,Z6276,Z1845,Z1845⟩,⟨(R u112 Z2476 112),Z7094,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3501,(R Z7515 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3830,Z7685,(R u67 Z176 67)⟩,⟨Z1197,Z5696,Z1197,Z1197⟩,⟨Z2026,(R Z6507 u89 89),Z2026,Z2026⟩,⟨(R Z2839 u115 115),(R Z7229 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4971,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1431 32),Z5960,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6731 u74 74),Z2226,Z2226⟩,⟨(R u116 Z3086 116),Z7310,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),Z6156,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z6984 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7420,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u116 Z1030 116),Z5502,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6332,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7129,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3555,Z7534,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3873,(R Z7705 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z5738,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6564,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u67 Z543 67),Z5065,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1483,Z6028,Z1483,Z1483⟩,⟨(R u48 Z2255 48),(R Z6762 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3143,Z7335,Z3143,Z3143⟩⟩,⟨⟨Z763,Z5260,Z763,Z763⟩,⟨(R u96 Z1648 96),(R (R Z6191 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R Z7045 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,Z7446,Z3351,Z3351⟩⟩,⟨⟨Z1095,Z5538,Z1095,Z1095⟩,⟨Z1932,Z6386,Z1932,Z1932⟩,⟨(R u113 Z2718 113),(R (R Z7177 u74 74) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3620,Z7565,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z335,Z4751,(R Z7731 u89 89),Z335⟩,⟨Z1348,Z5810,Z1348,Z1348⟩,⟨(R (R Z2135 u73 73) u97 97),Z6618,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2985,(R Z7265 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R u32 Z1520 32),Z6072,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2309,(R Z6834 u89 89),Z2309,Z2309⟩,⟨Z3175,Z7359,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5298,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6238,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z7066,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7492,Z3399,Z3399⟩⟩,⟨⟨Z1129,Z5576,Z1129,Z1129⟩,⟨Z1968,Z6424,Z1968,Z1968⟩,⟨Z2754,(R Z7194 u74 74),Z2754,Z2754⟩,⟨Z3670,Z7598,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3763,Z7655,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1177,Z5671,Z1177,Z1177⟩,⟨Z2014,Z6488,Z2014,Z2014⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7216 u74 74) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4882,Z7800,Z403⟩,⟨(R Z1407 u89 89),Z5862,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2203,Z6692,Z2203,Z2203⟩,⟨Z3041,Z7293,Z3041,Z3041⟩⟩,⟨⟨Z677,Z5183,Z677,Z677⟩,⟨(R u32 Z1574 32),(R Z6126 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,(R Z6915 u74 74),Z2339,Z2339⟩,⟨Z3234,(R Z7400 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z989,Z5462,Z989,Z989⟩,⟨(R u116 Z1850 116),Z6284,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2480 112),Z7108,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R Z7520 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3855,(R Z7692 u89 89),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R Z6518 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2865 u52 52),(R Z7234 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z472,Z5007,Z472,Z472⟩,⟨(R u96 Z1446 96),Z5982,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,(R Z6749 u74 74),Z2230,Z2230⟩,⟨Z3105,Z7315,Z3105,Z3105⟩⟩,⟨⟨Z737,Z5230,Z737,Z737⟩,⟨(R u96 Z1607 96),Z6168,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R Z6989 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7429,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1036,Z5521,Z1036,Z1036⟩,⟨Z1905,Z6348,Z1905,Z1905⟩,⟨(R u116 Z2672 116),Z7134,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3572,Z7543,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z300,Z3877,(R Z7710 u89 89),Z300⟩,⟨(R u96 Z1245 96),Z5744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6576,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2957 50),(R Z7252 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z557,Z5069,Z557,Z557⟩,⟨Z1489,(R Z6036 u74 74),Z1489,Z1489⟩,⟨(R u112 Z2269 112),Z6786,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3152,(R Z7344 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z772,Z5264,Z772,Z772⟩,⟨(R u96 Z1652 96),(R Z6198 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R Z7050 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩,⟨⟨Z1102,Z5553,Z1102,Z1102⟩,⟨Z1950,Z6398,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z7181 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3642,(R Z7578 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4763,Z7743,(R u67 Z345 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5823,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2146,Z6628,Z2146,Z2146⟩,⟨(R Z2994 u114 114),(R Z7270 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z628,Z5137,Z628,Z628⟩,⟨(R u32 Z1531 32),Z6088,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R Z6838 u89 89),Z2313,Z2313⟩,⟨Z3182,Z7372,Z3182,Z3182⟩⟩,⟨⟨(R u50 Z901 50),Z5306,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1765,Z6246,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z7072,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3437,Z7498,Z3437,Z3437⟩⟩,⟨⟨Z1134,Z5582,Z1134,Z1134⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨Z2774,(R Z7199 u74 74),Z2774,Z2774⟩,⟨Z3680,(R Z7635 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3822,Z7668,Z158⟩,⟨Z1187,Z5683,Z1187,Z1187⟩,⟨Z2018,(R Z6495 u89 89),Z2018,Z2018⟩,⟨Z2821,(R Z7220 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4910,Z7843,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1411,Z5871,Z1411,Z1411⟩,⟨Z2209,Z6702,Z2209,Z2209⟩,⟨(R Z3049 u115 115),Z7297,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z681,Z5189,Z681,Z681⟩,⟨(R u32 Z1578 32),Z6134,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z6945,Z2343,Z2343⟩,⟨Z3258,Z7406,Z3258,Z3258⟩⟩,⟨⟨(R Z1015 u52 52),Z5482,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1857,Z6292,Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z7119 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,Z7524,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z263,Z3861,(R Z7696 u89 89),Z263⟩,⟨(R u32 Z1216 32),Z5721,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z6528 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2873 116),(R (R Z7238 u74 74) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u9 Z515 9),Z5057,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1456 96),Z5996,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R (R Z6753 u74 74) u89 89),Z2236,Z2236⟩,⟨Z3121,Z7319,Z3121,Z3121⟩⟩,⟨⟨Z741,Z5247,Z741,Z741⟩,⟨(R u32 Z1633 32),(R Z6176 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z7017,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,(R Z7436 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5527,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6356,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7149,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3594,Z7548,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z320,Z3881,(R Z7715 u89 89),Z320⟩,⟨(R (R Z1276 u17 17) u57 57),Z5749,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2110,Z6592,Z2110,Z2110⟩,⟨(R u50 Z2964 50),(R Z7256 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z588,Z5077,Z588,Z588⟩,⟨Z1507,Z6052,Z1507,Z1507⟩,⟨(R u112 Z2280 112),(R Z6807 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3156,(R Z7349 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z777,Z5272,Z777,Z777⟩,⟨(R u96 Z1656 96),(R Z6208 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z7054,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,Z7470,Z3385,Z3385⟩⟩,⟨⟨Z1116,Z5561,Z1116,Z1116⟩,⟨Z1955,(R Z6406 u89 89),Z1955,Z1955⟩,⟨(R u50 Z2746 50),(R Z7186 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3649,(R Z7583 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z354,Z4799,Z7759,Z354⟩,⟨Z1360,Z5827,Z1360,Z1360⟩,⟨Z2164,Z6642,Z2164,Z2164⟩,⟨Z2999,(R Z7275 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u9 Z637 9),Z5142,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1535 32),Z6098,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2320,(R Z6901 u74 74),Z2320,Z2320⟩,⟨Z3201,Z7378,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5368,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z6256,Z1796,Z1796⟩,⟨(R u48 Z2465 48),Z7082,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3454,Z7503,Z3454,Z3454⟩⟩,⟨⟨Z1142,Z5586,Z1142,Z1142⟩,⟨Z1977,(R Z6452 u89 89),Z1977,Z1977⟩,⟨(R Z2781 u114 114),(R Z7203 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3715,(R Z7640 u89 89),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3741,Z7645,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1147,Z5624,Z1147,Z1147⟩,⟨Z1996,Z6468,Z1996,Z1996⟩,⟨Z2787,(R Z7208 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z374,Z4822,Z7779,Z374⟩,⟨Z1380,Z5836,Z1380,Z1380⟩,⟨Z2176,Z6676,Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7285 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5147,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z6110,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,(R Z6907 u74 74),Z2330,Z2330⟩,⟨Z3210,Z7390,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5427,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6266,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z7088,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,(R Z7512 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3827,Z7680,(R (R Z165 u2 2) u3 3)⟩,⟨Z1194,Z5692,Z1194,Z1194⟩,⟨Z2023,(R Z6504 u89 89),Z2023,Z2023⟩,⟨(R Z2835 u115 115),(R Z7226 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4932,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1425 32),Z5951,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z6712,Z2219,Z2219⟩,⟨(R Z3078 u52 52),Z7307,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z706,Z5213,Z706,Z706⟩,⟨(R u96 Z1600 96),Z6144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z6975,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7412 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u116 Z1024 116),Z5497,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1871,(R Z6308 u89 89),Z1871,Z1871⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7125 u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3528,Z7530,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z293,Z3868,(R Z7702 u89 89),Z293⟩,⟨(R u96 Z1232 96),Z5730,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6552,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R (R Z7244 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u9 Z525 9),Z5062,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1477,Z6020,Z1477,Z1477⟩,⟨(R u48 Z2248 48),(R Z6759 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,Z7327,Z3137,Z3137⟩⟩,⟨⟨Z749,Z5257,Z749,Z749⟩,⟨(R u96 Z1645 96),(R Z6186 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,(R Z7442 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5534,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1929,Z6370,Z1929,Z1929⟩,⟨(R u113 Z2712 113),(R Z7174 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3617,Z7560,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3886,(R Z7726 u89 89),(R u67 Z331 67)⟩,⟨Z1329,Z5792,Z1329,Z1329⟩,⟨(R (R Z2131 u73 73) u97 97),Z6612,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2979,(R Z7262 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R Z617 u74 74),Z5103,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1516,Z6064,Z1516,Z1516⟩,⟨Z2295,(R Z6830 u89 89),Z2295,Z2295⟩,⟨Z3166,Z7355,Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5288,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u50 Z1729 50),(R Z6224 u74 74),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2433 112),Z7063,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,Z7489,Z3394,Z3394⟩⟩,⟨⟨Z1126,Z5568,Z1126,Z1126⟩,⟨Z1960,Z6416,Z1960,Z1960⟩,⟨(R u50 Z2751 50),(R (R Z7191 u74 74) u89 89),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3665,Z7588,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3760,Z7650,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1162,Z5658,Z1162,Z1162⟩,⟨Z2007,Z6480,Z2007,Z2007⟩,⟨Z2807,(R Z7213 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z380,Z4854,Z7790,Z380⟩,⟨Z1404,Z5856,Z1404,Z1404⟩,⟨(R Z2185 u74 74),Z6686,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3032,(R Z7289 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5167,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z6120,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,(R Z6912 u74 74),Z2335,Z2335⟩,⟨Z3226,Z7396,Z3226,Z3226⟩⟩,⟨⟨(R u67 Z970 67),Z5453,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1846,Z6278,Z1846,Z1846⟩,⟨(R u112 Z2477 112),(R Z7096 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3503,(R Z7517 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3831,(R Z7688 u89 89),(R u67 Z177 67)⟩,⟨Z1198,Z5697,Z1198,Z1198⟩,⟨Z2027,(R Z6508 u89 89),Z2027,Z2027⟩,⟨Z2840,(R Z7230 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u9 Z460 9),Z4996,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1432 32),(R Z5964 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6734,Z2227,Z2227⟩,⟨(R u116 Z3087 116),Z7311,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z724,Z5223,Z724,Z724⟩,⟨(R u96 Z1604 96),Z6160,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z6985 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7423 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u116 Z1031 116),Z5505,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6334,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7130,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3559,Z7535,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3874,(R Z7707 u89 89),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5741,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6568,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7248 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z5066,Z545,Z545⟩,⟨Z1484,Z6030,Z1484,Z1484⟩,⟨(R u48 Z2259 48),(R Z6763 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3145,Z7338,Z3145,Z3145⟩⟩,⟨⟨Z764,Z5261,Z764,Z764⟩,⟨(R u96 Z1649 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z7046 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,Z7448,Z3352,Z3352⟩⟩,⟨⟨Z1099,Z5540,Z1099,Z1099⟩,⟨Z1933,Z6388,Z1933,Z1933⟩,⟨(R u113 Z2719 113),(R Z7178 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3632,Z7566,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z336,Z4754,Z7733,Z336⟩,⟨Z1351,Z5813,Z1351,Z1351⟩,⟨Z2136,Z6620,Z2136,Z2136⟩,⟨Z2988,(R Z7267 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u32 Z1521 32),Z6076,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,(R Z6835 u89 89),Z2310,Z2310⟩,⟨Z3179,Z7360,Z3179,Z3179⟩⟩,⟨⟨Z883,Z5303,Z883,Z883⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6240,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z7067,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,Z7493,Z3433,Z3433⟩⟩,⟨⟨Z1130,Z5577,Z1130,Z1130⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z2763,(R Z7195 u74 74),Z2763,Z2763⟩,⟨Z3672,Z7600,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3764,Z7657,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1178,Z5679,Z1178,Z1178⟩,⟨Z2015,Z6492,Z2015,Z2015⟩,⟨Z2815,(R Z7217 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z404,Z4900,Z7809,Z404⟩,⟨(R Z1408 u89 89),Z5864,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2204,Z6696,Z2204,Z2204⟩,⟨Z3044,Z7294,Z3044,Z3044⟩⟩,⟨⟨Z678,Z5184,Z678,Z678⟩,⟨(R u32 Z1575 32),(R Z6128 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,(R Z6916 u74 74),Z2340,Z2340⟩,⟨Z3235,Z7401,Z3235,Z3235⟩⟩,⟨⟨Z992,Z5463,Z992,Z992⟩,⟨(R u116 Z1852 116),Z6286,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2481 112),Z7113,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R Z7521 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3858,(R Z7693 u89 89),Z247⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z6520 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R Z7235 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z475,Z5028,Z475,Z475⟩,⟨(R u96 Z1450 96),Z5984,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,(R Z6750 u74 74),Z2231,Z2231⟩,⟨Z3108,Z7316,Z3108,Z3108⟩⟩,⟨⟨Z738,Z5231,Z738,Z738⟩,⟨(R u96 Z1608 96),(R Z6170 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R Z6991 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩,⟨⟨Z1042,Z5524,Z1042,Z1042⟩,⟨Z1911,Z6350,Z1911,Z1911⟩,⟨(R u116 Z2673 116),Z7140,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3578,Z7544,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z308,Z3878,(R Z7711 u89 89),Z308⟩,⟨(R u96 Z1247 96),Z5745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6584,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R Z7253 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u67 Z558 67),Z5070,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1500,Z6040,Z1500,Z1500⟩,⟨(R u112 Z2273 112),Z6793,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3153,(R Z7345 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z773,Z5265,Z773,Z773⟩,⟨(R u96 Z1653 96),(R Z6200 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),(R Z7051 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,Z7452,Z3378,Z3378⟩⟩,⟨⟨Z1103,Z5558,Z1103,Z1103⟩,⟨Z1951,Z6400,Z1951,Z1951⟩,⟨(R u113 Z2726 113),(R Z7183 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3644,(R Z7579 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z346,Z4773,Z7745,Z346⟩,⟨(R (R Z1357 u74 74) u89 89),Z5824,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2156,Z6634,Z2156,Z2156⟩,⟨(R Z2996 u114 114),(R Z7271 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u9 Z630 9),Z5139,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1532 32),Z6090,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,Z6851,Z2314,Z2314⟩,⟨Z3184,Z7374,Z3184,Z3184⟩⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6248,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z7075,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3439,Z7500,Z3439,Z3439⟩⟩,⟨⟨Z1138,Z5583,Z1138,Z1138⟩,⟨Z1974,Z6444,Z1974,Z1974⟩,⟨Z2775,(R Z7200 u74 74),Z2775,Z2775⟩,⟨Z3704,(R Z7636 u89 89),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3823,Z7669,Z159⟩,⟨Z1188,Z5684,Z1188,Z1188⟩,⟨Z2019,(R Z6496 u89 89),Z2019,Z2019⟩,⟨Z2822,(R Z7222 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4916,Z7844,(R u9 (R u1 Z414 1) 9)⟩,⟨(R Z1412 u89 89),Z5872,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2212,Z6704,Z2212,Z2212⟩,⟨(R Z3050 u115 115),Z7300,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z689,Z5192,Z689,Z689⟩,⟨(R u32 Z1580 32),Z6136,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,(R Z6948 u89 89),Z2344,Z2344⟩,⟨Z3260,Z7407,Z3260,Z3260⟩⟩,⟨⟨Z1016,Z5484,Z1016,Z1016⟩,⟨(R u116 Z1858 116),Z6298,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2485 112),(R Z7120 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,Z7526,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z267,Z3862,(R Z7697 u89 89),Z267⟩,⟨(R u32 Z1218 32),Z5723,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z6530 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2878 116),(R (R Z7239 u74 74) u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z518,Z5058,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5998,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R Z6754 u74 74),Z2237,Z2237⟩,⟨(R (R Z3130 u53 53) u57 57),Z7320,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z742,Z5252,Z742,Z742⟩,⟨(R u32 Z1636 32),(R Z6178 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),(R Z7037 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3328,(R Z7437 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1070,Z5528,Z1070,Z1070⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6358 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7153,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3613,Z7549,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3882,(R Z7716 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z5750,Z1307,Z1307⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,⟨Z2965,(R Z7257 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨Z1512,Z6054,Z1512,Z1512⟩,⟨(R u112 Z2281 112),Z6813,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3157,(R Z7350 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5277,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6214 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z7056,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,Z7471,Z3388,Z3388⟩⟩,⟨⟨Z1119,Z5562,Z1119,Z1119⟩,⟨Z1956,(R Z6408 u89 89),Z1956,Z1956⟩,⟨(R u50 Z2747 50),(R Z7187 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3651,(R Z7584 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z356,Z4804,Z7760,Z356⟩,⟨Z1371,Z5830,Z1371,Z1371⟩,⟨Z2165,Z6644,Z2165,Z2165⟩,⟨Z3005,(R Z7276 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z647,Z5143,Z647,Z647⟩,⟨(R u96 Z1546 96),(R Z6102 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R Z6902 u74 74),Z2326,Z2326⟩,⟨Z3202,Z7379,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5414,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1798 67),Z6258,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2466 48),(R Z7084 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,Z7504,Z3456,Z3456⟩⟩,⟨⟨Z1143,Z5597,Z1143,Z1143⟩,⟨Z1989,Z6458,Z1989,Z1989⟩,⟨(R Z2782 u114 114),(R (R Z7204 u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3716,(R Z7641 u89 89),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3756,Z7647,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1148,Z5629,Z1148,Z1148⟩,⟨Z2001,Z6474,Z2001,Z2001⟩,⟨Z2795,(R Z7210 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z377,Z4843,Z7787,Z377⟩,⟨Z1383,Z5837,Z1383,Z1383⟩,⟨Z2179,Z6678,Z2179,Z2179⟩,⟨Z3026,(R Z7286 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5152,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z6114,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R Z6908 u74 74),Z2332,Z2332⟩,⟨Z3211,Z7391,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5429,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,⟨(R u112 Z2474 112),Z7090,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3498,(R Z7513 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3828,Z7681,(R u67 Z173 67)⟩,⟨Z1195,Z5694,Z1195,Z1195⟩,⟨Z2024,(R Z6505 u89 89),Z2024,Z2024⟩,⟨(R Z2836 u115 115),(R (R Z7227 u74 74) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4960,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1426 32),Z5954,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z6714 u74 74),Z2223,Z2223⟩,⟨(R u116 Z3080 116),Z7308,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z719 u74 74),Z5214,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1601 96),Z6152,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R Z6982 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7413,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u116 Z1025 116),Z5498,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1873,Z6314,Z1873,Z1873⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7126 u89 89),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3531,Z7531,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3870,(R Z7703 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5731,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6556,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R (R Z7245 u74 74) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u9 Z528 9),Z5063,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1479,Z6022,Z1479,Z1479⟩,⟨(R u48 Z2249 48),(R Z6760 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R Z7332 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z761,Z5258,Z761,Z761⟩,⟨(R u96 Z1646 96),(R (R Z6189 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R Z7043 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,(R Z7443 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5536,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1930,Z6372,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z7175 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3618,Z7561,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4737,(R Z7727 u89 89),(R u67 Z332 67)⟩,⟨Z1330,Z5794,Z1330,Z1330⟩,⟨(R (R Z2133 u73 73) u97 97),Z6614,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2982,(R Z7263 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z618,Z5107,Z618,Z618⟩,⟨(R Z1517 u89 89),Z6066,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2305,(R Z6831 u89 89),Z2305,Z2305⟩,⟨Z3167,Z7357,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5291,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6230 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z7064,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7490 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1127,Z5571,Z1127,Z1127⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨(R u50 Z2752 50),(R Z7192 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3666,Z7592,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3761,Z7651,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1164,Z5661,Z1164,Z1164⟩,⟨Z2009,Z6482,Z2009,Z2009⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7214 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z383,Z4863,Z7791,Z383⟩,⟨Z1405,Z5857,Z1405,Z1405⟩,⟨(R Z2188 u74 74),Z6688,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3035,(R Z7290 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u96 Z1561 96),Z6122,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,(R Z6913 u74 74),Z2336,Z2336⟩,⟨Z3228,Z7398,Z3228,Z3228⟩⟩,⟨⟨(R u67 Z979 67),Z5459,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u116 Z1847 116),Z6280,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2478 112),Z7097,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,(R Z7518 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3832,(R Z7689 u89 89),Z186⟩,⟨Z1199,Z5702,Z1199,Z1199⟩,⟨Z2028,(R Z6514 u89 89),Z2028,Z2028⟩,⟨(R Z2862 u52 52),(R Z7231 u74 74),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u9 Z462 9),Z4998,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1440 96),Z5974,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R Z6737 u89 89),Z2228,Z2228⟩,⟨(R u116 Z3092 116),Z7312,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z735,Z5224,Z735,Z735⟩,⟨(R u96 Z1605 96),Z6164,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R Z6987 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7424,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 Z1034 116),Z5508,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1899,Z6336,Z1899,Z1899⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7132,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3564,Z7536,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3875,(R Z7708 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z5742,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z6570,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2942 u89 89),(R Z7249 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z548,Z5067,Z548,Z548⟩,⟨Z1485,Z6032,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6768 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3150,Z7340,Z3150,Z3150⟩⟩,⟨⟨Z766,Z5262,Z766,Z766⟩,⟨(R u96 Z1650 96),(R Z6194 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R Z7048 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,Z7449,Z3357,Z3357⟩⟩,⟨⟨Z1100,Z5541,Z1100,Z1100⟩,⟨Z1934,Z6392,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R Z7179 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3633,(R Z7567 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4757,Z7736,(R u67 Z343 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5815,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2144,Z6622,Z2144,Z2144⟩,⟨Z2991,(R Z7268 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z624 9),Z5127,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1522 32),Z6084,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,(R Z6836 u89 89),Z2311,Z2311⟩,⟨Z3180,Z7361,Z3180,Z3180⟩⟩,⟨⟨(R u50 Z896 50),Z5304,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6242,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2453,Z7068,Z2453,Z2453⟩,⟨Z3434,Z7494,Z3434,Z3434⟩⟩,⟨⟨Z1131,Z5578,Z1131,Z1131⟩,⟨Z1971,Z6434,Z1971,Z1971⟩,⟨Z2764,(R Z7197 u74 74),Z2764,Z2764⟩,⟨Z3675,(R Z7633 u89 89),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3820,Z7662,(R u67 Z139 67)⟩,⟨Z1181,Z5681,Z1181,Z1181⟩,⟨Z2016,(R Z6493 u89 89),Z2016,Z2016⟩,⟨Z2816,(R Z7218 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z405,Z4903,Z7810,Z405⟩,⟨(R Z1409 u89 89),Z5865,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2205,Z6698,Z2205,Z2205⟩,⟨(R Z3046 u115 115),Z7295,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨(R u32 Z1576 32),Z6130,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R Z6921 u89 89),Z2341,Z2341⟩,⟨Z3248,Z7402,Z3248,Z3248⟩⟩,⟨⟨Z997,Z5473,Z997,Z997⟩,⟨(R u116 Z1854 116),Z6288,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),Z7115,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,Z7522,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3859,(R Z7694 u89 89),Z261⟩,⟨(R u32 Z1212 32),Z5712,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6522 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2867 116),(R Z7236 u74 74),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z512,Z5053,Z512,Z512⟩,⟨(R u96 Z1451 96),(R Z5986 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,(R Z6751 u74 74),Z2234,Z2234⟩,⟨Z3109,Z7317,Z3109,Z3109⟩⟩,⟨⟨Z739,Z5236,Z739,Z739⟩,⟨(R u32 Z1628 32),(R Z6172 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z6994,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7434 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5525,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1918 u97 97),Z6352,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),Z7142,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3579,Z7545,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z309,Z3879,(R Z7713 u89 89),Z309⟩,⟨(R u9 Z1257 9),Z5746,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2083,Z6586,Z2083,Z2083⟩,⟨Z2959,(R Z7254 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z561 u73 73),Z5071,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1501,Z6048,Z1501,Z1501⟩,⟨(R u112 Z2274 112),(R Z6795 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,(R Z7346 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z774,Z5266,Z774,Z774⟩,⟨(R u96 Z1654 96),(R Z6202 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),(R Z7052 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3380,Z7454,Z3380,Z3380⟩⟩,⟨⟨Z1105,Z5559,Z1105,Z1105⟩,⟨Z1953,Z6402,Z1953,Z1953⟩,⟨Z2734,(R Z7184 u74 74),Z2734,Z2734⟩,⟨Z3645,(R Z7580 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4776,Z7749,(R Z350 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5825,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2159,Z6636,Z2159,Z2159⟩,⟨(R Z2997 u114 114),(R Z7273 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u9 Z631 9),Z5140,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1533 32),Z6092,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z6864,Z2315,Z2315⟩,⟨Z3189,Z7375,Z3189,Z3189⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5312,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6250 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z7077,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R Z7501 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1139,Z5584,Z1139,Z1139⟩,⟨Z1975,Z6448,Z1975,Z1975⟩,⟨Z2776,(R Z7201 u74 74),Z2776,Z2776⟩,⟨Z3708,(R Z7638 u89 89),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3824,Z7670,Z160⟩,⟨Z1189,Z5685,Z1189,Z1189⟩,⟨Z2020,(R Z6498 u89 89),Z2020,Z2020⟩,⟨Z2823,(R Z7223 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4923,Z7845,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1418 32),Z5883,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2215,Z6706,Z2215,Z2215⟩,⟨(R Z3051 u115 115),Z7302,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z694,Z5197,Z694,Z694⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6952,Z2345,Z2345⟩,⟨Z3261,Z7408,Z3261,Z3261⟩⟩,⟨⟨Z1017,Z5487,Z1017,Z1017⟩,⟨(R u116 Z1860 116),Z6300,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2487 112),(R Z7121 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,Z7527,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3863,(R Z7698 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5724,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z6532 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2879 116),(R (R Z7240 u74 74) u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z519,Z5059,Z519,Z519⟩,⟨(R u96 Z1458 96),Z6004,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R Z6755 u74 74),Z2238,Z2238⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7321 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z746,Z5253,Z746,Z746⟩,⟨(R u32 Z1642 32),(R Z6180 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z7039 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,(R Z7439 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1077,Z5529,Z1077,Z1077⟩,⟨(R (R Z1923 u69 69) u97 97),Z6364,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7163,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3614,Z7550,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3883,(R Z7723 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨Z1315,Z5751,Z1315,Z1315⟩,⟨Z2115,Z6600,Z2115,Z2115⟩,⟨Z2975,(R Z7258 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z591,Z5091,Z591,Z591⟩,⟨(R Z1513 u89 89),Z6056,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6818 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z7351 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5280,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6216 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R Z7057 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3390,Z7473,Z3390,Z3390⟩⟩,⟨⟨Z1121,Z5563,Z1121,Z1121⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨Z2748,(R Z7188 u74 74),Z2748,Z2748⟩,⟨Z3654,(R Z7585 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z359,Z4807,Z7761,Z359⟩,⟨Z1374,Z5831,Z1374,Z1374⟩,⟨Z2167,Z6648,Z2167,Z2167⟩,⟨Z3006,(R Z7277 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z648,Z5144,Z648,Z648⟩,⟨(R u96 Z1547 96),(R Z6104 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z6904 u74 74),Z2327,Z2327⟩,⟨Z3206,Z7381,Z3206,Z3206⟩⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨(R u67 Z1800 67),Z6260,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2467 48),Z7085,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,Z7505,Z3460,Z3460⟩⟩,⟨⟨Z1144,Z5601,Z1144,Z1144⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨(R Z2783 u114 114),(R Z7205 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3719,(R Z7642 u89 89),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3758,Z7648,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1160,Z5649,Z1160,Z1160⟩,⟨Z2004,Z6476,Z2004,Z2004⟩,⟨Z2796,(R Z7211 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z378,Z4846,Z7788,Z378⟩,⟨Z1385,Z5849,Z1385,Z1385⟩,⟨Z2183,Z6680,Z2183,Z2183⟩,⟨Z3028,(R Z7287 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R Z667 u73 73),Z5160,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1558 96),Z6116,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6909 u74 74),Z2333,Z2333⟩,⟨Z3222,Z7392,Z3222,Z3222⟩⟩,⟨⟨Z967,Z5430,Z967,Z967⟩,⟨(R Z1844 u52 52),Z6274,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),Z7092,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,(R Z7514 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3829,Z7682,(R u67 Z174 67)⟩,⟨Z1196,Z5695,Z1196,Z1196⟩,⟨Z2025,(R Z6506 u89 89),Z2025,Z2025⟩,⟨(R Z2838 u115 115),(R Z7228 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4967,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1430 32),Z5956,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,(R Z6720 u89 89),Z2225,Z2225⟩,⟨Z3081,(R Z7309 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z720 u74 74),Z5216,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z6154,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z6983 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7416,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u116 Z1028 116),Z5501,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6316,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7127 u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3533,Z7532,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3871,(R Z7704 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5733,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6560,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z7246 u74 74) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z531,Z5064,Z531,Z531⟩,⟨Z1482,Z6026,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R Z6761 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7333,Z3141,Z3141⟩⟩,⟨⟨Z762,Z5259,Z762,Z762⟩,⟨(R u96 Z1647 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),(R Z7044 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7444,Z3341,Z3341⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5537,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1931,Z6384,Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R Z7176 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3619,Z7564,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4743,(R Z7730 u89 89),(R u67 Z333 67)⟩,⟨Z1333,Z5795,Z1333,Z1333⟩,⟨(R (R Z2134 u73 73) u97 97),Z6616,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2984,(R Z7264 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z619 9),Z5110,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R Z1518 u89 89),Z6068,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2308,(R Z6832 u89 89),Z2308,Z2308⟩,⟨Z3168,Z7358,Z3168,Z3168⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5293,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,(R Z6232 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z7065,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z7491,Z3397,Z3397⟩⟩,⟨⟨Z1128,Z5574,Z1128,Z1128⟩,⟨Z1963,Z6420,Z1963,Z1963⟩,⟨(R u50 Z2753 50),(R Z7193 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3668,Z7593,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3762,Z7653,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1167,Z5662,Z1167,Z1167⟩,⟨Z2010,Z6484,Z2010,Z2010⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7215 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z4875,Z7798,Z401⟩,⟨Z1406,Z5859,Z1406,Z1406⟩,⟨Z2189,Z6690,Z2189,Z2189⟩,⟨Z3037,(R Z7291 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z676,Z5178,Z676,Z676⟩,⟨(R u32 Z1573 32),Z6124,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,(R Z6914 u74 74),Z2338,Z2338⟩,⟨Z3233,Z7399,Z3233,Z3233⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5460,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1848,Z6282,Z1848,Z1848⟩,⟨(R u112 Z2479 112),(R Z7107 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,(R Z7519 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3854,(R Z7690 u89 89),Z187⟩,⟨Z1200,Z5704,Z1200,Z1200⟩,⟨Z2029,(R Z6516 u89 89),Z2029,Z2029⟩,⟨Z2864,(R Z7233 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z471,Z5001,Z471,Z471⟩,⟨(R u96 Z1444 96),Z5980,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z6748 u74 74),Z2229,Z2229⟩,⟨Z3101,Z7313,Z3101,Z3101⟩⟩,⟨⟨Z736,Z5227,Z736,Z736⟩,⟨(R u96 Z1606 96),Z6166,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R Z6988 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7427,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 Z1035 116),Z5513,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1900,Z6344,Z1900,Z1900⟩,⟨(R u116 Z2671 116),Z7133,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3876,(R Z7709 u89 89),(R Z299 u66 66)⟩,⟨(R u96 Z1244 96),Z5743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6572,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7250 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u67 Z556 67),Z5068,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1486,(R Z6034 u74 74),Z1486,Z1486⟩,⟨(R u48 Z2261 48),(R Z6782 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3151,(R Z7343 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z771,Z5263,Z771,Z771⟩,⟨(R u96 Z1651 96),(R Z6196 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),(R Z7049 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,Z7450,Z3359,Z3359⟩⟩,⟨⟨Z1101,Z5551,Z1101,Z1101⟩,⟨Z1948,Z6396,Z1948,Z1948⟩,⟨(R u113 Z2724 113),(R Z7180 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3639,Z7568,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4760,Z7738,(R u67 Z344 67)⟩,⟨(R Z1355 u89 89),Z5816,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2145,Z6624,Z2145,Z2145⟩,⟨(R Z2993 u114 114),(R Z7269 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u9 Z625 9),Z5133,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1523 32),Z6086,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z6837 u89 89),Z2312,Z2312⟩,⟨Z3181,Z7367,Z3181,Z3181⟩⟩,⟨⟨(R u50 Z898 50),Z5305,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6244,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R Z7071 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3436,Z7496,Z3436,Z3436⟩⟩,⟨⟨Z1133,Z5580,Z1133,Z1133⟩,⟨Z1972,Z6436,Z1972,Z1972⟩,⟨Z2770,(R Z7198 u74 74),Z2770,Z2770⟩,⟨Z3677,(R Z7634 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3821,Z7664,Z141⟩,⟨Z1186,Z5682,Z1186,Z1186⟩,⟨Z2017,(R Z6494 u89 89),Z2017,Z2017⟩,⟨Z2817,(R Z7219 u74 74),Z2817,Z2817⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4904,Z7815,(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1410 u89 89),Z5870,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2208,Z6700,Z2208,Z2208⟩,⟨(R Z3047 u115 115),(R Z7296 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z680,Z5186,Z680,Z680⟩,⟨(R u32 Z1577 32),Z6132,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,(R Z6935 u89 89),Z2342,Z2342⟩,⟨Z3250,Z7404,Z3250,Z3250⟩⟩,⟨⟨(R Z1014 u52 52),Z5480,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),Z6290,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),(R Z7118 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,Z7523,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z262,Z3860,(R Z7695 u89 89),Z262⟩,⟨(R u32 Z1215 32),Z5720,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R Z6524 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2872 116),(R Z7237 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u9 Z513 9),Z5056,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1452 96),(R Z5988 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,(R Z6752 u74 74),Z2235,Z2235⟩,⟨Z3115,Z7318,Z3115,Z3115⟩⟩,⟨⟨Z740,Z5242,Z740,Z740⟩,⟨(R u32 Z1629 32),(R Z6174 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z7004,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7435 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5526,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6354,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7147,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3591,Z7547,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z310,Z3880,(R Z7714 u89 89),Z310⟩,⟨(R u9 Z1266 9),Z5748,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6588,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u50 Z2961 50),(R Z7255 u74 74),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z567,Z5072,Z567,Z567⟩,⟨Z1506,Z6050,Z1506,Z1506⟩,⟨(R u112 Z2279 112),Z6805,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,(R Z7348 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z775,Z5267,Z775,Z775⟩,⟨(R u96 Z1655 96),(R Z6206 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),Z7053,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,Z7469,Z3384,Z3384⟩⟩,⟨⟨Z1114,Z5560,Z1114,Z1114⟩,⟨Z1954,Z6404,Z1954,Z1954⟩,⟨(R u50 Z2745 50),(R Z7185 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3647,(R Z7581 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z353,Z4779,Z7751,Z353⟩,⟨(R Z1359 u74 74),Z5826,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2162,Z6640,Z2162,Z2162⟩,⟨(R Z2998 u114 114),(R Z7274 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z634,Z5141,Z634,Z634⟩,⟨(R u32 Z1534 32),Z6096,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R Z6884 u74 74),Z2318,Z2318⟩,⟨Z3192,Z7376,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5362,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6252 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z7079,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,Z7502,Z3452,Z3452⟩⟩,⟨⟨Z1140,Z5585,Z1140,Z1140⟩,⟨Z1976,(R Z6450 u89 89),Z1976,Z1976⟩,⟨Z2780,(R Z7202 u74 74),Z2780,Z2780⟩,⟨Z3710,(R Z7639 u89 89),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3825,Z7678,Z161⟩,⟨Z1190,Z5686,Z1190,Z1190⟩,⟨Z2021,(R Z6500 u89 89),Z2021,Z2021⟩,⟨Z2833,(R Z7224 u74 74),Z2833,Z2833⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4926,Z7846,(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1419 32),(R Z5887 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z6708,Z2217,Z2217⟩,⟨Z3075,Z7305,Z3075,Z3075⟩⟩,⟨⟨Z695,Z5203,Z695,Z695⟩,⟨(R u32 Z1582 32),Z6140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R Z6960 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,Z7409,Z3262,Z3262⟩⟩,⟨⟨(R u116 Z1019 116),Z5495,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1863 116),Z6304,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2515 113),(R Z7123 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,Z7528,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z287,Z3864,(R Z7700 u89 89),Z287⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6536,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2890,(R (R Z7241 u74 74) u89 89),Z2890,Z2890⟩⟩,⟨⟨Z522,Z5060,Z522,Z522⟩,⟨Z1466,Z6012,Z1466,Z1466⟩,⟨Z2240,(R Z6756 u74 74),Z2240,Z2240⟩,⟨Z3132,Z7322,Z3132,Z3132⟩⟩,⟨⟨Z747,Z5254,Z747,Z747⟩,⟨(R u96 Z1643 96),(R Z6182 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R Z7040 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R Z7440 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5530,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7164,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3615,Z7558,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3884,(R Z7724 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1316,Z5785,Z1316,Z1316⟩,⟨Z2121,Z6602,Z2121,Z2121⟩,⟨Z2976,(R Z7260 u74 74),Z2976,Z2976⟩⟩,⟨⟨(R Z614 u74 74),Z5097,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1514 u89 89),(R Z6058 u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2286 112),Z6826,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R Z7352 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5284,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,(R Z6220 u74 74),Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z7058,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3392,Z7480,Z3392,Z3392⟩⟩,⟨⟨Z1122,Z5564,Z1122,Z1122⟩,⟨Z1958,Z6412,Z1958,Z1958⟩,⟨Z2749,(R Z7189 u74 74),Z2749,Z2749⟩,⟨Z3661,(R Z7586 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z366,Z4814,Z7762,Z366⟩,⟨Z1375,Z5833,Z1375,Z1375⟩,⟨Z2168,Z6650,Z2168,Z2168⟩,⟨Z3009,(R Z7283 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z654,Z5145,Z654,Z654⟩,⟨(R u96 Z1548 96),Z6106,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R Z6905 u74 74),Z2328,Z2328⟩,⟨Z3207,Z7388,Z3207,Z3207⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5422,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u67 Z1809 67),Z6262,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2471 48),Z7086,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,Z7507,Z3462,Z3462⟩⟩,⟨⟨Z1145,Z5603,Z1145,Z1145⟩,⟨Z1993,Z6462,Z1993,Z1993⟩,⟨(R Z2785 u114 114),(R Z7206 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3724,Z7643,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35679 ok35679)
