import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s32379 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 3211631) (lf 122889) (lf 122889)) (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 8707664920497642422284) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 8560172046994641551398) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 6862963500321660567580) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058227) (lf 1157533966891794468) (lf 12685058227) (lf 12685058227)) (node (lf 48933972254741) (lf 7305712371992677990414) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711999671) (lf 9224263847445717893170) (lf 16711999671) (lf 16711999671))) (node (node (lf 10671595675) (lf 7822203205952626606120) (lf 10671595675) (lf 10671595675)) (node (lf 4094124085) (lf 6124949611188743929864) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 9224263830953043476500) (lf 121510733439131) (lf 121510733439131)) (lf 1056889)) (node (node (lf 57727649128485) (lf 8855419035764380090414) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 9224254817156718952456) (lf 5302198343) (lf 5302198343)) (node (lf 15705358564) (lf 9224434971037418749978) (lf 15705358564) (lf 15705358564)) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105872015) (lf 882794047046451212) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330887) (lf 9224317869750525509644) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735787) (lf 8781596026274342125606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114908697059465) (lf 8043699236229295472668) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639143) (lf 1157540564095877158) (lf 12416639143) (lf 12416639143)) (node (lf 121510330671253) (lf 8560181040999756775438) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016089) (lf 7453376426261984362564) (lf 16712016089) (lf 16712016089))) (node (node (lf 103914386137229) (lf 9298239969427482083368) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 8559928836122088685576) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 8781388854094412939290) (lf 6241820701) (lf 6241820701)) (lf 3178765)) (node (node (lf 101716168319113) (lf 9371909859828724056118) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 6124958620587021942796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8781415881189735350308) (lf 16040911047) (lf 16040911047)) (lf 3473729))) (node (node (node (lf 1663131) (lf 9371648630159615164432) (lf 1663131) (lf 1663131)) (node (lf 7583703057) (lf 1157536164438687758) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 8559982882616152113166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 7453367404769078444074) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136348821) (lf 6420241643651337650206) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 1157533967831318578) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 9224434964440348983310) (lf 14430134471) (lf 14430134471)) (node (lf 138004481663163) (lf 8707773038774536716358) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 9371783753541599313964) (lf 270361) (lf 270361)) (node (lf 499761) (lf 8707556831907562078216) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 8560054946807259938842) (lf 8523604055) (lf 8523604055)) (lf 3490073)) (node (node (lf 11745468587) (lf 9371900862525073948744) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 6272586616372495335436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 8560181053094384680996) (lf 128108474212521) (lf 128108474212521)) (lf 3293515))) (node (node (node (lf 13758734477) (lf 9371864802941729341456) (lf 13758734477) (lf 13758734477)) (node (lf 1378133375436881971) (lf 1157518573057687578) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 7453232281387094294542) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 8707809052178392956970) (lf 679987) (lf 679987))) (node (node (lf 10330573028833030774792) (lf 8043708244528061857822) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 94905178124558541550665754) (lf 1157562556476244038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 7748398204264028389396) (lf 14564368585) (lf 14564368585)) (node (lf 16980598973) (lf 9224317903835385970762) (lf 16980598973) (lf 16980598973))) (node (node (lf 125355869667493) (lf 7600896323561772761134) (lf 125355869667493) (lf 125355869667493)) (node (lf 1613893) (lf 6567806576947399835656) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 8707745992987516633114) (lf 729169) (lf 729169)) (lf 3227941)) (node (node (lf 95119232770189) (lf 9298122896727891165262) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 7453232280287582666764) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 7748398214159633039398) (lf 16040943819) (lf 16040943819)) (lf 3318163)))) (node (node (node (node (lf 581647) (lf 3342703) (lf 581647) (lf 581647)) (node (lf 34637770743823) (lf 1157532865501102088) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 7748515293456293724172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 7453376409769309945894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927837191354318991) (lf 7822203199355556839452) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716973625493) (lf 1157554857613033508) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368595) (lf 8707664921597154050062) (lf 14564368595) (lf 14564368595)) (node (lf 17114521783) (lf 8781560004074392862770) (lf 17114521783) (lf 17114521783))) (node (node (lf 12550660251) (lf 9297978760649094119464) (lf 12550660251) (lf 12550660251)) (node (lf 8389107741) (lf 7748263089678137262088) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 8781596016378737475604) (lf 138003676356763) (lf 138003676356763)) (lf 2105593)) (node (node (lf 89464347826477860678565896) (lf 9372026949020989390894) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023060679) (lf 8707754990291166740488) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 7305658340891777351716) (lf 15638241445) (lf 15638241445)) (lf 3457327))) (node (node (node (lf 109961364504713) (lf 3391869) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651750) (lf 1157540562351046668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 6124985643284297842702) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 8781713119864653971494) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850312) (lf 8043708243428550230044) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12282388647) (lf 1157562554328760358) (lf 12282388647) (lf 12282388647)) (node (lf 52232641470535) (lf 7748542316153569624078) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 8781541999571487998020) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8117414157133615939732) (lf 7527055302971760164908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 6567707497755597504520) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7231871359099246788634) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 6789194545579406164104) (lf 9372080996614564446262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 7305550241306580729868) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 7453286336677250744356) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 24740957921293) (lf 9371720687753653223440) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 1157552657113350158) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 6567779558648170446862) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 8781532978078582079530) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 116560313417877) (lf 8043564129339985739806) (lf 116560313417877) (lf 116560313417877)) (node (lf 16711622839) (lf 1157562555134066738) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 6567779561946705330196) (lf 1827031) (lf 1827031)) (node (lf 9372081034554964132026) (lf 8707809067571555745862) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319065) (lf 8855355984270085161004) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 6272631650169745866760) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 7231925402294775332890) (lf 8523603999) (lf 8523603999)) (lf 3326235)) (node (node (lf 15772115115) (lf 9372062992111659581512) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 8707556834106585333772) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 7748542328248197529636) (lf 136904835670185) (lf 136904835670185)) (lf 3490125))) (node (node (node (lf 918828892453732493) (lf 9372080975723843518480) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12483723443) (lf 1157532866709061658) (lf 12483723443) (lf 12483723443)) (node (lf 16174948497) (lf 8781397854696597929998) (lf 16174948497) (lf 16174948497)) (node (lf 16980418773) (lf 7305793456577180106802) (lf 16980418773) (lf 16980418773))) (node (node (lf 12416393353) (lf 7896161313535881281566) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610995) (lf 1157562556744679498) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 8560090972305744085012) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 9224416987425234813010) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 9371783754641110941742) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521434181) (lf 8560054936911655288840) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 8560181047596826542106) (lf 1827025) (lf 1827025)) (lf 3162407)) (node (node (lf 130304007577765) (lf 9371927887421373104206) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 8781397853597086302220) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 9224137740059081523238) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)))) (node (node (node (node (lf 2751602697) (lf 3482023) (lf 2751602697) (lf 2751602697)) (node (lf 91277957943850287122137102) (lf 1157555955245629448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 8707754992490189996044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 8781541983078813581350) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 9371729701549977747484) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058197) (lf 801732003941990438) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785941) (lf 7453367389375915655182) (lf 121510330785941) (lf 121510330785941)) (node (lf 136354878636214) (lf 8781596032871411892274) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 1286173) (lf 8855355982071061905448) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 6051171642093026263048) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 6272631660065350516762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3252619)) (node (node (lf 128104447402149) (lf 9372026952319524274228) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129735) (lf 8560199052099731406856) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876165) (lf 8707610890496253411364) (lf 1876165) (lf 1876165)) (lf 3359031))) (node (node (node (lf 1171597) (lf 3506557) (lf 1171597) (lf 1171597)) (node (lf 8781505959233624260750) (lf 1157562552583929868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 7748299121773691174926) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017710) (lf 7305712387385840779306) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190542357) (lf 9371900838335818137628) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292327) (lf 1157536166317735978) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 9224281842053018107918) (lf 14564384979) (lf 14564384979)) (node (lf 8255135803) (lf 8707809066472044118084) (lf 8255135803) (lf 8255135803))) (node (node (lf 10551816850933027127310) (lf 9297942734051098345516) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819292335) (lf 6125012661583527231496) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 8560036932408750424090) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 8560118009301034123400) (lf 9371864826031473524794) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 8781289767206029213708) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 8781451909986754379812) (lf 62129453998121) (lf 62129453998121)) (lf 3342661))) (node (node (node (lf 1206988891270283277) (lf 8855220860888101011472) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879653521) (lf 1157532866306408468) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 7748371179367729233934) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856689) (lf 8707755008982864412714) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429905055) (lf 7600878300367170224158) (lf 14429905055) (lf 14429905055)) (node (lf 12416524441) (lf 1157554859760517188) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 7231871355800711905300) (lf 8120901719) (lf 8120901719)) (node (lf 68727731888189) (lf 8781695123058330501190) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1315079681447624741) (lf 9371873825534146887724) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 9224110701968642834440) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 8560090975604278968346) (lf 14967070879) (lf 14967070879)) (lf 3490077)) (node (node (lf 59926403964965) (lf 9298086866831360507980) (lf 59926403964965) (lf 59926403964965)) (node (lf 181425459019851) (lf 7305649320498383061004) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150634525732254580904) (lf 8781596025174830497828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277139))) (node (node (node (lf 5301739535) (lf 9372080980121890029592) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 1044919784603189274) (lf 33538661720085) (lf 33538661720085)) (node (lf 1522266157846528083) (lf 7305676343195658960910) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 138555109966004) (lf 8707746006181656166450) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1269787) (lf 9371909846634584522782) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1157562557281550418) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398212635) (lf 7305793440084505690132) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114816751) (lf 9224444021117626990696) (lf 17114816751) (lf 17114816751))) (node (node (lf 100067236446375) (lf 8043708253324154880046) (lf 100067236446375) (lf 100067236446375)) (node (lf 125908377215173) (lf 7748434226463977652232) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 7748542322750639390746) (lf 2105565) (lf 2105565)) (lf 3424553)) (node (node (lf 130303739076749) (lf 9298122900026426048596) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 7748434242956652068902) (lf 62129722466349) (lf 62129722466349)) (lf 3228009)))) (node (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 1157515273583230988) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556295) (lf 8781559983183671934988) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 8781559997477323096102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849072136) (lf 9371765730346996776988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1396149973103861798) (lf 891803990382395425) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14564368581) (lf 8781532962685419290638) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070709319761976) (lf 9224416969833048768562) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736280076) (lf 9298086847040151207976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 7231763262812585050120) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 7453223280784909303834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251)) (node (node (lf 128105521160359) (lf 9298086854736732602422) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 8781596009781667708936) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 7231889378995314442276) (lf 1908967) (lf 1908967)) (lf 3350935))) (node (node (node (lf 1269903) (lf 3441023) (lf 1269903) (lf 1269903)) (node (lf 3288702993) (lf 1157518572252381198) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 6567734522651896659982) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 8707664936990316838954) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132513813) (lf 9372026939125384740892) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639543) (lf 1157555957527330858) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 9224317870850037137422) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 9224434994127162933316) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12819095695) (lf 7527109346167288709164) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 7305604282303086018568) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 6567806586843004485658) (lf 16980353181) (lf 16980353181)) (lf 3293461)) (node (node (lf 163830319906859) (lf 9298140900131284402234) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455598217) (lf 7748299120674179547148) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598065704) (lf 8707745998485074772004) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162443))) (node (node (node (lf 11611021453) (lf 7600896307069098344464) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 1157555956050935828) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 6272640660667535507470) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 8707773023381373927466) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117659959279768) (lf 8043618172535514284062) (lf 117659959279768) (lf 117659959279768)) (node (lf 32439015923739) (lf 1157540566243360838) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901657) (lf 8707610881700160389140) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 9224444002425929318470) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 6862999539014284247086) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 7305658325498614562824) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 7305793443383040573466) (lf 17114587343) (lf 17114587343)) (lf 3490079)) (node (node (lf 90673421238059478307602444) (lf 9371927886321861476428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 6272640659568023879692) (lf 14698537163) (lf 14698537163)) (node (lf 16846266603) (lf 6567806593440074252326) (lf 16846266603) (lf 16846266603)) (lf 3539285))) (node (node (node (lf 43433863667727) (lf 9297870667660967264284) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 1157562553523453978) (lf 101716973740181) (lf 101716973740181)) (node (lf 14631469267) (lf 8707628892800135020558) (lf 14631469267) (lf 14631469267)) (node (lf 1135043460841767092) (lf 7748524321546269409330) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 50031738740763) (lf 6420241649148895789096) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1157555961956515948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 7748524305053594992660) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099197104318)) (node (node (lf 126456052433063) (lf 9298113871936450363438) (lf 126456052433063) (lf 126456052433063)) (node (lf 125358554284229) (lf 9224173752363426136072) (lf 125358554284229) (lf 125358554284229)) (node (lf 9445732885817342951584) (lf 8781596019677272358938) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162411)) (node (node (lf 8707655931444491223180) (lf 9372081014206750490710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 7305712370893166362636) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 9224173768856100552742) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3244397))))) (node (node (node (node (node (lf 319497) (lf 3244399) (lf 319497) (lf 319497)) (node (lf 26941189349391) (lf 141303082745889) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 8781451896792614846476) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 8707745999584586399782) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745353871) (lf 8855211860285916020764) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 1157536165915082788) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200349672429731860) (lf 7453286324582622838798) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711868599) (lf 7748542335944778924082) (lf 16711868599) (lf 16711868599))) (node (node (lf 12550643867) (lf 8855220874082240544808) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 6567671468958578475016) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 7748542319452104507412) (lf 138003542139035) (lf 138003542139035)) (lf 1056881)) (node (node (lf 57728185999397) (lf 9371927869829187059758) (lf 57728185999397) (lf 57728185999397)) (node (lf 1468220762757857351) (lf 7453376393276635529224) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906709733) (lf 6272640672762163413028) (lf 15906709733) (lf 15906709733)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 1157532865769537548) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 8707908114877520871436) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 9224317884044176670758) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316510998665) (lf 8855355975473992138780) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515703) (lf 1157552658723962918) (lf 1515703) (lf 1515703)) (node (lf 14295802005) (lf 8707754993589701623822) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 7748524331441874059332) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719730837) (lf 9372026945722454507560) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341879) (lf 8707502788712033533960) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9224110711864247484442) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 128105521160357) (lf 9371927874227233570870) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 6272532573176966791180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 9224137738959569895460) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 1663147) (lf 7526983229984559317008) (lf 1663147) (lf 1663147)) (node (lf 11879702701) (lf 945833992576573454) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 9224065669270903930894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 7748515309948968140842) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 98966516727957) (lf 6862963501421172195358) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639157) (lf 1157552659529269298) (lf 12416639157) (lf 12416639157)) (node (lf 1761491) (lf 7453178241490100633620) (lf 1761491) (lf 1761491)) (node (lf 1144052860663447770) (lf 8781560015069509140550) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270353) (lf 9371846803936382615596) (lf 270353) (lf 270353)) (node (lf 1056829) (lf 8781343808202534502408) (lf 1056829) (lf 1056829)) (node (lf 6376054815) (lf 8707628899397204787226) (lf 6376054815) (lf 6376054815)) (lf 3162395)) (node (node (lf 12550774955) (lf 9298122893429356281928) (lf 12550774955) (lf 12550774955)) (node (lf 7969930299079227113608) (lf 6567734521552385032204) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 8707755005684329529380) (lf 136905372803273) (lf 136905372803273)) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 8043708236831480463376) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619602099) (lf 801725399423000602) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 7748380186566983991310) (lf 14027432081) (lf 14027432081)) (node (lf 16711983317) (lf 8781596028473365381162) (lf 16711983317) (lf 16711983317))) (node (node (lf 84628054252200188107194376) (lf 8855364983772758523934) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 1157552661139882058) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 7305712375291212873748) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 8707908148962381332554) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125356406538405) (lf 8043618181331607306286) (lf 125356406538405) (lf 125356406538405)) (node (lf 46734412161093) (lf 7231889363602151653384) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 8781532969282489057306) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260709)) (node (node (lf 130303739125925) (lf 9371909873022863589454) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 7748380185467472363532) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 8560054953404329705510) (lf 16040943787) (lf 16040943787)) (lf 3375457)))) (node (node (node (node (lf 581671) (lf 3375473) (lf 581671) (lf 581671)) (node (lf 61026049810447) (lf 1157533965012746248) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 7453376395475658784780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 7748524314949199642662) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1187857) (lf 7895990175650529263644) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 1157555957124677668) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530389) (lf 8781451897892126474254) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654621610198) (lf 9224281861844227407922) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 14698143899) (lf 9371765736944066543656) (lf 14698143899) (lf 14698143899)) (node (lf 12685107381) (lf 8559919828922833928200) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 9224317874148572020756) (lf 138003407855819) (lf 138003407855819)) (lf 2105585)) (node (node (lf 97318121824421) (lf 9372080992216517935150) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865450695) (lf 8781541966586139164680) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1941733) (lf 7453232293481722200100) (lf 1941733) (lf 1941733)) (lf 3277107))) (node (node (node (lf 109962438246537) (lf 3416479) (lf 109962438246537) (lf 109962438246537)) (node (lf 8781442908838841073806) (lf 1157552656979132428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 6567707501054132387854) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 9224434977634488516646) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7674638256168252833928) (lf 8855364982673246896156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388647) (lf 1157522972178006058) (lf 12282388647) (lf 12282388647)) (node (lf 1540282755513507910) (lf 8560199055398266290190) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 8389615675) (lf 9224263857341322543172) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 7600842279266732589100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 7305577260705321746440) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 7305658335394219212826) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 8560118009301034123428) (lf 8043699252721969889338) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 7748272099076415275020) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 7748434241857140441124) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 42333143965709) (lf 7527055287578597376016) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 1157554856136638478) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 7231862345302922264590) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 7453376411968333201450) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224793) (lf 8855220868584682405918) (lf 12282224793) (lf 12282224793)) (node (lf 12416622761) (lf 1157533969039278148) (lf 12416622761) (lf 12416622761)) (node (lf 1761479) (lf 7305649324896429572116) (lf 1761479) (lf 1761479)) (node (lf 1135045110511911098) (lf 8781596043866528170054) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319057) (lf 9371864818334892130348) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 6567779555349635563528) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 7305712378589747757082) (lf 14967070935) (lf 14967070935)) (lf 3375389)) (node (node (lf 1053944579064430763) (lf 9372081006510169096264) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50033081294923) (lf 9224065668171392303116) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 9224281854147646013476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359))) (node (node (node (lf 1171471) (lf 9371765728147973521432) (lf 1171471) (lf 1171471)) (node (lf 12483739827) (lf 1157536165243994138) (lf 12483739827) (lf 12483739827)) (node (lf 1728595) (lf 9224119712466432475150) (lf 1728595) (lf 1728595)) (node (lf 16980418741) (lf 7453367409167124955186) (lf 16980418741) (lf 16980418741))) (node (node (lf 14563877001) (lf 9298113863140357341214) (lf 14563877001) (lf 14563877001)) (node (lf 138001528610987) (lf 1157552661676752978) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 8707664924895688933396) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577273406) (lf 8781713144053909782610) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3154452519) (lf 7600977388355065577518) (lf 3154452519) (lf 3154452519)) (node (lf 178126521466949) (lf 7231925392399170682888) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 8707755000186771390490) (lf 2105567) (lf 2105567)) (lf 3211559)) (node (node (lf 130304007577741) (lf 9298239990318203011150) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 9224119711366920847372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7231925408891845099558) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 4899086345) (lf 3506545) (lf 4899086345) (lf 4899086345)) (node (lf 97318524510375) (lf 1157503178955145228) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 8781541968785162420236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 9224263840848648126502) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854089) (lf 7822239228152575868956) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148056213) (lf 801732001794506790) (lf 12148056213) (lf 12148056213)) (node (lf 14295916741) (lf 7748515294555805351950) (lf 14295916741) (lf 14295916741)) (node (lf 139653413519542) (lf 9224317890641246437426) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 15944730714125) (lf 9371864816135868874792) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 6124958618387998687240) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 6567779565245240213530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 97318121824393) (lf 9371846809433940754486) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200178887) (lf 8781559980984648679432) (lf 126458200178887) (lf 126458200178887)) (node (lf 1876133) (lf 8781397866791225835556) (lf 1876133) (lf 1876133)) (lf 3424567))) (node (node (node (lf 1269901) (lf 3359103) (lf 1269901) (lf 1269901)) (node (lf 3288719401) (lf 1157509776159227918) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 9224038647673139658766) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 7453286339975785627690) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801187861) (lf 8855401011470265925660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564855) (lf 1157540564364312618) (lf 1564855) (lf 1564855)) (node (lf 14564384967) (lf 8560235084195285319694) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140459) (lf 8781596042767016542276) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10551960982613844549658) (lf 9371729710346070769708) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819292319) (lf 6272586614173472079880) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8707610884998695272474) (lf 14832803997) (lf 14832803997)) (lf 3178773)) (node (node (lf 8560118009301034107016) (lf 8043708259921224646714) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 9224011624975863758860) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 9224173767756588924964) (lf 66527500509225) (lf 66527500509225)) (lf 3162439))) (node (node (node (lf 1207006483456327693) (lf 9371729694952907980816) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16174686377) (lf 1157540562887917588) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 8707601871202370748430) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464107210014928) (lf 8781541985277836836906) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12215107736) (lf 7822239229252087496734) (lf 12215107736) (lf 12215107736)) (node (lf 16711622825) (lf 1157555959272161348) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 7305658332095684329492) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227553884) (lf 9224416980828165046342) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 160531650773029) (lf 9298140892434703007788) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548465) (lf 6272640657369000624136) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 8707664928194223816730) (lf 14967038159) (lf 14967038159)) (lf 3359007)) (node (node (lf 59926403964941) (lf 9371873843126332932172) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 7748371178268217606156) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579047833768) (lf 9224317882944665042980) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293523))) (node (node (node (lf 25840603766799) (lf 6715326497336932417564) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 1157552657918656538) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 120410953392339) (lf 7453250295785603809294) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555109834932) (lf 8781532982476628590642) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 32437673631771) (lf 9298239963929923944478) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001260109979) (lf 1157554862176436328) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909840411) (lf 7453367392674450538516) (lf 52232909840411) (lf 52232909840411)) (lf 17114816735)) (node (node (lf 1035927981531660455) (lf 8855364992568851546158) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1026937276964864197) (lf 8560090965708674318344) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 8560199061995336056858) (lf 1777873) (lf 1777873)) (lf 3457321)) (node (node (lf 130304812884109) (lf 9372026969911710318676) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 7748398199865981878284) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 8560090982201348735014) (lf 68726792233005) (lf 68726792233005)) (lf 3309929)))) (node (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 1157516373094875148) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 8560235083095773691916) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 9224281855247157641254) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 82209907429036952849055752) (lf 7527109337371195686940) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639155) (lf 891803994342080550) (lf 12416639155) (lf 12416639155)) (node (lf 119311307415701) (lf 9224254820455253835790) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070709319761976) (lf 8781713126461723738162) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736230924) (lf 9371873823335123632168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 7305550239107557474312) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 7748371185964799000602) (lf 8389369947) (lf 8389369947)) (lf 3482023)) (node (node (lf 128104447402121) (lf 9371873831031705026614) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 9224317867551502254088) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 7305676355290286866468) (lf 15638257863) (lf 15638257863)) (lf 3375425))) (node (node (node (lf 1400975) (lf 3506559) (lf 1400975) (lf 1400975)) (node (lf 7583703085) (lf 1157522970298957838) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 7231817309306648477710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 8781451913285289263146) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 9372080982320913285148) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639465) (lf 1157562554597195818) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 8707908115977032499214) (lf 14967038163) (lf 14967038163)) (node (lf 140204578791643) (lf 9224444001326417690692) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843104910) (lf 7600896322462261133356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 7453178234893030866952) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 7231889373497756303386) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 163831125213227) (lf 9371927876426256826426) (lf 163831125213227) (lf 163831125213227)) (node (lf 119310502109321) (lf 8559955859918876213260) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 9224254832549881741348) (lf 136905372803303) (lf 136905372803303)) (lf 3195211))) (node (node (node (lf 13758505101) (lf 8043618164838932889616) (lf 13758505101) (lf 13758505101)) (node (lf 3691421747) (lf 747682203089248282) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 6567788565847425204238) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 8781559999676346351658) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14362787998) (lf 7896107270340352737310) (lf 14362787998) (lf 14362787998)) (node (lf 67623924949035) (lf 1157552660871446598) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384981) (lf 8781397857995132813332) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498287898684) (lf 8560235117180634153034) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 125905692598437) (lf 7822239238048180518958) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105521) (lf 7453232278088559411208) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 7453367395972985421850) (lf 14966972575) (lf 14966972575)) (lf 3522847)) (node (node (lf 97318390292645) (lf 9372026965513663807564) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173398221003) (lf 6567788564747913576460) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726091) (lf 7231889380094826070054) (lf 15906726091) (lf 15906726091)) (lf 3359063))) (node (node (node (lf 10671497359) (lf 9371657643955939688476) (lf 10671497359) (lf 10671497359)) (node (lf 12416622771) (lf 1157518573728776228) (lf 12416622771) (lf 12416622771)) (node (lf 14631485651) (lf 8781415869095107444750) (lf 14631485651) (lf 14631485651)) (node (lf 17114800359) (lf 8560181060790966075442) (lf 17114800359) (lf 17114800359))) (node (node (lf 1270064574955225115) (lf 7822194198753371848744) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9224227824150619963546) (lf 1157562559026380908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 8560181044298291658772) (lf 67626072629275) (lf 67626072629275)) (lf 2105473)) (node (node (lf 1384489) (lf 9371900848231422787630) (lf 1384489) (lf 1384489)) (node (lf 125358554316997) (lf 7305793433487435923464) (lf 125358554316997) (lf 125358554316997)) (node (lf 1892581) (lf 9224317877447106904090) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 8707709976289488486540) (lf 9372026973210245202010) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 7453286323483111211020) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441399271468) (lf 7305793449980110340134) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309933))))) (node (node (node (node (node (lf 581641) (lf 3285391) (lf 581641) (lf 581641)) (node (lf 25841409253391) (lf 1157502079175065608) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 9224173754562449391628) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 8781532975879558823974) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892837519) (lf 9371720694350722990108) (lf 13892837519) (lf 13892837519)) (node (lf 12148170917) (lf 1157540563961659428) (lf 12148170917) (lf 12148170917)) (node (lf 12544200349672429617172) (lf 7748434229762512535566) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114652887) (lf 8560199075189475590194) (lf 17114652887) (lf 17114652887))) (node (node (lf 14698127515) (lf 9297942731852075089960) (lf 14698127515) (lf 14698127515)) (node (lf 8389107765) (lf 7231754255613330292744) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 8781559987581718446100) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 57727112224777) (lf 9150666020136072118318) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 7748524298456525225992) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908965) (lf 6567788577942053109796) (lf 1908965) (lf 1908965)) (lf 3391789))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 1157533965281181708) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 9224434963340837355532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 8707908129171172032550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674566190327676371080) (lf 9371864809538799108124) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292339) (lf 1157554857747251238) (lf 12819292339) (lf 12819292339)) (node (lf 8117540287063797563540) (lf 8781541969884674048014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 9372080988917983051816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8523341871) (lf 9224011622776840503304) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 6272640667264605274138) (lf 8389369885) (lf 8389369885)) (lf 3293453)) (node (node (lf 128104447385737) (lf 9372026953419035902006) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 6567680478356856487948) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892551) (lf 7231925407792333471780) (lf 1892551) (lf 1892551)) (lf 3547567))) (node (node (node (lf 909820593553129612) (lf 8043492064049366286352) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 11879702697) (lf 945833995731091470) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 6125057700878335901710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 8560172049193664806954) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116558702772373) (lf 7527046288075924013086) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639145) (lf 1157554858552557618) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 8559982885914686996500) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663447738) (lf 9224281872839343685702) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319071) (lf 7600977387255553949740) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9224065665972369047560) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 8781415875692177211418) (lf 8523604047) (lf 8523604047)) (lf 3277083)) (node (node (lf 12550791339) (lf 9371927884122838220872) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769480) (lf 7305604284502109274124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 8781541981979301953572) (lf 136905372803241) (lf 136905372803241)) (lf 3391821))) (node (node (node (lf 112711552868493) (lf 8855364976076177129488) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266796671155) (lf 801725404724740122) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948553) (lf 8560036925811680657422) (lf 16174948553) (lf 16174948553)) (node (lf 16711983285) (lf 9224317886243199926314) (lf 16711983285) (lf 16711983285))) (node (node (lf 10268876937) (lf 9298086841542593069086) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393259) (lf 1157554860163170378) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 7453286327881157722132) (lf 14564368537) (lf 14564368537)) (node (lf 16980484285) (lf 9224434997425697816650) (lf 16980484285) (lf 16980484285))) (node (node (lf 125356406571173) (lf 8855274920576303972398) (lf 125356406571173) (lf 125356406571173)) (node (lf 1459212463857270853) (lf 7305676339897124077576) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 7453376403172240179226) (lf 1827037) (lf 1827037)) (lf 3309861)) (node (node (lf 130303739125901) (lf 8855419053356566134862) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 8560036924712169029644) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 8707628905994274553894) (lf 16846250187) (lf 16846250187)) (lf 3408225)))) (node (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1157552656710696968) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 7748524300655548481548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 8560181054193896308774) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 8855220867485170778140) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 1157518573862993958) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 9224173755661961019406) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621610166) (lf 8560235103986494619698) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 120409073901723) (lf 8855337967672552390696) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 5460875831733246869512) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 9224443974938138624020) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 101716168335525) (lf 9371765743541136310324) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570236615) (lf 9224263824355973709832) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906676933) (lf 7748380198661611896868) (lf 15906676933) (lf 15906676933)) (lf 3391797))) (node (node (node (lf 109962438312073) (lf 3441021) (lf 109962438312073) (lf 109962438312073)) (node (lf 8781505959783715651726) (lf 1157554856002420748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 7231790287708884205582) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 9224443984833743274022) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220629) (lf 9298086840443081441308) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 1157532867782803498) (lf 1499315) (lf 1499315)) (node (lf 119311441748167) (lf 8707773007988211138574) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 7748542345840383574084) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615890572) (lf 8043564137036567134252) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 7748299118475156291592) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 7453232287984164061210) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 8560081976655523119240) (lf 8855355991966666555450) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 8559928838321111941132) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 8560090981101837107236) (lf 66528037642313) (lf 66528037642313)) (lf 3260741))) (node (node (node (lf 42334217707533) (lf 7600842263873569800208) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 1157555955648282638) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 7305649321597894688782) (lf 7583965261) (lf 7583965261)) (node (lf 132507191877809) (lf 7748524317148222898218) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429708441) (lf 9371729702649489375262) (lf 14429708441) (lf 14429708441)) (node (lf 12416622745) (lf 1157540566109143108) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 6272640663966070390804) (lf 5973401685) (lf 5973401685)) (node (lf 1144052309766652090) (lf 9224317901636362715206) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1351717) (lf 8043708252224643252268) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 7305649318299359805448) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 7453286331179692605466) (lf 14967070927) (lf 14967070927)) (lf 3391773)) (node (node (lf 1417261) (lf 8043708269816829296716) (lf 1417261) (lf 1417261)) (node (lf 181424653697099) (lf 6125057699778824273932) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052579048063144) (lf 8560235096289913225252) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162451))) (node (node (node (lf 2080514063) (lf 9371864807339775852568) (lf 2080514063) (lf 2080514063)) (node (lf 1482805) (lf 1157540563290570778) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 6567806580245934718990) (lf 6107603027) (lf 6107603027)) (node (lf 16980287669) (lf 7748515314347014651954) (lf 16980287669) (lf 16980287669))) (node (node (lf 101715094446217) (lf 8855401012569777553438) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528610971) (lf 1157554860700041298) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 8781451901190661357588) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 9224435001823744327762) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3691372583) (lf 9298077843139431333934) (lf 3691372583) (lf 3691372583)) (node (lf 117111747322053) (lf 7305712368694143107080) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 8781541976481743814682) (lf 1810649) (lf 1810649)) (lf 3227943)) (node (node (lf 103915460010125) (lf 9372026966613175435342) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 6567806579146423091212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 7305712385186817523750) (lf 68727060930637) (lf 68727060930637)) (lf 3178857)))) (node (node (node (node (lf 4899282953) (lf 3539313) (lf 4899282953) (lf 4899282953)) (node (lf 97318524477583) (lf 1157509776025010188) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9224263826554996965388) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 7748542329347709157414) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 7896026204447548293148) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 1157522971909570598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 8560172033800502018062) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8707908135768241799218) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 7822347321140702724136) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058205) (lf 6272532570977943535624) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 7231862351899992031258) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 128104984289447) (lf 9371864823832450269238) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 8560235080896750436360) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9224119724561060380708) (lf 15369543845) (lf 15369543845)) (lf 3522871))) (node (node (node (lf 1400973) (lf 3383707) (lf 1400973) (lf 1400973)) (node (lf 3288719377) (lf 1157515273717448718) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 6051225688587089690638) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 7748434245155675324458) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1243039678521868309) (lf 9298122869240100470812) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1499303) (lf 1157552658992398378) (lf 1499303) (lf 1499303)) (node (lf 14564384967) (lf 8707809036785230168078) (lf 14564384967) (lf 14564384967)) (node (lf 139105067163867) (lf 9224317900536851087428) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10551960982613844549646) (lf 7527091331768779194412) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325175) (lf 6567734519353361776648) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 8781397861293667696666) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 1400875) (lf 9371873833230728282170) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 6567707499954620760076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098120) (lf 7305793448880598712356) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211591))) (node (node (node (lf 1207006484530069517) (lf 9371765723749927010320) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686353) (lf 1157552657516003348) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 8781388847497343172622) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 9224263843047671382058) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14362591384) (lf 9297978755151535980574) (lf 14362591384) (lf 14362591384)) (node (lf 16711622809) (lf 1157536168196784198) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 7453232284685629177876) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553852) (lf 8781713137456840015942) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 160532187643941) (lf 9372026947921477763116) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105533) (lf 6567788562548890320904) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 8781451904489196240922) (lf 17114587351) (lf 17114587351)) (lf 3408159)) (node (node (lf 59926403915789) (lf 8855419052257054507084) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 8707601870102859120652) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 8707908128071660404772) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391829))) (node (node (node (lf 43432789811215) (lf 7822131141761518780444) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464596172608667668) (lf 1157554856941944858) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119861130461395) (lf 7748398200965493506062) (lf 119861130461395) (lf 119861130461395)) (node (lf 136354744402100) (lf 9224254840246463135794) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 50029859676187) (lf 9372026940224896368670) (lf 50029859676187) (lf 50029859676187)) (node (lf 7010609527555859234970) (lf 1157555961688080488) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 8560172037099036901396) (lf 67626072694859) (lf 67626072694859)) (lf 17114816703)) (node (node (lf 126455515512999) (lf 9298086850338686091310) (lf 126455515512999) (lf 126455515512999)) (node (lf 116561924391109) (lf 8707664918298619166728) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 8560235090792355086362) (lf 2105561) (lf 2105561)) (lf 3506473)) (node (node (lf 6936768500368374268044) (lf 9372081013107238862932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 8560054939110678544396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868428) (lf 8707664934791293583398) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342697)))) (node (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 1157518572118163468) (lf 131403384971431) (lf 131403384971431)) (node (lf 61029271330891) (lf 8707809035685718540300) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648379043718479918) (lf 8560235097389424853030) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 79724190736521) (lf 8043618171436002656284) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639155) (lf 1157536166049300518) (lf 12416639155) (lf 12416639155)) (node (lf 14564368533) (lf 7453376396575170412558) (lf 14564368533) (lf 14564368533)) (node (lf 2040041) (lf 9224434984231558283314) (lf 2040041) (lf 2040041))) (node (node (lf 86322065875085) (lf 9371900844932887904296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7453124191697502322696) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8560027925209495666714) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 97318121808009) (lf 9298113876334496874550) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 8707908112678497615880) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7453250307880231714852) (lf 15638257831) (lf 15638257831)) (lf 3408193))) (node (node (node (lf 1663119) (lf 3539327) (lf 1663119) (lf 1663119)) (node (lf 3288670225) (lf 1157532865903755278) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 7305604285601620901902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184944) (lf 9224173771055123808298) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117108525703317) (lf 7822176178857304195102) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 1157532868319674418) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 8781695092272004923406) (lf 14967038163) (lf 14967038163)) (node (lf 140204578791611) (lf 7748542346939895201862) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270367) (lf 8043618180232095678508) (lf 270367) (lf 270367)) (node (lf 516145) (lf 7748326140072920563720) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 7305676349792728727578) (lf 6376087639) (lf 6376087639)) (lf 3408153)) (node (node (lf 163831125229611) (lf 9372026955618059157562) (lf 163831125229611) (lf 163831125229611)) (node (lf 128106595131529) (lf 6051225687487578062860) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 7453376408669798318116) (lf 132506789404873) (lf 132506789404873)) (lf 3244363))) (node (node (node (lf 11611119757) (lf 7600977371862391160848) (lf 11611119757) (lf 11611119757)) (node (lf 3959857203) (lf 747682209196195866) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 7231871352502177021966) (lf 14027448465) (lf 14027448465)) (node (lf 1007699) (lf 9224281857446180896810) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 9298059819944828796958) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 1157554859894734918) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 6567806583544469602324) (lf 14564384969) (lf 14564384969)) (node (lf 16980599021) (lf 8707809069770579001418) (lf 16980599021) (lf 16980599021))) (node (node (lf 125906229469349) (lf 9297978763947629002798) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105505) (lf 7748380183268449107976) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 7748515301152875118618) (lf 778329) (lf 778329)) (lf 3178789)) (node (node (lf 130304007577771) (lf 9372062994310682837068) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 7231871351402665394188) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7305676356389798494246) (lf 15906726059) (lf 15906726059)) (lf 3424599))) (node (node (node (lf 11745239183) (lf 7895963154052764991516) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995749) (lf 1157522971775352868) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 9224137726864941989902) (lf 1744981) (lf 1744981)) (node (lf 17114800343) (lf 8707755013380910923826) (lf 17114800343) (lf 17114800343))) (node (node (lf 1270064576834273307) (lf 8043555127638289121320) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9224218816401005428890) (lf 1157562559160598638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 8707754996888236507156) (lf 121510733439179) (lf 121510733439179)) (lf 1056895)) (node (node (lf 22542605918217) (lf 9298122879135705120814) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 7748515291257270468616) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 8707908122574102265882) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 8707709974640019669132) (lf 9372063014101892137072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7748434228663000907788) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 7453367402570055188518) (lf 139104127639757) (lf 139104127639757)) (lf 3342701))))) (node (node (node (node (node (lf 319503) (lf 3309935) (lf 319503) (lf 319503)) (node (lf 61026049810471) (lf 1157506477221642248) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 7305793435686459179020) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 9224254833649393369126) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892968591) (lf 7600842270470639566876) (lf 13892968591) (lf 13892968591)) (node (lf 12148170901) (lf 1157552658589745188) (lf 12148170901) (lf 12148170901)) (node (lf 119311307530437) (lf 8560090969007209201678) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114652855) (lf 8707773027779420438578) (lf 17114652855) (lf 17114652855))) (node (node (lf 120409073885339) (lf 9371729708147047514152) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 7305541231908302716936) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 8560235087493820203028) (lf 138003676356811) (lf 138003676356811)) (lf 2105597)) (node (node (lf 89464347826477860678582280) (lf 9298239972726016966702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 8560181037701221892104) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 7231871364596804927524) (lf 15638241477) (lf 15638241477)) (lf 3506477))) (node (node (node (lf 92369178460297) (lf 3375485) (lf 92369178460297) (lf 92369178460297)) (node (lf 7010555477762724118670) (lf 1157536164304470028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 5682263785514463297550) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 9224416963235979001894) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850316) (lf 7896134290838605381660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292339) (lf 1157555957258895398) (lf 12819292339) (lf 12819292339)) (node (lf 1761367) (lf 9224263827654508593166) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 8707755023276515573828) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117288054694580748428) (lf 6862972516317008347180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 6272559592575707807752) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 6567788572444494970906) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 128104984289417) (lf 9372062982216054931510) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125765) (lf 7231763265011608305676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892519) (lf 7305712384087305895972) (lf 1892519) (lf 1892519)) (lf 3178821))) (node (node (node (lf 1155085) (lf 6862963493724590800912) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1157540562485264398) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 6272631653468280750094) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 8707746001783609655338) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116560313385109) (lf 7600842271570151194654) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639129) (lf 1157555958064201778) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 6125057704176870785044) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663316666) (lf 8560235114981610897478) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 8043699245025388494892) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 6125057697579801018376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9224137733462011756570) (lf 6375989279) (lf 6375989279)) (lf 3293467)) (node (node (lf 129205167055019) (lf 9372026963314640552008) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262142083443753096) (lf 7748326142271943819276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 9224263839749136498724) (lf 132506789159081) (lf 132506789159081)) (lf 3457357))) (node (node (node (lf 112711552966797) (lf 9372026932528314974224) (lf 112711552966797) (lf 112711552966797)) (node (lf 12215287987) (lf 1157522971104264218) (lf 12215287987) (lf 12215287987)) (node (lf 14027399313) (lf 8707610878401625505806) (lf 14027399313) (lf 14027399313)) (node (lf 16711852213) (lf 8707908131370195288106) (lf 16711852213) (lf 16711852213))) (node (node (lf 14563877013) (lf 9371873817837565493278) (lf 14563877013) (lf 14563877013)) (node (lf 138001394393243) (lf 1157555959674814538) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 7748434233061047418900) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 8707908153360427843666) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 7748398197666958622728) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 7748524308352129875994) (lf 1827033) (lf 1827033)) (lf 3326245)) (node (node (lf 97318390243469) (lf 9298140911126400680014) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 8707610877302113878028) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 8781415882289246978086) (lf 16846250155) (lf 16846250155)) (lf 3473761)))) (node (node (node (node (lf 1677860873) (lf 3441009) (lf 1677860873) (lf 1677860873)) (node (lf 61027123585039) (lf 1157554855733985288) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854109071898132620) (lf 8560181039900245147660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 8707755006783841157158) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 26939175854093) (lf 9297942725255005323292) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058213) (lf 801731996492808225) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 7305793436785970806798) (lf 14832804051) (lf 14832804051)) (node (lf 139654621479094) (lf 8707809056576439468082) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 14698373275) (lf 9371846801737359360040) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 5682236760618164142088) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 6125057707475405668378) (lf 138003407855771) (lf 138003407855771)) (lf 3219847)) (node (node (lf 92919941079177) (lf 9371864822732938641460) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457663258823) (lf 7748542312855034740744) (lf 126457663258823) (lf 126457663258823)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3424565))) (node (node (node (lf 900812294652559497) (lf 3473789) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 1157555955514064908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 7305577264003856629774) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 7231925411090868355114) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139004497941) (lf 7896161312436369653788) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 1157533967294447658) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 8781559984283183562766) (lf 14564384979) (lf 14564384979)) (node (lf 69827243499579) (lf 8560235113882099269700) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1302559) (lf 8855220876281263800364) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 6051225685288554807304) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 7748380193164053757978) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 8560118005452542083208) (lf 9298077849736501100602) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 8707502790911056789516) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 8707664933691781955620) (lf 66528037642281) (lf 66528037642281)) (lf 3293509))) (node (node (node (lf 42334217805837) (lf 8043564121643404345360) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 1157562552718147598) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 7453223274187839537166) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 8560181056392919564330) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905049) (lf 7379517371482252951582) (lf 14429905049) (lf 14429905049)) (node (lf 16711622837) (lf 1157552660737228868) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 6567788569145960087572) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 8707908146763358076998) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 8855364991469339918380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105535) (lf 7748371176069194350600) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 7748434236359582302234) (lf 17114587355) (lf 17114587355)) (lf 3440925)) (node (node (lf 24741897609229) (lf 8855365009061525962828) (lf 24741897609229) (lf 24741897609229)) (node (lf 181425459003467) (lf 6567779557548658819084) (lf 181425459003467) (lf 181425459003467)) (node (lf 8855486620552901755048) (lf 8707809048879858073636) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227987))) (node (node (node (lf 3154255887) (lf 9372026936926361485336) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 1044919782924886042) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 7231889366900686536718) (lf 6107619411) (lf 6107619411)) (node (lf 138555109966036) (lf 8560172053591711318066) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 7969822190145161560200) (lf 9298122870339612098590) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816351084699) (lf 1157555960211685458) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 9224173758960495902740) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889002892771967038) (lf 9224444009022999085138) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1324087980348211239) (lf 9371864819434403758126) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 7453286321284087955464) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 9224263834251578359834) (lf 1810641) (lf 1810641)) (lf 3408169)) (node (node (lf 130304812884133) (lf 9372081009808703979598) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 7305676342096147333132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 7453286337776762372134) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)))) (node (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 738678858970333196) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 7748542315054057996300) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 8707773021182350671910) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072140) (lf 9297978754052024352796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 1157532867514368038) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 8707745986390446866446) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756377656) (lf 8781695112063214223410) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736280084) (lf 8855364989270316662824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 6567680476157833232392) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 7305649328194964455450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3416479)) (node (node (lf 101716168335497) (lf 7822347328837284118582) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 8707809033486695284744) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 6567806592340562624548) (lf 16040927463) (lf 16040927463)) (lf 3359035))) (node (node (node (lf 1663117) (lf 3408255) (lf 1663117) (lf 1663117)) (node (lf 7583703087) (lf 1157516373229092878) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 6125012664882062114830) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 8560090984400371990570) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1243039680132481045) (lf 9371909845535072895004) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825655849) (lf 1157554858015686698) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 8781596013080202592270) (lf 1777879) (lf 1777879)) (node (lf 139105067163835) (lf 8707908145663846449220) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 10671579279) (lf 9371765739143089799212) (lf 10671579279) (lf 10671579279)) (node (lf 12819226783) (lf 7231817306008113594376) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9224119719063502241818) (lf 14832738461) (lf 14832738461)) (lf 3277077)) (node (node (lf 32438747504683) (lf 8855419042361449857082) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 7305577262904345001996) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 7748515306650433257508) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490121))) (node (node (node (lf 1207006484530167821) (lf 7527109330774125920272) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8855234388183685070992) (lf 1157554856539291668) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 9224110705267177717774) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 7748542331546732412970) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14362787992) (lf 9371765731446508404766) (lf 14362787992) (lf 14362787992)) (node (lf 1531963) (lf 945864784204152902) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7748380189865518874644) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 9224434995226674561094) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 160532187676709) (lf 9372080991117006307372) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 7231871349203642138632) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 9224173762259030786074) (lf 14967038111) (lf 14967038111)) (lf 3440927)) (node (node (lf 90671650296583557193433100) (lf 9298140910026889052236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 9224110704167666089996) (lf 14698520779) (lf 14698520779)) (node (lf 16040960235) (lf 9224434976534976888868) (lf 16040960235) (lf 16040960235)) (lf 3424597))) (node (node (node (lf 43433863553039) (lf 7895918118056491204636) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 1157555956453589018) (lf 101716973740197) (lf 101716973740197)) (node (lf 14363033811) (lf 8560054940210190172174) (lf 14363033811) (lf 14363033811)) (node (lf 138553767657652) (lf 7453376416366379712562) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 50031738724379) (lf 9372080983420424912926) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 1157562558757945448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 7453376399873705295892) (lf 50033349713947) (lf 50033349713947)) (lf 140204578824383)) (node (node (lf 126456052383911) (lf 9371873826633658515502) (lf 126456052383911) (lf 126456052383911)) (node (lf 125358017413317) (lf 8781451894593591590920) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105553) (lf 8707809043382299934746) (lf 2105553) (lf 2105553)) (lf 3522857)) (node (node (lf 8707709976289488486564) (lf 9372026971011221946454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 7231925394598193938444) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868396) (lf 8781451911086266007590) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3178861)))) (node (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971407) (lf 1157522970164740108) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 8781596011980690964492) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 8707809049979369701414) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 97316511015049) (lf 7896107269240841109532) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 945847192018108454) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 7748524301755060109326) (lf 14832804037) (lf 14832804037)) (node (lf 2040025) (lf 9224443991430813040690) (lf 2040025) (lf 2040025))) (node (node (lf 121506572230805) (lf 9371909852132142661672) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341807) (lf 7748272096877392019464) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 8707601877799440515098) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 128104984289445) (lf 9371900852629469298742) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 6051171644292049518604) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 7748398213060121411620) (lf 1958119) (lf 1958119)) (lf 3440961))) (node (node (node (lf 1400987) (lf 7600761199080276983824) (lf 1400987) (lf 1400987)) (node (lf 7583703081) (lf 1157533965415399438) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 7748326143371455447054) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991998988336) (lf 7305793452179133595690) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117110136316053) (lf 9297915704756752678942) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 891810593559330866) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 8781713106670514438158) (lf 14430134471) (lf 14430134471)) (node (lf 140204578660539) (lf 8560199086184591867974) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 9297996777246626889772) (lf 270365) (lf 270365)) (node (lf 499769) (lf 8559982879317617229832) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 7748398207562563272730) (lf 6376054863) (lf 6376054863)) (lf 3424537)) (node (node (lf 102816082665643) (lf 9371864833728054919240) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 6125012663782550487052) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 7748524313849688014884) (lf 136904835899593) (lf 136904835899593)) (lf 3260747))) (node (node (node (lf 13758603405) (lf 8043699229632225706000) (lf 13758603405) (lf 13758603405)) (node (lf 3959873587) (lf 1157516374034399258) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 7305658328797149446158) (lf 14027432137) (lf 14027432137)) (node (lf 1007667) (lf 8560235099588448108586) (lf 1007667) (lf 1007667))) (node (node (lf 10330573028833030774804) (lf 7896134291938117009438) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67623924883483) (lf 1157555959406379078) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 7305676346494193844244) (lf 14564384921) (lf 14564384921)) (node (lf 16980599005) (lf 8781596046065551425610) (lf 16980599005) (lf 16980599005))) (node (node (lf 125906229502117) (lf 7527109347266800336942) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 8707610875103090622472) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 8560172040397571784730) (lf 761937) (lf 761937)) (lf 3195173)) (node (node (lf 103915460059301) (lf 9372081008709192351820) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 7305658327697637818380) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 7453250308979743342630) (lf 16846282987) (lf 16846282987)) (lf 3473751))) (node (node (node (lf 13892722831) (lf 9371702679952213475356) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 1157532867380150308) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734814781461) (lf 7231925395697705566222) (lf 46734814781461) (lf 46734814781461)) (node (lf 16711999703) (lf 8781541989675883348018) (lf 16711999703) (lf 16711999703))) (node (node (lf 1270064576834289691) (lf 8855211866882985787432) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227823600260169882) (lf 5239505895649074839560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 8781541973183208931348) (lf 138003542139091) (lf 138003542139091)) (lf 1056893)) (node (node (lf 57727112241189) (lf 9371909855430677545006) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 8707745983091911983112) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 8781695098869074690074) (lf 1925351) (lf 1925351)) (lf 3260715)) (node (node (lf 8707709976289488437388) (lf 9372081028500401651824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 8560090967907697573900) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 7748515307749944885286) (lf 139104127639725) (lf 139104127639725)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p32379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc0dd4a7f850a099a514c5df124127ae2d08580930b178c490c59f0b01245e24b84788f2f20d43cb49118bbe1602377c6fd0ddd2436415880c9207164c2c047db906a1f6a47fc7790fef208c3fb48f99e5e0f3a3e6c29302c91ef62d286908f071c2c383870513de18544f547158e161c1c382898b131217b44b74713837a1c3e38a878288671c543d8421f843e1c3c2ef87070e0a1b1417882d70d8613b4385800700161ef42bd85a10b2e28fc5578adb0f9a0804319841508662b541e887c10e261e040dd81cd1506181c54081d115b91f363848707037a1de4386875d150619c4540826d1e791ef6005821f0e1e177c38387050d8a0bc416b86c309da059c385835b069e18bc31884150402089c219843915aa2abc3d3c3d10efb3cbc0de421f8e1e177c38587070e0a0d541a786c505ea1df4003800b14762b0410f85a10c611df61aa834f0e1e177c38387050d8a0bd4385877d043e1e9a3bec6610e1e001c3be47a78b3e18c23beca470b3e3c62399c8170f791c3e38387051e121b0c78487070e0a23e479f873314522acc36282d7121a0bc43878ab90b162be42c2859315ea2a2c788817f03a21c463be81530e221d823b5c7150ecd1c3e2b8856b0a2616142c5859306aa0d6c0fb835902ce06ac1a7822905ae1c2c38787a714fe3cb455687cd159d1c3e3848705156e3c3c5798a89040e1dec0bf868d0e1e0a5c3b547a78e161c143d38a87156a07441038933126224bc309892907a624aa3d3c35906b6059c0d582d70e161c2438387050c7623fc77d8207037a24c44c287790d1a16cc38682630f4e19cc23e836491ff1c2c38387051206248449188ff0c3217cc48b83d3122124360b3870b0e121c142bb857506b60d645638abd0b0a162c2c98ac303562b1453e863b02fe1a2c2658ac107822432559c7331e121602529c5910b0128a678485910e6616023e6c1d10c7623fa399c5710ad623e42898f090e0e1c142bd86c505ae3d0c17887cd15de2acc77e87790e1a1ccc53687090e0e19bc338828708fa09b452980370172044c51447cd9e121c1c38286c51e860bc416b857b0ae215ac47c851309da1c2c384857506b60d54337867115060a1c23e826d094a0d84569803703ea181c1788f4f14f63be450e8ab70f9a0754386875d02ad3d3e16b8efd0efa1c443e78ef895a72ae45458ad31e223d360e88f4b82ae3d2679a87789e873cfc7a14743822603f405c87431e8f208c3994f438b4a002c5604f3f91f23cfc3308f429e8b044c07e4f438b4a002c56c47d38fc21f4a3e8c8050fa13d0610381b895a71c2c3838af915a60fd43024f3f91f23c242c081670e161c2438285770aea0d6c1ac868b099619845778ad90b0a162c2c8859303562bac5768acd07822a1431d817f121b0e644864f3d82fe055247ccf191e12142c383870511f21b1279cc57b0e161c242bb85750b360f0c2ea48f99e7223e279dc11301713ce601d85a5000e002c51f4f37892619ba79ac8230eb93c6e2bd8ab18e121c1c1ac83550ce2241c14a472190461c82483c7090e0e125c337478b900a1e2a47cc2d709da059c385870706b60d541a7822905ea241c2bd88f915722b9c558860515f23c6c54181f69e373c6c0dd87810e261f041e783e7126228bc102803114993c6e0e98a2f0062001c5264ab195ce15ec385870707ba0f3c3e087130f0206ec0e6860715f22a0c78848f9920e15ec1aa834f05ea0b5c276870b0e0e23e43028607039a0f7427682d7156213b41ee8efd0f021c4c3e083cf0b4a002c56a4ab185ae2ac4388876106aa0d3c17a8f1b1e53002c5574f1b8af6166c5418a7b1df6054a558c77d0f7a3bf41e78ab091f315ec47c8a838e121c1c142867091f315ec47c8ab11e522ada4c3cf2b07a123e64c38599150623e24c3cefd0f021c4c3e0820706aa0d6c0fb8167069e08a41e783d1083224c456e859b151223e40bf8af292631c2c38389871261241e16b85811e3616144834f3387c60f3c798cf2306cd3cbe3c08f2b8fc21f02483c58b09da241c2c98efb1dfa1e0438987c115063cac2c88f2c95072a0c0bf8ae29e570f3c1e883e31e553cb653f817f159d28e61f183ce920f162c2c988f982ce0d3c1ad82290e161c1c382835906aa07dc0d58a39040e3bf44818905120e23e43c086130bde1c4c57287c107a128e61ac835b02ce06ac1aa81f7069e08a43858ab714f62ad431d88ff120607541068a1d006228e23b5c76b02dd3c6e2c0858b15ce0b5c2768af915723c6c1e783e30b222b4a78dc7c10e261e042c98f109e131c1c38285e51e123c6c3634f2b88323c7c56e4f298e121c1c337847d09262ab4793c3e31e4b0f3c1b58f238f723c8641187a69e3f1c2438284bf0d153c76249837a9e3715c42b585130afe3c6638487051e2f130c34549878e161c1c2f885f3130d24c649885ed125d3c262f3857f0e121c14784868c9e2b07541f38f138226015a788cefd037607445454f0f956e3bf457c4f0d87c60daa785c7090e0e19c2784c57d0e0e1c241aa834f05ea098c33847b5904a1ed2783c8170ef93c160e983e7128d3c0e260847a9e0320943b54eff8e161c1410e86309dfb081c0de4efb956a05fc53d4ef99df2129c2384ef98e121c1c382868f0d16098c2bd86709def169c3464ef588a208fc2d886409de715dc2ba83850781) (ReplayFast.packedGroup 6 0x1c1438589a50e0e26a42f683450ae20d741ad8355145a012c0268899126e04ac01f81fa88671c1438589a50e12269c1b285af1216008c42a802510d626842af83450aee15c41ae83550866104c207836d06de18f44c6893700922264558c04102552636382870b134a1c244d385af12160d14383835b06aa07fc39fc1590cf118f6383870513521c241a2870b134a0d6c1aa8a2d0bde19e449b815903fd10ce382870b134a115438489a709b20504023809b0e561c6439f80e086cb0d14382870b134a1c1c4d485770ae218f42f689950fd20d94219881b881200dc20947e98e0a1c2c4d28707135217b44ca85ef126e0d1438489a706b60d5415f82bd121626340ac806103fd0d96384870706ca28342c2866e86cb1c1438489a7133e135438389a90df61a6c40f871b0ee6206c38c872b0e16269431e85ed132a17bc49b83450aee15c41ad83550abe0d9420981ff06de05340c4867902b2242a1b2c04700ca21540a183648c7b1c1438489a7068a283c4d08af3076a0ef438589a50abe18f440787190ee22b743f484d910d60094485800b030d268615f82c11216009443547e9868a283c57983b5077a1c1438589a50abe18f4407871910361c244d386fb0d3518f61a287050e16269437d85770ae215ac321863d089a112c22a8611132a266c42a8413013a110a2afc23f0482242c011885488670d14382870b134a1c1c4d4836d132a17b450783bd15e50d9622a809a868b162c7be87050e12269c38587070aea15c43028365068a135426b84d9133e264c435836d094a02fc33843458abe02b47c085eb0e0a1c244d3870b134a1c1c4d486fb0aee0d741ad87e9113204fc292830908661b6c1a282bf058220a4418890b10d61c5c38e880d0ea2190c08d845108aa011c4c98855004a02aa3f4c55f015a1c2c3838f7d0c0a181c7c085eb0e0a1c244d389a50df61fa434d88191036208438b87190e3a20a44078741134221ac0a080e3001a3e2c42a824108aa190a4d0c7070e0a26a437d80bd0176267c4c6851f10570c1436d47e985820af443580bb1319157e38587071efa181430387050ae20d741aa855f0ac32264033812c8abf3e042f587050e12269c38589a50e0e26a437d857506ba0d6429283090db610cc4148345057e0b0438b890b10d620340778643004a11444c944338612149434d86db10320e26415882886cb1c2c3838f7d0c0a181c7c085eb0e0a1c244d389a513521bec2b8835d06aa10cc48582bf047e0d9405683890d36206440d87170e3220a440786430abe115436d8855061201947c143898712053438587071efa181430387050e12269c2bb857509a2135426b89a1133e264c1b684c115620f04030826b03863dc21c4c365015a1c1438589a50866242c11f8709134e0afc7c085eb0df615d41ae83591f1a1a6c2b084d90c8621ac40780ef0e3200343b8818886cb1c1438489a70866242c15f846b0e0e3e044d486fb0fd20d947c683890d353e2e2bb835d06b63e2a1c4c6fb0e0e1c144d48709134e3e04235843312160afc3f48365133e1c2c4d2823f1efa18142f585770aea158426884d70c8626844c9880f06da1c642c087710712062400683c29f1b1c1438589a5047e1c244d382bf0e0e3df430286071f0217ac37d857706ba0d6c40d881f0e321c6c40787730c86062422a800d10aa3e2e03280aa8fd3135428f869b09061fa440c436588661c2c3838f7d0c0a181c0e68f810e0a267c1b2849714a929467c4836a86cb1c144cf870907ba1c1c38585d5072a0db41b2826d0ce10d961b2890714a10d961b28f898f622a1e3b5815688671c2c3838f7d0c0a0f7430381cd1f021c240bd866f0ce2160423e849304da05642cc8a87159e10cc0a74f878eca1d9e3f087ae88671d9c219836a9f033df43828709134e1c2c4d287070aee15d42d585af0b5a242c4c9858b0c0e18143378f8106da0f027c2c81d10593e0e09688989f031c24383835b06b2160433885a91eff05640d54f7d8e1215fc382868c9ef72bdc57184f515d53de65618ab505b62bda7bbc2930ce13dd607b86ad14f13dce292811a9ee31c24383870b0aee15c41ad835503ea181c307857f0bb6172c205836d0cdd18d655b8a2d039e2a22319c6350afe18ca7b7c2f304d52b86570841915f93db62c98a829ed71c2c38385d70c093da62cf862e9ecf16841c94f658e0e1c14361850f043d3d8e2608392958f2a0c32f8ac69ec3162c7afc70b0e0e177430247018a5a04140954109865a042409d453d8e02134429e85629ebb0d3c2b5813a9eaf158c37588330fc53d3e2c481629447090c0fd43d388b215347ab8f4f0af20f4c270837a8cb71c2c232865a94432884511835e9eb70db4297840a9eb31c2c32d4f578a4e14a41bd4f558f3a0d1a7a9c63b0c393d3e22c8f4f0af13d460ac81b29e9f0e9c21e4f438b0a0dea79fc1470a6e019c09547e990561f523e4c71d0fd2158a3c3c5230be607641f787870fd61f22419c8351065372e6e984f71b953cb6415878c867f135429084850faa1f5c38b871910321d3c34d833f02353c462c383789e1f16a42c04f098bb2183250cc5a70b01285e50c8a1706bd3bee125831302b207d277cc5e70b012bbe2c1858095a715442894ab98dee18c2559c32905e92abe144818d02c52ab62ef89ea9517124c23c4a81879a)) (q (ReplayFast.packedGroup 6 0x38c023814d0e12277438389df0aea0d741ac898f060a0af40c4886d01de02b413a878f0e321d3c1078f731149083e3848707017a19ca0c4c70501c615c41ae8355031202b405788a5006604a20c4c7090e0a277426c82bd0e0e277c1828143029a09d43c687170e7a037a071c14d00c61c2438289dd0e0e277c38589db0aee15d42b8835d06b60d641aa81890b5616b42d789bf1226083c43081430c1e07ec0ac815b131e0c14320812d114a038c1e281b101de16a4436863d015e296431d8a5681c70af4006802510da136405780e304ea3cb439e46418e121c144ee82bd0e0e277c182870b13b616bc48985ad137e02b413a878d0e2e1cf4320800d004a21b426c80e28c8316ac2bb8575078e128c1bd463d8bc63bfa307c7050e12277438589db031216b44df85af1226083c43080630e0e277c2b8835d06aa252c2f78a2d0092164c45287cd0259083e2bb835d06b6008c05541898c1e19e4382863d131e16240a6870913ba1c2c2b8835d06aa0a4c09688a50e5e244c1f785cd0b2e0afc382870713be0d542b8835d025a22941848525027e15d41ac873f10c20624006801701de21b20c4c70b0e0a276c22a823f0e0e277c37d835b069e06243b787710e2e1c64414872b0f3e203c36d8099068e1904035820f045e1c5239fc70b0e0a276c11f870913ba1bec2bb835d06b602ac0068021031221b43b984d90e36207c34d472f8e0a18f44c7860f00c61c1c4ef870b13b615dc1ae835b02b206944a580ab0866218233cc5890e161c242ce81910b9918f6384870704da183c2c486708c1f164c1aa806306b61c1438589db0e0e277c57985ef129607ec51587090ae20d743388293025a29544528113007e29ca031c7090e0a277438589db0e0e0d6c1aa834f0ac2018c04b858b0c0a3d7c2bf85d903ea3bec2e68f6d12260bdc2d78f791361182e1b385d39f0e054a04bc7090e0e162c3384063808e1c1c3858561012e00340f285eb0e0a276c37d85770ad60d6c1a7858b0c0a3dac2ec85db0ba6229403188610286090422a809b00621cbc11684410e3a25bc4e988130c2e18fa04bc7070e1615840f281f10e121c144ee89db06b60d6404b81b3122616bc2c586050bb2176c57b85d58066170204bc7070e1615840f280470bd61c144ed86fb0aee15ac1ad834f0b56160c3028f6b0bb2176c2e988a500c621840a1824108aa190c409871d0e5e025c035822d088225bc03b89d28ba71c1438389df0df615c42b58355069e04fc29283090db620c438e8751023203c417d8515136203dc4ec45c18d4a1c1438389df0ae215ac1aa834f05f614544d886ad13b11586307857d0c15157e7b081f48a4715dc1ae835b06aa10740ac802b00b2146e053803b03f510761ad8355083910ce08881cd0bde01240348a2c87df17542bd85d287db282c504839914190d1638f877682830fb4382870b134a1c244d38141132616b4228870713521bec2b8835d06aa0fbc2c28671068a24dc11d85ef060e190c406871710521b6c292851b1132268c060810502510d161f785850e121c1c38581410ce217541a2835b06aa056420ec1f7006a07fa1f7c7050e16269438389a9068a1c244d38141132616b457985ed132a17bc49b80610e0a1c2c4d28709134e05044c985ad0e0e26a41a28af30bda26542f789370aee15c41ad835503f6010c20743ed82820fb42c8837887db1c144cf85710aee0d14382870713521c2c4d2814113260fb440d899487db17b41b18ad086cb1c2438385910cdd0d0630b8af8828315dc0a0800d0aea0fb41e285ab083a0d84382870b134a0d944ca844d0e0e26a42f685230df610cc02383ef0f8a1f1c38b871b101a20bc32183410db50fb61f684338e0a0d944ca8141001a15dc1ae835b086510763828365132a0504006857706ba0d6c20e8433815618f442a441d828200342ba857707860fb6382870b134a1c1c4d48365132a17b40a0800d068a15dc1ae835b006600c47ae80a91496235c42a807513360e1406d43658282003438587090aee15d41b283ed06da0f1c79c85850b990fb6382870b134a1c244d38365121616bc15f8141001a0d1438389a90df615dc2ba857106ba0d644cf84d50a3e1a6c40c87170faa0fb42f789371f16215400b886b01de02b4242836110350fb63828709134e1c2c4d28365121616bc1a28af306df16142044365828200341a287050e121c1c2bb85750ae20d741ad835906aa0d941f685ab078e06cc1b6836f133e19e41498a5701de21ac058889900be04b21f6c365068a15dc2b88af30b8210241b683ed0825102638487070cdd0fb61a285770ae20db401b840886cb0d142bb857110361c1438589a50e0e26a42f789370fd205040068709134e1bec2ba857106ba0d641aa836106da267c26a851f06ca16ac34d88190e2e1f5424280ad01de21ac058856086cb1c1c38289a906da1c241b7870b134a050400685ef126e0d6c1ac873f036505061a287050e12269c38589a50e0e26a42bb857506b60d641b285ab0b5e242c0a08a0f078e06cc2f785ed0b2a24dc4ca815906da19e20a0c7050e16269438489a706ca16bc48585ab0e0e26a437d855f004a008c43588550282136422a8433132a148c2f6863d008e026c394872d0e5e1c5c38d871d0f8a1f9c40983ef07da158c31f8361083a266c779868e8c7b) (ReplayFast.packedGroup 6 0x19cc1368293067e162c2c2836315a2280c5448af3012e2b741e08399138227244e389cb0a3a135422685af02aa1d7438687b3047610744a1423b84760c1c36d8829105a1c5c38c87e5101a1f5c2b1863f090610842548382812f0d8c19f857b1e3e025a1b1c33f0b16007438387090ce60a4c031841d0135025e19f858b003a1c1c3848673050e025a19fc01d08110c160c7815a83b30a1c0c4c2ab04cd007600e814f8e121c142d284cb0d15007624b847d0252018c38587090e0e15dc2ba801d072a0f042c2860f0b3219c42e6826d052605ec0c4841d029d062638587070ac2073419f406981ca035a00ec129003a018c384870700d206241b280630252007403481890e161c24382835b06b23c2c2bd858503b2026c5688add15e60e644e389c90b5e1a3448782b503550766094801d00d210720c4c497050e148c0a7c09b012f2bb43308ac480d31c2c3838561012e0a4c05f820f00b200a200ec0630e161c2438387050aee15d42b8856b06b60d6400e83c3029e06240ec89c7139201a42c580970c0a17642ed82930366241c48785110b5e3dec4e240698aea15dc1e18069029e1c24383835b06b20dbc2ea41d987da0e840ec4189803a053c2ba85770786018c38587090e0a0d6c1ac8a0915962b3c1ce89c7139201a42d78ad1121e170404b414f8aea15dc1e1870b0e121c1c2c283ef1eee0622034c70b0e0e1c144e585ed138d00763848707003a16143388063003a16142cd870b0e1217342e5839506c601a4568809b0526107204dc70b0e0e1c1404d845113fd01a61ad817b0b0a018c38487070e0a15dc1ae86710cde157c136829308fa107403480ab060a2a24516814f009e0134420430586b60d540ff809b060918f602181fa8c1f1c2438382870ce10d8e0bd870b0e121c1c2b08097039a09b41498287120e19bc23e833f867e29f40a78abc867f0cfc0a7866115090cfe3308acc829f053c7c38368803b02b403187090e0e1c1437d85770aea0f1c307801d017618f42ea8643052602fc32085ed1402272c45d830513ea16b409f804706c60cfa321c7070e0a056c32085ed0be210744ab46418e161c1c38289ff083a026a2eac5770aea0f1c38587090e0a175457989fd138e16ce2d989228c7b0d6c1ac87090e0e0dba00ec7090e0e0d6c1ac801d06df0dbc0d9401d8aee15d41e387090e0e1c1405485d50bda28044e58871124a16b400e460f8e161c1c2bb856b06b60d542b0858b012e18147b58f5f0bb60a4c2bf81f5071e00c422045d58aee15d41e387090e0a2bcc5688a0f074202f44e445c1852606ca05ec5af121d02ee3848707017a02ec339455f8e121c1c33880c10cdd11462f8895686df0a4c1b2c5930ce10c1638387050e1627fc2bb835d06b60d5405581ff10d2255c02685f11459083e385870706b60d542af856081371c2c382809a83b30e6c56d40a98e161c241f7870513fa21bc49189c70b66007600e8a0c813717b42f9895480c71c2c383870513b6277c03180a9013617bc20e894a83131c2c38485770aea0d6c1ac81a9078616742e5412989460d9204dc12902f6026c38587090b0a0762094c09b06de018c0548a8901361c24383847d02522b44107826d0b0a19c2094c06302522b140548a890e0a06244c7826f0946295a0c4c35906aa128c14a412980c602a4544809b0e121c1c09485850ce219bc136847d031205ec1078ad105ef0ef41bb420f86d607867c381548313018c04d812901c616140c48aa50e121c1c33882870cde1c2c2ba857107de17341de857f094a3d9457d8035006e17520c4c70b0e1216740cd85cc8253038c05480630ae20d741aa818905521074019803100d204a47ae80d30176099a0c4c063141e02a4544870506b60d640f040e38152018c382870713be1c2c4ed857106ba0d6c1aa81ff129617bc31a818910c210cc07188a483c306a4552817d1225062605480630e161c144ed870713be0d541ad81ff129617bc31a857706ba00ec053415f8e3e1cc204dc0a900c6107405480630e0a1c244ee870713be1c2c4ed857106ba0d6c1ac8355129617bc57985ad0b5e26fc48981b3001a008c4308433114a026c31a80e3807e04aa04dc70b0e0a276c430845500c61c1c4ef894b0bde280c183823b0df6011c04d8035006e00cc39485c10e2e20a436a40a980c61c1438489dd0e0e277c38589db0152244c2d780e3129605842f7858915e5038e0c480a90e121c2c0af80e303b316642e640e39eda038c0f087090e0a277438589db0152244c2d7870706aa0d3c56181d9041e15fc36286c30cc20bd42878aea841f1c2438289dd0e16276c05489130b5e038c0f08f6d03b22b0c0c4815f0aee15ac2c085e50bbe2b8c57a866115d63c7c56d843b0832274a0eccac3156a1c141aa834f15ee0bdc16d89b0831302a40adc59302c502a60718047029a1c1438489dd0e0e277c38589db0df602a44df84510b5a06244a5815902b63c2a0c4c23b0bde0c1c0ec8643121a1e12054c0e3008e0534382870713be1c2c4ed820f001a008c43081430482115404d87290e2e1e14054898f02b2252c2f7830703b102a6382820f004a21b4011818910c101a62bb835d06b602a4034420f81c61c142bb835d06b6083c43080a9806202a2107c0e30ae20d741aa808b041e05640348033052604a2107c7050286))) (q (q (ReplayFast.packedGroup 6 0x136404940958d4a1c1c382870b13fe0c24292813f0b5e0d541a7811901e23db417c85b3143d024e382870b0df600641b88017001a04fc38489fd0c1e21bc16080e10e821c7441086968123018c41487070e0a1c2c4ff83090a4a16bc38489fd0df60d6c1aa89f309aa1b6c04d81fb012602442ca837a81271f543a68525027e10241f48484812316bc385870506b60d641aa834f016221bc01088670086012c51383e31441023e2ca83788033005c0a6801f0e2e20a43c687850e0e1c1438589ff061214942d7870913fa1bec1ad83550032024c0c7808f13220af441586d704e617ac04a8039007e02440fd8954812b096435287070e0a1c2c4ff85710ad60d541a782f9137a1ab416e82db13f6298402185148127005c2d7870b0e0a1c244fe857706ba0d6c05e83ef1456044c0158a730072029a047c017029a007c38b88290f0a1c1c382870b13fe0c2429285af0df605740ac818f12aa024436d809b011e038a048c7070e0a1c2c4ff83090b5e15dc1ae835b014e219c02482391436075c50981b50abd023e38387050e1627fc18485250b5e1bec2bb85710ad60d541a7803b007200f420785eb0c0e1b642ec851505f616b200cc0170aee0d6c1ae85af0e0a1c2c38389ff0a4a04fc00f87170e9a102438489fd06121e340a6808f1322006443380a710521bec36d85eb0a461c1c382870b13fe0c2400f87171052149437d86db0bd616bc2bb85710136038c01e840e80331c2c382808b009200644aa408f857a09d200cc1590055005e3858705003e1c5c04889f30aee0d6c1ae85af0156219c414874d0e0e27fc18485250df615d41ac86db0bd6006405680ef10de02bc4c88093011e0f1c1b680630096026c5028159002e248a049c7050e160d741ac8575015a03bc43780af132215dc1ad85af0156219c4e380a901260564024895480331c14385857706b60d742d780ab10ce1c1c4ff8525027e15c4204804b01c6104c1b689c709461c14385857706b60d742d780ab10ce15d41ac80ef140e006443740918e0a1c2c2bb835b06ba16bc055886710521f543a6870713fe0c24292813f0e1227f437d857109aa1b6c2f580910812121402583610826038a048c70b0e0a15d41ae8359015a02c404840938e0a1c2c2bb835b06ba16bc05588670e0e27fc1848525027e15d41ac811b140a02b400c809181de21ba047c6790e0a1c2c2bb835b06ba16bc0558867003e1c5c3e2874d0e0e27fc1848525027e15c42b5808f06c20db4031804b089e046450d83eb01e2087c1e48a310a2a12a2047c5770aea053c1e1401f8e0e1c1438589ff061204fc2d7870913fa1bec2bb857506ba0d6c39e8819011e264400f886f09b20b0407080df001a02c405589f310ce005c00c8923138e02440a6815912aa0124049851d078d024e11c836106da018c227878681231bec1ad83590a3a06ca00fc8190b5e1c14384870b13fa1bec2bb835d06b6024c4fb84d10122219c0558641003e248c15f869881231c14384870b13fa024c4fb84d1011e26443f287550e0e27fc292813f0b5e1bec20e80cd06760afc15c8923028202fc06580e511ea150c2b18135012a024450240cd8e0a1c2c04989f710321c14384870b13fa134432140bf86ba0d642ba80ef001a1c14384870b13fa13443f287290e0e27fc292813f0df600944e384530ac614f404c854313f601ac47a810b1eb9024e382870b011e264440c879d0e0e27fc184813f0b5e1c244fe86fb0aee0d741ad80cd019e23d40a082b906420d1c04980e5017e02ac4f9886709aa08f411c869b124625542d583ec81271c14385808f13221d5409f85af0e1227f42bb857506ba0d6c1ac80ef01261074433801f014e19041f7806b14aa28ac0898130883b16bc3858705047a08e411a892312aa26240e08efa81271c2c3828021004a219c11e8922811f1e743aa873d0e0e1c1438589ff061204fc2d7870913fa1bec2bb835d06b60af42f6886f0daa157426889f7019a033c47a814106420d1c09a806b014e219c0478092867b128c20e408f8e161c1419e808f026a033447a40938e0a1c2c38489fd0daa135c4e384d113ee157439e85ed10de0af43ce87550e0e27fc184813f0b5e1bec06680cf11ea05041908347026a08f40498923004a281236ac7050e161c244fe82bd1032190e37d86968c83007c01080bc8c1f1c14385806306ee012c01088668bdb0af409f84d9015e037a2eac7090e0e3cda2d7c5d5056a16ba2eac5af0e0a1c2477b45c18f3e0d1a2d9c2dd137916be38587070e0a0d741ad834f006a00c401985af044e3d744c488f500e6219c02d805900c6158404d8ab70abe2a922d7c7070e0a1c2c4ff85710ad60d541a78035006200cc01b8a37043e0bec28a8a4f0b5b26f435689fa8abf1c2c382835b069e01ac1028227131114762d58698895313ec4fd44518e3e1e52226c8350f2110862f586da883b1c2c38285770ae20d741ad835508160f5c01e804107aa27ec053812b1eba27b443388b911ea01d407a8a3288130c2408d43078e120c1a05ec70b0e0a02f42d685b2817b1c2c38280bd138d0fb61ad83591ea10dbe2c5860686cb08ec3f143638ae20d741aa8ab101890cfe38d872c860f1c1c2c5866e847720d43a941299f0a1f5a04bc58d06f5007605680630e161c2438387050df615dc2ba8129003a) (ReplayFast.packedGroup 6 0x14541e783cd045e02ee05d86190c2e005a05dc70b017a184c4b2888d0d5e02ea117ca7709f62bf20e2c35500e60d3c17d8421037206ec066826b055203060608207038729dc16f8afc81e701cc1e48045087a293c07983cf09ea050452340f380e610842bd87c10fc21e040dd82db150628ea057c1cd00e610841e4857f0af61c2c38387050aee15c41ad8355081218cc0188039040207ec0dc86050f020f7420587e10f820f3c27686c3011a13ec27b814115e1023653c84f5028229b2039c5770ad600ec021807307da1102039c03b008600d401f80f3043e1c142bf87070d8a070c0e0857b0e16181c0e2857106aa0d74095835b0aee029c3198073144e2b9c54e8ae50b3a16a45718ad50c76108c455894f00922192039c7050afe1c1c07986c5038a1c2c319803b008600d401f821f038607042bb85710af6181c207835d1eba0d6c0538073011a08bc5168a2f015e24c420f861510c908be01a835b06ba15dc01d80a7007e3d74382857f0e0e03cc36281c5008615c42bd870b0386181c207821f038201cc046856b0d86144c17885751e3605841f383e5154a2b442ce85a9031e0f141bb408d9096217403c884280e71c142bf870701e61b140e2870b0c6600ec0218035007e087c0e181c10aee15c42bd8607081e0d747ae8073145a28bc117841f083a24c2039c7050afe1c1c07986c5038a1c2c319803b008600d401f821f038607042bb85710af6181c207856b0d86144c178835d1eba0d54095808d1e360584227841f09a201cc4b5804b110d113e553818f1421107603984d0845f107c20e41c18aee15c42bd857f0e161c1c303840f0ad6284c5208a371496168c2d483e70882293451f8419083903ce2cf80430ae200fc2b5851506ba00ec7ae8355006a04ac1ad8577014e0d3c22080f314d6290457381c10b4e08ba0e0c70b0e0a07042d38a9d041a2144426861310a50706385870509aa01d403b88cb0c262332079c0430ae200fc2b5851506ba00ec7ae803506b615dc053834f01e606fc20f841b14ee2bf456f84fb0b5208bc0e0884500f2213a0e0c07500ee23220dfca4d0832169451f40f3808615ac01d8577088215c401f851506ba3d741aa803502560d6c05387070e0a03cc53b8a2f149a2bf427d89e7115227a443188e10d52012403989b3129a06fc4b840f3808615c401f856b0a2a0d7401d8f5d06aa00d4095835b0aee029c2278a4f14f2135c0e081c309a2135442c80f3107d135e518857f0af61c2c38385770ae2181c2078afb07ce107226ac4d100e6221c07a897089a31c2c38288e711c61854463444f806a010c01f844f09f613d45368141095313ec50a87070aee15c42058a6907ca018c242c6a713a1113e38587070e0a27944f389e90c2a1aa44b881c5136510f62bf87070e0a1b1408786c2884310842d38a8c88431694794441d80c61c2c38389cf0827184c4a285ef13a110262bf85770ad6089c1f6c5a10879089e385870506b60d3c319862f0b46089a1f5c6690b010f0e12680a686db18741e683659e56201a076c0ed018d0d8e152826b065a034a1acc45f0a5215e219ec467014d0cee11b863e860f0c2436c42f78b0e0bda160c58d06ed0afe2b28569081d0af626e855308b215e215cc5d70c6d09d62b18365026903862bb857106b60d540fd840f01610076070801c84e7174c1b442398b2e1732107c4a306f107fe2c2801883af164c3e640af8e161c1c057806282bb0eac1bb41418b221752098c52506121b6c08b812d90621fac3a8411b8b360f1a08cc70b0e0e15ec2bf85a90b3616843038aa7154618ec55240958b220252066c0cd02320b7416f8aaa82332aec16c8ac881c703e453c401d8e0e1c1400e40e18e0e1c142b8856b0a2a176436240df8e3e1d6a066ca6114f20b6c53340b18e161c1c0318561013602c2065c3ab005502f638280bd112103065548a5f151a02fe16f81ba817b1c1c382898b13063dd44b440bb81ee29e2058c70506b60d5451681fb009b0134420804f10910136025804d110900762ec86c8802f00742d787050e16005c45c83550ae20d7409687070e1202c419e867281631c14385801711720d542d7857106ba04b405d801d0aee03041b18307081d0076382870b06ba16bc2b88355002e22e400e812c815f158404d8a2c815329ac1f38a14812b162c209409386aa0d6c0fa870b0e0e018c2b0809b0c69007e2c480198b32160200bc7070e0a1c2c4ff83090a4a1bec00f87171052108400c80170b5e1c2c38285770ae20d6c1ac8355069e07fc20789550126025450b81d10086287204ac0930e0a1c2c2d7835506b6005c0ff89550ae215dc00c840f03a607540218a7a81271c14385801f0e2e20a438389ff0612149437d86da8033005c2d7870b0e0a0d6c1aa8063003207fc4aa809b0123013c5164019802e16bc1074017803e1c5c41487070e0a1c2c4ff83090a4a1bec2108019002e007c38b87d50e0e1c1438589ff0a4a16bc38489fd0aee15c41ad83550122104c207836106da16544f984d5090a02c443780250c7a0582048c0630126024403185af06b60d641aa834f144228b41f1809b0c7a289a049c5af0e161c142bb835d06b60d54025804f10ce146c4aa4091802e006400f871701220dc4414874d0e0e1c1438589ff0612149438489fd0df61b5c04a860f10de)) (q (ReplayFast.packedGroup 6 0x1c2c4a2894f1256185420e40af815600cc2bb83c90ae215ec2bf870b0e0e181c207835b009a01ac1a78073081208b4210841f015e10740488205125103362b8856b079202ac21e8511006601cc2bf857b0e161c1c2bb835b06aa07ec3028141081502ae026806b00e60f24204801d084215fc38387050156087c36286c305ae13b405783d10f821f843c081bd041603062d38aa6815f107c20d8aa70b522b7a055c35b00d60d3c11683c90ae215ac1aa82fb0a2a02ac05789611366082c11740af879215c42b5851506ba01ac7ae841f045e236403c896281570f242b8856b0a2a0d740358f5d0e0e1c140e1820b083e13444bb897512e2024e35480e2809b024c01e8577009a15ac2cf85a50875024e026801d00e610842bf857b0e161c1c382835d0aee15c41ad8355069e290401b804107aa0f640538a13025628cc30286c303f6292c52782fb0162074c046c2df037e1a9c49f401d882a01cc210857f0af61c2c38385770ae215ac1e4804f006200e403f8085010e023421d85a9070e0074303840f01260ddc10f8a9714362a9408c83e50153074c4a4401d80e610841e4857f0af61c2c383835b06aa07340fd860507ba0f343e087e10f0206ec0dc82d7003a0302046c073084215fc2bd870b0e0e1c142d1808d0c0e024c10f86c50d86286c55282d709da026e1f381d307d9024e1e4857106aa0d7409580e10aee103c38587070ad60d3c17d85150136024c05580a910ae226c4d68433135d02a61e480a909f603ca055c70b0e0e0702049c09b0aee0f242b8840f0e0e06dc049896d0d52071204dc3c90ae215ac28a8707013602a407984fb037d026e1e485710ad614542bb840f03ee0712049c3c901520b7c079408d80e610841e4857f0af61c2c383835b06aa07340fa81fb0c0a0f741e687c10fc21e040dd82d7003a2a0c066404f8aee15ac2048440809b013c0268039007a167c046821f0b4e2a72046c03d15ce00e42b8835506ba00c4095807308420d6c1a782fb002e169c114401794d62ba416f85710ad6145438380170b4e2a74103806392c61a9c4b340178e0a005c05e8617136901360278073084215fc2bd870b0e0e1c141ae85770ae20d6c1aa834f044e08b45268a41006e01040538a130256018c3038a4b03a6013404686c307ae02c42098948811b28cc3828355069e293c17d82df124e250430c893a809b1c2c382804d1262186430a894e80c701045198355006e01cc210857f0af61c2c383870506b607340fd860507ea0f741eb8a3d0d86293c16f81bb0f021f842cc85a50f5e292451f806187320d9a027c073084215fc2bd870b0e0e1c142bb85710792018430380af006200e420783cb011a087c36286c305ae13b40278063079e1f043f08781037606f404886190c2a273a048ca2f03a62be2027c57106aa0d74095857b0afe1c2c383860700e610841ad834f083a013c10082290f4e16a420c8a2507ce2b72027c57b0afe1c2c3838607083a0f2403984210682024c04887a71262184c516804f1119024638586190c2a1e0c45585f30121024e2bd857f0e161c1c30385770ae2103c039835d06b6038404d809301562a94227c18f02c10d0638581bb0f021f843e083d10682184c30c892e883b28bc1f38af886831c1400b809b068224ca046c3cb0ae20d541ae8031007204ac2bd857f0e161c1c30385770792103c03984210ad60d3c17d8515083a113c1178485017601f4041808c890b15ec2bf870b0e0e181c2bb83c90ae2103c031848509ad113e031870b13aa26ac4e68613038510761e485710ad614541aa835d02561c2c38280f301520b7c27d89b3136e22744dd893d0c26013c51743cb807200c42bd857f0e161c1c303807308421c142d18633040201f4041808d043e1b143618a1b154a0b5c27683e711f206f2046c3c90ae20d541ae812b01c215dc20787070ad60d3c17d8515011a07140fb83cb0d4e1abc4d743cb8e161c1c4ea88a113ae10cc42f41f792721abc4a341c5879215c42b585150aee103c5188a7915f63c140e9893901f22312046c3c90ae215ac28a835506ba04ac2bb840f0e161c1c079808d01520b7c27d81c1936e22744dc843310b502a60548a74811b0f242b8856b0a2a1c1c0df83cb095213ec04641bf927a1aa44a940f394620f9c57d40af8af615fc385870700c2181c1e4807308421c141ad8355069e10241168a4d149602bc01980f3043e1b1451b82f50b3a16a45248a3f0c7610644a781d11eda28d2079c073084201841ad83c908120d3c1168a4d015e00cc51985710ad60d540df40af8af615fc38587070c0e292c1e485770ae207042078a13040e074c1f3892880c301cc2bf857b0e161c1c382835b06aa0d3c079803300c218140fb80af0d8a2a0c17a40af81e600c40198a33015e0f2403984210ae215ac1aa834f037f0bec28a8a4f037e0b7c27d89b281e707340398421079215fc2bd870b0e0e1c142bb857106b60d540fa81fb0c0a0f7420580f3038a1b1436182d709da0fb647c81ba838b00e41e485770ae21c2c2bd87070afe0d6c039835503f6181420583dd015e0734210834f038a080411481b90b521e043f087c1079e0f3404684fb15c107162b8803906aa01cc1a782fb06ba04ac385857b0e0e15fc1ad81fb0c0a0f7405781cd07da1f043f0878103890fb61e485710ad6) (ReplayFast.packedGroup 6 0x17c61e685f10c391c562bd838e8e1b1c3c404470b877a3c42382c4c11ec60e4422c87048e130dac23e84788e0f08040de4705872211ec1d885048e031d8478381ba803b13b400e46fb875a0ec4282847b08f212e424785788df3161c1d483768923124423c46ed8b223c72222c3950889141627f85050af11bae2c883768dcf124c23b46db8b3a066414f81768db3116c09d46d78bbe294a36ac63b0b6d1b4e1aa87b08d930e4c1c88415072a1abe79883cc8d531c3c0dc46a787560de234dc3a5071d1a662cd83a9071d1a5e0be81528cf3082c0dc465988ae0dda32ac59b0ca9195e1e686170bf119561d483908ca73d240dc46438b0e1602320c0e5005918fe79183cc8c7b3c1c0dc463583a2055a317c205037118ae2ca81cd0c5605ec0b0462b87ba17c41bb83950b6d18561d08b38860b0c140c7828f02ea05dc198835e8c270394013460f85c609a22f7c2e70bdd17d6145818d02b517ce2ca81648bdf0bb41af45ed851a05922eac2d70375174e2d18217031605d22e0c40306f516ce1f183668b5f07442ba45ad88b616b2222c445071d16b61298f588aef0f8c23f836a8aeb06140a945718376055c210c2d7084115ae11b85c08ac70d043c0455f844a05d22aec38f072a0d9a29ec17902ee08040bd851c8a4710541c7451d8e2206e228dc7650f021362288c7ab043e17ea26cc15309af06e40bd820102e913562ef85a11205134618681fa89530394062433d8d9e18e42fa4211850a10fa0a1c211067a050a242c1d307ce17ea222c415079910fe1798268887b0f9c1e640498c6e13b4024443384da055a210c26d04d11076251859106f504c609f813086771c0c19d43078dfe0c1a08bc13f022d104e37e86ea88131bf437643d98dfe1b5a1ebc6ff0da50f2e3f587b687871fac3ac435d8f321d221adc7990e750d563cc8726869f1f843a343478fc21ce21a0c7e10e490cf64088788846320743ee422f903a1e4a115c8050e89089e4028736843f205c3fc41f7902e1c8a0e2c8250fdd070e41187ec83831f942b141bf8fc6158a0a1c7a1068d04ce09e81328133050c04c4135827a04d20dbc14b078505460a5833c82130514084414788be3d6a052c14b0149029e0a580a6824f051c0934125828e0492095c14702550506385865882771c2c32b41198e161952087c70b0ca503e63818ef481df052407740f5828a04ea079c7050df1038e38386e681c30c6479f40cd830e0d1c3cf881d0ee103063cd8346817b0d1c3d287a2815f168421c8392812311142b4843e80eb08ac1a68230802f005c38487051e2e02bc00b87090e0a024434682b500e902ee10d8178816305fc0a840af802e024478c800b15b2198456040ab85de0132049c5850b01024638280170e120ab4346408d8f9620443ef40759542198454a4073902e200a031c4fb07a1013e0e781ba809b0ab4135404b904a2002024c41507a100761ee83ce802f15fc2bd870b0e0e1c141ae85770ae215ac1ad8355069e01cc210804d00d602ac11680170d8a1b0c21e8109003a00dc1ec83d7014e04ac30281fb016201d400b843d043e02ac0604017802e010400ec04d003a169c0038a9c802f01340398421015615ac2bb806b00c615ec2bf870b0e0e181c00b8049088616a401b835b069e08b41ea83d906aa0bec1ae808c809315c41aa835d006e04ac035835b0aee029c1a782fb1eba08b4385870700960f5c048820b017602f4027884d110e25840798049146102462b8835506ba04ac53b81c30122220446180f51279012e2b8835506ba04ac035835b0aee029c1a782fb1eba08b438587070162012c03ac20b009e01d44b98975109a10cc44340758c26214403a88ca809f24bc309892a809715c41aa835d0256070c5178091127222040258846802f15ec2bf870b0e0e018c303835500e60d3c17d835b009a01ac055822d003a1084535804f15ce2ba40228ae50416005c16f893100be257a031c04d00d601cc2bf857b0e161c1c1ad835500c6013c01b83d5015d018e066835500e60d3c17d835d009a01ac7ae835b015608b421087070ae2038401b812b01c602f403180bb09a225d44b8809312c1018e3838afd0386018a05dc0bd0e1602ec309898081c701cc055804d0842082c10280c081c30d54039834f05f60d6c026806b015608b400e842115ce011402e8016819b01cc2bf857b0e161c1c2b8856b06b60d5428a83d7006e02be30281fa8157013403984210b4601ac20480370e1615ec383857f044e0f54302862b00820f6438286c306b60d540fd834f05f60d742bb808d814e15c409580b1011a001c50d81d3154902361ae806b1eba02341028929125a2304493893101f229d2046c7071552023452f401d809a01ac03984210afe15ec38587070e0a0d6c1a783c9003a102411680ab006610f406680e10c0e02bc07180910416135c4bb89750d4e25c2071c70501c62542070c0ab087a00cc039804d00d60f2420484210afe15ec385870706b60d540e681f503f618141ee80e1079a1f043f087810372082c5638afc81c301cc026806b0792102420f841b0b4a2b7a066c04d00d60d6c1ae8577015600cc053843d069e01cc1e48409045a0074210857f0af61c2c38383550e02043c066860701c202bc071809109ae03cc105896081e706dc354897481c715dc1e48571081e)))) (q (q (q (ReplayFast.packedGroup 6 0x166449f420f8a4a23220d7c591041d06b60d78357035922a600488a891af177c46b496583a606e239ec5a30e791c5e2cd8716860f149418349618b1e258235fc32f0d7d07f62cd81fc9183163c46048678b520e423f2c58d0fc913ae29a84ea8eb713a43ad47758b2a0dda375c17702f206340c588668acb0c6c29880e28a3319142e6445988b21baa1e5c3cb0ee9145e28c85650a2d042607280690212034a3c9c5a70f25258e156826692c307c40b046bf8d7e257e2a780f292af16941c949558cf616024a9c5d70da125460f181ca929f165c321494d898611ea466c5d7119922ae2eb88aa9297175c49049398de224e24a3c1a502c1250e2c989209283161434e85ca927f161434e85cc927b107c10586a8927717940ff49398bbe1b3249bc5e50b0124ce450835e816702cc1b54931839e054a436c92b10d9139627280ee925f082c30e452d8a5a04aa24cc499093e0d7a496c2b5108d24ae1c88459072524a67a581ba924f176436e86ca8b6f14a42074575874206142ba85b7122707143af46258c4a116c0a0490f87560e42486c47d0191046e2b385690726046c1c6481f8652059440f815a92170e9c1bc4907839e3cec0ab88f9844e1d8a471c5990c85173e2cd83a90b0e173a470c1d502a523660a281490996035246bc6f11ed123362c58920918f05140a488c691971a74338474b822e04cc11d874a91930c241ec48c58b322312463c2b501a523162c2869d0ba1217e35e80f2858f0b1c0bb445d88ba217a461c2cb058605da460c1f102c922e61418f4e8fab149c2a587d483fb0ed41c741f983f20d4c0fe48ab8b061d22454c00700022d62068c0d104d60cb407a84bd1151034619980d101ea22a62a8847a914b15fc0bc817704ce09ac195824505960a0417f48a189c2136c1c8489b8aca15bc220489183de07a417f41e783ce07b417f488d87c60db21c2c5db0f110af61c282bd06ee14bc047488790921ca40a0481184922044424880e8abf168c2af4885855e05e21adc35b0f6110462d1818f089e1e542e981630446104400b487188b6043a437c17706620b0c00b47b38b2a058a208c7b3059a0b1c20881628f67009c0a887b290db0f1c1c8486590ca21b420f84231ced21b6744841b1cfd21ae29580e290d321a40ba45ad8b4616b2434c57b02c1219e10c82fe90cb322c6408419190518260f1858f0c11218e2c488618b323be242fc2470102029a42ec63704923d6242dc54b06be137426d808e857b0af42a9808f09b60d7a412c54b1049216631d85f890af0f941b348558aae1d72429c3e50c7f18fc1b5485182ca0b2c0b0484f8342058a426c3a106cd212e2ab80f486bb0d743e1484988ca0502423c5a3044a05e2422ce7b073639ba421c52f06bd21060b0831302c520fe26580d6906b06442ce8176882315ec0bb440d882215bc206483187360d9a416c5a902f120ae285847a9053066c0ba482589ba0d62411c41f07a12086294840a903f0b1440d481d8ab6024422085a908b203441c8481b84960c3417f414b829605240c78026903316943ee481783ae1292409c00500162d6a408c45b0c4e09240a0480f8b520e3a406c57f0af6202e306860708c20502403c21d0b4605e2402c465021d200e2be857f075605741bc8391071e100c22b84db0aa60d7a400c59f0de21a2a2d6c6310c6e16b40ba47f987c60f323f7c5df0b2e024a301c4c308ed13ae18d860301c50b5627582d501dd1fb627584df0d1d1fae26e84e901ad099614082648213155c08447e983a61c6c2b181b88fcf142c23c47e5880a0dda3f1c52d0a6611e23a0c5290a5e11e2382c5d915dd005e00b87408df7005c37d45ef802e1c12182c0170609141600b85048af3005c2f74359802e0d6215ec01705790f4e00b83d286bf005c2bc42ff802e0d7a17ec2fd06920bfa0f0c1e106d11f860c781768fbf0ad40bb47dd89960e4a193c549064e3d5a3ebc1d315011f5623985128f9b027401447cb89f60b7c3d347c78fee1ee23e2c1d107c6182a3e0cf2b0ec91ede10084150f4d047608e80c88f6b087c2fc43838f6a0e0a389c71310111ece0c7802c8efb1df41e647af89960e423d2c3670f473c843bc47a18bae1602354c6a907991e7e2ee85808f3b3e241b3479b8bba1b462c5858088131c440dd433b889608de1c481c0829f261c3c04017829e005a05ec2370676202c4098815106602f43e486d108111e6606880888d8f0b5c3634795831e05d23c9c2b502f11e462ec8a528f1f1764481478d8732182a3c4c58f0b011e1e05380a504a200b23c2c12702560c5406347838a4e14523bbc28304d11dce18c81fa8ee3092409d476f80ea08b412281768ebb0cdc07a475b804a0b4407747598a1e11e23aac41907991d4e1aa87c28ea32f8c0188c628be30e247aa407380e61ccc783841f041617c40dc474f87c60dac1e7874d88fa13b423c47498b2e16023a3c50f08f51d1612581fa8e830c4c121835e8e7f16841c7473d8bbe088c55c473b89da0f3a39cc00316d91cde2308f588e630f9c1f18bf68e5f0f9c1f18bdc84fb09f4307472d849e04ea393c59d0e4d1cae1cd8b3e8e53116c1c74727832205d22d9c3a10b651c9639983ce8e470b2c0d8471f83461c76145815a836f118c0db471b83a6015238cc6b70ced1c5e2c481a5076a173a354c6a90f85) (ReplayFast.packedGroup 6 0x3d9e0f181d6885f10bc7b34f99876a1742396c4650e591c9e2c487269f2f16747cac5e50125269e2ce89a69e3306940b14f178b3207f41da8f18886310c41c946e98dd23c5a784c6dd1e113e4e0028b6e8e23074478f817f0e2107962f386dd03ca18327c8c00b1bb13e3e0058d849f1b063c4b04f8b83c61b743034f898dea1b127c2c5a71df13e0e31d8aa89f03136c3484f7d82c605940c681e684430ac411081788277094c09d4f7b8bb607fa393c59d0e4d3de634e866e9eef15bc0a04f758bc224827b9c4f91d893dc636e86049edb1a0c33a4f6b9ed617642ed8e8a9ed73a742f28e869ed313dc1e84f6588ba00aa7b0c003162d3d7e23e8f3a9ebb1b7433b4f5b8bca240a7abc3e517cd3d5627689269ea3197c7704f4b8cbe2e6a55ec5a515793cfe1f281cf07d93ce610387ca82db05b40de4f37800e32e4796c4310fb93ca656787650f023ca24d8c9b102a53ca60e8816b82a605ac0dc48f991f2055231ec2070c793c7e1038adc9e3b0b7c1f64f1b8aaa03ca2aec7b10f8615724dac26d13693c6634e88c90ba2094c36c4f178d3a1a32788c1df0bd90c1632e8e8a8297052c1824f0b8cc237ba377c65d1a45037e377813501be20f2782c43110313bfe34e86749df719846d44ef78d3a059433a85658aca19c277ace650cbe38d2779c5e701253b8e34e868a90df10e40fe47278e4e06440b1886f02c1005e46180169d6f179c4814e67851e05922aec7f907c61572182c5f5089e1e5412183049bab081c77e870d0c391b261f186c896b70f8c59fc5a50d93132c3644b218b4a3be257ec66119c52bee3308d4a95f300045b64af79d82160c75f4af58cc23af2579c47f15e313dc7924aef89ee3c9a32dc1d10cb52bb626580ae95d7001c6f74ae9840e1472573c41510312b960038c748abb10542ae4ae391fe17e2203c3ff080d2b865678a0c95bf162c60e4add83a206e256dc58b1c3d0d6e1f2835a95b31fe47918f0c8a372ff40e783e5088a146a53dc58b14f52b562c585851975244e48986d495a306145124acf87c61112566c65f1c3529b60ea8f1514da055a55cc58b157110de21b842b06bd2b2e262843707252b2620f8eca958f097c4944ac582ae2b0e3b284458ece3cac2228366873f0e7c2408368958326c40ab4abd898a10d41c942198426086255dc58b1c2d2ae62c28ece956f198473e4ab58b1639f2558c1d109b126560ea8a46843308644ca4a4787d2044c523836a955719ac3624aa98f6a0daa553c65d1d012a9631d8aa3883e0db2550c1d50bf1008e0578439044a211c2af879900460e3a259c2d91df90ece25983b307212a7616e8e54952f161475f4a9583a227f251cc4f714712a3608c880515130954129802a950f1d4c1e7465b8af628ca326c8d710ba193432d4a058b222812542c63911ad29662c58a589507164c2c28d1c94fb162c53e4a598b26296253ec5851c4929ee2c28e6694f3162c2c28ee694ef16142c58ee294eb1f0c1e64a7387d20d6e79d835b06d529b61a0876494d719846e44a698cc2346a533c76700c129862c985911a29297e0e9805694b316146ea4a578f563c1c4b24a5583a606ea527c00918a129362c9858b1b9d292e2c985911b6d29262c98bd2948f1b4c02b4a418b16161474a4a3f84ba06ea51ec1d5150d28ee2c28d74946f0fa40ea8056946b19842c985911b49033611980cc879705fc49841878796061a519c2b50a79282e16c8a0a9463009c0a8802c945f093c7ac48158b16336226bc4d712610d16378821d0b5903e607c8187068a2052516c3e900c128ae6f281d517b116d60e285b4944f002c6c94a2584de0552510c00b000a2d7250fc2d9125126d636789b4943b0b6450dc1d11251285e0058d8c942b36ac509c65f1ba5284632f8eb4941f3a3432f8ee8941b074428d4a0b8f0206ea504c2010f25281e004800b18b928162c2858b1d6d18d613786349407063c2af4a018cc235424fec2d9037527ee15a89b693ef0a840bc49ed81ba02da10dc21b0f2527a60028b4b0cbe2d424f3c005169d279633089df800a2d2a4eec65f194d276e3308c8093b30e840c2860a936326c42fc49d78cbe326a4eacc8513a7197c65c49d18cbe315a4e7c65d0cc232324e6c6611891272e3308da691f323e405b47258e4a16ca3dac7b50f5515d631d81d10ae921762be857b0de2217446b49c98ffa17e24e3c4f70aee1c961f187250f55271662689c1801631124dfc4db0949101e203835e937b15343c149bb82fe05f459049b9874206140f049b783a214f24dac157136717ec4d8c21f0ec1260e2bd8982935f0ab47b749ad8562088c0bc46cd8afa1a2436686c306222aca4d5c3390d1912e619482fe823710b425c811a934f066c0bb49a38af612b44508476934305e412281b2932b0bfc4c8c2a11321264e37886c29323065c0bb498f8f620daa4c6c2d90379262619c80f2930f07cc0f582fe93071bc4346498189ee0f3a316c4cb0c5a20622dfc5bf0d2125c616f8efc87630ec425ac4b5072125be258847692db10540fe496b8a4e0d7a4b4c3b507210bbe177826892cf320c1f18c8892a305fc1cc81e092830f741b5462d8c5a1a4a193c13d064d17be2cd85ee8823052c208481f8b26207a15ec595057914662cb851888b3115c22c41318dfe04c249fc5dd12a123262cc894086af)) (q (ReplayFast.packedGroup 6 0x149411b83068b8f094c2e388488d431a841af506197822ef468881d31a3d09d62a38274884b14fc212456b8e0615aa3a5c5430e9526f622a89bca0bf417c82e8e5103aa2fba82fcdc317a2074c6cd505d83a2073c608409588be025433b505b835a06c412581d6a0b305e47f488c304d6415e185832b05fd22962ce82a90b0a22942c0505583aa0f9c829c63b13611b5631d86d50bf2087c3f840178b5205d40bb87b31faa0cc400b448583a6121435681ba9227061448985aea0a3106410387a69fbb04dc069484588e619da1cec39d16d62db41cc8b72873b21141ce83a11cd110a60e886a8825b10a41af40f59fba03d208bc12d022d127e24f837aa09f1e041a780fca09b0c3417a904b869a07d2824c1cf17cd411e3308df4a08b19845b050439b1a41063308d849a8719846cf4c259ce20f947434bcb984a301416c8bca984b0b7c16d8bc29793197c6124bc1978207540e78d4297832f240e88bc0a07f181481ec24f03e940ee3308d969c8f39641f28e46937b090404c4495892a207a32cc2b50986036c085847a89af073c26b43d38a9a149c243843706be0f4c32c45019f72130c026810d08f50ec62cd8f631e0613042f783b10a9a26f4495850106bd40e62f385e301e514c607280d48327064c0cb82fe86e30dc42988390a06f115c1db8376937b11dc4de847a9ffb124c40f4059928e069402c8825876a00aa299c351059614ca40fc82508ed05160a2881e904b05144124017828a005a394c1450e513fee0a28ffa8a6305142984fb7828a3eda7f7c1451ff9372e0a28dca8973051425c4fc1828a3f02221c14508853f460a28fee9efb05147e84f23828a3df2203c145080d1c9e0a287268433051410c4437828a10da4c3c145130d12660a284988dd7051437541e7828a079a448c145112122960a288a4857b051415e481b828a206a42dc14510b5200e0a288028df7051437d45ef828a17ba282c1450a0915e60a2857886b305141ac43d3828a0f4a1afc14506bd0bfe0a282fe93470e641b48f2307a125ae0a2857b072615344958477134625aa81ac57b056a198c3485033874a0fc438a8376a0630fd404b4843849e2122300cfd50f6616243ba83790c02199c1f74741828a169429384a5097e24ac4218392870f05141d584c1071a0e442bd838706f23c0c3a08457090e210a817c591143140b62ec8a18870f15ec1c38376a05716341fa8376a053106c1e650278bce294a811c57d0dce124c23c86c10d6a408c13540638832018a812c3f50bb61812811c6830cdd4086251870aa03f0a1c299501d839a3c262c58f088e03073c380893093d7175c4f5501b839e06e280cc2d712511e7e2c1879e9fb7078c7ed50178bce3e9a80ac5e71f51404e2d2879aa0230bc4135500f8bce07fa806c3950f5d400e136896295af107c7b44abf839e2a02548c59712212416482891900f222fa0a2d003028923662c6860c918f0f74792414591b2051455f88c700162a4254fc5d90da105263608092828b2a7c0a281490986035254fc661028a052406980d5056a132c54f800b15ad402e2498602a013232c0d850078b3e1a3431085caa00705140a49002a00b18ec5715003855a034a3d0c5a10b1e1e82800c5d90b4a1e220a7c14f0371194e10386530d2d3ffe10384190d511276073849d01893ff67fd85c112160d7a7fdc49b09420d7a78cc5891e313fe61698ff7849606c27fac32f05f53fce2c385d09fe3128c2c886749fdf3fa40bc833705fd1cd639987349fdb0f947924feb8b4e0aac7f4c177048a05e27f3c193042a05d27f2c86b1f8a038a7f1c31105f53f866308c690832317a7acc141119a3d624a3c589128d14c626d853106bd1b662ec85df0db13f7e198832b06960d2413582949fbb0ccc06b4f739fba35947b98ebc9fbb3f7476684fb1acd3f7627b84f51add10961bf84249fb7163c0b04101820203d27ecc57b0afe18127ebc46108153f562ca816084ab11a412a41db83b63f4e0ce8160903f0a1440f4fd186320bfc1258fd08ee7092c3b94fd1849a009a7e7c5a902953f361d581ae9f97125c3014fc989861d1a7e3c0e501853f16247847889730b0c25c4fc38dba176449386c50a9e149c2894279853a09e41334ae395c606e2299c0c3018e14cc0954fc1855622927dfc59b0b01372e293854f06bd24ce4998d231a3613d468c49339b9613ec27c8dc8903b024440e855b0eba20b2221c933088512ee25d847a9f7b116c31387709f770ab43494fb9898621a615680da8427062c109483d88d2050229cc53902551146228883c84ab0954053421383b6084c434481f903e09a27dbc33104920bfa4c9c5df1325209641283789f6b0f941e74fb38cbe37627d8c4650c090b2616182c90ce13ebe3308de0904b0dec4128478908715341af472986f20ddc26d8842875b0eb439485ca9f5b19846ec4e499c9208346ed4fab840a082c7104fa98b36024a7d3c5a51205056e149815a9f4b01040218d108433169c10c4f178b0a3c5a193c6fd064d07962c581e48047168401148cb8b0a232a110c5a704413de62c28f78876716941d945198b0614621d8c59b076125a62cd89688f5f16943d7409d813a00aa05ec6ff01793e8e10e85a302e93e862ec858b1e1d0c6e125831b03f50d162f383449f3f1a242d64f9d861a0bd27cdc6dd0d85) (ReplayFast.packedGroup 6 0x265a086c10d0266104c41b883b07120f0c1a18909117e241483589188267247c492891b124621fc26686ff0263112c11b410d923a22f448083251229041e1f983f706be141c5cf40bda13207741a6858b0dba19bc34f85d90c0a206c05e840107f60d7c37986c507a6142427385511f3a098c06d40bd8b161b7433785d9017a255436240bd8b1617642c0810d02664264125824303d207ac2c586dd0cde1a7c2ec860510360c4c16785eb0d4a19ec2d286810cfe0f4c1e088cf0a06041c22b80f105e6102c14a8447015a02f44f889c313f222d42698326817b04f4098887d113e229c44a88af1166222c45b82b709a6151c190861701790436099909903d6162c36e866f0d3e176430285eb0d4a2a7c33d85a50cfe0f4c1e088cf0a0604340838457081623b446f887711e2236c47788e9088e1c0c2a284d3046d04ce2c586dd0cde176430284a7119e255440d90990626162c36e866f059e07a41798295015a1d64078824b04861a7c2ec86050bd61a941e9888f0a061424083835f08ae0d6422381330d021602099c757099a04cc0df813d0a8607044cc895d064a26a20dfc44910e504ce09981bf064618c42a084cd106e20e41c4823109560d0c46e837f11c90d0e28f83d6837f23dc098887a8267133409e85430642070409980df047614843a58343037d1d5e43a854311260c840998757078608bc41d8631123a05a44bd4893912604c44ce487590ea04c447541c18dfe147c0e048cfa13207ac2c586dd0cde176423b8581115a233a2b9c56d0ae6102a7d8c24f02810f061e0845f1f6123560058c0c91a319846a448bb8016359a456c5290a2615a420541c183820e241eb48978bb21b7412785791f120bfa350c6a10281223e2ec86dd0d8a0f4c2948551021a144a273c5290a960d7a1e0c4e7078121e63308c5a81bf22b445d8879111e225c19180de919f19ec1e9444991a2233c46a853f08921bfc11b50999e1217642c586dd0c0e118433790990a52426c1af85510a962a7c34080daa137162c36e869f0cdd42662ec858b213122d6290851f116942664aa83d2973f1bcc1e941298a3e04a219ecf79067a2322347c2ad09861a3a0c4c1890556169c82c468f84ce11ec23b86670d1d1566156804d0b4a15642c047bd8f5e166c15a87df0b921ef2150c2b105420bfa13dc27b05020bfa1edc5e50a160f6a359cb9f03a6314a321c6b30c85425e05f82df209d425610580730c761c343f8c7f10c560db227ec4fd1e49424e13d829d853a099a304c293019103e62d880f88bbb17747ed85c70c1142462d481748c0306941de86008f7b132c3de442f875210ba421c6dd0b220ddc78488430c09423e32e8bfca11b1974602436f8dba0dba845c0e50051422656c81d107c60e043ce470d841619e43868f52921b1c84790805706d60444486503785ce1b12819ce811ff3197473c4325864a037a35ccda50cc236da2fec5350bfa038a11ac6b910d5004e009823500de0262563c25b158d3e6e3d587330ea93d7621583a50719206e2c58f5c8d7f206c3bb468f84d61a44347859f0d7d06a634e857d0afe23242e8825303513d8e2bf84cb056a1a4a1e9c5d91f35046e40c84cb0b4a180c4b58f0307a6046a78dc427206519d614981d702b63fe433a48a18d221a341978f1a84ff09fc307481b8506206c133484583e20ffc7844407880e3c22332c6b9108913f61ee8f0888870de44648461093110c62bd86910cca099a217c58707220e3c81b85871f01046e450886d12563d8c1d88f03085e10c408d84fd0885421e2c8849306f1421607280d2a1070ad453f443581ae0b54348412d886a04b2840c3ab0f5d06460c8815aa0ff0a1c4b1507d850e099a83dc84103f541e6265842ea0ef169c1108fe905fd088e11185ad066a05e2511c661162d05ce511817290bf177c481405b8336016a3aec5510eb90dd61bc83750af60f541c746298b4a153625f847b08ee0e4c495854d0a4e22841af45598b4a0e4c3498559065e18a442f50758b4a132c156869105aa20fa094c3d90252120a25cc30b0971115e2a6845706bd3e062a987289dc7161c4b4870b02ba07f426d852f0aa640dc1af481b865205940b182c510351f3e2ca814a88c7138c7c0442d8b323b8a053c4c7085a0e3202dc59d02ea0ef417b802b08c601f402d80a68a471f3c399852307a10a662cf8298a06b0fa40e985fa92df195434c83a90aa640d229cc48b12dd040e2c8867704d2032418881030a7120c61f48830a0e7107c1f283cca0e316a40bb506f85a206c2836c3e50d5d40d61bb837908ae3fea15ec80f10ce115c15e43c7872214c406a80e7078d221615a87930eba036a3f5c7eb10d91cae44282af066e034a30ac61507321caa30ac6151ad1119e016802708ce0f027dcc4ed1e491c2627687089f3f130c81a860292d713044b54785892e1d62062c78501892aae10e8f9f100d25ae4b5847a930715f41318aaa8a030ab44b186651305034628080d11f7118c62a084128c33094c16282fe8b8b094c2e28f5885331bc42ef863082d30adc0b48298884b112421245498652099a06fc54900f2186406f506b8642151c09a422d86920d4c11650699446090c1a4822c8e2b05741d58714814f091c05344dd89ba0d7a833c3291035419632e86611aad05160a28a7ea0c7125c23b4237827e))) (q (q (ReplayFast.packedGroup 6 0x19b60c28408831b1e944b2418b8316063417f464d831606342c98f230c970a3c17f44d9839e1dac38784d88c630c844da8f788c5b0f8c2fd45d586d629443d5826d1e0e175413443d9850e09a200dc7810ef20d043b38f3500aa0d9c00d815286770cec1ec46258dc219c2291c4f70a4611c22bece870cc23b72080c1d1081101ee072908b005a094403d81ab06960b2c08080c282a303943ca818f02a10aa6247835e848f162c1238c1100162f9c2be8c1d0cc20aa4600457d8b16091c608858b00163e7c5f34247848e25ac56f42478b1619842be8c0082a300b4013807d048e0542288cf0d07c61442310c00700162ea230bc47708f616642c281ff085a0cd434e84890c42372c1df85ca82070a1c08145d78556201a2ddc50f1e0515f626582ad0861135e2be8a77140a0f9426b8ad514b215ec0e7901b0d521e0420d84451571135e2eb8a7d007629ec2be8a7714b2281401885bb07ca173455c84d70ece3cac1b385f187020f3226bc57b0eca1e0426b45cd87ca15ec2e6844502f61e040ba82012035175e2be8a77140a15ec0058ab9006216ec1f2803b14f611142eb45dd88f213b47da45d78f021d9452c81cf02ae06ec13682d704d2097452045cd8af6171e1f28ac3126115f62e38a7d000e15f22e3c2a9148200f456a8009157225ac3308a788b8705ec51845bb8b16161461142a98552151a2bec03d15a915ae3f18126846b162c143891720c6125c1338269046a1a0c33945558f621d3a2a3c57b0a8b41641334263865608b417a41b78616098c559406580ca06da2a1c58b0cee18342a0c47d128114ee0c981748a53107c10587a68a4b074c571451f8b4a18b2283c3e70226297a13cc27f04f20bfa1c5c395082a0e2a281c00500162d1a25ac5e514a50e9e1d384b4858f0b4416344f989f23a4c27d8e8289f313dc27c8e8a887310e442e44ef8cc23932273c34b036513364028871071d12e620f8ad706cb0d947a944698cc23a8a22bc1d10e19114620f870c889b0c4421c864c889707e4206863b0e622522224c5031325111e0038c94885f0a84375413f885e04fc62e442f9c9208141058e04882f0f8c786836708fa0e5419e441388fa01e219ac69d085a1a4419a895e882316844a9440b8996206429880e50ab603d21fbc20d154508e6325823887e72eac0e78c50842b08541509076863b0ad406d42838b120a0c3bb88b904ce0c740b243d78b520f0e48783ab07863e041c743c388b21a6a1b8c57b06e10f062be900687133f0c03c42238b46088a1acc2d320b50d0e2ec8f8a8207128c0814339940610420ccc5850331004e22980128663161c4b743258b1a4092191c2871fe10c862c28efe863b0b14833431188721cfa11ac31104690c262ce8828860f168c4d643038b4a2b2a16ac69d0b0a19bc18b8efe859f1a442aa868c857310140f882b91181098616c8260833316740cc86a30b990b0e408909085733f542ca80970eea19b42b0860d0bae171a15bc2ff03ce067c7ea42758bba1dd2121c03d005200dc3c3423387c607447928f0d09de1eac3d88f07043e1dac0dd81b90bf6054c0ab831f04660c0c1ec82bb0be108ee2cd842e82770ddc2cc844311921a742b4813b1fe508de3308dea846319746ca422f8cc2344a0f4c3370662034a0eec2c30d19070616c904f037906fe35981cf03a22eba0b4c6391191052622d8636827f32641038c6e827b19846e8413580162db2099c6e1206d04c637186c4822f0f8c7ff410d995a325c1f28bae820f19845ca40df8612083c292811681b332fc5d883e9193101e636e858b0bb219bc84c8079049e03642c085bb0c49036640d909900f2093c2c586dd0cde0b3c18982ff020e12e419680df01b211a408685bb1eb1043603c881b2132093c2c586dd0cde0b3c18982ff020e12e419680df01b20cbc2ec80e105723de441e40df90364264189858b0dba19bc1678079049e0bfc083832f0bb203842e180df1091036684c80790b16206c18986dd0cde0b3c12782ff020e0cbc2ec80e101be1b742ec881b21320c4c2c5866f059e01e412782ff021a041c19783d305d6225c0a0856f0ad228647bf85810cfe0362086c81b21320c4c2c586dd0cde0b3c03c824f05fe041c19783d30b760522083c5d90dba3e22070c33906561b1206fc59f0571036607080df01b10386189829308ee07d401b851280f31b747bc807881bf00ac16a40bd8d96153c36240798dba17642c5860510364264189866f059e1a7c08380bd05fe1bd436283d305da14a403c86030a2501e640d858b0dba19bc16790990bb22864302869f020e02f47bf831305fe1bd436282ed01c20f4c2948457065a415c25c831d0bd61a9429d854b021a04cc0df8131099a037c09f8521027a04d447b898b13fe01e4381844b04e904d637e8413107220ec11883c30f9212ac20b844b026a23ca09ec99913de25d4209845102d104c62668343104e20cc11d844d0fb6104c0ee8131027a04d40e084ab02d2105c4bb41318dfe21ec47a813111cd077637f899b113204c44d241bf86260b3c17f831d037e0d0c41388330476104c4f188f112fe01e409a41bf92fa23bc4fc832513c104ce18982cf05fe0c7409982b7037e104c458897b13ea27cc1848169045e04fc2b541bf906e20e41c4822f02d2222418389788267267c469895b064a) (ReplayFast.packedGroup 6 0x357468d88bb1aea06a454f8d77116235e40038aed187d22c61f1817f0c7641541fb88af978e00c461f48a78a9a20e40d4854d153e155c449c3e30ead22160058d6890ab0f943ab46318aae0f8c262817f0ab6074430589b1073218ec6b644c59a8235fc2628d68822f045c68d8855117514461f1863108fa144452886cf04da232a42ac5850e0a1fbc77c8d771af23c5c69f8207167a074456e8f490d2d045e2c281a90e0a3be448885ef04a2155c2ad884f03a221540018b37022e2d0a42ac0031671213e26186169073002c6ac4557801635aa128c00b1a2d01ee2518f4280d3094484280690aae01ea412c003165d200e45d8a9f0dae294c4498d751af235dc0bf905500062f1c4018b3c903b000c5a047999e923d023bac3e508891aee6bd865f1a9d1a863308d268cab00ec32a46999ad6040469e46558016001c61e44ab987a00c45e2439189560e42313c2d707b1174654f8d328b9f0f7480e455b801634f228fcc3900622f0a262c1d11ffd116e133826b04da40621d6c3bb1df10dce069885501ad021e4168819099620e4043855b11090b3e15a8793103220e428f808710390af615e87748493169c34682cf131205e20cac69d0b0e169c32a8249075a1b6c2628195104a126416a42498d3219542a983a90b52164484885cf0ba209247de862708b61a8424c840106e506a60d487990d7520962d382a105fe26ac4164545855615123ccc661031235322e5c27b04d10f0616b804c862b0a4c0d780250c810b2e2ca829309460c8433a40c78b220394251837b0952031c18a805e858b16941e141a99a5a172c3cc800b21023592079c5990d3a07fc0d48ff306960b1416582cf0d1a0f04465864301e51c5e47185990d3a1ad616786b48db30eac44f46418946031a187c591050e0f6425180c9061e017c1bd45cb9a5a1aec3cc8641028a346442786bb0c82356c15686bb04ce41f4135826d198611fc2e58d7302fe40340f045cb8b4a1a742c281fd076a3efc1e085d10b9622840d386d88c8319846a64059834a07f402c8717104a01fc12a4251a1160944320489fa116190444f825184a20b140d5489f80d24214263807a91330bc41c448958b4e21fe2c9814a8c2f185c23d46bb912a35c443f854f8b4e180c15a8f9f08f61a4c2c0854f0d761e0a43fcd2d10fe213a30bc617112f07fc35d842c8aa315442984895898635c2154c58506ae17447db83bf05520b5235ac68d065e1af481c8ff48a2b3de423c852b0d6a1452449c4bf0dcd21fe2d2854d1ae112ae255838e8f331e6459d484f801635923ccc0031a5902be26080ae810b132c40c840b010a14c23b8c289109d05d60ba877106ad12f615a89a68873166438243bb8776346421c8d17097a1c3643f8b2e87770eec68b803d001230d225eca8314c2162c68f83e30e1a00246908c3500622ef451687ab0e6610f41e7841509da224c23d84791f8a136c0058d0f108e089425e879901420d7a449c58b1a3e29845418009186a00c45de83e3145a1eac39983cf0e1a34841e48d1b126619842808d1288731c34690858b0b0a21fc597896b1a362af41d9812d0ade224c32e8c350872348a449c96b1a3619846898189000e343a444c4ff1f8904b61af812d075e1cfa386c58b1a3e29841f18a830c761c344448d11079a0db43dc820b0fee30d42fc888f80624182445c00b1a1d22262c58d1f150618ec53083e3007630d41fb88891a1d1c362c58d1f150618ec530857b082a107c20c8c351a2e0e3c1ca8031177a1bac01d90608777162c68f8a610af641e401e80371a4230d45de83bb082a010c1c78d11072a082c0c643bb807a30d483c8d21150600dc2c58d1f00863e94830870c87730eec1dc488991162224691488b8cbe06246894889856a062468986611a36169c7cf84c314321a4c35d847a90ff21fc68d86611a2606240018d0e90ff21fc0028d1690ff003408d487d839e24a2055c18910fa34dc0558de890fb26bc692853785e2013202fc53700be04aa239c473137d15262a482688a7f197c71544cf8cc2327a046c4cf011913762a584dc895b197c59244ab895a10da212c65f1c250dfe32e8b44811b14fc1bf8425011a12aa43dc007195121de0038c3e90eb125c062487383a2073c6004871800a2d5242ec4f509f6353a424d0651a9d03d60038c8c81ab03d406a483d880a20de251809681ef0f9c0e981530eca10241a08f2b00ae03dc1e747d58b46254a38ac7d50a4e2b4c06d45af95ba3d242d744278bb62362121c715075620dc21380cf048520ee5ae8b9502fe2d3a41cc4cb01b51196232902a906f05742bd890e862f18ec103852481c713ac07183170be520ce65a863b19650b7616e8e31153a34f216ec83305ba0b7c74048339a960b6c6b74313862607ea414c113212d11d6249847485bb0b7416c8e54904f093c1f7481b903630740e78dce9037074c37e8bd289a3092c268481187fa1dd2336c1d10cd9201e7898cf887730ee41af47e38f021f6e1a08f128f93081c80247b587f60ee416047a583c617ca3c3c49300f1123624684ff08f11dde1af850509751d5e30184c308fa3ee423d45558f8615523a7c65d1bf11d2e3308c2a8e6305144e7418d87d20632375c3e90dd51c0e32f8bfc8dff3bb432f8e8e8dfb07540e88bf28dd71ed41b346b38cbe3212351c1d313f9)) (q (ReplayFast.packedGroup 6 0x3162cc80b1816203141dd84170366175c23c41b3816203141178417077611e415581b30a8e05e450c8219038e09920d9c2ab1fd605dc12482d3036502ee15a80ba845f0eec2018259045e11e683286ba880702c41dd822f0a8a2122117c479045d0eee11790270189039e2c88494818b08bc05883c3018a039c2a283bb0cc21aea1ddc54501ce0eec32e8d56877715146a740e7856a06243c880e7077619842a443bb93f6354a073ca691a25031605883c31a7e06241dd405f8b2206bc25180c706f6117c1e2856d01ce1274062812100bd0b3e0e78156845f0b3c11788d10a8a02c2117c22f059e150c058422f89ba0b3c058822f080600ec3308009187108be11784dd059e02c40d48a9f0a8a229c3308d391aa6153c6a845438a8a419228ac4d90f863ed226ec2cf0162021c2a28afa845f0b3c0588545045d1316172853a859f105c6ae84c5059e359c004803b187d021e15a8086859f0b3c05844c58162346c2628d75035234fc26e8d67073214540048c3f0442153c35d85431aed153e1f18a671419150e2ec83890dba162c17a8f9d0616181c2a186710c721ea434a85b48a2b0aac28a8549936e35da28acfc10da1137668d8ae11aee2a7c21886ba898b131445286ba898b13142f3803b187e13740048d6689bb16ac51d8fbe898b06a469f888f0e0a35da248cf9b00c105d61df8174882f0f0c0584403855640421e1c4c30a9d0ee62f18aaa872713fc24841ab83363e62058c0b1035634dc32e8d2f1a6e1a3c1bfc65f1a4d06ae0588393080606a4058839306fe343c0d587911a66074436b8d3508a230dc1dc8d2b08321a840188bbf07ce0f0455f43b983a2114461b859107862cc40c2905500622efa1c9c37f0162343c0d583b91a4a0e4c6958009007630da1c9c3b91a4a11ac1c986a0877334a40d483b91a560e643528a5d14b6105c699823308da3cca20bc46b0b56156c35043b98ba20f8c0e88acf0f021fec56e88590bf2080469a863905310dfe0588d2f07720dfa201d0271a490ee68058d2e86ff02c40d48d29153e224c69941c98cc620020d5c0b11a62343c0e48d27035634a40ee832b8cc234ba128c7f7082d07260588d311a1e07242a58d28839334c40d5c1a90b0a3be4692888f0e0a34ca08bc591124102c6058851509ba045c0d590650b221e4477c86d71402094433086428357045c05885150b220f0c330866a81631a6408b837f0a2a13740d485910b0202c437781ab039201320d5c1a9035616442c085e90b2216044b1804d055a0a0416b8ff505f61ad47dd834d0656199c264837b06f20ee41ee87370b8219743198bc11a8e105454043838b22128c14383d90a923f8c33b41ab8f3616444a58963009a194c14086671fea0dec1bc8fbb080213241dc40978946040c2028096816316443c88ef90dae0e0c2018251212606ac1a9817f0b223be43c8858112c60134156826d0d7a1ad47dd86950cce13241bc83b9072a17042dc8bc10fea1dac058440384a205fc2c88ef90f2216044b1804d055a0a0436086bd0d6a3eec33384c906f60de41dc840303f22f0447e846d11f511be2c884a3050e1c641ec43839a3a35a46be8d411afe13140e8820708320f747a0814f06ee1dec237839507051a6608b837f0bfb16441e1437f8a2a137408b84310e1a22142fe837e8d2319746b7437f80060dfa2fec7910b223be436b881d00062ccc3888b428a2b137408b81a90a2a17f468d88030d75190e6a98d390e2235522fed00b022d14ae32f8c428a2b045c218900b1175137628a811709ba14aa03dc1ff00f6128c16a85fd1ef114ae079882489bb152c08b44798926421c7bc83b70dce11e429584dc8a2b045c07985870b02145445d456f914209aa2a5c963009a0ab418587168a2b124c54586e70a961452079cee3075203ca14ac47d0c0507762c3849500321a74249902305aa3de419082950c86077208bc1170ade41942b781170cba10c40058d6e8b7f07544d981528ab30ab426587af0b7e1562344c1d10ed61c3c51f81568ca7013415688a08adf045c2b788bb0d1e155a2b7c4310a9a1aea2abc00b089b35bc32f8d4a875b351c32f8d38822f045c2ab83ad0caa0eb4235839311a10eb654f83ad1a7615bc6b081d11abe189c6b180071876113441c462782fe2ba2226c44d155915be54f83ad107234ec6b081d10fde3c5c6b18653166d155e08b83ad0352155c54f8627104a19542b7817f00160f0434c456f8d4a15ba313ca9f0aae045c1d6846b0352189c1c98a0102fe19846a983e30d1240341b346898f621dac4708035178519ae0018b3487273be42f382f1202209a4335898300761b2c05e86890de2144c44d83928c4f1a942188a0102fe19845328a631aa634e41f1823303a211b40a987c1079d10c626582ad086215622b7ca6f14e235046be823307c6074423f846d198a189c1f6455b8dba01e42c585d912c60ab414386670d221c544df89930ade14bc7848fb10c09155e08b83ad03521c1435b8ef30ab6223c2ab48b189da264a35bc70503521adc77988a78cc2354c69c888f83a2144235bc7051f521fbc35b8f1720e92096330800b1a950eee3308d38875b06a468a88251a3a2a7c1dd8d1f07c628a41d68d211a2218ec10383f715c6223c61a482584a21c143f78f1710491ade14383d90d6e232a08bc117114e) (q (ReplayFast.packedGroup 6 0xcf601a8cab02fe32b463981d10c4e102465782d90a02320a09fc481000e011406c85cf0ada00d411d84f702ce1fbc19e8c9718de04fc0e88003029e25b458c433d8fde0cf4001888f1e2e2c8a19ec4f718f228e41f18aef1e661ee423e83950fee0cf22b6c035194631c42b6861383a2175a2e7cc9d00062c742bfc4cb12d11206022803501b20114003843901e2120427b8801194231c40bf85cf0afe323a2e7c5d9080a163449088428aff01e41c4847d05ae3c942e78408890303640038c9d0862200a065c8611c95011606c80450902032c0038c9f195232d45d583e700062c7c1d58ee3196605fc2bf88e1196e1d9439f8f2b082a10f2065c481008a036400380cb0c251d4e3308c888197000c065908115fd032e11d80030ea61e640ea83e713021ee43908f3500aa054c045817b019626ea3ccd08116451d4e00180d921022c72309cc9d1752328c1f381d50006260458d87b90e423cd478a805511c230bc045817b0c2512060228481000e09fc64f44f382ce05f441d4481808a1204003827f17511206022827f000e276c00380d9008a16342408a291949120607885d1113231c2205c5a514a509fe2d2879084e303c4081838905ae0bc47a28cde808b03640228271081609fc0038c91192e0f9c0ea898100061ee458c87211e6a3c5402b8157185a04441368fc68817001c649427f800e2e9a138c045000e2004647404584e209fc078848101b203c402280070006102a278c0f1081719842058b16808b03c41ec82f1008912060038003010a2c7a223c7f50a8109c613f80d9000e111c6188bab195209c44ca833b900232d2138c47d04e201e465a8f150ea63ed2138c4f109e60f945218a450d4a11f42408079196a3c540ea81f706821c843b087fb0f72055c2fc862d087a09c419d4447800e03642188447000e207427b83e50f321d2a40ec00710051fd64568389153e1b7478482f105c640f47ec454180f215043fa48038cc2320a400c5a5153d1fd62ec89270b161b743fa8f0884ff03c440080070006327c58d80e513b609fc80f480181b2001c3108c9d193e30bc1f28af28feb0b8c178903e8f830f943ccc47f1e49198e1c48ec881b300f400580d90cc6142c0038f0318991cde0058dbe8cc703643318007007a314238cc00b1c991c5e0058e788e1b000c5a546ef8c720d5a365c009188d1b060038f608d77166c38246b79b86417c52346638cc2198a35aca291b61198e01e86628d43000c5a746998a023712331c00b0cc51a460038c488cd7169449b466381b219540038431189119560038c4c8ca709ec324836e8c87001c6284633800e31fa280c501145100662c180188c6321cc5ff8627180515c62f288e282130ab408440d9801603622a1c4970fcd13765b38b991e3e2e5a1f7ccb307962eaa12ac02b04aa0fba223c6611749036602180d88807198463f41bf8b363e5206cc0370a86100c2b8803d20f2179425a80070126036426e844681b32a7c0df8631197a03640bf900d0c1518c63138207175a32ec806818c8a87100c2b8803d0c6205fc0038543096a31ba2a1c03d20f22a7c5d18c7907d2150a318c03d0bca001c0498c768ae316942014543974631ec2b88c7889bb2e9c2478c988807010c01e8037080615b426e8a9f20be150c2ebc2ad08b5137601b840309ba198402185990b3e394c6098ed11cfe073c0bf83c10811137601e84dc8bab000c5bd45d1a006151a26ec0370086166426e45c1800e32022b6c00713b5100e20185a50ad916d60038c848aff2eac65a857183aa414a2b6c5450939156e0038c9e8a93001c6474545898620aa201c5e50126100c2a285488aaf00c46064549807a1524003804318e9153e0018b1e8a9300f40038cb30c4e074454f8cb48a8f073c3cc81568a8b142c7818043006e00f426ec4dd0a87001c63844dd800e32845d4848f839e189a201c48f20f200f420184ab800e32da247c48f093b001c01e8c9e891f00f424780071949123e28587e70bca0fac4c944038a163c0a1ddc0ab01620eec201865d0b4e34da201c00b077602ac05885a50d210eee10c80b1095612720e3c5a5016102ae05880ab038e002c20141c78b4a167c6b640ab843202c41dd84ab09ba071c330848f0d4a150c0da80aa8a87198424785a71a4a00241568c3708b600c40e78bbe89bb002c1dd44ab8016169c69743bb818a02c41dd854309ba169432a8d3d0c4e001c0e784aa8a8716946b444dd8b4a345a24ec219016216946b3448f8b4e349a20bc4a300f1100e2d3859f1a690dfe0e7857084cb10144214219816208642d3868f04ca0dfc69b426584321a3c05885a50aad08660d480b10432099416984030b3e169c2d28d2b1a6a0e6420c849120da0f741f18bbf03ca34ca169c0b10432169432a42ab892e01e2132c0b1018a0aac05880c50b4a221210cc0c5016206a410c826505a6002c201c5a71a5215ec7fe42d3835202c4062821904ca0b4a1ddc5a70b4a34aa169c5a520163562155c5a71a61099613282ab07320b4c2d3859f1a6a10648368bbf001200c461b42d380160aae132857f0af6169c2d2859f1a7a34ac6b686310c4e01e436e81cd039e123c244860d178a0ffc3bb42658b4a35a42d3800b1a6109261f383ce845f073c1f285d4843302c42d28d170b4e222a0e3c5a71a1d06ce276847d1345) (ReplayFast.packedGroup 6 0xf745fc8981039e0f02152ce771dc60a920d3c1a70a96135c2ae8e6889af152c2cb85df09ee15645778f2507ca135c001870516e9135e01884d68ab311fc7d48ce28a97152c2ac800316d5194e0018b768ab3000c5948b6d08fe166c3828aef16e9152e27b854b1cd239cc0fe8031040e105440f8bf68a9713dc01884d707ca121c792852388fe33b226bcbb517f211fc2914487839e3ed41e0cf2f1e81069e3528ce51cd639dc0d38652854b000c5b741a7840e11fc2d5803117f6265426b8f6b1f7d027e14e82a5013e069c0058559061e1eda0d3c29d054a027c00586bb0bb2011401383c0813f03640558045013e002c0d38003004e156413cc88f1711069e04f84f70b76000c35d802700622c1a04fc00b0006009c2ac8b82804f03941b18279034e027c01342a580160a921e0c8e30ba90a9614e82a5090e0f042a585590f6f184c75343c181b202ac27b83c10c8a013446b829905ae1eda1e0c6bb0782152c75443c181b202ac35d8861008a152c27b846b07821e041a7838905ae3d140188c0687830f0477e48618a9633c2243c2a501b202ac14e80450016121c2ac80031705121e24385591d42161c01882f71522302c1ee8ec3039e3c4c2b18f408a47166c1da8969094e148a152c0d901560a7402282a50016218244cc0031655218627b85bb10c211fc57780310ab210e460848618ab213dc2dd860580622eda2ddcfb50f721f0c79a870f06fd0a96005855901b2011405582a50062302a152c55906c211ac2d58cf708fe241c4ca826d15ee3b04133860f0bb201e436e82a5053619c417f84e30ca21294297860487df16141de813a853b0364022829d07de41fc01d85ba9073002c73445bb913622642cd87050d9238e21f7d07f1c66405441c429d808a036405583ef0b760a7443088990bce3ea400588a591c639a244cce2f1132226e0058e3091333b8c0018b6090c313dc23f8aef001621842c285e708fe3c941f283dd1f7e2fe40f28e7c90c338e435d8e30853b002c2ac80d9008a02ac14e803b0a9638fa14ec03b09ee11fc5778f2507ba0f94005855908d639445f78f09071207cc0f582e904f60a7417f45bb8b0a036402283ef0b7621847194839801639da2ddc04501b200ec2dd854b1c8116ee02280d9015611fc01d800b1c961aec0188e59132a2fc21f7c58507dd12560058ce287df00ec1f78aad0016337a1f7c00b0006337c59383b18d763c5a024cb2b092a2e12022c00b000e012406c8045015620e44568003210222ca024c00b000e012464780d9008a02ac41c85bb1925012644c80d9008a02ac0248007113620e445683b10066229c1f288a50f0a0fbc2d28ac2916716ec58f48a5839e0f94452826f0b4a2b12453c5bb17550ec6001859b076207f40198415114e073c1f28abf04ba2b12456cfc9193d0ec61d88b1e914f17bc5d548a58b7630c244dc89b00163272450c6dd1195226e33085bb1951226600380d9008a02ac41c800b007e31c42dd8c74909310e476048398cc201223fac4131cc11a5e5148b768093036402280ab1072001c024803f18d9012606c86970fea20e40038c831912321c0bf871103a2322c0a984090eca1d8416b8f2b1e0e06e410085df0b3e1bc402489388feb1a5c06c804501561fd441c8007007e321c63688990822212244ccc8b0c4e081c0e6888511171764784836f07ba18e41b64885882a2064432482390463a4200ec927003a3c2240fc1cf029d1fd606c8839103d1a5e0058697107215742e04697801620e434b85e71f52170234bc88510721fd40038c8b190231b4644859b040e074456e87810ef23cd434b8b171dc62b3c63f48859072001c35d88498016320241dc639125d20e606c8045135e02aa412cf4d15b9207e0038c828feb002c3fa48038cce01e23fac0d9008a02ac0038c83193a00fc21f86bb18e609b465681d102ae1d847838f410fde32ba2acc59b0ab11e6600387538cc232a23a5c4191ed1100e2018c92897f28a4739448d883e0f32243ccf71dc633ca022c00b0089046e2c687b5091a207c06ac4870eed01160018007008a035408d8b1a81ab011425f839301e20352332c91720c608d41ec82870cc912fe022900b000e011440187f5000e01143a98799000e01143a584bf190230bc650826f1e7a1dac01a85551752328c40ec41306b51e6625f8c81185e3284638826f1e7a1d8478381c9096632923a9c7f5000e011406c900f0ea612fc6408c2f04de28743cc4803897e323a3fac68f00891e6621c8ca28ea70ec4638474b800e036464e84bf00891d06133826b04da0b5c0aa8f4903791cfe1d88ec28ad30ec45c141498bbe1bc42cf81490531035607285390eee15a426180d4839328a426181c90c05194e3f78e88897f402c25f45cf87ca263a25fcf03097e0ecc3a0847688df12fc8314323864611bc83e868114a515b62f388e282130424026455d8bbe3ea2278c5df022d12062d08a5282bb16340ae40458016011219dc5df129d04fe2ec8652808b011409f8007067600d463a433b800e04fc06c8c9f090232cc0bf84f1190a0b6420481d1067513c609f80070862327a240c481202a31d2240cca90d7632d42cd8003163e3b8c7948c92867b1c3c2ae413f808a03640038481027e0cf42b6843109e2000c3308b17210231fa278c75315de11fc00184f10e95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2258c0f1000610a402280d91d8600c460583cb039e1d941a0834f0cca33dc789844709620f7444487770ab23b041f4900b1d41156654f86dd0c8e3f62223c47b08ee13b423e8f450842241a214c17f011a011406c8ebd1dbe2e3c1888031072a0eac60b8ead0796073c305876507d21d9c2238edc815f3a0c73b80af1d110f1e72b8e4b1cb60e362d0854c84e3099404680d9008a00ec1384273886e0ebc1c6427184e205fc1038627039e0a943a0829702de1da43b68f351e0e055421081bc84e3395c3478e3284cb03640138e8508623afa0f0c5d904c904fe137847f13710236330808c826f00c45ff409f80622fd2046c00b008a00ec013804501b2023404f8137027e078413f803110e61694265881915da243c20a863104e2189c32942719d2e3a5410383e70851078673d803117f2073c31384f11cfd04fe73b8e8509961ebc576827f0b4a243c1ca8e891d0e244c5b7413788620114018804d055a140416b813702fe1d042048207039e304a09bc027181e1744768409f811a009c02280d9013e38cc7188e3700622bb413f817f17da38ec82a8e38813f10c406c80270b06023423580451c9e26bc01889630aba14040bf80ab17de09b4729815520aa1d94728834f04e102761ee82c0811b009c022808d013a027c2ac8e6e813f10c40138ea502fe0134156896305ae0ba43a08409040e07340e88ea9027e3a9a04ec3c71c5d023609b8027008a036423f808d013a027c0f087af10320e5420a83690f561ccc7b4817c83c311fc08a854b0089027e73b8e850f5e05fc1ca8273039e0a9204ec5971c65023604f8431013a15b423f8027008a01ac06c89af055a258c2ae80ab04da15a40bf8f3d0e8207843b282071e561f4c7b4808d08e115a60188c0e813b11fc2188027008a036475f817f135e258c055826d0006241c0f08b83013a302a04fc0d90b0610c42b4847f004e01147278bef12c605fc001826d013e2d922c1c4311c9504561f281cf022915a623f804501b20f94792855d89ee05f601c80aa813b0e5404e4137804e011409b817d1cde38bc2acce6900622bb45fb848f1ce505f683f817c878f10c471f417d886233c209bc55d004e011406c85690b06165c2ea800d02fa16ec01885a50b8e132c576892b18060f1c2ac8137015517560228597004e175401885a50cc605fc2e385ef1605198e5b985ef807202122eac0450b2e009c2ddce7b0a9605fc1f281cf07961c04313876505ae39fc795873b1271165e71887af103200c41ca841520da2fb22c1cce919c6337440c8aed082a33b410386270e2207344458cea8ad3157483f8569008a10c4302856d87ca08bc2dd8767076115a62188cde8abb000c02280d90aba00e405580f120fe39dc0428b6e8abb33942188cf68a8f00c460c454185ae198a29cc4150fb90fbe21c83ee86af231439683568a47148c74844dd8072011226bc1cf07ca2942013c0450072009a236c661171d0f061ee863e877f000c59443b188da0daa1c8c52f09490dfe0188bfc867b13b41e942c980622fb208ac36b022a1ec204ec7cd013a03740bd88f8854b00c45fd426780622fca0eec0311771027e0aa81e10eca0e541a389ed0f99009e04f856d013e009c2cc81dc80ff073c3f1901a804f002c06c80ab008a01fc04f802702ce000c0798b84804f161c77182f7006239341ee8c0d039e009c73c89fd20421e043ed8cf8804f00c46068a911d963d043c08341004e201a117c7810eca0dfa0d3c3930a721ddc05083bf2115027e005809e82d709ec17f82c904cd027e02281a7013e166c44486fb0721027e0d39015034e05ac04f807f045e09e60018b7c845f01fc3f786bb0b36000c5cb833d09b9069e0b5809f201e17540018b650b322a7c13c416b813e01fc02281a7045e21bc0fe83b5006210540b59015054905ae2cd816a854b166c7218eb31812073c10386a907ce1c14758422f834e01fc4278ea2834f08bc0d3429d8ed61552117c03b0089069e04f857f00fe213c726888f08723b220b5c889072104a67488bfd040e0f940e786a8822b1dac387816a819708bc3a685ba813f027c08a80d900fe02ac0949015019504a60948b831c9605f416c81011091032e0da85ab152e032a08ac07f01b215fc4278ebc813f036403f809f00060452094c0030bde2e3a08ac569171d027e022803b00fe036414e81a70fde0364055807f008a0a94018809f0e7e3b7a04fc59b0e0a1a9410383b1039e3d043c08779013e0d043b387f707d2063451b85fb06d63c4c269811502510ec62f78c16854b036405580451cee3b0c0188c0b004e073c2a38cf71e8209b4089878104d20d041a7876705ae28dc07e8ec109da150214ece570bde392a0d3cead0bde3a8204fcedd0bde3b0203fc6610016027c06c80ab053a01140d3807f06c20cc415283c10bbe229203fc0d9008a02ac14e809f034e0ec403f855d0e7101fe022886f008a177c06c807f09ee39a426b83dd07c639f42c186451ee1135e792847d00f2135a1d8c0d9008a02ac14e809f034e01fc1d880310ca6156627b800316d6121c58143b1853a036402280ab013e069c03f83b1053a036405584f7013e01147348e7f090e152e0188bf889af223c73e407f9cee000c5b781fd076a01fc84541a7834e0a9419d83c18782000c11d8b6c87833b8c17b80311cfe) (ReplayFast.packedGroup 6 0x197c75a85a50f1e135475b8eb11d66390c31d841f05b237522f7c4ff0b2f165c2f785830c16186e32e84c11919182e31485b51be1181632e8db28bdf165c2c186610cbe18a42eaccb9000e388a2ddc65d1ce9165e2cb85830b7617443308c49000e36122e8c62900fe36322ddc5a5004e16ec3308a9f0d9237d22ddc0270b4a18a454f86c91c3d165e31486b9004e160c11b856c8b0703c404344c585d60874262456d9bfe009c6db456987c621622aec72f1ead1566150819320e1153631c861a8a8f13ec16f809a805f066c18480cf005d15060e981d51b0514ee129880c82bb16140ae45339d2a0f1c6d644ff8b5221fa040c3e51e623ed2017c081005d13ce1378a1a89cf197c71943cb8b520f2c4ab44dd8bb61b42260c0071bf112c61378cd48917197c65844779fd241c4273876e88e70e9440843cb92560f2c436446f82c63fdc0b244478192110e0b1877302c910ae2c9898485130a247a7421785fe085c29d44298c762232213cc01048e17647874421887a0f9c4b280770e350f2e2b3844087171f0c3d883cd07160d9a19ac59906690e0e0a684f286470c8c1c143c78b522b8211fc1b5103503e611f80f8875f0b4429943a7832a03ca165c3150595038e29a80e28687162c1a1438d8b321e7a1c3c52708e50c5618a815a86df0fd421342738bd6091a138c5a5074d099e2ec836e84cb169c3ef4027829a009a0eec5891ded04ee2c2813a8357164c33a417d8bb2210a0b6c587088505762cd81aa8237197c71641158b4216a46fb40f781ee01fc06c843102fa009c07884f700062d2c0188bcf0b4a132c042890f19921f046d240f781ee002c013865481ef009c07b807f004e046c01881150016009c5e880d90aba009c01c80ab00062d34156804d05ae3bf43c0834f01fe3d1409790851995046e01381150016009c34c41158016369a07bc00b0076366a06ac415072a41b203fc07f004e132c40c87af082a0e5406a8db70d5e0f945e980310c8503562d28027121e1a8204fc63b110501fe013873680d310ac34d40458cc23142013c00b00d2027c0468027008a01fc01d86291c9d01fe01d8e5e80d3002c046802701b2027c0348edb0c523afa034c00b09ba01a404f808d004e0114001807f072611bc0188b8701ca21d203fcec7010a2e52034c0450072027c034808d004e011406c80ab05b2035407b8cfb00fe3c0c26086e709da3cfc67a40f784de28743148ecf006201e43c38c0f08fa045475240d59d8e341c1378a1d10023b9a065c003171d027e00580af0c52032c057809f008a130c831803b19bd032e06c804500d205fc04f80af0016180c26186290e8e02ac16c8409039e125c30240af808a036401c80ab01e202bc001800b008a027c046803b19c239340428b66815f000c005809f02fe01a4046804501b205f407882d90812073c0ee855700620214584409f82fe01a402280d904de28943b28347013e02bc065800b09861d1c07b80aa8197027c057808d008a036401d8e56815f01a40bf8a250ec61e2c3b08f0704de023402280d901aa032c2618747015d032e0658ede81ab1d84783875f1e0205fc10380d48197002c5768ebc813f01a40bf804501b2032c04f800b02363f24055411b944a1d941a3826f01ef00ec31480310c063d7c5f7409f80d205fc51287630f161d84783826f008a036404f817c819701a4046804501b2032c0be40d582de097c0de40cb82fe28943b1878b0ec23c1c3b28347068209bc04f803b04ce3c543fa8f3a815f02ac04fc2d902da098203fc031177501a6005806900fe027c34780af008a15342608f030b4211dc276847d01aa39cc7f68031180502be034809f0d1e0114057854b004e39ec0bf80d90796073c3b2876b08123cac16b80cb1cd22a2c3c3850f1cfa03dc05540cb8aaa3ed47aa8e7c815f09c4022409f80fe01a40468027008a027c7468e791d2205fc2d08311072a00ec71a84110dae3a3c3e28e6c813f01a404f8431008a03640be808d004e011406c8ec702fe155c07881cf01ee1504204409f808a00ec03f808d1cc6027c576804480ff011406c817d008a01fc0bf80af0236189c0e780cb0006152c0ae80311605046e057804504ca046c2a582c90006057401a8b0282bb130423b8f0309fe057208dc06900fe02bc132804502361304781847709da11f406a8fed007638ba08dc17f20aa39f40018b6d023621547344271807638c206acf0309fe13047ae80d484cb1a3c057415d891209cc3bb40af80fe05fc0468045015e189c0e7837f0197081c3a0829702de1da43b68f351e0e05542108efc815f01fc0bf8069011a011404f84311c6a0dfc82a90131d1d027e01d8e4c80ff01a40468027008a00ec04f80af00fe10c478184ed026e121c7378003070e2dca03fc2071cf6199467d8003170e00c460780cb00fe3a941f3811b1d9d02be0228027011a01a401d809f040e3b1c0578d0700062e540188c1b00fe0f741f283e71d5e057477340af9d8e081c0b380311836406c3c0876700062e5436c889f1d5e0e5442b409f9cbe393c2608f0308ee13b423e8003013e2da41c38fed1c8901a6046804501b2099413880af00760f1c0be80f1000610a4013804501b2059c2588069075e0e342a343af87961d941a784c1088d01a62a684c11e06168423b84ff1a0a2e4c2458777075e)) (q (ReplayFast.packedGroup 6 0x121c3308629007e00e463a862909aa16943c78652890f04dc01186610c5234fc01d8876871f04dc314866100fd0cae32f86611d690a9619581370c52198400382a48657008c31486611ab904de09b8025071e121c19586610c5211c4314803317c60f942d28a291c4216042ec8e1f03a624f4253c03918c50cae01280230c520caa243c025026e198431485a51bc23be4238c65f1c45112e02c80c4871f009431486611bfd091e3148247183905764b489a70d060572152c039192504de33080230b2604da057c0af071d04de2bd80b10c5200cc0128dff17c603563d780d5103100963d78265056a009441f40af8f2a063c7b24023826e008c15280af00fa36a2057c1370046112c6f780271d161974057444b805e0a9601180af026e160c6f782a50b4a197474580271d6e36a2152c1370046160c6f780af1cd6112c64182a5011a36a402c8e851c660c142d2878f1d0e0fa426a83171d1102360a6808d0609112e09b80230b062baa213c3e902d10e2e6ef8fcf1b390c4608884a8826f1984057c62900463a0c09b80af0c52197c5148ee08593009c7a841378c52008c7418edf015e1ebc1da8edb0b06385432f8ee10c52009c6e485a51df21e3c72b8edd05b217ba057c0230c523a0c31485831c2a197c77080270b26372203ec5950589008e8408022805f16441eb4023897202bc017831100460e5403e8137059200c427b8311072a020432e84d518090b2601884f701022f3c5ed8291804e423209bc6111bd602140a684be810b0e2c6d2407d897200bc1888395004602bc3148e6d1be201f404084f909aa01fa03ec62906fd00be05784b90c521304017803b00fa13dc018808518063fb42c9865d08fa148c74f82930591021601d84f709fe00c40788291026e3ed47f6865d0f8611f423f870f084e081c7a08965039a021403c81d719dd02160428cea884f333c6fc82930b260b2603c8446826f00ec27f8059052200c409b8bdb040e0b24600865d10023012164c3e3147218ec3dc8ae31e4207342bb81d717690a4627b80f105923fb423f808519b901f605786291d2238d425c84c1005e01f46f8820700b23a341bf83e502d23a3c1488fb51fda1f0c23e870f12e201e474942918c5202bc748802f00b23a342608e35097201f46f8820706fe0f940b48e8f200213e20b4c63b0a4901f631485a91f9e1e540c7858f040201f41bf8e8f005602a61ca818c805f12e401d84b90a7213dc05780a912d20ed40fe802f094e105432e8f6905221eec3df804b0fa211c423e842702d236c40138e9e82d3081c0b4861c884f37e403c8f16815314e405780a9084e36c46fb8027086f197474f4427897202bc260853901520a4401884f7086e169427b865d084d10de09b8dad090e37ca213c629084e361407b8db2884f109c54f8df9090e3012213c4cd10e6189c2258df48523365c6ec80270247197471e40a9815e12e42608539006213dc2d48fe7110e048c0548db10a2a300a054c0af097200c427b8291015214ca148c65d05223e846d942918b520a4428a8c04852317ac2ec84270b9a3c3a054c1f9081a0a446d78bcf07c618ec05442918b520f1c4398c0107ca171c04085b11291048e2d48fe709ee0b247f6808108fa11fc1ca83b30442337440784370ab20a4409180c88a7318a405785391c6a00ec25c4539815e18a47488dab097214e40fe8415005e37c401382070f963a4a29cc0af0c5236ac26084b91d1a169428d8df102fe171c1bf451b8b4a18a4018851a898312e401d80af098239cc71786291cda016473786751bd6081c32e8e750b4a1e3c738853906cb0d947b444c1815e36943148e6d0b0637ac1c5c0270b7502be330856d015e1e8425c856d015e00ec2c78fcf098200c42d2865f0c521e3c7118eef1dea308425983e50e1e132c1c544c18c5216943c78a10815f15b425c84c10062186c809865f0c5202bc2cd87051ba630843058e64815f197c31485a5015e17446e940af8cbe18a405786630c1619960138ef4815f2f8c60d80af1841198e3148d8d0c16378230dc629006216a401d865f0baa091c3058fa11ba5182e1f281cf088a282a123c5eb0c52091c8168c208bab18a47d08ef4805f25a41da81fd005e269a260c56d0c521304314865f1f423ad22b6c4b915da15b22cbc62918422924514456d897215b427f8597006200ec5ad85d48bdf18ec33145d58c52387c7758c1d1cc20f9416c820715ce1df22cbc56d09fe01640a686291bfe3ac47598eaf0c76197c75a85a514963be43328e428adb160c2b686290cbe2d6c70f807f1dd915b631484c18ada284225cc5970baa17bc25c858f1f9e16943c7861a897317bc2ea85970c1612e427f84c109aa273a260c4d50cba130225cc0590b4a13fc32e84b918b6321c6448c8b139e28e475b87bb18da012c10388851ea512e60038df31bea37dc6fc84b91d6e082c6ec460b8b2e17542f7814d18fe39c430584bf946a12fc2dd4675829a18c651a8fce8c170164737814d097228d41068fcf1bd517be2ea8629190a18a42c180071be1175633085ef0b2e18a4305865f0c6216943c785d48c63197c02c86290b4a18c46318cb909aa3adc65b8c751066199616c866395ce3752318c0070c61194e7308e630c870f8c1fbc63b07ed18c63148b5b1c3d182e2f7859700b218a47578dff1926) (ReplayFast.packedGroup 6 0x4dc0428001169d02160548085013a0f2412c8137000602ea054c0a9074e021205dc6290cbe403c5cd4085810a000c31483c904b204dc057c167015d021631480bb0792096404e85a5036a197c71185e714a6021205dc0c10b4a0274314865f0152000405d8cb9022b179c81740c1813a03042f181170151030631483c904b204dc2d2809d0cbe2e6c2f38a530076132c1e540a9813a06d41e48259010b00fc042409d8c5202a41e48259026e2d3c04e800100723142054c0a9013a0f2412c8137022a000c06041158c520f2412c813716ba000425340f5919a3422060c629015f197c05740a9813a16a4054865f018217ac019824701bf073c51940c18c5200cc11f85a9146502a62d4809d0792096409b862916ce3bd42ea8e610152390c36b81951cc6397c0c2905500662fca054c6291cc20f2412c813716ce0f8c05487bd1cbd02a631489d900661bf204ec3c904b204dc3148087013a2d3c0018d8c813b021c1e481c704b204dc314809d05b2197c05780031c46169454f8e1f0152223c1d38dfe815f2d740138b9a8153387c3368e1c813b09643328de0811b074411f80311969021601186290cbe021404680871b1a2d7471185a51df2161456d8e1d07c627640ea80010ea1023631480871bc10216011862916fa390c01d80011925008e03e82c9004606a401c8c8315d60214011807d03520b242d487cf1f9e1e54735858f040200cc743803f17f602bc0548e32810b18a4164807d1d0636a404682c900fa02147198023035200cc5fd8da90c523a0c6f785a90cba3a2c7d08e87013a00bc735409d839e136450683e90f621ff41a085fb00ae0dac23f80de810b008c03e803f035101f6042807d00460b241dd8085013a18a401c85b50cba030401380f481830d8451a82c4810b021404e82c90046030408a8129040600cc01c805904120a940038c86854b0f94003873109aa40046458317191108265ff8ba50cba301480084d51802190c601420380b2027416480231aa2001c28f83e50cba355c26a90011aaa0c5c6a941299a9200e4319411580460b2404e8085018201641018115006600fc01c8bed1c6e31b41f2865d1c7a16943c784d51c720fdc71d41158592008c69c865d202e355a060c6291a9e00e42da408580460b241dd809d025215fc0608629010a0454104865d1b6603dc3484209804e0824148c65d1d3108260e7802702fe189c32e85c70b423a7a094c2c9013a008c09483ba83fb197467741298182197401f8d97004e38f208ac03305222f3a060c0330c5239b46d58bfd07ca030471a81cf022a3a342cd81fd088a10543c081290c5e21bc6424115839e18a40bf86270b8e168474840c18c5200cc06082a51d1903063148dab17fa0f940bf85a5088a1d94470879b1d1d0276060807d00460eec0608ee307560b24019803f007200bc6c28dd91be62f6c62d81cf013a04542fe409d883e115c49e809d1be9030606083550592008c10482e1071600cc01c84ff17b6316c1f283c70cba13546fc43c79bee24f432e81d31bf240046fa438b89fe349a170c14d0c6237aa104c0c10592008c27f8d27007e3762101cd49007e38ba060c023077600e41c58023077600cc1aa82c9078e16840128deb15262a3c62d8d8517b6073c2e383e5088a1d943c08157203606ec15d820304120c0406087970cba0b821e3c38b00460eec01982c9004a37ac62d8d8517b637dc0e783b587ca24f21c5c023077600fc1c543b38cba32321c7c41f10a50e2e16480251bb10d5616480230c52353c6f88e6d0b520d547e787950b1e08040198e8f007e2ff405780a91c690d5601186290592353c1aa803317f90d5631482c91b560d54642803b0a3638d21aac3e50c520b246d583551c6a0f1c0e7893d0b9a3a3c4f58e9086ab18a41648023007e353a164c12d00fa19840118137035200e4164862910f50b260968023026e06a401982c90cc20e2a037c06f06aa1c6a057c5a9015d0e2e3148ead1c2a305c2d48fcf015e1e542c783950402063476e42c9829a00fc2c9838a825b04dc3148a6b025a008c09b81a900720b22096c12d026e1984314802f1c290b26013800709150a968098585130a3c5a096c137025a198431482c91b9104b63308023026e06a43148e150c523ab46e4803f1cae0a9476f865f1dc20ecc55e812d0dbe1122152c62900660a9401c8ca8854b18a460b81cf0cf21de479a815704da09bc681890d07d23b7432f8fa11dc104de8408661026d08161498446826f0e3c1528137004608141da84870c52197c23c80070895121e3148059090e12a46ba8039000e32ca254c3e50c5212a401c80070b4a1e3c26a8cb5062e32da254c6290b4a1e3c26a8d77062e35e2243c6a50c5201640a68bc7183600e45d585a50f1e30741f183f70b2e307a1dac0590c52011c01988af1aea197c2d28d7b0f1e35dc1f183f709aa35e2102c38f0c520a9409b8487095212fc1f284c1076a374c6e682db03fa10543be8205040e31444378dd0876b18a450785a5076a23140bd85c6898318a45098629039e05fc32f86270b8e168477744bf8c5212e632f8c20890f008c3148033015611e21c7c661090e0e3c09b8629000e197c225c03919710e3e09b838f0046112c33086290952016401f8e5e895318a403f444b8896350401d800718810e3e1528137071e))) (q (q (ReplayFast.packedGroup 6 0x3bd401e85390072169c05884bf0312154c257865f19cd12be28f84fb095e197c1bf45538312342c74982d904de21f40188c208a730624091892d007a00e429c85a7016219740c485530312198474f874b0f861c3c20c84f70f2608043d3901b00622f2a2a9c6611d1514e60c483c68a47048c77a451f9dc2197c74144bb897612fe6e981890cbe36aa25dc1890716181221bc661086d048e3308122895f073c414408d811a1bf473044a78cbe3aaa223cb9b12263bb21ebc37107ab39e432f8ecc86e31984553435597fa136471a4175833605d446242a587320e6c5c8413d851e19da07bc0f70c221a3c09e40f78c2203dc218813c81ef11241b88d890caa11241aa8dbd027a0a941b88d8904b203da1bac03117a10dc60c4813c86ab1124152813d01b206246c442a58892090e1aa8dbe827b11241218629054a313409e82a9800e362209ec2430c52112415482a5189a12fc09e8dbd083e0f0c31484491b6a1d64019847d10a62f42152c449048618a425f82a51b1203646de82a91b6a18a4018885517a10aa68058242854b00ec1218629089212fc6d382a5201636d46cd803d1b7a0aa46e083c30c5200f46de8759006611f45e883e50b4e2a7c6e1905f1f050aa63148db509820c246e182010552345c16c81bd0f02111c3bc42a98db60c242ce89a70336143c3a384bb0d0612bc15442a5848611243148b4d054a000c6c44243897e147c253802301b2410c0118041010d038678d803d075617942d483d710ce203c2a983d506ea090c1b8882d01c21dba28fc51f0a463124299c001169514a62f385258b52294a161c5a90586094c44345238a3e19845a7800118a1147e291851f0a46129c25f86610a0603646c645238072021c253451f9696000c6c2451b9f4236ba253c449094d12fe22484bf0c52122a1aecfb506ba3d12281c0a91b910c7615a831c89ff331c23f8d8689c7197c6e3448b8916371a253cda70cc236fa245c65f1b4d121e271868a8893037405b803f008600ec1e184a6888f1d9c12840dd888e02dc0c480dc888f111c52784470a3d0c762d3831d01ae0b1c7e84447807602da21ac0071b19037601d84a6816f037405b8449144e0cde01e833681bb02dc06e86cb086a002c19b8d82886b00f4365433780720f0a139c3c909da143c29482d90431037606e84a701ba02dc245824789861e4c132831d066e146a0d3c2732059037605b868f048e10d405b84ff088e140c7c783c900720864035841905b2180c4a6847d09da268c1e890511b1e1efc06e81a70456121a281c0390a05111e05b843508320f2401c82190a06111c6d98f391b09140e1e483c289ff10d405b89e90a060f247e483c2848f10d41e480b7048e00e400583c31b0d10d627f843509fe02dc01c800b0786362a27fc03d094e02dc09ec13d0953130c3c9894d0eba0c72223c65f0a4510d60048c4e827b14344a640b7816e04f42548db0827b02dc09e42038336231206ecc4500622f3205bc0dd016e13fa06ec247016e36dc6cf84351b5603741018a171b3e091c6e484191a360b646db879304021df400483e518a200c45e94203942e00dc5e987930b4e12f41008dcd0cbe0e646e9818d149a24da06ec0b7142e02dc0208dc9086a091c20c8db7097a37341cc86af07ca00cc5e940b7888e080c1e48435048e062429283bb0e9613dc3dc87bf12c60ab40268f47045609b416b800b01fe361c097908501a6331c06e847f016d14962238189135e19742914447a076111c3308f8e8a47002c6ca4447840610641e484350f2612f41008523077613dc3e584470f4e36cc6d682d706ca0e246d745238072147e33084cc8407147c12c837d0312080a28fd03b1df6091c01b86b90cc22f3c32e8db301b217946c281ff0f26169c6d68201153e0e640c68dae8a3708b40c9443593ce10d44f2451581b20e2a25fca15078f19843024247a016091c1e384a98312289a224c00918a90f1e1e38247848e11246cb81890016360a123d00b048d10d60c48502854b169c15a84c30869091e1238449054a12a425f8dab09ff062450b44bf89fe12fc1dd874b09ee1efc1158f8f00160ab402682d70a5203fc622812f006242142438bcc897f3e3c01c804d135e0b5c25f9051001213d462b44ff80b6106427f83bb031236b43c9820106ca1f2c6d7844b1b6513fe01c8189099b002462444c18b3a1c12254c4a90a0512fe6228d9509ea14a2254c4490312277a123c449054a36a40c482468893402c22444a780122702245c009000a2c42224c6610892285a243cf45198d1126224838b0897163481644499a860a943308dcf1b9210644f3805b1b9a00246288793007208041dd8f5305b21c4a223c2d909ee1e9a1e3c13d1b61017e01c805e854b0a941e3900b0b2211141c5c65f07150a961528009007a31221e5c3cb1b6511162f28a18879719746d543c78016002401e8c44871719846e942a5831209641e4837d0405091e0058d8a8407080c1528203048e036400583558cba371a170c00316a10b2632e8da2854b002c6de4247848e369c3478dbe848f002c10142358986036a104d07d050e418c24b82351ed9080e6c5803d1b120024622419588fa1f9a09bc2b5107d04a616382b513420992060c5a50f5e132c15a87ea81771984054c085013a18a4054803b18a102a631483c904b2) (ReplayFast.packedGroup 6 0x22c14e805b0b3a168454f80f1009209bc0e7815700021d845c48073171501262c3800100910a76330808b022a02742d0844b053a402c76383119d963b242348456853b402c75e422787ca3a9a08ac08b013a045401b81b517a215ec6da86611b7e142c02087e7122e345c23e8ccb05ea1f5435b4115813a022c33080370b4e17940da8a9f0b02417408a850b008220ac366853c822b196c764409d8c52022c0da8115044e198404e8ca8844f04542d48629011641e43308c51196e0c446498fa11f2e20cc65a81d1006e2eac26c83e91391045608a802482e3073c00d8678822b022c31481b501c2198404e8311019f00045c740c18b5211dc416408b811603046408da71c62033c73481151cf2010c2e38e7700022db401a8bf902e239fc1508fa3156a05ec14e4171a0e60e3c01487b908fa338c39080791e2a39f208acda71cd2010c08a803f1a95045673b8115006a2fe208ac4f707ca3c9423e847f00f2338c73e81d514721ee479a84331219033e04580c1022a38c2060c0cf004b0094060412d80022dc2067c08b0a5203845b0800118d9022e04580cf1b3618a46a140cf819e19842e68dbe819f18a40218661088d022e096808b019e392c2928e3f09de21545f7813f806612a2067c6290975022e096808b08da17447cb8e3f19be09bc1e48e4f027e2d9401b8bef09de1f9c41585cf08fa136c79d82270ec61eb40aa836b06d205ec1ee839508ce0f6c01580cf08ba05c209fc26f137204fc23e87e71c991746096846d0a4b19848058e4c88db009406083118bca1492096c043062204b405d86290ea504b6096831086b718a4236412d825a00041ad446d8cc2340a1adc629017611b2188c1150116010c1ad85d5062111a65648c9e86b7010c2e684690ba22bd42ee826f06b611f423f807914da3b222eec66119f1175601f83c28a8728f42aa40e1804641e407043118cc200d4606408b8a86022c188866118ea00045b344bb8cc212ea188c0250a8613bc045c54301160c4426780430ea6000423644cf8086008a188c04315e903c60008b82811702ec04540c18f7a0302045c54301e100a607283e5083e41cc83687b9072a1c84790802906d6022c23e831100a503c626783c901e2174601f80aa81e303c43c982b506e6039400086611709173e31485c71c96010469e45c7807e010c05545438b8e18a42e685431c95171e2e3862901ce173442a8e3e8b9b00fc25445c7895218a4019803f17dd17162d385bf8616136423e87c30bb916ee506810107ce3cac2df86ad079d16c61f2890c853b0a74470443d87ca1e321e0c33700d50dfe344855485eb03dc6e242a18b4624420dbc4491b7904c632f8ec480d712fc0354129825204da035c03b00d5027e089809e80d70624035412387c6124206ec0dd1b3502f62ec80790dba02f424c406b925a04c401e812301da169c0358e351d2239e474181b708321e4473681f317fa07ac112c0791e1211f41e0406b826203b401e806b1d96393475e82251d460a8417a8ec8854307441f1888f0d123b1c3fe8858844b39342d3812300621e4482f8a32811b23fc42c406b826203b401e82251cc6395c20c806b1c860bd473185a71cc20f8c002849116ce05d472f406b8b4e048c03580310f2202345f98e6107ce10f43dc8f350fee238442c85f902f61bbc72f41f389b20f9453a41eb8b4e07340f581f3054214f2185c4d90b9d089601e813101da089417a830b06fe169c4fd8eea86ff169c06f841900620dfa2afc8590f8e1d521bfcc090b6a307206fc5a701bd0c2e2a98edc844b169c091813101da01ac0188791011a14e407641b79c6a3a4473c8e831d1e10641bf81d107ce10f43dc8f2b0fee283442c859d1d19053e20c843c826300f40a7830b044a157c4238123026206da2d0c5a30dad0c2e0a7803d05eb048c110803905e9053e49686610b62048c01e85a1007202ac0a78e311cfa169c185854a829f053c71d8e3908321d2c3dd804b0b4e1e4c15a82011ea6187c3748e36829f00c40a78e9b1806169c185c3e7061628320a7c87309ee053a2dac7f91e5628322d8c0dd1b4d16866d48e330aa63a1a0dbc3890b161b740db82990ce2191c2e2430b9e562602098c5a3044a27dc2af88470bb2088414c86f102610bd61c4830b06a60bd2098c6490c3215e4098430b87121b7417a830b0bb20e242c58f9d10150c2e37183890616232a2cbc5a7153d160e1b78fb1064915fe0028b668af71794817456d8cbe12ba2acc4dd1dd9154e0e885398b4e28ca058c5a7016113e64398a32824700e40438122897738d40548e56895f3b840548e928247086c25d8039024600f41dd84af031224b4018855309f2393475e8c0d05ba3dcc79f44f989f214e477a455389f23bd416f85391d7a30347518f73039e026c1f68ec907ba20da29cc70305be013c3c08f2b0cbe3a440318e8289f33b347328c211dde3b84749841905b22afc00283e51736031c75a41238312048a270c2df0811048e01c80870cba00ec0918039078e00f4018892d0776198427c8e811d16301474f81cf029f1064504814e888f140c6d543559dde111c77442c79cda2ff41aa87b110ad065e26e8e8e81db03746df402d858e230c0cb802d01da1384233451f8cc23d42257c21b095e12fe01c8086895f12bc0c483d503120dc4257c1890a72)) (q (ReplayFast.packedGroup 6 0xa4139802f058600a418583110092142c48b8005161a09bc3f3803708fa241c57f4311800a2c52185c02f025200a2024c65f009106567cb8615032a0da2184c5a30cc2197c4a98cb903fe0d12163d02f0bce0382161c02f008600a4139c3c3025104b60028b1c825300143308b1e822b001458f404980120014592402f801200a60248029091600a40248629079618a40148049071500a60148273022a00cc1e14029805200bc0948e3117f209cc73b8115025a168c80585bf1cd109ce01b8273008200bc01480491d0204540948bf9025a168c71881cf1902352c05f877900023cd45b6830701ca264410b83530b86054a139c037005e00a40248129022a04b40208e3117f2073c6718d4b05ba0bf408987d50ad607e4440412d990200041238b6c8253010c2ea8115809200bc8198029805e012401489dc81171e4c15a83728053197c024802f022a04b4094808b026239541398d01058e00cc60a80291db2168c16187d509b2155476b4273809200bc08a812d0252022c72a813104de0b1c0198c15039e055c3b2876106823cac78384210cf209cc76b42c7822a0f0c096408b811604c432f8035182a00a476c821d0612418c3ea83b8805300a4161408b8cbe04c4680826f058e00cc60a900b1d56150c04542c784de08648058eab058e3b643ea80351dae150c60a42c7a0163aac04583e3091a1ee43908f15006a3052161c0e71d5509ce3ea8ed8832f0b6c43e4115806e0452094c049005e04a20aec65f1a0104b6024802f0cbe0dc47664115809200bc08a865f025230540e783711d9a10cc8058eab008235bc3ea8ed707d2287454a826d04de1de44868d008253197c0008b8c822b197c017804900863952045ced70b4e1e6a017c08b005e18a464280490765027673a865d1cd9016e32e8b78805f00bc045862902ba04b4024808b005e057432e809c805f022c314802f006e008c02d812c805f04a408a81b5011616a4314802f06c2065c011865d1d1a3a0c16383a116e1065e0458129022a00bc2d4862920f2016c7468bfd1d2203040cb405b8cba0452017c5a90c5200bc011865d1d1a3a0c5fe8e6d16e206140e789310b7610243b28e8f0d623cac2c689eb104500be2d4862920f20b0c32e8e8d1cda3a4402d820b1d1e16bc0178b70822b04a4045804904e6301401b811484e73a642d4811520f209cc74f8e750182137474e42739d3216a483c8e9f0586082c02d8e9d005e16bc5bc4129811618a402481290333323432e8c84825304a4045819904e6008c314808b025909ce32e8128833318a432e80431c6904a604580491c7a01240458043022b008c04ec00116f1022e32f808b0c5201243308cb88117012404e808b0092045432f90790c52198477741158f7a197c31481150b5200dc3308ee9184203042ac41158cbe16a431481150cc217f475a41158b5241e4161820b0c5219847748eb51736016c2d78eec81c319844e9409d8cbe18a433084ae8117022c31480490086198477a408b8c520124330856c80b7176c81883eb06490126045804900b6369c624809d01c2008c29940e19b4a00dc5e780e11f2e36b2070d0791b62030428d409d80b601246d3809d0b0e0cc407b86b4813b016c024808b036a369c07085a90251016e045809d0092016c73481151f2e39dc1398bf9111e39f47cb819906223202139cf971cee1674139830b1cf909ce0e78f970a2239da08ac09d0092022c640805b022a39dc73482731cfa0c442d18a9e862339dc09f8e7e84e739ec2f581d108a20f8c73f85a30bbe1bc42d685b50402098620a8a8515c50456024809d0116045473e85a709b904562f585a7006e13e202dc049013a320408a805b15f1045604e8049022a112c73e4115813a01242bd8e771cf6320404581d108a2168473f409d813a0092060c3e901e102761d3808b036a03842d082b501810126045809d022a01246268dbd0cc236fc14e8dc505ea09cc48b42238b4600b41118216827f162c2ec841f0416222c0e68679127a1dec1ee804b10763dc2024c115013a022c0248661193e327409f80ab0a1e1d643c28a8b08fa30bc647826f09ae00cc5d4413f827e165c651413f952a1de479a8635185e039c1738c8e80930124019808b022a04fc05582d90622269c1848297040206f43bf878b04c209b445085850b3a0a840ba4311827e167404e808b153e167418841998c8a1cf40cc898704cd0c4600089fb171104fe0248115013a022c330813f00661f542d183c313f63b2209fc0490066022c04e8661027e0c442548ec68623165c254831085cf2a540d3c70f0aa904fe3308049022a027409f8ebc80e30b9c10b4049822a02740458661009201c46068c0b034e301c1bf8c1080e30124330808b022a02741c7807109821fbc2ce81cf076a05d400083da80e3073c0da8ea1098207e42068ec107d21fbc0488ec3128a082c03887e8871f022c04e80490cc204542cb838e861701e423e830a888f0b6443e43b59d460ed47654433836a091a1c7c1cf071e168c51943db96f62e2426c8554871f06d40fc840d071e073c56383db1d4e0ed476a43db87ce0ad449a438f9d423af47608ebf07d203c4761829d9f3e0a82078c20b02d101263308115013a022c0248c0b181a03c402d8001160d03c63c38c0f20ba304422885a1182501263308115013a) (q (ReplayFast.packedGroup 6 0x4b404b808503d6038c03d810300d2017a081c1c705863b340048cb881c7025c071808500f6040c41e84370cba1984602848f1d31040e4668084812f025c042406986061694138806906bd021616982db01620924058807b0206021407181d105da283c2c881af083a3dd40bf839507ba1b540058eca85db038c081807b01620744330865d0b2206bc20e8f751d323a7c1ca83dd02fe1b52081c10305b702c42914103816201ec04280e30206092617886fe82070744081841d07ba001c0f9865f1d06321401c847910ba3c720f9c00b1d99040e1b8800900be273a058c4a302060a1c08e830e810b07cc29181f3010a41e401e833101c606bc7e6839501620d540e3c0070d6502c600389ce810b07cc29181f300460cc407181c705da0b0c0588383010a054c20487650ec20b6c7958f07043e3a0c5fe848504910bc632e86611d39071e0f9833101c60bb404281d100460e0c161803309c2071a042cedd010a3a3a176c1f300461984172c00300b50b860988e76858304e484240ed87f60edc1604095857207ac25181d7035e107414984eb0129038e07182e105ca0bb432e88cd01d90bb607182e1032606bc20e82e503d6117c251859112160c0c1af42e181c6375c170819b1b8d0b867e682e085cb19746e740e382ce17ac07182e485a7059c071c31501c60b4a172c2e5032601ec02f42e5832600ec0c985eb0b4a00f42c8858115da17a2169c1d702b608fc125906e81c7128c0d7815b083a0a4c2e480e30ce50b0e31484ae85530d842ae409d8656027209ec59302790a763148502851317647b8426381b20b4a123c44905e902ee0a680ba810b0534042423f85261902112c06b1b1900b60a6802c84470f04014407d879201f210ec1a30511085e0a6802880d701ac01441938052064c10b8c510c52271210bc029032627140c984311399064e0c98217005210d210bc0090052001c10e8217044613fc6c38d8901ee364c83c8d8b082236445738ad8844703dc6c985df0902362210ec029000e085c10e81fd2081087610b80090052001c6c48d83043a362c2f28fa920f2364c10582231b0e363c4008d91018200dc5e642239b1e107420b803707ba36440b48bcc843b36241e4821d00fa00045a3421d8862362210bc029000e08c20f5c58d03d5080e2f3840a83fb0bc41ec41f3864600cc08141eb880212841bd41cb89e211220cdc8cd0891064e314802900120aa20bac26d10f904ce32e8e54821b0bc401f838881bf197465340459d5619747514029831200a2017c32508ca160a014c029005a1334014802d08920114017810d189e037c44987d518a50116017802d00890436016802f13a200bc0168029089219841618c5081bf00bc01689d1005e00b462580df005103ae1f387d681bf1684224407183fa339a024c661097100b611f802f005a012463f80711906037c63683c3006617145d240df805e012401685d500e3010c06f8c6c80930124016802f047e01c407589d7078600cc32f8c7d196217145d940eb807e00b41e18071809200bc2d380430cbe31f426e855319810126016829d005a0124038803f048d01c6254802d805e00b464289cf005e00b4075804900520c1403885a30bbe0c1c4c882170de204ca038c37d19160104641886500e212f464340718732124483683dd07c62e94644803518da07ac784402d805e038402484bd021a177c2d180eb047e0124014837d0de2064c016817500e21b120c9c0eb021a177c01786f10cc200fc63a8c3104de233465a85ad040220920bac5df02661b7411140718b460bb4038410d805e03840758305005e012401480410cc232dc6548419007e31d42d38175044a07cc0f58baa81d70c14017823f009200a40758c85021a273c0c986f103360e541cc8203190d066e6428c39190613dc7998c89056a01e438a83d28327064c63685a3006e2e9426c87b1153e3e5c6448a2d190d064e2ef85a300863e8c10e84c5190605ec0cd81cb006a321c0e6843d1749043664289cf191630e4642810d18da037c641874b0f721f0c79a870f0b4e1e4c55882630712322206fc03701be2e92086cc8b06fa010c64188650b4e12f43c98c87040212441b2879b006a0432075c02f01c2064c01780490bbe19841848c750b461bc415a853901161a4c0e683f303a203ac26484071969064e01780e1060a00bc02480290622064c3308ca902ea0e24131879283271984654817507120bac172819304c905d665b8cb507c612440ba8cb28623165c182802f0052198465b8cb51f2e32cc419803707322eac185c1d50dd50c16017823f08050b1e36e89928587142c16187e682eb16740ba423f847e00bc163858d060a40b44e742c7847e00bc64482c7060b402c64242c7939e16447c2855318d908fe805802f0cc208fc22580e0847f32d4163855318e904b61fa883681631bf411f8e60809300a402480b080b7016c5b84129860a3a0a024c12d005e0124014830b0252001425687590f0a11f41888597000a2c645868b2304de4222188c03f06210c2e017830b092601243ac8345005104b6024802f005201040964345800a12b2161c2a10cd2264a139c90d0f7106563308f4a8093012401480b1805e001458b404980520df40178049016219842958c3f161e3e5c2858c41122e402c6138c3b15a23e1c0ca4049805e) (ReplayFast.packedGroup 6 0xc0e27b80fe84e30ba413842fd87ce157a17ac45908750bc60058d0085db002c169c007194d0b0e005889884f3000c5964277800e326a0d1c58904ee068c0b14271854e09aa0f9c58f03e507ee2f1874883e70bfc4488fd283bb17844a141c18a8e3aaa09ac2ff03ce3f4a025c0d50096164c011866b0c52197c33085a51e6d012e09a900b0096070209ac04b026a002c5f74135809604d40e0800b1c7e151442a8e4a8383198438c41358096197c0058e548097164c0e0804b2016002c09a41c18382402c02541c18cc2235406a804b03e601740038a290016198467c8c9f1d96081c01c82711ace1ed403c8113093207ec0e0404b8096002c09a80070a8a197c01e8ca6826b198424e404b81aa0774003804b001604d2139c1a520f6251a09ac65f026a00e464e8c8f194e2ea46518a2903a61554652870f1e8104d602e813504e6302c6038893182109ce32f8279145209cc7538ea11d523a94160c1d307ce1f22139c273040e215475f84271d8109ce514827284f33b1416e8d011dae113452a85630a0d012e0ee800b04f2001c32f804b194e143c3a3878f052f1a141e942798072002c025c65f00ba09e45db8c0b178a301c60a82d90f1e28a42cc8c13181e081c259877b0f0225343ab804b069e1d9c27683dd07be0f841cf80ff05120c9c2a6427980ba0a5c6ac8cf11296044c754820704f10a5e02e894b04e6081c42a8cf70352044c13cc94d09da0702139c8551d850776330816f0cc201740ee8039001609c675e8ec9181a33e46b3826183a6141c2b189fc83bb0174005866107aa3af47518c0d0bb201e436e83e508fa04140ee860d06d63b2c0e6863d0f55029e053849884bf18040d289471e320ef438583130cce209a12dc1a506ae251a11cc51705fa0b7444e4135834a251c09a835683f71bcc19e4169820a3c2209ac1a5128e1a7442082390a3207ea06ac0d50006096c5b08b0316d6165409a862900b613545bb820704fe19ac09d8b7504e22dcc1f3816884b7164c00180d50cc2097c12d8b6320162d9a12dc261201619845848a2904b62e6413f866b040e2e5c09d8b8f07ce05a45ca42618cc22df4314800b16f5097e00581aa84b7002c5c241f38cbe19840f9413b875204ea125c401093d07762cf89930de2149c1c38487094903562c9805d0016077400180d516c22c0c5948b6d0c522dc434b866b2002081c1388b7514ae15da06ac661049618a4584866b01aa2e3a125cb07170a151442a8b8283bb002c00181ab00b618a45b641ab832a197c3148b8c8293423c60241058ae60e4203dc4c3066a11ea02ec05d00f6030e2c981ab020a3c447b38fe50185042e4a684c30292042c29841ab83da0a4c48b80c3118221aa082c91705a6041404e4149929a180c26185510f05030e24b82930ced02760eb891705a602740f7852c813b0a4c22182d280f7051402e805f013a075c1498007039a01ec06189d5029200f4011414980ba001c0a440c38cba19844e78039007a00c46ab8069180a13dc125407b80ba0a4c2c9800703ae01ec4ea81ab0ee203940618f7d05660b020d5c05d000e01ec0a4c9d502ce06ac14988c102b6075c2c9814908de232c19085990bfe0faa03dc05d00f506ae149815b03ae164c0ee81ab06b21592125cfb507ca09ca0f6c28d03da0592065c2df09f60fb202ec59300ba032a095c7671e560b0a02ec3930f0a075c169831900ba04aa0b7c00b0ab5032e0b780cb0d7e19ac0058007043b00f4640416f8196002c330866b0939032e065821d00161afc590812d800e039e01d8c80819705bc10e829302b6075c35f81670196008c26a900105da00c40038c8a819705bc10e80cb03ae073400586bf00be39fc7348e3101ce09840968e7c82df002c10e86bf02b60a4c0eb816702de008c80082ed00621b020b7c15b02f6075c0e682931c62001c1038c811e821dec0018f0116da05bc0728771052e034c06181391ef908760058661043a092c5908a291d95092e10e866104f2032c0eb81cd0526056c00586bf02ce096c125825f09aa393476480e70259097e33080310955096e10e8661001640041308eca84970c6c1768677004611f47658c0d11623fb210ec21d0cc2002c5908229800e00ec64f421d8d7e002c0eb815b0526032c330827905e2081c0bd81cd1e821dec780816f04be096c3bc87f70c22059c11481f101ce092c01180310439092e76485691d8d08a60e68229200216c46064229849607ec268834904522562178c66102ce3934011900105da00c457242ed849607ec18d8351201109e600586bf00be3a8c01182788197002c35f80cb1cee000c13840cb80161afc3308ebd0046032a0d3c1a712c90b6e276894c85a7125c30442c387ca0a8e3848fb484e3008c5b742618b1e28a210ec0070a9d07ae01b80228397079c0b0414985a20a8c7ee83ae825b0f8c09682610d5104b61008299029228ba073c15b033e0a4c10e85890b321a7431282ff01c71bd4159868c812f07340dd405f81ce017c013809701b2038c09681c701623f3438641c78cc20a72096cdbf0cc202c46d34129945239fa081c49b1215038e02f80270396025e0b382ca810b094c0d8405f81ce017a034c51f0251017e03480b100be001c01d89d480d302c4034807b80160dc2034c0b10cc23f34172405f810a025404b8523010a))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0b6815d001a078c805803b01e905b617580bc81eb003400f805d0cc2197c07a8c311a161064106888a8233039c03440cb86b63392006c14500ba007c0068ce506b6007c02e800d010b002c67b400d801a021400f80cb0c5201743308031000e30c2065c0cb010a007c32f859300ba002c6808a9104b62262065c085003e0514065802302d9032e00f805d0232032c00680850cbe007c02e819f0062002c6788cfb19fe190c61741b180ba0bc20cfc01f0b2601745148d01001200c461940cb828a032c0118085003e05b6314805d0cc209e206ac66102d9032e042900b01a900360a2800d0097008c0258084801b007c02e8119010a007c02e800d019505b632f8d0a801b003400f805d0016224c6784119801633f206ac01f00ba032e00585dc812f002c0ae4085828a017400f806900460efa034c01f00ba051424a401f812e021400f86290b2605145908068812f032c04b8031010a007c3148798819705b404bc01f028a008c06a4085810a067c00f81190196132c04b4119836204620cfc003028a007c1be80850b36164c01180d51df206ac08cc11902db051400f8023000605140038031162d046600f80850b360514011859301aa3be408c410787521be415f816c810b021402e8167020e00ac0cf81b18006051400f802306fa06aa0cfc145003e050601181198c520b92083c085028a007c011901301a9038e0f185931fb600fc0b2872304a60a3c1a6824504ce0be449f4085810a051400f802301c6000c314810681c7038c0428145003e008c00180350c520df433081ab172e0c445b384d510320b645cc84150c763752071c01f028a008c042804b8b26051402586291642000c0ca4085828a007c0118085006600d440c84150c52000c2c9814516e62dc45ba805b16c22cd434b820706c902160a2801f004618a42d28903028a03542f382e480570ae408c8084803f00ac00f800b000e00c464e40978dea10b2015c01f0056032c04b85990d3a038a065c71f0b26079c0e58165033e192a015c01f012e059c065802b010b164c042402b801600ac00f81b10016050400f80310386001c65141c39126152208cc5df0b261b7403c88c112c207c408c81a50c1a14bc147828b033a129409a85670dee0f4c36285790a2506c633080070062327a0a0c00b0056007c01a900b09de032c00f802b0016402c33082b91d8e3b2c76482070c7605041b68f530ffe20240e1870f0c5606e20a0c03108d102162ec86dd118225840f881410c0e0a2c042412d8b2604b20d2c5931222177c36e807903e2211430384890c4614141e941418b26176436e896103e22114303819d028104662ef8593023104b62ec86dd0f1e25840f8853b0c0d046636e88c112c207c4303828b0c9206c2065c255012f025c005802b0cbe0b4a04bc031003d00ae0058145003e00c42e0401f8016046400f81451cee00ac431804a80570514170401f803e032c08c886301cd007e06581190056176400f402b828a002c04b8e690196164c08c8a911cfe218c0a28e7d17f2164c71880d5040e251c0d28273031a09341ca802a819704b408c80cb071a039a065c0970016046409681db028a2fe474083e5071a051471880d5128e001c0e68c8101960c220edc1451d56197c734412d8016025c08c812d0b26076c0fd825b044f000c0d541db81ce04b60a28bf91cd23a0442a8ff88233002c1138c0b012e3a8402e812d028a012c11c81691d820fa420685e71d7e164c3308ebd007e24840d48ec3022618ec0018b8303b604642b588a2847304b4113800b0261089e1138239025a017404b800b028a198402581690582215401d816e8583164c6078c1114520f8c60983f700762ea2113c239025a017404b800b028a012c0b48c07044e3a9c0a28ea50096164c5148ea907ee00ec6474239812e04b400584a7028a198432f83d510aa3052096c145001604b40a2800b012e2fe473b8e6904723a042c980d503420b0403c847d1fda13b41e98927065e0c164488e6703e50b0600581451c6239ec04b8e691cee2fe41f28e7d05820c5c73f42c1828a08e474082558b2628a211cc3e5028a19743ab8e7882d3078c03c8169024f078c1a188891fae3c2204bc145012e002c12a8e76812f0b0404b800b00761984187400d80160b040068145156d025e0a2804b0b260034160800b060a092c235814500ba38c45fc8007000632045b680390f6a352c09384f7022608e403c80bd08fa0b5c3a18f4504da08ac2f9877f012d0c160a2804b1cf90b0618d800b201608a2073c14500950036073800b001a09568058af4801b039c330800b001a0954805814510c60f5212ac5930bd60034073800b04aa0f9c160842b20163b1c76583f7193d0b0601d800c84ab3034376849306f2117c2db840f08ea14d4337867f0cbe3be460a41a183421c72073c00d00160c1407381a51e321c2c1de866700760952073c00d0b26402c005814517f239dc1f38e791cf61974740812907ee039a006c1450096051406a814504be003418d85930cba0c840058e311cf639dc1608318864305140058bf886370514025900b028a1c5a18cc319004604a474043198d2e2de217bc65f182901961de81a5128e0bdc032802a843b051410e4313823225ca188c03316790c3e0a285c0844f0f9c11343098072352a182c1450e71) (ReplayFast.packedGroup 6 0x13dc3a587bf0f8608ac38780fd060606ec09781cd02122e840d68b1301ae0b8417f8c67151a028c0e88257033a064a170c869096e1324203410998be00140898b13021230a2168c27918c619840a28c5a859b09e4631804318b2073c2eb887885870b0c635804d05ae09e4631847f04e2424c1798c3715de13dc633835d1e4a2e841ee8096812709e463185990d3a0134156868d0cba31ac35e8092858741fc614428d851a0862160c29f0052002c13c42bd800a0af215fc24d095a2c5a15ecca70cbe320214fc00d04f20a6e32c84a884f30934635865f01a2316a126c629048a09e40148c5f049a402c503424d84f200a4122824d0a8a3182126c279005209143148c5f0792180c4a6875708fa13b41f18c67087209344d18c6484f3091413c900b18ba0a5413c82450a8a31843148c5f035a2c4c2c984c3129a28a42768fe11346185c63242798b26111412942738b4e052a133c1d30abd094e32c83c2849b091431488cd1fc1091600680270325058e0c78162848700f40c942399c2a00340138dc8843b05bc6ee421b8c520af40354207840e03ba10cc5d3060e0bfc14f85a3060e062c0bb41ad800a06b2106c92d0051079e2c781e6840f0b34168816281d3164c2fa864d0395035e1a5829b01d2035c42580d283ff2f7c0048ba083f700ec01441d59c1e07545ef41f3801a036207bc0f71b2505a60b48dec83cf062c44885ec83cb163c0a541e180d6360a0e3c00b038e076e00680270385071e00680270d4a05bc1e481c6838700ec0c940e3801a18a40c98dd30076038c6d141b384b20352071c66101c506c632e8de8835b000462f41a1801a36d40138eaa833f198406a4199801a37040138ed282df00346cd80271ca905b632f80d4826b2f9c4668be8805b04d410d802c826b04d40b78deb02da18a46f8859116421d3a0b7c13502da133c5aa80431bde00d45ed816f07ca07544ec85111be505be8098df482db04d46f6803b02d3002462d414180122f6c0188c5a826b053400c80430cc2048631480a91c29047631480b8803300640218117822e382208dc6611c29045e004803b18c102e633084708033046c00c80b9022e04743c38e04823b045c1558cdb04de047205cc0190172381480581168173045c4498e288033046c0908019017237ec3c381328173046c0908019026a0f741f281e517bd00662f3801911c610641e4814d2016198403c841703c211f466b8be304de00fc0be83bb07ba3cec39a83cc803302e420c80190cc237fc70e8399092241b41ee81e517c500662f3801881730f240a6803f04320e3420c8603129a11f427683d10f723d1c0a089a3006a0aac5ee8cd1022609bc05c41419c023fb401a8be4824304840a08dfb201604ca0a0ce0f07c604d63ab81338cc2382a090c5e70242238c80586611c3e3874091803517c5048e0ea82fc8243048480786611c3e37fc0918e1c824310642f38603129a11f427683d10f723c843fb81ff0242268c7868e248243380c70080350c761cbc5508bdc8237046c33081210266109420c865f1c0e388c1c68603129a06cc71341218cc214fc09081338cbe402c71141218cbe384c7038e2307c601ec2488e26823b00fc69a8035103a2fa208cc0791c25045e3308e2081eb03d406a8117004e002c099411781aa002c3478e4c81eb0354006819300760034073c00b1b35035606a80e3004e008431480f51e0a039a07ac0d501c60084013814081cf001c04240e3801a008431480d51b56038c06c83c681c7003406a802100461c3206ac4310041029e02f80f68113047404480c88143073c28e408982420bea010c00b0042022405080272066009c05382ed12c6013413682d710fa02ae0188c14814f19740b78963009a09b416b887d0aad02860068dbf1b4e19746e380d91b7a41fc4d782ad12c6091c66580ab0de2167c23f868d15de200c6e1408980161a3c2e0803d00161a3c73b854b10aa0082042c9cf13a901162c5800d12961122010c021008a001c0058c8e808b0084005900b000e327c0068193004e037a010c0a7004201140138084808b008405381b5001a36946d380b71b56045c2ef83c68043029c0108089004e002c0224097930e3c22044c00d012e008601e80a701aa00c401390930b22017c0da800d12c60ab4026803904da0a0416b8ff505f63f7c1b1832d0fda036c07784c90042022420a845905ea1264466837b07ba002c82f8a1b15023b02010c0a100421ca206ac59100be00341238a290016090a053d00b014d032e0d68256814f1a3c41c4097801636d2042c00b2065007e0d0859303ce399c09a400d801a00dc00f40718cc2283a034c3d3065e249a02ec1a10b260c12025c4dd0a160f4c342882a803f003402180e7003e051400686290b2619ac003803d033100ae78d86a70756029a00fc00d000e002c10e400d801a017400f81450196007c006805d01090036006801f00ba01a4314802b0b362a7c06a8069028a008c02e801f077d00ae0348629001a012c0b3805d003e00ac06a806902ce0174025800d00560514314801f00e101a602e801f001a012c0f88069128e0b0a034c06900ba007c0b3804b001a00ac32f81b080970514025805d02320034071816900d2007c04b40e3801a04641c6805d003e046400687a5051e164c0f1885100d205140b380e30f6a)) (q (ReplayFast.packedGroup 6 0x1f0c3d882a2823b084c3148e13068a0cd47038213023a07fa19ad00b0427388c10983351b29084e71182131c260024049803117d600ec6f481cf0cc2175c6fc434585862faa08ec0d902390cce1f287671e5617c442b411d823a384a109c3331c4507fe42a809c823b10c408e41ad80d606b2093d00b024d06963f78212825b0694096419589e20fba0a4c62103fd00ae2c8802a809301240a4405b832a016a1a1c02907110c262c9830880ff059c03f430386960c0a125c58d0495025620b80948513162c1444263801a098a10cc21904190cf6006809c866b19840a28df8823b04746fc4333886219846fc433180760cc2197c001065d0cc60c9809300020cc4021809c866305141e48023065f19845aa41e5886218a40f2432b80d63622194d00b16c5084e21c825a83bf402c6ed41658426077c0b2828f0426169c2174327800a09cc5be41df8b4e077a191c00d07ae009c6df43218dba3f4c4064307860e03a218dccb300022e52184c28f0c49077e0ef842e860b13dc28383e7150d0b2651482c885f708dc0148d2904b22004171cdfb05c600f450342c7858e380a171cdeb1bf6037c171803b1bb50b8e04e8dfb1b0e0b8c702874b0f861c3c02682d7009e0b960188bdc85c719747038d87058e380c2cf82ad12c61bc4401868c858f184c11b40a98c5202a46f840bb8792008c05d8b551be637dc8068912811300dc04442398d0219c20d8c3c90471042669581b1021108e604e82571bf60224669847f118e08e2044c09d006634ac27b808907b2079a044c035013a0b1c12b8dfb03ce08e414383dd1e4a11f403c8088858f0ca483e81e684af233412b42979a5606c470942578fca10141828e132016197470542398cba19847098ded012f09c4849809683c7095c2358029047234d406c8029177e0d841c4809d07760b5c1f28419062207340f18a811a4908e603c847d153e08e406c809d09ee3fb211cc07908fa2fa411c80d9013908e627b8419134616645f240d9807a037a014c4390051008600680211b2d00a6400829700520bec06c81b1001a009c4e5807e83630bec1718dec81b30364014830905f606c46f58df30082027411c8bdb02d300c40b44239873241b4040841909da0b1c6fb41b180520b9406cc02905f6009c122803b0362198403fc00d01b201fc11c41b1801a06c2014d02d0b1e00e40144317800a2d5a172c2e5062d0c6601c8192862f20042cb82e2862301e478481d7020901de02a81b900ee0c3e01c809285c7198470582978a1e1d1c2ec82970da102f605e83fb05c504ce0998dec8613176407680790dba126428486f30d850c162c685d914a605f42de828881db03b41fd84f102f90c0e1a483331fa10bf6306860708c2208217dc2f31ede176436e86d104671a1c362421187ca00760f38a99153611fc1088d8906d619743d58e130e6610fc179803f04da37745288233039a0074707421184220422133c3e704cd0be61118cce85eb00246f642ed813a035472542eb844203a2170ccd304de37b2148c03b0125095e2cf8a9e837703546f64071941e01c414841b181aa365a083c7b90f863cd4387815703760782079c09d06c211ac330865d1bb237a440082e080b311ac023859b00b207840d8809d01e6376c32e82eb1bd101660d8859b008e01646ed865d05f2041a02cc05916a6095c04e82ed0b360bd46f2865d05f32a7c6f442f5999a11fc57780391a4906c60df81b085db18a46f082ed1b060bc60a28fac85db0bb41988dda85db027402386291bc206c42cd82eb8e0a379408b851085c337946ed8de105c2349451c87b91e4215dc83f8ccc85c337844d781b085a318a470f8431208d0b363ba822e80c7018c79780be84af0004049411794560744824409d84ae385404e868f1bdd027604e82cd17c1027612b8e15013a011c12b8e150c5200b408b8dde84af0b4412b8d8a85a33c2c16882e085c71644144864f0179095e0a28f0a823700ec06f409da01637f2016c09d1b1618a470488130d1e00b204ed00b0c52382440981451bde06d42c98acd023633543c2809c823718a470480df0c520b8c70b805d02720acc11a402d9bde046c0118e091bde0b0c5f08fcb19aa095c32f8e1b0c062534287847d0352241c5398ddf1576261401642d185d6382416182d117c10bae218802285c7382417181a905cb00e406f42e39bfa3824301847d05ca291c17142e59c12074c171c2c317c10b8621888131c110b4632e8e1b055a258c026901104da0b5c43e8dde859b046c3148e090587002415fc031012503d607a8e14857b0af4704841f1c210af6211841b1c31095e2588dee83cf19846f641e5846e37fa0d6c02d033b11246c44161804e148a084c65d1c2503d61f18e1e81bf002404940d184b203d2051c16101a2067464f80a301bd034608480d1049a0afc15e81618c523e840b08028833b042405181150e6200a20b0c1450109042601485a703c903be3f680ee81af163c557889103ce0582051c5d90052163c50c4093812609e4631843110f1024e62f809318c20b4401b8193059a2e82049c27918c6198462d80d70146024c63240d784f2318c32e8c6b0cc2316c2cf86d705863172051c27918c61974635866118b60df429b80a280d301a402e40a398d2317c03a8c5904f2318c2d5804d05ae0bcc17182e9186e) (ReplayFast.packedGroup 6 0x329a096c021008a197c09840818062064a010c021008b0cdc14d402180420204025865f008a0472010c0810c5200d4010812d1b0a402c6f58135067a21540a04135807a0bd4049412d8446059412940818016020405fc04b115601ea040d00b029a088c09681351bd637cc1cc813f17b6002404980810f0204ac0614081839e012c8058deb023a013c05f86b11a4e0204020809c827f05341118135029a088c3148168826b012c1a5412d80960534111811d006a3eca07fc4df040d012e805804b0bb203fc3c4858f0dba0a1411c8a7e8097176407f87890b1e00a401a86dd0872012c096894d05fa07bc09a86c515663e741968234826b1b742c786f50cf622441458670825f018c6f540ff81fe233431482ab048d03fe097802701fe165c301894d0a8a11f42768fed013904be2cb802701fe00d46ed80291a520aac03c8cd108fa241c137810d8d1e37aa07fc10d004e165c07f8bdd006e027401a8ddb05ca0934466813f1c09043607f85970c52043207fc0ff032618a40cd837481ff00a42cb802701fe17ac314843900f2012c23e809d025e2f7c5f2813508320b6c4d1412f804e165c03c848911120aac347877707fe3c240e682c3023700d43148ddd1bda0b8450f40ff877600dc5df40c580622f6a031c00b00c6402c07f4063818a0cdc4a684ed0c0611f4031803d0062027420c89a31fda2f9207fc0c5066e253427684c3006a376c01c8d2905b200c45ee803d013a106400283d116ae1efc11580ff1e8a04bc2988cd0818b180c06283370236402c702411b8c06031419b894d09da11f406180311fda2fa2062c00d0892009c23e8063018a09bc32f8ef12016254475d40c5801a1124013865f092e3432031c063001a0312044c50d1cb9018e03181ad0112037c06c8031013a00d442a8bd8811306b406c81ad00c6027400480930062022442a8be8811306b404e8005006a046c05b80630b561064301847d15b201ec21c8088823700144278063035a037c32f811d0186223c21c8b5e81d700d40ef4063835a018c06f81c1018b046c22440638382112408d81ad006a077c80581c1089206b4702803117ba073c01e8039013a031420c844700c60b64137811d01d633441558e02838306b401a800d0382071c018803d0072097c04e8d291bb638145ee865f08320b6408e80eb0872380a0e3c00d01bd070680581ad001a0c5a0d6c727044506ae0c581ca834f0e6c1cc8b0a82cb169c1c240ab8c5202aa061c03d013901be006868f00de030c018829f02ca0bd2061c06f067a030c00688cd05521d5a037c06f0785030e037800d01860f0c04e40c3919a402c347800d01860c1c6f5865f03920472061c06f0186164c006868f201600d40d58339034d06ae6f58ddb19a22f7470182611a51069e805806f0b26003431481a7035600146fd8c071d4e356415081c083572d5c59b8b0516fe0a842a38b80834f402c01a86291c7e0014194406f84a601ba0a4cfed182101be01988cd001a402c314833d007209e40d582a900de0024707406f806a18a400481490aaa377403781a6835718a45038dfa82cb003412a834a82bb03546c240c38b2628a4061415581a238c2098c0350c5206ec71841198cbe0872086cdb50016361a085c0350c5239440058de4806b006400580350262006408c80270c52057400c80030262006408c8027021a0f2408581aa806b00d409881190032009c1134035823204c400c8027006a0554314865f109e3b4a0aac119026209bc00c8027021a18a40bf81550ed6197c80581a103fe3052098c10d0c521a3c8058e69006a21545fc411b804e01ea08cc01900161a3c00c800d021a06d43148da7038e138a086c01900161a3c31480431cee00640068dbd004e04c2084c00b034103ee0018019821203ec0b280188213164c07dc1fb00310226712825b16bd01b61618be28033046c00c405380660aa201fc4f10689006600c85a500a500660448043013a014c0368019007e0eec07d81e50cba1e6c08e8ef9021211fc57782d082132d6c40a408980da022432e81fd023903ee03680530cba080c08e40a996aa27646f940898086014c01d809300460cbc036c0530032010c04e843101510066029814d06620064021803b012600045ae81450045014e0368e0f0032382c0448cd30086027401a8bdf07ce014c01f8d2a80db04641518019008601b41ee80fb09e2043413a81ac81f700641a28e0a80db022466981190546095c5ef80191c160424029c043013a13dc08989810f721efc390822b00a603ec03682908233022466980191c16010c04e847f006a2f7c1f2821115e234aa00ec47f07c62bbc00e8d2a811300647058043013a0d546fd811907ca0f8c5ef80891c1d0466021809d05de34ac00c83551bf6046401a8bde8233382c4c087b909ee3fb423e811903aa362414981d7039a243208cce0b09ee3fb423e811883ab011c79a87211c1e075451b8157022209b406442ef86ae0bba08cc65d02310bbe00c8e0b0cc20bbc6f643578032382c14381e686ab006470581278162079a00cd00b023618a4021809d1bf600644498e0e8033046c314868f1bda049c4668018824f18a408d868f1bda010c01a812706950d4601882a885eb18a417a434b8cbe04721a2c65d02390cd65ef83e91c1d006600c819c854707946fd41ff87ca))) (q (q (ReplayFast.packedGroup 6 0x42604a830702120254074814501d61984734822107c611fc432863e82130514081801d01d600c408486611cf6320473f8865212904260a284f106e102560068094803b0084075800d02121c9c04e8e0b1bf6042c707801d19a60a0c0f3410b836213d427b82968213008400681090e4e382a084c103001a1c9c33081bb0346197408e827d04e20ada081c00d00763774010803b1c9a19840c48e3081d705140108593001a0f5c2f28f5b019a28646f640cd804219842d38e0a818b008419540b7818a00840b3808180760202055c021007602ac0b380b70102031601081f3018706cc1eb40b7804202ac0b3803b015b3af433082ec81570084055809d00d6164c01080ab015a0272055c0ab0042225403540ad84e601aa055c095012f3624010809b00763774705865d0426175c0e781d117be383c1fc80968137008409940958042382c0a281e68103393432e821c80f7096433083231c1500ee00c81db007601ec00c865d05a501ee0108229003101be00c8de280c71ebc132875b026d017e3c0876512620b3c027901b05760c0418f80cc80af00840a8806a80ab164c102404580421f3c03540358b2a017c00c84a3012a0812016c021097e086c1d2806b0b2a040c40c802100d611041af8ffb023e0a3406440178b2a07b400b847303163fbc18184c7055e036a010c021001600b40108245006a18a40228c7102da329a022c0070043011401680930012015c0108629008a383c02a80351bba074401680ad00c637b408d80ab1f9234aa031c0450c5200847078055006a184c6ee4057808a00b4031862900ae01bc6f681c9015501be022862900ae08246694057808a00b406f405580c600b40c9800d008a02dc016806f032500b603d800b0c5201ec016803502aa18a4016803500f6197c0b7402d80f600c431480d500ae009c01682f7001601ea016c02d20160202016c057005a01ec01380d50c520fa402a865f007a1d5c762408180f618a406a865f0211015e03d80d50cbe01ec006803100c6015c0e48bd680af402c03d802d001a018c02b8055039236ea02bd00b00f60354016800d0c5236d46e381f3007236f41dd812b0f021a8a016d00b00f6008400680570c52370c0188bd51b7200b401c8d1e80af008402b80450215015e02b807b01aa009c01880211791015e805807b004e0114010862902da3ae476b802d0072015a03dc03100f600e480580ea80f7402c018807b0d1e020203dc03100f60114062809b17ba2f340628045018600f401c82e70775026e086803100f6011406182db01350436018807b05b200e4086407b808a00d4314807b1bb904360228629177e34a402a8d2a81d7011401086291c1e2f9c701802d1a65020602280811bd50316031804500de02de0ee809c80df018c1e4806e810301145ed8055026101ee01080351bca376c02a8bd880c725342618063112e01ea031d00b008a0204031868f0261020605b825900c6008401a86290cbe03ac0408ed7008a130c01c8e1320c60b740068d0109e6091a040c0450c5202dc01e810d00c6197c4a6860309da11f4062860308fa25342768063004218a47078ea7029200340138080821b027419e8027036d031631480c51e4e0682062c6291e4e37ea05bc063004218a405b86a5048a093406280eb041601142a28e0d1c1e37ec15e8429013903ae01a8629008a0872062c0630c52011470840b780c602ae314865f008a329c0038e1280c7011403140899be6048c0624063806a018c05b800d01be402c0068089028a04ba031c0890156402c0868063001209e2055c0ab01120354031900b0cbe009c13b40aba01600d405580b7011200d400680451bb502ae04480ab029a088a055c00b01d5022605580890d1e011408c812d01aa2f6a096c0090016018c0494119806a002c5ec40bf81aa37da055c00900620b0204cc217012502260448055005a008404c8e951aa63a6c0208361184a124474340998312002c044805500421a3c6fa40898cbe011402a802d0042015c30184c3129a11f43a384ed0a1a3fb47724057804234cc1318d8080ab0fa4301847d06d61eac3998055005a00d402b83c92052053c0058089013231ec01c8d44813301bc1064089806a0c3c692405780160154016803500ae062404e80411a49015e016894d006a022402b850d09cd022601a81a90a160eb202bc0350a1e022202ac29503a60fa41b58aa90f5607dc783821f0e36015c52a903504821154355820f105e0cfc0048005013100b6022800b01560154023811d10aa151401640ab801601540558045023902ae004824d007a00d41b0802101563964723875681570024126800b07d21d5c02280c280ab1a3c23580ab05be02fc0e983e914aa1e043bc83410ece1fdc02a80571e2620c41b3836b0bf214841cb84830fb2057c00489bc817f02ac010865f01aa01146fa40ab8cbe00d405582231f2102ae01a800d008a3762025c04b03ea0c342e5404b8692412a010c68f009618a40108045026202ac0068424815700840228131006a18a408c8021008a04c4805804b0c52129c31480bf00420114098804b09c6008402281310c0611f44a684ed009600d431480ab1fda04b432f81991d8a05fc02082dd0e0104b609886291c26065c24b82e0815700840228131009618a421286290096008409680070156) (ReplayFast.packedGroup 6 0xec025c431001d00ee01d80158042006400a8de7009e003c025809d1bc217ac0a686610cba376408e804d12c626bc16b826d1a4a1d2c0048107013200c408b404b804200640098ddb1bc205340158344802b008400c8de1002600fc6ed4013802600640258bd9002a013e01080191bc219842188dd88097184c008804b03a2004c3308bdb03d600dc04e83e3111e02a2025c021002605345f186131be200440f5812120f22d7471085751c3a06fc05c401b97c60056161800e8027011c2f580130096006c04e80150c22169444782cd01750056010801900b1004e0108019002637843308dd92006004c00c805f001e0fa40a6854115821e7431c839507322324037401387d2053400c8541002a07dc783821f0e3628dc0dc804f206a17e410086ab0c72047403d879d041e20bc19f801280f70b5c136825d04d20a6405f4015829a00642a0807b0029017e00c805f1bcd01ee3fe870f0ff60d041f4814d0f560dac23e80190a821d840ab826d009e1a2451b82d7022202cc13480c9199d00563b0815702a60aec1f487ab06ce17e400a80f880bf008400c8de120f203ca02cc0f31bc1012e02580210022003c1f48611029a08bc3b38f2b00c20d9c1b5814f072a11f404e8041023a197470e869d05aa166446288c90ade0a9c30c404b8042003c1f486110032045c0a68de10cba0474020809d09221444037401b80420d8400c81170036378402c804b0689006e1be801b07d2082c33c80c102e202843f4818d0f021de411e84530ece3cd41b5815709a60aec0c383a2809707cc00c90791bca376c6f3806f17b218ec806830a808300840f9806b001e007449d8019008237946f3806f0c760e64185803717b101060f98019002200dc020401d8042003c015806b03e637fc33082e30039010608b85d6805f00841638dfe805707cc00c859109e200bc2b88041009600aa020c5910cd60102028c2810c1d010601081f300d613c42c8819d00a2017c849827104f6183c17f402b804213c403581f300560674010802b00d60144010806b03e600640178037022e15c4015800f06a607e4278859100be0104058812500f6175c6f28de717b2333404f806e80f7008403581f3003900ae0108571006e07cc00c802f03f213c4035803d00563c6c03a80a50195017e0f980191bb219ac008405183e60964008805e8097201408783f106ed00be01b84f10dba00bc028832506de1944025401d803a0104687405f804200647d7403b86fa184c008c00f002200ea028c3f5008202b48268f088077027400ec009003700f404c40118042053400783c9002237c451082c300122f8c04c81cf00720eec22389fd04de1e0466b8333018e37fa008c6610022003c5ed800900620262008c00f00220534330865d1bd6047427880bf0012001404c8b550072349c06381950e9613dc17c80890f7e044c6fa822b01fa0b5c0564011839e0f940048661151e2a4c19980050eca1e0402f815302ae013c80d849103060604180831f0285003e010800f05ae00740358081007637747058661009a06ea007c021003a0204062806b001e37ec04b8095007637740e7804f0e020044055809d16b2006c0c283351ef63832008c021003a01ac04b8095007602046ee80c5009e1e043b3800f1bf6382c1f283b11e7d003e010801d00d60204705834500420074040806b1c16026c010801d010203140358097012a00ec6ee81cf1c160044707802900f202b4695847d05ae044c027878106820d1c1a78051016a3d1400784f701562d62008c021003a0204062806b012e025401d8ddd039e382c03d81bb016e0b5c179804f020234ac3c0830502260d04055805100222d6203dc021003a01ac03d40b78042007404080c500d613c47088097012a00ec6ee81cf037609a4135826d059e1d943b08f2b1e0e087c4b280b71c1a15c404e83e70cad02de42c863b07ce17dc04e86cf0bca08cc25a40ad804213c41a186dd017a00ba040c021003a00ec05b80210101025e0108097003a00ec05680b79b36067c6df40ad8042025c040c0270186008400e806b0101026e0938cd2812f008400e806b012e382c0858e0f00420074035803b1bba0314309809a812f0084056801d00d60274010801d00d6025a056c021003a01ac01d80b701590256010803b17de00740358bdf01aa2f4401382f6803b008400e810301d6003404a8661028a39dc6f683d717f2164c0d68e7b019a00a473e83e7025200e40788c80819b008400680950cc205146f685a707ae352c0668a9f1cf9033607580950cc2051473b84f70b2600346f685a702962db40d68e7b003a2fe408183050e4a338c01a8e68812b00840068e0b210600840068e0b0b2639e41eb80cd02962e1404a81090002327a084c0211ace00ec0068e0b035a3b1c73c801d181a03ac75e8103044224b4765808d1d921e441a18f9d062102360e983e7011a1a8a04ac021001a39e40668e0b0b26052c5c280010072327a00ec021003a025408482eb193d0426010801d012a000444a8b84803b00740758661028a39da00ec1450212007433080951cfa3e345b64109812a198400082eb1901007600e81450212043457e8119847e10740d7831509d20ff41e2410d8212051404a801d021a19847348e7b1cfe338c1f1815b03ae05ec0c781cd073a1b52086c3070129)) (q (ReplayFast.packedGroup 6 0x842d3802d112a0c243708f5b0d2a1a7c09e847d094a149c0028025001e010c0d34005802a1a541b480050f56003c783886d037a19f4363400586d21ea43d581c51e0e16e400280368087010c1998853000a1e043f983810b7200da021c01500420a940c6857c807b00840f786e5070a04f408284630ac23ddc40b4037802a2c2c4b28b9c805b00dc01e802d014500f611080d6806f076402186610322014401e8037002a169c3c9802500ae08041ce8053031a2dd40008c8880a72c0c0008ba480a3169c3c98025056a080400787e11f2606441ce800f002a075c14981cd03721e043bc87670b6200241b383e312ce0bac60040438f26010c0c880510b260084100803700662abc0f681ab042a07a4072805500b2014c5cb800119690166010831a80ab00840678ca880a7008400a802d163e30fc2d987a3131900b6004802c80a300841008043006e06447478e8d1d060f8c2c98aaf03da086410a8e91154a3212021c5a70f26009415a87e1001e005c100859303ae01540e6847d008600f47ba9068808700540dc87810ece0dac00280428077004c00c803b005a00842c983268077004c00c8661031200ec44a8b6a803300640098021001a37fc0a28236805300345ed8b5500020afa00cc0210026003400c821300520cf42f28fa7001e003406c40298042004c00c8051001a084c0a280530052104c3308d2709ee3fb45ed81f109f9014e0098019028a0144006805300b219846678d27138e37d202cc00d0cc2333c6fa857707c61eac3998b3f001e40a41874053802600640a2805100b2005c00a800d00a600cc3308df517b6074c1498055121a11f43bc8f0d10a61b4c03b4059804200540098019028a0144006821303ae0a4c0e686611a4e37d451c83e30f721f0c3fb870f0c5a17e40dc86cf0c72080446582991be6216405f4051804200341098051028a0084006809d00b20f7407a83e51e1207c45f140598042003404e80590f56017c03e900115ce2d7470f83cd109a1ee41288e1c80bf003c010800d013a01643d5800516ba01840d28e1c80b3008400a800d1e0e1ccc1e783cd09da1054573800f0eaa38842cf85df0de224e431b82d70e0d0146010800d0426179401e80931f4e0072025ca21001d00660108013001a197400c402f8042003400cc65f028a37c2009c319004201ac00c80131b0e343c025802f04860272017c015004201ac0ae8021044a01ac01782308097008400a8013044a01ac00c815d1b0e3644121809d09ee28e457787bf08fa13fc11583d9050e0b5c07e81110191006601080130cc20892009c019002a0354025829d002501361c580d480970054010851501a900660cf8014802f06d400ac015002e0064020c00b0095005e00a80170032003402081c2808700845cb83e3171d01060108019004e016c02180230025005e07d8015802e003c0028015028a0104822804c802b014400a903b009901460108015002e03440f040418042005c00a804101ce0782020c04d0cc222540068040802f0144006804d0cc2010400b836100490146010801503c2064c01e8d9d00062d24218807c809b008400a8d9f001a37842c9827300422d9c00b80151b3e00346f0836100770014016c025001d005e010802d002a367c0068de11c86005c01d803500c6003a01dc021005a00ec2bf4017804200b400a8d9f001a378401d8017009a148c2d385f501d21bd415880ef0e550136010802d002a05146cf4017804200b400a8d9f001a378472181ad002e046201dc021002a00b46cf8e430b2a00341398de0805b00b400a8d99001a376c33081891c5d00b62c8803b009a169c01d802d00a201140a2904480a3013401d402d805a00aa01dc021005a005416480dc805b008400a802d03c200ec6d0865d1452038a016c02d0099013e03180178b52005c01a402d804216a40a285810a463d8c25a808700c61bcc016404d801a0bc2020c1451bb100ee0108015014e0782015c005001d0056015804b00420052015c021029a01ac0b08010803b00240074015829a01ac00580108027002c0074011804200540098019029a00746f08df10022048456d80210cd602e200ec65d002a004c823811d002a00744008010803b005400c8fac802b010400e809d005600ec00a811c808310c400780df00820074015814d009e01341dd404f80420104015801d013a197408e807908fa0d0c16b80b109ee00c400c896304da013c666874317b1013e0108431001e258c13682ad000a01042c6802b0cba047413880510dba05ac00e834305ae01e42ec803108b621f40e68b010c1a181c0a38a88809b00a41a24041802600646f28431001e002404c8031009a258c5f382d702e9007601b84310056053400e865d023a1404020401d8862003c015814d0cba04740f1801c80771974015c02100323784218800f05862f8c0e785d6802b0054015814d002600bc83f8cd8805f00841e48029077613dc02883430b161b7403c82e902d611f479283dd005d00ae1e4814d08fe00ac007800901320144849827105fe26bc1dd84f71e4a0f741a8802f9e12093c144402b9002004c16840158042004c701814d05f637fa009c02b002a17ac009802e8057013c02c814d0cba0474015809d09e200ec0078015074e02ea02cc0210076003c0a6804f1be2048401580b8809f) (q (ReplayFast.packedGroup 5 0x4e3308008802300140138000801b01040024009800a035400a4005800a0044000400584460534000c0150042005c016801b00320014009802b067a00340128661003a084c0a28bdb1be602fc000800f006a00cc6fa800900ba092c03480ed012604e4159885b01b500060108015000a004c00d8661003200340a282cb199e005c5ed8025042600ac19e8595058a20045aa8df500020c1404980391a4d005e00d8019000a004c2ca8047002e003c1628661028a00a200bc01b00320014009800d0b2a005c5148344802f005c00a837d000a006400982b9005a006c015833d001a19840a28df31bea02fc01a863b083200c400f809300ea02441a6820b062500b6017802d001e006c00c81450cc200d2017c017005e0064002803104bd00d600c800500260034438402f803200340028013012600b403288a8805b00842cc801b00320014009800d0cba084c19d87050275006e002802d0476008400c800d000a004c00d8017004200640028013005a011c12f823b009500b600c8145004200140098019001a38740178e1f005a003c015833d0b2a37c432f821314523884036803384ce0052017c021002a00640068005002600b4007802b067a165401780391a5e00cc6f88a2105b202e4514878f02fa38841ee8419150207341904033828a0062017c019001a0014009802d01be003a016c00500260064006802f04fe00b2017c019001a00140098595005e28a4016402f8042005400c800d000a004c70f8e1d00560cf4710863b005e01cc2288fab083e1fc2017c0150042006400680050026387c70e802b067a024c01c87511a5e02342188df0805700140098019001a1654015866b005b009408e402b801e0064006800500260362012c0050032004c32e802e80330054010801901aa0094330807e804b0054010804d0033008400282250026006407b801d802600fa00cc021002a089400280130cc202c40ae4013804201ac0098fd50be60a3c0c58595089e00642d3802c802700840358013009e003a009c5a700120084022801900d617d415a801d02ee05e4009808301a5007600b802100d60ad400e8145014600940bc822d10be0212012c0170e8a05ca00ec02100d600740ac8264803b0084035859502c61ecc00c85f5002600cc018808a80330084035841d0946075c149803500ce0322009c75b09ca023a002c005056a0062002c005002600640128a7f112a003c00e80370056288a01bc021022900b61a4872b01fe0c72002c03b002600642fa8031056a211c53f9077004200542d38179040205dc0bd8353106a2254016803d000a01c4024805b074206340108248800b) (ReplayFast.packedGroup 1 0xa00240008021000e004c00180ae800f00140068009004200440058007001e16940118f2d01c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32379 : (runProg 6 (evenMask 217) (s32379,get4 s32379 0) p32379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h75 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u11 := (R u75 Z512 75)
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s32379 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3820,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1148,Z5872,Z1148,Z1148⟩,⟨Z1967,Z6987,Z1967,Z1967⟩,⟨Z2776,Z7591,Z2776,Z2776⟩⟩,⟨⟨Z336,Z5091,Z336,Z336⟩,⟨(R u122 Z1340 122),Z6368,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2151,Z7119,Z2151,Z2151⟩,⟨(R u123 Z3034 123),Z7704,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u69 Z646 69),Z5333,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1520 32),Z6718,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z7264,Z2328,Z2328⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1002,Z5577,Z1002,Z1002⟩,⟨(R u3 Z1772 3),Z6847,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7482,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3524⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1191,Z6062,Z1191,Z1191⟩,⟨Z1994,Z7021,Z1994,Z1994⟩,⟨Z2815,Z7614,Z2815,Z2815⟩⟩,⟨⟨Z386,Z5160,Z386,Z386⟩,⟨(R u123 Z1395 123),Z6424,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2180,Z7139,Z2180,Z2180⟩,⟨(R u122 Z3092 122),Z7733,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z714,Z5413,Z714,Z714⟩,⟨(R u32 Z1578 32),Z6742,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z7407,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3372⟩,⟨⟨Z1029,Z5697,Z1029,Z1029⟩,⟨Z1834,Z6888,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7508,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4767,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1221 32),Z6140,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z7076,Z2027,Z2027⟩,⟨Z2865,Z7644,Z2865,Z2865⟩⟩,⟨⟨Z504,Z5208,Z504,Z504⟩,⟨(R u32 Z1432 32),Z6500,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2230 75),Z7166,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3151,Z7771,Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5463,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z6788,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z7428,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3437⟩,⟨⟨(R u69 Z1071 69),Z5773,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨Z1865,Z6934,Z1865,Z1865⟩,⟨Z2670,Z7533,Z2670,Z2670⟩,Z3668⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4875,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6304,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z7099,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7668,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R Z590 u11 11),Z5287,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1489,Z6600,Z1489,Z1489⟩,⟨(R u112 Z2279 112),Z7231,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u122 Z3191 122),Z7802,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5534,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7448,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3491⟩,⟨⟨Z1127,Z5826,Z1127,Z1127⟩,⟨Z1929,Z6963,Z1929,Z1929⟩,⟨(R u113 Z2719 113),Z7571,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3825,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1162,Z5992,Z1162,Z1162⟩,⟨Z1971,Z6994,Z1971,Z1971⟩,⟨Z2783,Z7597,Z2783,Z2783⟩⟩,⟨⟨(R Z351 u67 67),Z5108,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1347,Z6384,Z1347,Z1347⟩,⟨(R u122 Z2165 122),Z7123,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 Z3044 123),Z7708,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u69 Z658 69),Z5361,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u32 Z1535 32),Z6724,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,Z7274,Z2337,Z2337⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1015,Z5583,Z1015,Z1015⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z7492,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3874,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1196,Z6076,Z1196,Z1196⟩,⟨Z2009,Z7040,Z2009,Z2009⟩,⟨Z2827,Z7623,Z2827,Z2827⟩⟩,⟨⟨Z404,Z5167,Z404,Z404⟩,⟨(R u75 Z1400 75),Z6448,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2200,Z7145,Z2200,Z2200⟩,⟨Z3109,Z7737,Z3109,Z3109⟩⟩,⟨⟨Z720,Z5422,Z720,Z720⟩,⟨(R u96 Z1599 96),Z6753,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z7413,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨Z1036,Z5707,Z1036,Z1036⟩,⟨Z1847,Z6892,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7514,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩,⟨⟨⟨Z261,Z4812,Z261,Z261⟩,⟨(R u96 Z1236 96),Z6148,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z7084,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,Z7648,Z2870,Z2870⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5230,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z6532,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 (R u75 Z2234 75) 123),Z7204,(R u123 (R u75 Z2234 75) 123),(R u123 (R u75 Z2234 75) 123)⟩,⟨Z3155,Z7777,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5477,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z6794,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z7434,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3449⟩,⟨⟨(R u69 Z1088 69),Z5787,(R u69 Z1088 69),(R u69 Z1088 69)⟩,⟨Z1871,Z6941,Z1871,Z1871⟩,⟨Z2674,Z7539,Z2674,Z2674⟩,Z3677⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4903,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6312,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z7103,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2989 122),Z7688,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u75 Z599 75),Z5292,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1505,Z6628,Z1505,Z1505⟩,⟨(R u112 Z2286 112),Z7242,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7822,Z3211,Z3211⟩⟩,⟨⟨Z941,Z5541,Z941,Z941⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6823,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7455,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3498⟩,⟨⟨Z1134,Z5831,Z1134,Z1134⟩,⟨Z1943,Z6967,Z1943,Z1943⟩,⟨Z2731,Z7577,Z2731,Z2731⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3830,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1173,Z6016,Z1173,Z1173⟩,⟨Z1975,Z7004,Z1975,Z1975⟩,⟨Z2787,Z7601,Z2787,Z2787⟩⟩,⟨⟨Z357,Z5114,Z357,Z357⟩,⟨(R u122 Z1352 122),Z6406,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2169,Z7129,Z2169,Z2169⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7714,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z671,Z5386,Z671,Z671⟩,⟨(R u96 Z1549 96),Z6734,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z7399,Z2342,Z2342⟩,Z3322⟩,⟨⟨Z1019,Z5649,Z1019,Z1019⟩,⟨(R (R Z1815 u67 67) u97 97),Z6857,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7496,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3572⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3878,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1200,Z6100,Z1200,Z1200⟩,⟨Z2016,Z7046,Z2016,Z2016⟩,⟨Z2835,Z7634,Z2835,Z2835⟩⟩,⟨⟨Z472,Z5177,Z472,Z472⟩,⟨(R u123 Z1404 123),Z6464,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u75 Z2219 75),Z7151,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u57 Z3124 57),Z7749,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z745 u11 11),Z5429,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1603 96),Z6780,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z7417,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨Z1040,Z5724,Z1040,Z1040⟩,⟨Z1852,Z6897,Z1852,Z1852⟩,⟨Z2647,Z7518,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4822,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z6196,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z7088,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2879,Z7655,Z2879,Z2879⟩⟩,⟨⟨(R u75 Z557 75),Z5250,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1456 96),Z6552,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z7217,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3168,Z7783,Z3168,Z3168⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5487,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6805,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z7438,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3456⟩,⟨⟨Z1102,Z5794,Z1102,Z1102⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6950,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2678,Z7548,Z2678,Z2678⟩,Z3703⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5056,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1324,Z6327,Z1324,Z1324⟩,⟨(R (R Z2105 u9 9) u33 33),Z7109,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7692,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z618,Z5302,Z618,Z618⟩,⟨Z1510,Z6652,Z1510,Z1510⟩,⟨Z2304,Z7248,Z2304,Z2304⟩,⟨(R u123 Z3248 123),Z7839,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5561,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1752,Z6832,Z1752,Z1752⟩,⟨(R u112 Z2479 112),Z7461,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3510⟩,⟨⟨Z1140,Z5841,Z1140,Z1140⟩,⟨Z1951,Z6974,Z1951,Z1951⟩,⟨Z2750,Z7581,Z2750,Z2750⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨Z1185,Z6048,Z1185,Z1185⟩,⟨Z1989,Z7012,Z1989,Z1989⟩,⟨Z2807,Z7608,Z2807,Z2807⟩⟩,⟨⟨Z378,Z5137,Z378,Z378⟩,⟨(R (R Z1385 u11 11) u59 59),Z6413,(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,⟨(R u122 Z2176 122),Z7133,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3077 u59 59),Z7722,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z695,Z5395,Z695,Z695⟩,⟨(R u96 Z1559 96),Z6738,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z7403,Z2347,Z2347⟩,Z3333⟩,⟨⟨Z1024,Z5685,Z1024,Z1024⟩,⟨Z1821,Z6865,Z1821,Z1821⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7502,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3613⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3883,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1215 32),Z6124,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,Z7071,Z2022,Z2022⟩,⟨Z2840,Z7638,Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5189,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z6480,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,Z7157,Z2226,Z2226⟩,⟨Z3141,Z7762,Z3141,Z3141⟩⟩,⟨⟨(R u75 Z767 75),Z5455,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1607 96),Z6784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z7423,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3418⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5745,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1857,Z6910,Z1857,Z1857⟩,⟨(R (R Z2652 u50 50) u51 51),Z7526,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3661⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4851,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1254,Z6220,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z7095,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2891,Z7662,Z2891,Z2891⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5263,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1483,Z6576,Z1483,Z1483⟩,⟨(R u48 Z2261 48),Z7222,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,Z7793,Z3182,Z3182⟩⟩,⟨⟨Z920,Z5510,Z920,Z920⟩,⟨(R u96 Z1654 96),Z6809,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7444,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3465⟩,⟨⟨Z1121,Z5810,Z1121,Z1121⟩,⟨(R u69 Z1912 69),Z6959,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R u113 Z2712 113),Z7567,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3715⟩⟩,⟨⟨⟨Z320,Z5071,Z320,Z320⟩,⟨Z1336,Z6348,Z1336,Z1336⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7113,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 Z2998 122),Z7698,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z634,Z5313,Z634,Z634⟩,⟨Z1515,Z6676,Z1515,Z1515⟩,⟨Z2314,Z7258,Z2314,Z2314⟩,Z3261⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5570,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6838,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z7470,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3517⟩,⟨⟨Z1144,Z5862,Z1144,Z1144⟩,⟨Z1960,Z6983,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),Z7587,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3821,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1151,Z5934,Z1151,Z1151⟩,⟨Z1968,Z6988,Z1968,Z1968⟩,⟨Z2780,Z7592,Z2780,Z2780⟩⟩,⟨⟨(R u69 Z340 69),Z5098,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨Z1341,Z6372,Z1341,Z1341⟩,⟨(R Z2159 u58 58),Z7120,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3035 123),Z7705,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u69 Z652 69),Z5336,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u32 Z1523 32),Z6720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,Z7265,Z2331,Z2331⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1004,Z5580,Z1004,Z1004⟩,⟨(R (R Z1786 u33 33) u51 51),Z6848,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2549 113),Z7489,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨Z1192,Z6064,Z1192,Z1192⟩,⟨Z1996,Z7022,Z1996,Z1996⟩,⟨Z2818,Z7617,Z2818,Z2818⟩⟩,⟨⟨Z391,Z5161,Z391,Z391⟩,⟨(R u123 (R u75 Z1396 75) 123),Z6428,(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,⟨(R u122 Z2182 122),Z7140,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3093 122),Z7734,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z716,Z5414,Z716,Z716⟩,⟨(R u32 Z1579 32),Z6743,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z7410,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨Z1030,Z5701,Z1030,Z1030⟩,⟨Z1843,Z6889,Z1843,Z1843⟩,⟨(R u113 Z2614 113),Z7511,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4775,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u96 Z1229 96),Z6141,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z7081,Z2028,Z2028⟩,⟨Z2866,Z7645,Z2866,Z2866⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5211,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z6512,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 (R u75 Z2231 75) 123),Z7194,(R u123 (R u75 Z2231 75) 123),(R u123 (R u75 Z2231 75) 123)⟩,⟨(R Z3152 u121 121),Z7772,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5472,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1635 32),Z6789,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2408 48),Z7429,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3441⟩,⟨⟨(R u69 Z1076 69),Z5777,(R u69 Z1076 69),(R u69 Z1076 69)⟩,⟨Z1866,Z6935,Z1866,Z1866⟩,⟨Z2671,Z7534,Z2671,Z2671⟩,Z3670⟩⟩,⟨⟨⟨Z287,Z4878,Z287,Z287⟩,⟨Z1281,Z6305,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z7100,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2986 122),Z7669,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z591,Z5288,Z591,Z591⟩,⟨Z1499,Z6608,Z1499,Z1499⟩,⟨(R u112 Z2280 112),Z7239,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,Z7803,Z3193,Z3193⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5537,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1723,Z6819,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z7449,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3493⟩,⟨⟨Z1128,Z5827,Z1128,Z1128⟩,⟨Z1930,Z6964,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z7572,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3826,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1164,Z5996,Z1164,Z1164⟩,⟨Z1972,Z7001,Z1972,Z1972⟩,⟨Z2784,Z7598,Z2784,Z2784⟩⟩,⟨⟨Z353,Z5109,Z353,Z353⟩,⟨(R u122 Z1348 122),Z6388,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2166,Z7124,Z2166,Z2166⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7711,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u69 Z659 69),Z5362,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1546 96),Z6725,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,Z7277,Z2338,Z2338⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1016,Z5586,Z1016,Z1016⟩,⟨(R Z1812 u97 97),Z6852,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7493,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3875,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1197,Z6080,Z1197,Z1197⟩,⟨Z2010,Z7042,Z2010,Z2010⟩,⟨Z2832,Z7626,Z2832,Z2832⟩⟩,⟨⟨Z405,Z5168,Z405,Z405⟩,⟨(R u123 Z1401 123),Z6452,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R (R Z2214 u11 11) u59 59),Z7146,(R (R Z2214 u11 11) u59 59),(R (R Z2214 u11 11) u59 59)⟩,⟨(R u57 Z3112 57),Z7740,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z721,Z5423,Z721,Z721⟩,⟨(R u96 Z1600 96),Z6755,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z7414,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨Z1037,Z5720,Z1037,Z1037⟩,⟨Z1848,Z6894,Z1848,Z1848⟩,⟨Z2628,Z7515,Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨Z262,Z4817,Z262,Z262⟩,⟨(R u96 Z1238 96),Z6152,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z7085,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2873,Z7652,Z2873,Z2873⟩⟩,⟨⟨(R u75 Z544 75),Z5231,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1450 96),Z6536,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 (R u75 Z2235 75) 123),Z7206,(R u123 (R u75 Z2235 75) 123),(R u123 (R u75 Z2235 75) 123)⟩,⟨(R Z3156 u121 121),Z7778,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5480,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z6795,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z7435,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3451⟩,⟨⟨(R Z1090 u81 81),Z5788,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1873,Z6945,Z1873,Z1873⟩,⟨Z2675,Z7545,Z2675,Z2675⟩,Z3684⟩⟩,⟨⟨⟨Z300,Z5001,Z300,Z300⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6320,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2083,Z7106,Z2083,Z2083⟩,⟨(R u122 Z2990 122),Z7689,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u75 Z600 75),Z5296,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1507,Z6632,Z1507,Z1507⟩,⟨(R u112 Z2287 112),Z7243,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3234 u59 59),Z7823,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u3 Z942 3),Z5551,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6829,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7456,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3500⟩,⟨⟨Z1137,Z5833,Z1137,Z1137⟩,⟨Z1946,Z6970,Z1946,Z1946⟩,⟨Z2734,Z7578,Z2734,Z2734⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3831,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1175,Z6032,Z1175,Z1175⟩,⟨Z1976,Z7005,Z1976,Z1976⟩,⟨Z2795,Z7604,Z2795,Z2795⟩⟩,⟨⟨Z359,Z5131,Z359,Z359⟩,⟨(R u122 Z1353 122),Z6407,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2170 122),Z7130,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7717,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z676,Z5389,Z676,Z676⟩,⟨(R u96 Z1556 96),Z6735,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z7400,Z2343,Z2343⟩,Z3326⟩,⟨⟨Z1021,Z5671,Z1021,Z1021⟩,⟨(R (R Z1817 u67 67) u97 97),Z6859,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7497,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3575⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3880,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1206 32),Z6112,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z7052,Z2019,Z2019⟩,⟨Z2837,Z7635,Z2837,Z2837⟩⟩,⟨⟨Z478,Z5179,Z478,Z478⟩,⟨(R u123 (R u75 Z1405 75) 123),Z6468,(R u123 (R u75 Z1405 75) 123),(R u123 (R u75 Z1405 75) 123)⟩,⟨(R u123 Z2223 123),Z7152,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3133,Z7750,Z3133,Z3133⟩⟩,⟨⟨(R Z747 u11 11),Z5430,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1604 96),Z6781,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z7418,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3412⟩,⟨⟨Z1041,Z5727,Z1041,Z1041⟩,⟨Z1853,Z6900,Z1853,Z1853⟩,⟨Z2648,Z7521,Z2648,Z2648⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4825,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z6208,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z7090,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2887,Z7656,Z2887,Z2887⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5251,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1457 96),Z6556,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z7218,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u58 58),Z7786,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5501,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z6806,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z7439,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩,⟨⟨Z1105,Z5795,Z1105,Z1105⟩,⟨Z1899,Z6952,Z1899,Z1899⟩,⟨Z2679,Z7551,Z2679,Z2679⟩,Z3704⟩⟩,⟨⟨⟨Z308,Z5061,Z308,Z308⟩,⟨(R Z1329 u58 58),Z6328,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2110,Z7110,Z2110,Z2110⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7693,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z621,Z5308,Z621,Z621⟩,⟨Z1511,Z6656,Z1511,Z1511⟩,⟨Z2310,Z7249,Z2310,Z2310⟩,(R u123 Z3249 123)⟩,⟨⟨(R Z984 u81 81),Z5562,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1759 u97 97),Z6833,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),Z7462,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3512⟩,⟨⟨Z1141,Z5849,Z1141,Z1141⟩,⟨Z1953,Z6975,Z1953,Z1953⟩,⟨Z2754,Z7582,Z2754,Z2754⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨Z1186,Z6052,Z1186,Z1186⟩,⟨Z1990,Z7016,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),Z7611,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z379,Z5139,Z379,Z379⟩,⟨(R u75 Z1389 75),Z6415,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2177,Z7136,Z2177,Z2177⟩,⟨(R Z3078 u58 58),Z7723,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z697,Z5396,Z697,Z697⟩,⟨(R u96 Z1560 96),Z6739,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z7404,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3335⟩,⟨⟨Z1025,Z5686,Z1025,Z1025⟩,⟨Z1822,Z6868,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7503,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3885,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u32 Z1216 32),Z6128,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z7072,Z2024,Z2024⟩,⟨Z2841,Z7639,Z2841,Z2841⟩⟩,⟨⟨Z497,Z5192,Z497,Z497⟩,⟨(R u32 Z1424 32),Z6492,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u123 Z2227 123),Z7158,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3145,Z7765,Z3145,Z3145⟩⟩,⟨⟨Z774,Z5456,Z774,Z774⟩,⟨(R u32 Z1628 32),Z6785,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z7424,Z2401,Z2401⟩,Z3420⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5746,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1859,Z6911,Z1859,Z1859⟩,⟨Z2659,Z7530,Z2659,Z2659⟩,Z3663⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4854,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u57 Z1258 57),Z6297,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2064 112),Z7096,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,Z7663,Z2892,Z2892⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5271,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1484,Z6580,Z1484,Z1484⟩,⟨(R u112 Z2269 112),Z7223,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u58 58),Z7797,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z922,Z5525,Z922,Z922⟩,⟨(R u96 Z1656 96),Z6810,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z7445,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3467⟩,⟨⟨Z1122,Z5813,Z1122,Z1122⟩,⟨(R Z1918 u97 97),Z6960,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2713 113),Z7568,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5072,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u122 Z1337 122),Z6356,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7114,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u123 Z3030 123),Z7699,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5320,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1516,Z6688,Z1516,Z1516⟩,⟨Z2315,Z7259,Z2315,Z2315⟩,Z3264⟩,⟨⟨Z989,Z5571,Z989,Z989⟩,⟨(R (R Z1763 u66 66) u97 97),Z6839,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),Z7473,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩,⟨⟨Z1145,Z5865,Z1145,Z1145⟩,⟨Z1962,Z6984,Z1962,Z1962⟩,⟨(R (R Z2759 u50 50) u53 53),Z7588,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3823,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1160,Z5956,Z1160,Z1160⟩,⟨Z1969,Z6991,Z1969,Z1969⟩,⟨Z2781,Z7593,Z2781,Z2781⟩⟩,⟨⟨(R u69 Z341 69),Z5101,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u122 Z1342 122),Z6376,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R Z2162 u58 58),Z7121,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3042 123),Z7706,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u69 Z653 69),Z5338,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u32 Z1532 32),Z6721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z7268,Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1005,Z5581,Z1005,Z1005⟩,⟨Z1796,Z6849,Z1796,Z1796⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7490,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3528⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1193,Z6068,Z1193,Z1193⟩,⟨Z2002,Z7030,Z2002,Z2002⟩,⟨Z2819,Z7618,Z2819,Z2819⟩⟩,⟨⟨Z401,Z5164,Z401,Z401⟩,⟨(R u75 Z1398 75),Z6432,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2184,Z7141,Z2184,Z2184⟩,⟨Z3105,Z7735,Z3105,Z3105⟩⟩,⟨⟨Z718,Z5417,Z718,Z718⟩,⟨(R u32 Z1581 32),Z6747,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z7411,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3378⟩,⟨⟨Z1031,Z5704,Z1031,Z1031⟩,⟨Z1845,Z6890,Z1845,Z1845⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7512,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3620⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4779,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u96 Z1232 96),Z6143,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z7082,Z2029,Z2029⟩,⟨Z2867,Z7646,Z2867,Z2867⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5213,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z6516,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2232 123),Z7196,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3153 u121 121),Z7775,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5473,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z6792,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z7430,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3446⟩,⟨⟨(R u69 Z1082 69),Z5782,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨Z1869,Z6937,Z1869,Z1869⟩,⟨Z2672,Z7535,Z2672,Z2672⟩,Z3672⟩⟩,⟨⟨⟨Z289,Z4879,Z289,Z289⟩,⟨(R (R Z1302 u81 81) u121 121),Z6307,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),Z7101,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2987 122),Z7672,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R u75 Z593 75),Z5290,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1501,Z6612,Z1501,Z1501⟩,⟨(R u112 Z2281 112),Z7240,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3202 122),Z7811,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5538,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6820,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7453,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3495⟩,⟨⟨Z1131,Z5828,Z1131,Z1131⟩,⟨Z1931,Z6965,Z1931,Z1931⟩,⟨(R u113 Z2724 113),Z7573,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1167,Z6008,Z1167,Z1167⟩,⟨Z1973,Z7002,Z1973,Z1973⟩,⟨Z2785,Z7599,Z2785,Z2785⟩⟩,⟨⟨Z354,Z5111,Z354,Z354⟩,⟨Z1350,Z6404,Z1350,Z1350⟩,⟨Z2167,Z7127,Z2167,Z2167⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7712,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z660,Z5378,Z660,Z660⟩,⟨(R u96 Z1547 96),Z6731,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,Z7289,Z2339,Z2339⟩,Z3318⟩,⟨⟨Z1017,Z5597,Z1017,Z1017⟩,⟨(R (R Z1813 u67 67) u97 97),Z6855,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2554 113),Z7494,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3876,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1198,Z6084,Z1198,Z1198⟩,⟨Z2014,Z7043,Z2014,Z2014⟩,⟨Z2833,Z7629,Z2833,Z2833⟩⟩,⟨⟨Z459,Z5170,Z459,Z459⟩,⟨(R u123 (R u75 Z1402 75) 123),Z6456,(R u123 (R u75 Z1402 75) 123),(R u123 (R u75 Z1402 75) 123)⟩,⟨Z2217,Z7147,Z2217,Z2217⟩,⟨Z3115,Z7741,Z3115,Z3115⟩⟩,⟨⟨Z723,Z5426,Z723,Z723⟩,⟨(R u96 Z1601 96),Z6757,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z7415,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨Z1038,Z5721,Z1038,Z1038⟩,⟨Z1850,Z6895,Z1850,Z1850⟩,⟨Z2645,Z7516,Z2645,Z2645⟩,Z3637⟩⟩,⟨⟨⟨Z263,Z4818,Z263,Z263⟩,⟨(R u96 Z1241 96),Z6156,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z7086,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2876,Z7653,Z2876,Z2876⟩⟩,⟨⟨(R u75 Z545 75),Z5234,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1451 96),Z6544,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z7215,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u121 121),Z7781,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z883,Z5483,Z883,Z883⟩,⟨(R u96 Z1645 96),Z6797,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z7436,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩,⟨⟨Z1095,Z5791,Z1095,Z1095⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6946,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2676,Z7546,Z2676,Z2676⟩,Z3697⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5028,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1307,Z6324,Z1307,Z1307⟩,⟨(R u57 Z2089 57),Z7107,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z2991 122),Z7690,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z605,Z5299,Z605,Z605⟩,⟨Z1508,Z6636,Z1508,Z1508⟩,⟨Z2295,Z7244,Z2295,Z2295⟩,⟨Z3235,Z7826,Z3235,Z3235⟩⟩,⟨⟨(R u3 Z953 3),Z5557,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1749,Z6830,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7457,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3501⟩,⟨⟨Z1138,Z5834,Z1138,Z1138⟩,⟨Z1948,Z6971,Z1948,Z1948⟩,⟨Z2748,Z7579,Z2748,Z2748⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z3832,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1180,Z6044,Z1180,Z1180⟩,⟨Z1977,Z7008,Z1977,Z1977⟩,⟨Z2796,Z7605,Z2796,Z2796⟩⟩,⟨⟨Z360,Z5132,Z360,Z360⟩,⟨Z1354,Z6408,Z1354,Z1354⟩,⟨Z2171,Z7131,Z2171,Z2171⟩,⟨Z3052,Z7718,Z3052,Z3052⟩⟩,⟨⟨Z679,Z5390,Z679,Z679⟩,⟨(R u96 Z1557 96),Z6736,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z7401,Z2345,Z2345⟩,Z3328⟩,⟨⟨Z1022,Z5679,Z1022,Z1022⟩,⟨Z1818,Z6863,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z7500,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3881,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u32 Z1209 32),Z6116,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,Z7068,Z2020,Z2020⟩,⟨Z2838,Z7636,Z2838,Z2838⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5181,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u123 (R u75 Z1406 75) 123),Z6472,(R u123 (R u75 Z1406 75) 123),(R u123 (R u75 Z1406 75) 123)⟩,⟨(R u75 Z2224 75),Z7153,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3139,Z7753,Z3139,Z3139⟩⟩,⟨⟨(R Z749 u11 11),Z5445,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1605 96),Z6782,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z7419,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3415⟩,⟨⟨Z1042,Z5731,Z1042,Z1042⟩,⟨Z1854,Z6906,Z1854,Z1854⟩,⟨(R (R Z2649 u50 50) u51 51),Z7522,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4848,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z6212,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z7091,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2888,Z7659,Z2888,Z2888⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5256,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1458 96),Z6572,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7219,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u58 58),Z7787,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5505,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z6807,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7440,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3462⟩,⟨⟨Z1114,Z5807,Z1114,Z1114⟩,⟨(R u69 Z1901 69),Z6954,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨Z2680,Z7552,Z2680,Z2680⟩,Z3708⟩⟩,⟨⟨⟨Z309,Z5066,Z309,Z309⟩,⟨(R Z1333 u58 58),Z6332,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7111,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7696,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z622,Z5309,Z622,Z622⟩,⟨Z1513,Z6660,Z1513,Z1513⟩,⟨Z2312,Z7251,Z2312,Z2312⟩,(R u123 Z3250 123)⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5564,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6834,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),Z7468,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3514⟩,⟨⟨Z1142,Z5852,Z1142,Z1142⟩,⟨Z1956,Z6976,Z1956,Z1956⟩,⟨(R (R Z2755 u50 50) u53 53),Z7583,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1187,Z6056,Z1187,Z1187⟩,⟨Z1991,Z7017,Z1991,Z1991⟩,⟨(R (R Z2810 u51 51) u53 53),Z7612,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z380,Z5143,Z380,Z380⟩,⟨(R u123 Z1390 123),Z6420,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u122 Z2178 122),Z7137,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7726,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z702,Z5402,Z702,Z702⟩,⟨Z1572,Z6740,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z7405,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨Z1027,Z5691,Z1027,Z1027⟩,⟨Z1828,Z6869,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7504,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3886,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1218 32),Z6132,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z7073,Z2025,Z2025⟩,⟨Z2862,Z7642,Z2862,Z2862⟩⟩,⟨⟨Z498,Z5201,Z498,Z498⟩,⟨(R u32 Z1426 32),Z6496,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2228 75),Z7159,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3146,Z7769,Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5459,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z6786,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z7425,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3433⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5749,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1860,Z6932,Z1860,Z1860⟩,⟨Z2660,Z7531,Z2660,Z2660⟩,Z3665⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4868,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u57 Z1261 57),Z6299,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2065 112),Z7097,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7666,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z565,Z5275,Z565,Z565⟩,⟨Z1485,Z6584,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z7227,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3189 122),Z7798,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z924,Z5530,Z924,Z924⟩,⟨(R u96 Z1657 96),Z6811,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7446,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3488⟩,⟨⟨Z1125,Z5815,Z1125,Z1125⟩,⟨Z1924,Z6961,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7569,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5082,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1338,Z6360,Z1338,Z1338⟩,⟨Z2136,Z7117,Z2136,Z2136⟩,⟨(R u123 Z3031 123),Z7700,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5322,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1517,Z6700,Z1517,Z1517⟩,⟨Z2326,Z7260,Z2326,Z2326⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z992,Z5575,Z992,Z992⟩,⟨Z1765,Z6841,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z7474,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩,⟨⟨Z1146,Z5870,Z1146,Z1146⟩,⟨Z1963,Z6985,Z1963,Z1963⟩,⟨Z2768,Z7589,Z2768,Z2768⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3824,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1161,Z5964,Z1161,Z1161⟩,⟨Z1970,Z6992,Z1970,Z1970⟩,⟨Z2782,Z7596,Z2782,Z2782⟩⟩,⟨⟨(R u69 Z342 69),Z5107,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u122 Z1343 122),Z6380,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨Z2164,Z7122,Z2164,Z2164⟩,⟨(R u123 Z3043 123),Z7707,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z654,Z5339,Z654,Z654⟩,⟨(R u32 Z1534 32),Z6722,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z7272,Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1014,Z5582,Z1014,Z1014⟩,⟨Z1797,Z6850,Z1797,Z1797⟩,⟨(R u113 Z2551 113),Z7491,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3873,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1195,Z6072,Z1195,Z1195⟩,⟨Z2004,Z7038,Z2004,Z2004⟩,⟨Z2823,Z7622,Z2823,Z2823⟩⟩,⟨⟨Z403,Z5166,Z403,Z403⟩,⟨(R u123 Z1399 123),Z6436,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2189,Z7144,Z2189,Z2189⟩,⟨Z3108,Z7736,Z3108,Z3108⟩⟩,⟨⟨Z719,Z5420,Z719,Z719⟩,⟨(R u32 Z1582 32),Z6752,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z7412,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3380⟩,⟨⟨Z1034,Z5706,Z1034,Z1034⟩,⟨Z1846,Z6891,Z1846,Z1846⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7513,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z4802,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6144,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z7083,Z2030,Z2030⟩,⟨Z2869,Z7647,Z2869,Z2869⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5227,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),Z6520,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2233 75),Z7202,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3154 u121 121),Z7776,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5476,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z6793,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z7433,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3447⟩,⟨⟨Z1083,Z5785,Z1083,Z1083⟩,⟨Z1870,Z6939,Z1870,Z1870⟩,⟨Z2673,Z7538,Z2673,Z2673⟩,Z3675⟩⟩,⟨⟨⟨Z293,Z4900,Z293,Z293⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6308,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z7102,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2988 122),Z7673,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u75 Z595 75),Z5291,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1502,Z6616,Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z7241,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,Z7818,Z3208,Z3208⟩⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6822,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7454,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3496⟩,⟨⟨Z1133,Z5830,Z1133,Z1133⟩,⟨Z1934,Z6966,Z1934,Z1934⟩,⟨(R u113 Z2725 113),Z7574,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3828,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1168,Z6012,Z1168,Z1168⟩,⟨Z1974,Z7003,Z1974,Z1974⟩,⟨Z2786,Z7600,Z2786,Z2786⟩⟩,⟨⟨Z356,Z5113,Z356,Z356⟩,⟨(R u122 Z1351 122),Z6405,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2168 122),Z7128,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7713,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R u69 Z664 69),Z5381,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1548 96),Z6733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,Z7398,Z2340,Z2340⟩,Z3320⟩,⟨⟨Z1018,Z5624,Z1018,Z1018⟩,⟨(R (R Z1814 u67 67) u97 97),Z6856,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2555 113),Z7495,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3877,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1199,Z6088,Z1199,Z1199⟩,⟨Z2015,Z7044,Z2015,Z2015⟩,⟨Z2834,Z7633,Z2834,Z2834⟩⟩,⟨⟨Z471,Z5172,Z471,Z471⟩,⟨(R u75 Z1403 75),Z6460,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u123 Z2218 123),Z7148,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3121,Z7748,Z3121,Z3121⟩⟩,⟨⟨Z724,Z5427,Z724,Z724⟩,⟨(R u96 Z1602 96),Z6779,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z7416,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨Z1039,Z5723,Z1039,Z1039⟩,⟨Z1851,Z6896,Z1851,Z1851⟩,⟨Z2646,Z7517,Z2646,Z2646⟩,Z3639⟩⟩,⟨⟨⟨Z267,Z4821,Z267,Z267⟩,⟨(R u96 Z1242 96),Z6168,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z7087,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,Z7654,Z2878,Z2878⟩⟩,⟨⟨(R u75 Z548 75),Z5248,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1452 96),Z6548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z7216,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7782,Z3158,Z3158⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5484,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1647 96),Z6799,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z7437,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩,⟨⟨Z1101,Z5792,Z1101,Z1101⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6948,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2677,Z7547,Z2677,Z2677⟩,Z3701⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5053,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1315,Z6325,Z1315,Z1315⟩,⟨(R u57 Z2095 57),Z7108,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7691,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z617,Z5301,Z617,Z617⟩,⟨Z1509,Z6640,Z1509,Z1509⟩,⟨Z2300,Z7247,Z2300,Z2300⟩,⟨(R Z3236 u59 59),Z7829,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5558,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1750,Z6831,Z1750,Z1750⟩,⟨(R u112 Z2478 112),Z7460,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3509⟩,⟨⟨Z1139,Z5837,Z1139,Z1139⟩,⟨Z1950,Z6973,Z1950,Z1950⟩,⟨Z2749,Z7580,Z2749,Z2749⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨Z1181,Z6046,Z1181,Z1181⟩,⟨Z1984,Z7009,Z1984,Z1984⟩,⟨Z2797,Z7607,Z2797,Z2797⟩⟩,⟨⟨Z377,Z5136,Z377,Z377⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,⟨(R u122 Z2172 122),Z7132,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7719,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z694,Z5393,Z694,Z694⟩,⟨(R u96 Z1558 96),Z6737,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z7402,Z2346,Z2346⟩,Z3331⟩,⟨⟨Z1023,Z5680,Z1023,Z1023⟩,⟨Z1820,Z6864,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z7501,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3882,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1210 32),Z6120,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z7069,Z2021,Z2021⟩,⟨Z2839,Z7637,Z2839,Z2839⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5182,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z6476,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 (R u75 Z2225 75) 123),Z7154,(R u123 (R u75 Z2225 75) 123),(R u123 (R u75 Z2225 75) 123)⟩,⟨Z3140,Z7754,Z3140,Z3140⟩⟩,⟨⟨(R u75 Z761 75),Z5453,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1606 96),Z6783,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z7422,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3417⟩,⟨⟨Z1044,Z5743,Z1044,Z1044⟩,⟨Z1856,Z6908,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),Z7524,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4850,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1250,Z6216,Z1250,Z1250⟩,⟨(R u112 Z2058 112),Z7094,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2890,Z7660,Z2890,Z2890⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5257,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1466,Z6574,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z7220,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u58 58),Z7790,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5508,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6808,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7443,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3463⟩,⟨⟨Z1116,Z5809,Z1116,Z1116⟩,⟨(R u69 Z1906 69),Z6958,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u113 Z2708 113),Z7560,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩,⟨⟨⟨Z310,Z5067,Z310,Z310⟩,⟨Z1335,Z6336,Z1335,Z1335⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7112,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7697,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z628,Z5312,Z628,Z628⟩,⟨Z1514,Z6672,Z1514,Z1514⟩,⟨Z2313,Z7257,Z2313,Z2313⟩,Z3252⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5565,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6835,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),Z7469,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3515⟩,⟨⟨Z1143,Z5859,Z1143,Z1143⟩,⟨Z1958,Z6982,Z1958,Z1958⟩,⟨(R (R Z2756 u50 50) u53 53),Z7584,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z1190,Z6060,Z1190,Z1190⟩,⟨Z1993,Z7018,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z7613,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z385,Z5151,Z385,Z385⟩,⟨(R u75 Z1394 75),Z6422,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u122 Z2179 122),Z7138,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7729,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z704,Z5407,Z704,Z704⟩,⟨(R u32 Z1574 32),Z6741,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z7406,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩,⟨⟨Z1028,Z5692,Z1028,Z1028⟩,⟨Z1832,Z6887,Z1832,Z1832⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7505,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3616⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4760,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u32 Z1219 32),Z6136,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z7075,Z2026,Z2026⟩,⟨Z2864,Z7643,Z2864,Z2864⟩⟩,⟨⟨Z501,Z5206,Z501,Z501⟩,⟨(R u32 Z1431 32),Z6498,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2229 123),Z7163,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3147,Z7770,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z6787,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),Z7427,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3434⟩,⟨⟨Z1070,Z5760,Z1070,Z1070⟩,⟨Z1863,Z6933,Z1863,Z1863⟩,⟨Z2668,Z7532,Z2668,Z2668⟩,Z3666⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4871,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u57 Z1267 57),Z6300,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2067 112),Z7098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7667,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R Z588 u11 11),Z5286,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1486,Z6588,Z1486,Z1486⟩,⟨(R u112 Z2275 112),Z7229,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 Z3190 122),Z7799,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z927,Z5533,Z927,Z927⟩,⟨(R u96 Z1658 96),Z6813,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z7447,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩,⟨⟨Z1126,Z5816,Z1126,Z1126⟩,⟨Z1925,Z6962,Z1925,Z1925⟩,⟨(R u113 Z2718 113),Z7570,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5087,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨Z1339,Z6364,Z1339,Z1339⟩,⟨Z2145,Z7118,Z2145,Z2145⟩,⟨(R u123 Z3033 123),Z7701,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5323,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1518,Z6713,Z1518,Z1518⟩,⟨Z2327,Z7261,Z2327,Z2327⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z993,Z5576,Z993,Z993⟩,⟨Z1770,Z6843,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z7475,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3522⟩,⟨⟨Z1147,Z5871,Z1147,Z1147⟩,⟨Z1966,Z6986,Z1966,Z1966⟩,⟨Z2769,Z7590,Z2769,Z2769⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32379 ok32379)
