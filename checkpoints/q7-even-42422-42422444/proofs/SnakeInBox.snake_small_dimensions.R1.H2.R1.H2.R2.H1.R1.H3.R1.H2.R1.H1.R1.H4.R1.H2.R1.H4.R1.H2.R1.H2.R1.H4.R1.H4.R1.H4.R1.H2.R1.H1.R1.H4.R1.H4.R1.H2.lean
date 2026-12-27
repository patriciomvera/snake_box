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
private def s25928 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7600959357463881646096) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 9371765743541136310324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860459298954) (lf 882780298453483528) (lf 119860459298954) (lf 119860459298954)) (lf 138555109834932)) (node (node (lf 95117487743115) (lf 7600770212876601507868) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465417232526) (lf 9371927886321861476428) (lf 104465417232526) (lf 104465417232526)) (node (lf 6107603027) (lf 909805195020779534) (lf 6107603027) (lf 6107603027)) (lf 1056881)) (node (node (lf 1243022086335823893) (lf 7896107270340352737310) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639157) (lf 1157540562485264398) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 909820588183601174) (lf 16711884953) (lf 16711884953)) (lf 3506477)) (node (node (lf 8043618171440365453450) (lf 8855220876281263800364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 97867339972658) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 107756837699622) (lf 778329) (lf 778329)) (lf 3342701))) (node (node (node (lf 188425) (lf 6420169582758764707864) (lf 188425) (lf 188425)) (node (lf 102816082649227) (lf 9371900852629469298742) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629963) (lf 76972793446412) (lf 130306960629963) (lf 130306960629963)) (lf 1693423836756377656)) (node (node (lf 7527046280383705464964) (lf 8855220867485170778140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 9371909876321398472788) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731860) (lf 7748542316153569624078) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3178765)) (node (node (lf 117110136283269) (lf 6420241649148895789096) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399648939) (lf 141298653020182) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356819) (lf 7382548502) (lf 138003676356819) (lf 138003676356819)) (lf 3473729)) (node (node (lf 1302559) (lf 7822347323339725979692) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 141304022384710) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 1126015363751493670) (lf 2105553) (lf 2105553)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 9297915701458217795608) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059301) (lf 9371873833230728282170) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 945832893065248780) (lf 1695823) (lf 1695823)) (lf 140204713140411)) (node (node (lf 783713206245908618) (lf 9298086840443081441308) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 141303082745889) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 945837291111497748) (lf 14832804037) (lf 14832804037)) (lf 3375385)) (node (node (lf 84628054252200188107194376) (lf 9150404808059149271080) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150619963546) (lf 1157554856941944858) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 1125984577425817626) (lf 6241820701) (lf 6241820701)) (lf 3342667)) (node (node (lf 270367) (lf 7600896323561772761134) (lf 270367) (lf 270367)) (node (lf 116561924366468) (lf 5682236760618164142088) (lf 116561924366468) (lf 116561924366468)) (node (lf 1639378441399271468) (lf 97863917420594) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506559))) (node (node (node (lf 10403045515) (lf 8855337958876459368472) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 9298086864632337252424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7583965261) (lf 945833992576483342) (lf 7583965261) (lf 7583965261)) (lf 16980599005)) (node (node (lf 114908697059465) (lf 8855211861385427648542) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 1157509776025010188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901719) (lf 882795691481792534) (lf 8120901719) (lf 8120901719)) (lf 3178789)) (node (node (lf 102815008792731) (lf 7896161319033439420456) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 141300800765990) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 1062939679261245476) (lf 6376087631) (lf 6376087631)) (lf 3162463)) (node (node (lf 99517413499013) (lf 9150512897748741242926) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 7231862342004387381256) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 1126015363751493702) (lf 1974385) (lf 1974385)) (lf 7895918111459421437968)))) (node (node (node (node (lf 9463472261) (lf 7600977371862391160848) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 9371783759039157452854) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 42336231399437) (lf 74774173515784) (lf 42336231399437) (lf 42336231399437)) (lf 2089209)) (node (node (lf 112711552835723) (lf 9371657643955939688476) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 7896161339924160348238) (lf 3288719377) (lf 3288719377)) (node (lf 120410819158163) (lf 1125977980355788814) (lf 120410819158163) (lf 120410819158163)) (lf 2105585)) (node (node (lf 99516071190675) (lf 7896134291938117009438) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 1157562552718147598) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 93465870680086) (lf 67626341195803) (lf 67626341195803)) (lf 3227955)) (node (node (lf 51129237069845) (lf 9297978762848117375020) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056829) (lf 1157554858552557618) (lf 1056829) (lf 1056829)) (node (lf 1056861) (lf 115454224416806) (lf 1056861) (lf 1056861)) (lf 3342703))) (node (node (node (lf 319503) (lf 9371648634557661675544) (lf 319503) (lf 319503)) (node (lf 102266259726474) (lf 9372026953419035902006) (lf 102266259726474) (lf 102266259726474)) (node (lf 114912724033677) (lf 765688905285812236) (lf 114912724033677) (lf 114912724033677)) (lf 16711884985)) (node (node (lf 1171471) (lf 7896026204447548293148) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9371927891819419615318) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 765693303332192276) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 7527055300772736909352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 17247830038) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003407855819) (lf 115456103563286) (lf 138003407855819) (lf 138003407855819)) (lf 3178821)) (node (node (lf 52228882915343) (lf 9298086849239174463532) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 1157562556744679498) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 882798990151155754) (lf 62129453998121) (lf 62129453998121)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 7600842268271616311320) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884139) (lf 9371909862027747311674) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197523471) (lf 666610812726706190) (lf 61028197523471) (lf 61028197523471)) (lf 139654890217658)) (node (node (lf 927837191354310794) (lf 9371909845535072895004) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101716973740197) (lf 1157532865501102088) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 945837291111759892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3277083)) (node (node (lf 972878685320454280) (lf 8855274917277769089064) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 141298250596388) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 90167335764004) (lf 14832853205) (lf 14832853205)) (lf 3457359)) (node (node (lf 1319071) (lf 9297996778346138517550) (lf 1319071) (lf 1319071)) (node (lf 5839118407) (lf 639585921259388936) (lf 5839118407) (lf 5839118407)) (node (lf 138554573168812) (lf 945863679390826564) (lf 138554573168812) (lf 138554573168812)) (lf 6715299469142098378768))) (node (node (node (lf 13624369291) (lf 9298086838244058185752) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 9298122893429356281928) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 6051225688587089690638) (lf 7583965201) (lf 7583965201)) (lf 9445872513899808129212)) (node (node (lf 7674638256168252833928) (lf 7822203200455068467230) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437260579666835849238) (lf 1157540562351046668) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973385241) (lf 93461307244566) (lf 5973385241) (lf 5973385241)) (lf 3309861)) (node (node (lf 102814874558603) (lf 9298122875837170237480) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 17247879206) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 93463186325542) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 98967590576260) (lf 9371900848231422787630) (lf 98967590576260) (lf 98967590576260)) (node (lf 972891882211803272) (lf 801715503818391560) (lf 972891882211803272) (lf 972891882211803272)) (lf 111225898279994892218925104) (lf 9371720687753653223440)))) (node (node (node (node (lf 10000375941) (lf 8043708236831480463376) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9298059833138968330294) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 6567680478356856487948) (lf 59928551661581) (lf 59928551661581)) (lf 2089175)) (node (node (lf 112710479126669) (lf 6420241642551826022428) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 9298140911126400680014) (lf 7583703085) (lf 7583703085)) (node (lf 119860996235410) (lf 801718806379905038) (lf 119860996235410) (lf 119860996235410)) (lf 3318163)) (node (node (lf 117110136283283) (lf 9371873817837565493278) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 141297176854548) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 1125997771565187094) (lf 67626072629275) (lf 67626072629275)) (lf 3359031)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 141300398358596) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 137447141326886) (lf 1827033) (lf 1827033)) (lf 3457393))) (node (node (node (lf 581671) (lf 7600770210677578252312) (lf 581671) (lf 581671)) (node (lf 59926403964941) (lf 9150485882748046737466) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 909804095509151756) (lf 130305886822541) (lf 130305886822541)) (lf 69827377979483)) (node (node (lf 43432789811215) (lf 7896107269240841109532) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378133375436881971) (lf 9150666044325327929434) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832804051) (lf 81371242610708) (lf 14832804051) (lf 14832804051)) (lf 3457297)) (node (node (lf 5838675991) (lf 8043564134837543878696) (lf 5838675991) (lf 5838675991)) (node (lf 138001528610971) (lf 141297579245594) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675210) (lf 765696601867206682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293509)) (node (node (lf 86440483642843358226989070) (lf 9298140892434703007788) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111747322053) (lf 141303082745960) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551554600) (lf 1062942977796128810) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3441021))) (node (node (node (lf 900803498022609028) (lf 7379517368183718068248) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577741) (lf 9150666026733141884986) (lf 130304007577741) (lf 130304007577741)) (node (lf 122059751022794) (lf 7453151216593801478158) (lf 122059751022794) (lf 122059751022794)) (lf 2072701)) (node (node (lf 44531361882121) (lf 7379454321087469649950) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 141296371826696) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 84664945688598) (lf 47834326425623) (lf 47834326425623)) (lf 3440925)) (node (node (lf 50029859676187) (lf 8855355982071061905448) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 141298250924068) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 7748398213060121411620) (lf 14832804045) (lf 14832804045)) (lf 3293523)) (node (node (lf 1351717) (lf 8855337970971087274030) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 74769341005832) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574799) (lf 1126007667170000964) (lf 69826572574799) (lf 69826572574799)) (lf 5829873768000938803216))) (node (node (node (lf 24740957921293) (lf 8855401009271242670104) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 9372062992111659581512) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 693632414920163342) (lf 14027448465) (lf 14027448465)) (lf 14093889002892771967038)) (node (node (lf 12013756563) (lf 9371729702649489375262) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 1157562552583929868) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 111055640772630) (lf 14564384969) (lf 14564384969)) (lf 3457321)) (node (node (lf 102815008776331) (lf 9372026945722454507560) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 1157532867782803498) (lf 8523341879) (lf 8523341879)) (node (lf 105785658223678075989245982) (lf 93465870680102) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490145)) (node (node (lf 1324087980348211239) (lf 8855419035764380090414) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181425459003467) (lf 945830694041731080) (lf 181425459003467) (lf 181425459003467)) (lf 1007699) (lf 7895990169053459496976)))) (node (node (node (node (lf 13221666949) (lf 9371909838938003128336) (lf 13221666949) (lf 13221666949)) (node (lf 163831125229611) (lf 9298086854736732602422) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724082829) (lf 639588120282644492) (lf 114912724082829) (lf 114912724082829)) (lf 139654621479094)) (node (node (lf 112711552835717) (lf 9371720694350722990108) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 9372026966613175435342) (lf 11879702697) (lf 11879702697)) (node (lf 51132995624981) (lf 78072305467406) (lf 51132995624981) (lf 51132995624981)) (lf 3482023)) (node (node (lf 117110136316053) (lf 9298122870339612098590) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924949035) (lf 141297579147286) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139091) (lf 111055641034774) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 7600977387255553949740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 141301337702470) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 111058056986662) (lf 1810641) (lf 1810641)) (lf 3252619))) (node (node (node (lf 4899086345) (lf 9297870665461944008728) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238059478307602444) (lf 9371864826031473524794) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 765688907164893196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727731871803)) (node (node (lf 113810124972175) (lf 7822347314543632957468) (lf 113810124972175) (lf 113810124972175)) (node (lf 102266796671155) (lf 9372063014101892137072) (lf 102266796671155) (lf 102266796671155)) (node (lf 14295916693) (lf 765693303332323348) (lf 14295916693) (lf 14295916693)) (lf 3227925)) (node (node (lf 1253401) (lf 9371729708147047514152) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 141297579507738) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224362949183415074970) (lf 765696603746287642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195211)) (node (node (lf 999887088878043278) (lf 7600878309163263246382) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 116561924391109) (lf 1157562559026380908) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129722466349) (lf 909824986230341682) (lf 62129722466349) (lf 62129722466349)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 8855256894083166552088) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 9372080998813587701818) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 765690004797308942) (lf 1712209) (lf 1712209)) (lf 14020102025499227422780)) (node (node (lf 82209907429036952849055752) (lf 9150341752166807830558) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996881045) (lf 1157503178955145228) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060287959250) (lf 1125984577425457174) (lf 122060287959250) (lf 122060287959250)) (lf 3359007)) (node (node (lf 1270064574955225115) (lf 8855364989270316662824) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091067) (lf 4697931809) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 882795693897973796) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 160532187676709) (lf 7822347324439237607470) (lf 160532187676709) (lf 160532187676709)) (node (lf 57730333745221) (lf 945830694041600008) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740367253582) (lf 1126010965704917062) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 9371648630159615164432))) (node (node (node (lf 1206988891270283277) (lf 9372080980121890029592) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 855780697969082510) (lf 9298086866831360507980) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16174948553) (lf 6567779558648170446862) (lf 16174948553) (lf 16174948553)) (lf 2105473)) (node (node (lf 1220629) (lf 9297978755151535980574) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 1157522970298957838) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 7382286358) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 7527055302971760164908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 141298653528106) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 945853783786012710) (lf 14967070879) (lf 14967070879)) (lf 3178861)) (node (node (lf 57727112241161) (lf 9298239972726016966702) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221707) (lf 1125974681820905480) (lf 120410282221707) (lf 120410282221707)) (lf 16711852213) (lf 9297978747454954586128))))) (node (node (node (node (node (lf 1204357) (lf 7896107262643771342864) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 9371864822732938641460) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593516682) (lf 945830694041993224) (lf 119860593516682) (lf 119860593516682)) (lf 16644735156)) (node (node (lf 112709673787531) (lf 7822131141761518780444) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465350082702) (lf 9372026965513663807564) (lf 104465350082702) (lf 104465350082702)) (node (lf 1522266157846528083) (lf 945833992576614414) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105599)) (node (node (lf 1243039678521868309) (lf 9298059819944828796958) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639145) (lf 141296774479886) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 945849385739436054) (lf 1794139) (lf 1794139)) (lf 3359023)) (node (node (lf 8043618172539877081226) (lf 9297942734051098345516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 141299190120498) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 909834881834975270) (lf 778321) (lf 778321)) (lf 3211631))) (node (node (node (lf 319497) (lf 6715317487938654404632) (lf 319497) (lf 319497)) (node (lf 837765199746654346) (lf 9371909859828724056118) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793849485) (lf 693631310979350540) (lf 121509793849485) (lf 121509793849485)) (lf 13872528070709319761976)) (node (node (lf 7527046286980976582794) (lf 9297942725255005323292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 9372026969911710318676) (lf 16174686381) (lf 16174686381)) (node (lf 12544182333624451366932) (lf 78072708399118) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 8855211866882985787432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393267) (lf 10805100566) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 137447141326870) (lf 138003676356811) (lf 138003676356811)) (lf 3506497)) (node (node (lf 17044242358287) (lf 7896134299634698403884) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 141300801011786) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 7382827046) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 9371702677753190219800) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 8043744288718243676218) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 1062926485121712140) (lf 61028197556295) (lf 61028197556295)) (lf 139105067032763)) (node (node (lf 927828394321764490) (lf 7896161312436369653788) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 29140480991253) (lf 1157502079175065608) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 81370840088596) (lf 121510330671253) (lf 121510330671253)) (lf 3408153)) (node (node (lf 119309428007049) (lf 9297978760649094119464) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224218816401005428890) (lf 141297579835418) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369933) (lf 765702099425345572) (lf 8389369933) (lf 8389369933)) (lf 3391821)) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 6051171642093026263048) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057627309) (lf 1125997771565350962) (lf 132507057627309) (lf 132507057627309)) (lf 3539327))) (node (node (node (lf 11476787339) (lf 9371864807339775852568) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9371873840927309676616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448785) (lf 78072305074190) (lf 5436448785) (lf 5436448785)) (lf 16980598973)) (node (node (lf 114910844559503) (lf 9297933719155262193694) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 141296639721484) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 90164651393046) (lf 5973401625) (lf 5973401625)) (lf 3195173)) (node (node (lf 120407194837147) (lf 8855392010868080934952) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 141301337702438) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 1125990074983956516) (lf 6376087583) (lf 6376087583)) (lf 3293535)) (node (node (lf 98967590600869) (lf 9298086850338686091310) (lf 98967590600869) (lf 98967590600869)) (node (lf 118761216090308) (lf 738665110377365512) (lf 118761216090308) (lf 118761216090308)) (node (lf 62129856946281) (lf 137447141605446) (lf 62129856946281) (lf 62129856946281)) (lf 9297870661063897497616)))) (node (node (node (node (lf 10000343173) (lf 8043699229632225706000) (lf 10000343173) (lf 10000343173)) (node (lf 101166882300068) (lf 7896107283534492270646) (lf 101166882300068) (lf 101166882300068)) (node (lf 59928551710733) (lf 5460875833932270125068) (lf 59928551710733) (lf 59928551710733)) (lf 17114800311)) (node (node (lf 95117487743109) (lf 6420223628153316507676) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703087) (lf 9371909873022863589454) (lf 7583703087) (lf 7583703087)) (node (lf 120410953375891) (lf 765690006676520974) (lf 120410953375891) (lf 120410953375891)) (lf 3187075)) (node (node (lf 117108257235091) (lf 8043708244528061857822) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622837) (lf 141297176461332) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 1125993373518610454) (lf 67626072694859) (lf 67626072694859)) (lf 3277107)) (node (node (lf 51129237020685) (lf 9371765739143089799212) (lf 51129237020685) (lf 51129237020685)) (node (lf 466993) (lf 141299190448178) (lf 466993) (lf 466993)) (node (lf 729169) (lf 6979895334) (lf 729169) (lf 729169)) (lf 3375473))) (node (node (node (lf 581647) (lf 6198817661073102192664) (lf 581647) (lf 581647)) (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 801717702841647116) (lf 130306155323533) (lf 130306155323533)) (lf 16711884985)) (node (node (lf 2080514063) (lf 9297978754052024352796) (lf 2080514063) (lf 2080514063)) (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 81368558256148) (lf 14564368595) (lf 14564368595)) (lf 3375377)) (node (node (lf 7822230220957885309060) (lf 7600842277067709333544) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001528610995) (lf 141303082745878) (lf 138001528610995) (lf 138001528610995)) (node (lf 120410684874907) (lf 1126015363751493654) (lf 120410684874907) (lf 120410684874907)) (lf 3195205)) (node (node (lf 34636696838159) (lf 9371873825534146887724) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 141301337882706) (lf 178125984563269) (lf 178125984563269)) (node (lf 66527500509225) (lf 909820588183830570) (lf 66527500509225) (lf 66527500509225)) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 7822203197156533583896) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 8855419042361449857082) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 6272559595874242691086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144052860663316666)) (node (node (lf 1187857) (lf 9372026939125384740892) (lf 1187857) (lf 1187857)) (node (lf 12416622771) (lf 141296371548168) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 7748542319452104507412) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 7969822190145161560200) (lf 9150422822457658785832) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107765) (lf 1157536165915082788) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 6567806592340562624548) (lf 14832853197) (lf 14832853197)) (lf 3162451)) (node (node (lf 1319069) (lf 9371783754641110941742) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 131957301805228) (lf 107759119417412) (lf 131957301805228) (lf 131957301805228)) (lf 7600743184681767469072))) (node (node (node (lf 13624500363) (lf 9371873814539030609944) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 8855419050058031251528) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 7231817309306648477710) (lf 14027448525) (lf 14027448525)) (lf 14093889002893577404478)) (node (node (lf 10403094675) (lf 7895990176750040891422) (lf 10403094675) (lf 10403094675)) (node (lf 12416639155) (lf 141296640262156) (lf 12416639155) (lf 12416639155)) (node (lf 8120901705) (lf 97859890626582) (lf 8120901705) (lf 8120901705)) (lf 3326245)) (node (node (lf 120407060603019) (lf 9371909852132142661672) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 141304022384678) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 945849385739436070) (lf 8523604047) (lf 8523604047)) (lf 3408225)) (node (node (lf 30239724216359) (lf 8855401021365870575662) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 882780298319020040) (lf 1663051) (lf 1663051)) (lf 140753663525072) (lf 7527055287578597376016)))) (node (node (node (node (lf 11074117765) (lf 8855364976076177129488) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 9371846809433940754486) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 639588117598289932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089143)) (node (node (lf 112711552868493) (lf 6862963500321660567580) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 9371927887421373104206) (lf 7583703081) (lf 7583703081)) (node (lf 119861130453138) (lf 882783596988366862) (lf 119861130453138) (lf 119861130453138)) (lf 3350935)) (node (node (lf 99516339658901) (lf 7896161313535881281566) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 1157540562887917588) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 107756837699606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424567)) (node (node (lf 86322065875085) (lf 8855274919476792344620) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564849) (lf 1157554859760517188) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 945866977925742630) (lf 1827025) (lf 1827025)) (lf 3482023))) (node (node (node (lf 1122313) (lf 7822131139562495524888) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 9371846811632964010042) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 945832893064986636) (lf 130306960629901) (lf 130306960629901)) (lf 69827377979451)) (node (node (lf 43433863553039) (lf 8043699236229295472668) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619602099) (lf 9372026973210245202010) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330785941) (lf 6051225691885624573972) (lf 121510330785941) (lf 121510330785941)) (lf 3490065)) (node (node (lf 47832447000599) (lf 8855220874082240544808) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 1157518573057687578) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 84667093270554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3342661)) (node (node (lf 86441664369572614550798358) (lf 9372026947921477763116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 112713432342661) (lf 17247879272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 93465870909482) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 900812294115631236) (lf 7600878297068635340824) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103915460010125) (lf 9298239979323086733370) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728590) (lf 666610817155891214) (lf 999913480378728590) (lf 999913480378728590)) (lf 68727731888189)) (node (node (lf 44533509398537) (lf 7822176178857304195102) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170917) (lf 1157554855733985288) (lf 12148170917) (lf 12148170917)) (node (lf 12617996333166656798742) (lf 882790193923571734) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3473693)) (node (node (lf 50031738724379) (lf 9371864816135868874792) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 93469293232166) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 9224137738959569895460) (lf 16980353237) (lf 16980353237)) (lf 3375445)) (node (node (lf 1315079681447624741) (lf 9150485876150976970798) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 801715503818260488) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 945866977925742662) (lf 69826572574767) (lf 69826572574767)) (lf 6420169578360718196752))) (node (node (node (lf 42333143965709) (lf 9298122867041077215256) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 9372081006510169096264) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 693632415322816526) (lf 14027432137) (lf 14027432137)) (lf 17114816735)) (node (node (lf 14161240211) (lf 7379517371482252951582) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 1157509776159227918) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 115454224154646) (lf 16711885015) (lf 16711885015)) (lf 3522857)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 141298653249578) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 882803388063301670) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 1384489) (lf 9298140893534214635566) (lf 1384489) (lf 1384489)) (node (lf 181425459019851) (lf 74773770321928) (lf 181425459019851) (lf 181425459019851)) (lf 1007667) (lf 8855220860888101011472)))) (node (node (node (node (lf 13221798021) (lf 9372026932528314974224) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 9371873831031705026614) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 76968364261388) (lf 121509793849541) (lf 121509793849541)) (lf 2039929)) (node (node (lf 112711552966797) (lf 6715398554930970476572) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9372062995410194464846) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1062927584633339918) (lf 46734814781461) (lf 46734814781461)) (lf 3514795)) (node (node (lf 99516339626117) (lf 9371909846634584522782) (lf 99516339626117) (lf 99516339626117)) (node (lf 67623924949019) (lf 141298250317846) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 115454224416790) (lf 138003542139083) (lf 138003542139083)) (lf 3375425)) (node (node (lf 8117414157133615939732) (lf 8043699245025388494892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 17247830086) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 115455700910118) (lf 2105565) (lf 2105565)) (lf 3375481))) (node (node (node (lf 4899282953) (lf 9371657641756916432920) (lf 4899282953) (lf 4899282953)) (node (lf 97318390292645) (lf 8043708259921224646714) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 765688909446594572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523833435)) (node (node (lf 113811198713999) (lf 7896134290838605381660) (lf 113811198713999) (lf 113811198713999)) (node (lf 100067639189650) (lf 9372081028500401651824) (lf 100067639189650) (lf 100067639189650)) (node (lf 14564368581) (lf 801722100888158228) (lf 14564368581) (lf 14564368581)) (lf 3277077)) (node (node (lf 13745439023113) (lf 7379517376979811090472) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 1157536165243994138) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 801725400765317146) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244363)) (node (node (lf 999903581619609754) (lf 7822239238048180518958) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 954875284611965060) (lf 141304022384750) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792233005) (lf 945853783786176562) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 10403029131) (lf 9297978751853001097240) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 9371864833728054919240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 801718802353143822) (lf 5436465225) (lf 5436465225)) (lf 114852675792889672121417788)) (node (node (lf 79724190736521) (lf 6420241643651337650206) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058213) (lf 1157506477490077708) (lf 12685058213) (lf 12685058213)) (node (lf 1777753) (lf 90162503909398) (lf 1777753) (lf 1777753)) (lf 3440927)) (node (node (lf 1270064576834273307) (lf 9150512894450206359592) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058221) (lf 10805100582) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 909817289648947236) (lf 16980353181) (lf 16980353181)) (lf 3539285)) (node (node (lf 99517413531813) (lf 7896134300734210031662) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 1125974681820774408) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740367253550) (lf 115455700910150) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 6198817656675055681552))) (node (node (node (lf 1207006483456327693) (lf 6420178592157042720796) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 104465417232554) (lf 9371900864724097204300) (lf 104465417232554) (lf 104465417232554)) (node (lf 14027399313) (lf 765690004797440014) (lf 14027399313) (lf 14027399313)) (lf 1056895)) (node (node (lf 29139004497941) (lf 9371765731446508404766) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 1157532865903755278) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 137447141064726) (lf 14564368537) (lf 14564368537)) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 7600842279266732589100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1157554858015686698) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 97863514603558) (lf 14967038159) (lf 14967038159)) (lf 3195245)) (node (node (lf 57727649128485) (lf 9372026949020989390894) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439435) (lf 765686708141637640) (lf 120410416439435) (lf 120410416439435)) (lf 16980287669) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1204363) (lf 8855337954478412857360) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 9372026952319524274228) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 74773770584072) (lf 1679437) (lf 1679437)) (lf 16913170612)) (node (node (lf 95118293049483) (lf 7895918118056491204636) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 9372062994310682837068) (lf 1450033) (lf 1450033)) (node (lf 120410953392339) (lf 78072305205262) (lf 120410953392339) (lf 120410953392339)) (lf 2105597)) (node (node (lf 1243039680132513813) (lf 9371864810638310735902) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639129) (lf 1157554856136638478) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 93465468026902) (lf 51133398278219) (lf 51133398278219)) (lf 3457327)) (node (node (lf 1286173) (lf 9371729710346070769708) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1157536166854606898) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 945863679390810150) (lf 761945) (lf 761945)) (lf 3285391))) (node (node (node (lf 581641) (lf 7600761203478323494936) (lf 581641) (lf 581641)) (node (lf 95669055742090) (lf 9150666024534118629430) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871693) (lf 693631313126834188) (lf 130305886871693) (lf 130305886871693)) (lf 2040025)) (node (node (lf 7527046286980775231620) (lf 9371729701549977747484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 9372081013107238862932) (lf 11879653521) (lf 11879653521)) (node (lf 12544200348022960848916) (lf 738671705165316116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 6862972514117985091624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001394393259) (lf 17247551510) (lf 138001394393259) (lf 138001394393259)) (node (lf 122610245001371) (lf 1126010965704917014) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 34636696870935) (lf 8043708252224643252268) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 1157554860163170378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 137447141654566) (lf 66528037642313) (lf 66528037642313)) (lf 3506553))) (node (node (node (lf 110512261111941) (lf 7895981166252251250712) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125925) (lf 8855401027962940342330) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 1125976880844423180) (lf 43435743043599) (lf 43435743043599)) (lf 140204578660539)) (node (node (lf 927837190414786698) (lf 8855401011470265925660) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11363464596172608782372) (lf 1157506477221642248) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832803989) (lf 7748398204264028389396) (lf 14832803989) (lf 14832803989)) (lf 3424537)) (node (node (lf 828750302635262088) (lf 9371765736944066543656) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227823600260169882) (lf 1157562553523453978) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 882795691481808932) (lf 6241755165) (lf 6241755165)) (lf 3490125)) (node (node (lf 270361) (lf 8855274920576303972398) (lf 270361) (lf 270361)) (node (lf 5302198343) (lf 639585916427550728) (lf 5302198343) (lf 5302198343)) (node (lf 139104127393965) (lf 909824988646293554) (lf 139104127393965) (lf 139104127393965)) (lf 5829855753602429288464))) (node (node (node (lf 13624270987) (lf 7896134288639582126104) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 9371900862525073948744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 78072707727374) (lf 7583965257) (lf 7583965257)) (lf 139105067180221)) (node (node (lf 7674638256168252850316) (lf 6715398556030482104350) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 1157518572118163468) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 909817289648668694) (lf 5973385289) (lf 5973385289)) (lf 3227941)) (node (node (lf 102814874558611) (lf 9371900844932887904296) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091037) (lf 17247830054) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 801734195516096550) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 94569275629700) (lf 9371873826633658515502) (lf 94569275629700) (lf 94569275629700)) (node (lf 972891882211803272) (lf 738665112659066888) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 111225898279995991998988336) (lf 1126029657402867782) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6420223621556246741008)))) (node (node (node (node (lf 11074084997) (lf 9371864802941729341456) (lf 11074084997) (lf 11074084997)) (node (lf 101166882300040) (lf 8855337975369133785142) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535388872717) (lf 639588114377064460) (lf 44535388872717) (lf 44535388872717)) (lf 2040023)) (node (node (lf 112709673787525) (lf 7600815248872875294748) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703017) (lf 8855419053356566134862) (lf 3288703017) (lf 3288703017)) (node (lf 119861130461395) (lf 801718803695550478) (lf 119861130461395) (lf 119861130461395)) (lf 3219847)) (node (node (lf 99516339626131) (lf 8855364983772758523934) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416524441) (lf 1157509776561881108) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 97861232902166) (lf 50033349713947) (lf 50033349713947)) (lf 3391797)) (node (node (lf 85837127663781805736280084) (lf 7527109346167288709164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 1157562555134066738) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 129749620408358) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408241))) (node (node (node (lf 319511) (lf 6420178589958019465240) (lf 319511) (lf 319511)) (node (lf 24741897609229) (lf 9372080996614564446262) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 882782497342275596) (lf 130306960629957) (lf 130306960629957)) (lf 2056315)) (node (node (lf 3154255887) (lf 9371765730346996776988) (lf 3154255887) (lf 3154255887)) (node (lf 3959857203) (lf 9372026971011221946454) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 909808493555531796) (lf 119311307530389) (lf 119311307530389)) (lf 3408145)) (node (node (lf 30238650343447) (lf 7822203205952626606120) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 17247879190) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003407855771) (lf 129749620686870) (lf 138003407855771) (lf 138003407855771)) (lf 3227973)) (node (node (lf 52228882882575) (lf 7896161321232462676012) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 1157554860700041298) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621361844068098120) (lf 945849385739665450) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 7895990173451506008088) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 7231790287708884205582) (lf 114912858300559) (lf 114912858300559)) (lf 138555311210682)) (node (node (lf 44531361898505) (lf 9372080982320913285148) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996995749) (lf 1157536164036034568) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 945837292990906388) (lf 48934106587159) (lf 48934106587159)) (lf 3375389)) (node (node (lf 1269787) (lf 7600959370658021179432) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 141298250874916) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 7231889378995314442276) (lf 16980353243) (lf 16980353243)) (lf 3227987)) (node (node (lf 1319065) (lf 7600959373956556062766) (lf 1319065) (lf 1319065)) (node (lf 44535120453701) (lf 666607514191822856) (lf 44535120453701) (lf 44535120453701)) (node (lf 138554371571884) (lf 1062957271447289924) (lf 138554371571884) (lf 138554371571884)) (lf 7822104113566684741648))) (node (node (node (lf 7453250302387237781643) (lf 7896161310237346398232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585067) (lf 9298239987019668127816) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448521) (lf 693632412638461966) (lf 14027448521) (lf 14027448521)) (lf 14093889002893577273406)) (node (node (lf 12013707411) (lf 8855220868584682405918) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 1157554856002420748) (lf 12819292339) (lf 12819292339)) (node (lf 8120901657) (lf 107756703236118) (lf 8120901657) (lf 8120901657)) (lf 3211559)) (node (node (lf 120409073885339) (lf 8855419032465845207080) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 801734202965245994) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 93465468026918) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 3691323431) (lf 9150548926545760272430) (lf 3691323431) (lf 3691323431)) (node (lf 50033081294923) (lf 74771488620552) (lf 50033081294923) (lf 50033081294923)) (lf 140753663525040) (lf 7600842263873569800208)))) (node (node (node (node (lf 13221601413) (lf 9371900831738748370960) (lf 13221601413) (lf 13221601413)) (node (lf 163830319906859) (lf 9371864823832450269238) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082885) (lf 7453124193896525578252) (lf 114912724082885) (lf 114912724082885)) (lf 17114521783)) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703057) (lf 9150666037728258162766) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 7453367389375915655182) (lf 1744981) (lf 1744981)) (lf 3416479)) (node (node (lf 117108525703317) (lf 9298113863140357341214) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450035) (lf 141297177133076) (lf 67624193450035) (lf 67624193450035)) (node (lf 104576584816600607743361050) (lf 945863679390810134) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227961)) (node (node (lf 103914386137229) (lf 9297996777246626889772) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105535) (lf 141300398407748) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 111057654333478) (lf 2105567) (lf 2105567)) (lf 3506545))) (node (node (node (lf 1677860873) (lf 7895918115857467949080) (lf 1677860873) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 8043699252721969889338) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 76972793577484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389615707)) (node (node (lf 43433863667727) (lf 8855355975473992138780) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617462112403) (lf 9372081016405773746266) (lf 100617462112403) (lf 100617462112403)) (node (lf 14295916741) (lf 738671705299648532) (lf 14295916741) (lf 14295916741)) (lf 3522833)) (node (node (lf 3691241495) (lf 9150368779262130241576) (lf 3691241495) (lf 3691241495)) (node (lf 138001260109995) (lf 1157522971104264218) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 945840589646381082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490121)) (node (node (lf 86441664369572614550765582) (lf 9372080991117006307372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111478853765) (lf 141304022384744) (lf 117111478853765) (lf 117111478853765)) (node (lf 68727060930637) (lf 1125993373518839850) (lf 68727060930637) (lf 68727060930637)) (lf 3506557))) (node (node (node (lf 900812294652502148) (lf 7822239225953552613400) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884133) (lf 9372026955618059157562) (lf 130304812884133) (lf 130304812884133)) (node (lf 999913480378728590) (lf 738668406630432782) (lf 999913480378728590) (lf 999913480378728590)) (lf 14020102025499227553884)) (node (node (lf 82209907429036952849072140) (lf 7895963155152276619294) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12148170901) (lf 141296371875848) (lf 12148170901) (lf 12148170901)) (node (lf 14564384979) (lf 84667093172246) (lf 14564384979) (lf 14564384979)) (lf 3490077)) (node (node (lf 50031738740763) (lf 7822347321140702724136) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 141298653020198) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 801730898323456036) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 160531650773029) (lf 9371846805035894243374) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 882780298318888968) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856700463) (lf 111057654333510) (lf 62129856700463) (lf 62129856700463)) (lf 7600761199080276983824))) (node (node (node (lf 42334217707533) (lf 9371909843336049639448) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 8043708269816829296716) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 738668406764765198) (lf 16174948557) (lf 16174948557)) (lf 17114816703)) (node (node (lf 14161436819) (lf 7600878300367170224158) (lf 14161436819) (lf 14161436819)) (node (lf 3825639465) (lf 141296773939214) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 6979633174) (lf 14564384921) (lf 14564384921)) (lf 3162411)) (node (node (lf 120409073868947) (lf 9372080988917983051816) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 1157536166317735978) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 97861232902182) (lf 14967070927) (lf 14967070927)) (lf 3211625)) (node (node (lf 22542605918217) (lf 9371927869829187059758) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1062924286098194440) (lf 120410416455883) (lf 120410416455883)) (lf 679987) (lf 9371729694952907980816)))) (node (node (node (node (lf 7231862348606289805445) (lf 9372080975723843518480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218878664843) (lf 7896161326730020814902) (lf 96218878664843) (lf 96218878664843)) (node (lf 130305886871749) (lf 801717702841516044) (lf 130305886871749) (lf 130305886871749)) (lf 1693423836756508760)) (node (node (lf 6346382602072256233604) (lf 7600842270470639566876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 9372081009808703979598) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 78072708120590) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 117108525670533) (lf 9372026940224896368670) (lf 117108525670533) (lf 117108525670533)) (node (lf 67623924883483) (lf 10804838422) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139035) (lf 6979895318) (lf 138003542139035) (lf 138003542139035)) (lf 3408193)) (node (node (lf 8117414157133615939724) (lf 8855355984270085161004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 141303082745926) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 1062964968028782630) (lf 1777873) (lf 1777873)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 6715371531134182948888) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292621) (lf 8855364999165921312826) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 801717704183922700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523833403)) (node (node (lf 96217938911371) (lf 8043708243428550230044) (lf 96217938911371) (lf 96217938911371)) (node (lf 102266662445202) (lf 9372081032898448162936) (lf 102266662445202) (lf 102266662445202)) (node (lf 119311307415701) (lf 81368558387220) (lf 119311307415701) (lf 119311307415701)) (lf 3293461)) (node (node (lf 84628054252200188107210772) (lf 7896026211044618059816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 1157540563290570778) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 882790194058133530) (lf 8389369947) (lf 8389369947)) (lf 3260747)) (node (node (lf 8191210140627843104910) (lf 9297978763947629002798) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112163609419908) (lf 630578717172793352) (lf 112163609419908) (lf 112163609419908)) (node (lf 1639378441600868396) (lf 97863514767410) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3441023))) (node (node (node (lf 11476770955) (lf 9371765728147973521432) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 8043708267617806041160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965263) (lf 78070023372814) (lf 7583965263) (lf 7583965263)) (lf 14020102025498287898684)) (node (node (lf 97316511015053) (lf 6862963501421172195358) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058197) (lf 88520081457164) (lf 12685058197) (lf 12685058197)) (node (lf 5973401685) (lf 765702099425329174) (lf 5973401685) (lf 5973401685)) (lf 3490079)) (node (node (lf 1270064576834289691) (lf 9298086847040151207976) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058205) (lf 8657616934) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 945846087204782116) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 95119098552453) (lf 8043708253324154880046) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485861384) (lf 693629114103578632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648379043718479918) (lf 1062964968028782662) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7526983229984559317008))) (node (node (node (lf 1207006484530069517) (lf 6715326497336932417564) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 96768768688270) (lf 8855419052257054507084) (lf 96768768688270) (lf 96768768688270)) (node (lf 16174948497) (lf 801718802353274894) (lf 16174948497) (lf 16174948497)) (lf 1056893)) (node (node (lf 46731190542357) (lf 8043618172535514284062) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 141296774201358) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 801734195516096534) (lf 16711885001) (lf 16711885001)) (lf 3326251)) (node (node (lf 8043618172539944263826) (lf 7895990184446622285868) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 141298653577258) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1062947375842476070) (lf 17114587343) (lf 17114587343)) (lf 3244397)) (node (node (lf 57727112224777) (lf 9372062977818008420398) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 765686710423339016) (lf 119860593524939) (lf 119860593524939)) (lf 16913465556) (lf 7600896307069098344464))))) (node (node (node (node (node (lf 9799024772) (lf 9298059812248247402512) (lf 9799024772) (lf 9799024772)) (node (lf 101716168319113) (lf 9372080995515052818484) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 1125974681821167624) (lf 59928551710789) (lf 59928551710789)) (lf 138555109834932)) (node (node (lf 112710479093899) (lf 9297870667660967264284) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 9372081008709192351820) (lf 3288719401) (lf 3288719401)) (node (lf 118211795902611) (lf 78072707858446) (lf 118211795902611) (lf 118211795902611)) (lf 2105593)) (node (node (lf 86321931657363) (lf 7822347315643144585246) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622839) (lf 141296774529038) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1062942977795899414) (lf 52232909840411) (lf 52232909840411)) (lf 3162419)) (node (node (lf 15944730714125) (lf 8855256905078282829868) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 141299190399026) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 111055641034790) (lf 761937) (lf 761937)) (lf 3309935))) (node (node (node (lf 188431) (lf 7895909108658213191704) (lf 188431) (lf 188431)) (node (lf 102266125508746) (lf 9298239977124063477814) (lf 102266125508746) (lf 102266125508746)) (node (lf 130306155323589) (lf 738667309400621068) (lf 130306155323589) (lf 130306155323589)) (lf 2039993)) (node (node (lf 7527046286980976582788) (lf 7822239228152575868956) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9298140915524447191126) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429617172) (lf 81366410772500) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 7379481348182792060968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001394393243) (lf 141300800765974) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356763) (lf 115455700910102) (lf 138003676356763) (lf 138003676356763)) (lf 3547567)) (node (node (lf 52228882915351) (lf 8855364991469339918380) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 141300801060938) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 801734196858339370) (lf 66528037642281) (lf 66528037642281)) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 6715398552731947221016) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059277) (lf 9298122885732774887482) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556239) (lf 6051198666989325418510) (lf 61028197556239) (lf 61028197556239)) (lf 139654890217690)) (node (node (lf 927837191354318991) (lf 9298122869240100470812) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363464596172608667668) (lf 1157509775756574728) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14295802005) (lf 882786895523250196) (lf 14295802005) (lf 14295802005)) (lf 3490073)) (node (node (lf 972878685320454292) (lf 7379535391378320605224) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4094124061) (lf 1157518573728776228) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 90164651409444) (lf 8389369885) (lf 8389369885)) (lf 3359055)) (node (node (lf 270353) (lf 9150422825756193669166) (lf 270353) (lf 270353)) (node (lf 5839069255) (lf 639585918575034376) (lf 5839069255) (lf 5839069255)) (node (lf 138554573168844) (lf 909834881834991684) (lf 138554573168844) (lf 138554573168844)) (lf 6420151563962208682000))) (node (node (node (lf 11476885643) (lf 8855364980474223640600) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 8855401035659521736776) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1125977980355657742) (lf 5436416017) (lf 5436416017)) (lf 16980484317)) (node (node (lf 7674638256168252850312) (lf 7600842271570151194654) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 1157522970164740108) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 945846087204503574) (lf 8120901717) (lf 8120901717)) (lf 3260709)) (node (node (lf 120407060603027) (lf 8855401018067335692328) (lf 120407060603027) (lf 120407060603027)) (node (lf 9298010295745849426076) (lf 141303082745894) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604055) (lf 882798990016725030) (lf 8523604055) (lf 8523604055)) (lf 3342687)) (node (node (lf 98967322140804) (lf 7896161322331974303790) (lf 98967322140804) (lf 98967322140804)) (node (lf 118761216090248) (lf 765686706262556680) (lf 118761216090248) (lf 118761216090248)) (node (lf 111225898279995991730552880) (lf 137447141654598) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6862963493724590800912)))) (node (node (node (node (lf 13221568645) (lf 7822347307946563190800) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802157192) (lf 9150485880549023481910) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458639373) (lf 6272532573176966791180) (lf 51132458639373) (lf 51132458639373)) (lf 2039991)) (node (node (lf 95118293082253) (lf 7895963154052764991516) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 9150566958536455831630) (lf 3288702993) (lf 3288702993)) (node (lf 117661972979858) (lf 7453286324582622838798) (lf 117661972979858) (lf 117661972979858)) (lf 3252619)) (node (node (lf 117108525670547) (lf 9298086841542593069086) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622825) (lf 1157522970701611028) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 945853783786012694) (lf 67626072694811) (lf 67626072694811)) (lf 3424565)) (node (node (lf 85837127663781805736280076) (lf 7600896322462261133356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 141300398080068) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 7382548518) (lf 1827037) (lf 1827037)) (lf 3441009))) (node (node (node (lf 581655) (lf 7379409281792660979736) (lf 581655) (lf 581655)) (node (lf 59926403964965) (lf 8855337977568157040698) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 76970511876108) (lf 121509793800333) (lf 121509793800333)) (lf 8523849851)) (node (node (lf 25840603766799) (lf 8043618171436002656284) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959873587) (lf 9372081014206750490710) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 945837291111366676) (lf 121510330785989) (lf 121510330785989)) (lf 3440913)) (node (node (lf 47830836387863) (lf 7895990182247599030312) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610987) (lf 141304022384662) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407790235) (lf 738675005982015514) (lf 138003407790235) (lf 138003407790235)) (lf 3260741)) (node (node (lf 52231030431767) (lf 9298122878036193493036) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521466949) (lf 141301337931858) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621361844068098088) (lf 93465468256298) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3416479))) (node (node (node (lf 756688309946753156) (lf 8855220865286147522584) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304007577765) (lf 9371927876426256826426) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 666610814874189838) (lf 122609439694991) (lf 122609439694991)) (lf 139654822838458)) (node (node (lf 26939175837705) (lf 6715371534432717832222) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058227) (lf 1157540562082611208) (lf 12685058227) (lf 12685058227)) (node (lf 52232641470487) (lf 738675003700232214) (lf 52232641470487) (lf 52232641470487)) (lf 3391773)) (node (node (lf 32437673631771) (lf 9371846801737359360040) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 1157554857613033508) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 765702101304426532) (lf 14832853149) (lf 14832853149)) (lf 3277139)) (node (node (lf 1319057) (lf 7896107279136445759534) (lf 1319057) (lf 1319057)) (node (lf 48933166964805) (lf 666607518621007880) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135039063399170220) (lf 107759522070596) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7895891089861657165840))) (node (node (node (lf 1155085) (lf 9371900836136794882072) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 9372026963314640552008) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948559) (lf 7453178238191565750286) (lf 16174948559) (lf 16174948559)) (lf 115457138711704186097745982)) (node (node (lf 14161191059) (lf 9297942726354516951070) (lf 14161191059) (lf 14161191059)) (node (lf 104465954169010) (lf 141296640311308) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384981) (lf 4697931798) (lf 14564384981) (lf 14564384981)) (lf 3424553)) (node (node (lf 120407194820755) (lf 9298239969427482083368) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 1157522972178006058) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1062942977795899430) (lf 8523603999) (lf 8523603999)) (lf 3473761)) (node (node (lf 3691372583) (lf 9371909855430677545006) (lf 3691372583) (lf 3691372583)) (node (lf 181424653697099) (lf 909801896485896200) (lf 181424653697099) (lf 181424653697099)) (lf 140753663295664) (lf 7822203192758487072784)))) (node (node (node (node (lf 11074183301) (lf 9298122862643030704144) (lf 11074183301) (lf 11074183301)) (node (lf 163831125213227) (lf 8855364996966898057270) (lf 163831125213227) (lf 163831125213227)) (node (lf 130306155323595) (lf 639588119879991308) (lf 130306155323595) (lf 130306155323595)) (lf 1761463)) (node (node (lf 112710479093893) (lf 8855211860285916020764) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9298239990318203011150) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 945833992576876558) (lf 48933972369429) (lf 48933972369429)) (lf 3449251)) (node (node (lf 117108257235077) (lf 8855401012569777553438) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 1157554856539291668) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 1126007667169984534) (lf 121510733439179) (lf 121510733439179)) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 9371783753541599313964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 141300800766022) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 1062960569982205990) (lf 1810649) (lf 1810649)) (lf 3539313))) (node (node (node (lf 2751602697) (lf 8855148807692109463576) (lf 2751602697) (lf 2751602697)) (node (lf 90673421238059478307651596) (lf 9298077849736501100602) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1062926485121449996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389615675)) (node (node (lf 96216999387275) (lf 9371864809538799108124) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816619585683) (lf 9298276037806919712880) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 738671709728833556) (lf 117112149942421) (lf 117112149942421)) (lf 3178773)) (node (node (lf 47832447049751) (lf 9297942731852075089960) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001260109979) (lf 1157532866709061658) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 1062934181702844442) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162443)) (node (node (lf 122608365592719) (lf 6863008546213539004462) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747289221) (lf 141303082762348) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727060930605) (lf 882803388197666866) (lf 68727060930605) (lf 68727060930605)) (lf 3359103))) (node (node (node (lf 900812294652559497) (lf 7896026202248525037592) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130303739076749) (lf 9372062984415078187066) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059751022734) (lf 78067875889166) (lf 122059751022734) (lf 122059751022734)) (lf 14020102025499227553852)) (node (node (lf 82209907429036952849072136) (lf 8855193846986918133790) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 1157562552315494408) (lf 12416622757) (lf 12416622757)) (node (lf 14967038163) (lf 945840589646282774) (lf 14967038163) (lf 14967038163)) (lf 3522845)) (node (node (lf 1270046982769180699) (lf 7896134297435675148328) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107357) (lf 141299189956646) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 882795691616272420) (lf 16980353229) (lf 16980353229)) (lf 3424597)) (node (node (lf 160532187643941) (lf 7600977388355065577518) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729796874309) (lf 74771488489480) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438094895) (lf 1062960569982206022) (lf 69826438094895) (lf 69826438094895)) (lf 7822122127965194256400))) (node (node (node (lf 42334217805837) (lf 9372026936926361485336) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 8855365009061525962828) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 6272631653468280750094) (lf 14027432081) (lf 14027432081)) (lf 1153061709118423230)) (node (node (lf 945853788618653843) (lf 7822239229252087496734) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8120639541) (lf 1157518572252381198) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 129749620146198) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 120409073868939) (lf 6862972516317008347180) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 1157540564364312618) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 909824986230177830) (lf 17114587355) (lf 17114587355)) (lf 3309929)) (node (node (lf 57727112241189) (lf 9150666020136072118318) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 74774172975112) (lf 113813212455051) (lf 113813212455051)) (lf 16980582613) (lf 7822239221555506102288)))) (node (node (node (node (lf 122889) (lf 5829873772398985314328) (lf 122889) (lf 122889)) (node (lf 102815948431499) (lf 9298113876334496874550) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713566560397) (lf 76970511745036) (lf 112713566560397) (lf 112713566560397)) (lf 1693423836756508728)) (node (node (lf 7526974222789667537028) (lf 7895990175650529263644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686313) (lf 9298122900026426048596) (lf 11879686313) (lf 11879686313)) (node (lf 51132995510293) (lf 1125977980356050958) (lf 51132995510293) (lf 51132995510293)) (lf 3383707)) (node (node (lf 117110136348821) (lf 9372080983420424912926) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665754) (lf 17247289366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 129749620408342) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 8117414157133615890572) (lf 9371864818334892130348) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105529) (lf 17247879238) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 115456103563302) (lf 2105561) (lf 2105561)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 7895963151853741735960) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577771) (lf 9298086856935755857978) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 882782497476739084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69827243499579)) (node (node (lf 113811198828687) (lf 8855364982673246896156) (lf 113811198828687) (lf 113811198828687)) (node (lf 102266796662930) (lf 17247830049) (lf 102266796662930) (lf 102266796662930)) (node (lf 14564368533) (lf 909808493555662868) (lf 14564368533) (lf 14564368533)) (lf 3326229)) (node (node (lf 84628054252200188107210760) (lf 8855256902879259574312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 141297579786266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 945840589646643226) (lf 8389369941) (lf 8389369941)) (lf 3293515)) (node (node (lf 999903581619609742) (lf 7527109347266800336942) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 116561655931012) (lf 639585915353808904) (lf 116561655931012) (lf 116561655931012)) (node (lf 1639371844329504812) (lf 1062947375842639922) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473791))) (node (node (node (lf 13624254603) (lf 8855274908481676066840) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8855365006862502707272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465169) (lf 909805195020648462) (lf 5436465169) (lf 5436465169)) (lf 16980599021)) (node (node (lf 97316511015049) (lf 7527046288075924013086) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148056213) (lf 141296639590412) (lf 12148056213) (lf 12148056213)) (node (lf 5973401673) (lf 801730896981164054) (lf 5973401673) (lf 5973401673)) (lf 3522847)) (node (node (lf 87421711769747) (lf 9371873823335123632168) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091061) (lf 17247551526) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 90166933372964) (lf 6376087639) (lf 6376087639)) (lf 3359067)) (node (node (lf 99517145063557) (lf 8855364992568851546158) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 6272631650169745866760) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648386740299874350) (lf 115456103563334) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7822131135164449013776))) (node (node (node (lf 1207006484530167821) (lf 7379409283991684235292) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855780697969082510) (lf 9298140910026889052236) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1728595) (lf 78070023503886) (lf 1728595) (lf 1728595)) (lf 1056889)) (node (node (lf 46732801187861) (lf 8855274911780210950174) (lf 46732801187861) (lf 46732801187861)) (node (lf 94300641405253634983526424) (lf 1157536164438687758) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564270233) (lf 93463186325526) (lf 14564270233) (lf 14564270233)) (lf 3391789)) (node (node (lf 8043618172539944263818) (lf 8043564137036567134252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 1157562554597195818) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 97863917256742) (lf 14966972575) (lf 14966972575)) (lf 3309933)) (node (node (lf 89464347790445215167578120) (lf 9372080992216517935150) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 113263389532298) (lf 801715505160667144) (lf 113263389532298) (lf 113263389532298)) (lf 16913465524) (lf 8043618164838932889616))))))
set_option maxRecDepth 524288 in
private def p25928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16842cf801500120fa272fc6850d06191c29681de9cbb03cc72dc061000d39665b88b8b8be62e2a72bc6830afa168a72ac54f02d606720b8c37d02e206f271ece3d0321394e1ca8595037905a60b48165000d394607882be9c9f163433687b70ed139361ae81cb021a059c0cd4e4b816602c4416417f852e09820bec17f000a05f2229c46d0aea392c22985a307ea13dc1e04e4b8a92152c1e04e49906202bc4244e478e3a0e32722c5e30bb9390e09b885288a711b42294e4187ea10ea38dc71b071938fe34b879e9c7b163436787af0ed538ee0e58559013606723b8c7af0ea91d1634d87710b191c062a185bb0472104c38087730e891c6e38d87b78f721eda71cc3f50a6538de3d7870c9c6b1a543ce86209c670a7c1ad81db04b538c60e681490b3e0e92717c191058e1b443d0870e828b07340a24b6d96de2db41d24b5396a62d541d24e2b86f20cea574c4b509211a363468ae89c4f0b4c15c4b9585a60aea0a4c1cd02911d36348874c899f0d445ca44cd899e13342c64e058972124238bc7b90e2d37ce19a82288ce319ec3384b958cfa151c1c681910e3a1ebc3674b778f5e1e325a5c05d048602723a3c78b0f721d1a5a3c6f50ef31e9c3bc4b1396960fc2574c6f704292a7634486850d062a742e98a9682df16541d1839502de06ea4a5c59b0b2a03d40788534929316842cd8007001e002421f494787420e6c00d801504c91bf634486871296251c2d289488d6f1a2434386b68d271a4c37e4aab8d261cca512c3f30e9f2d2c10c474b801e001a39dc017000d1be634486870b5216ac51246b78b5216ac55546918f321cea0efc6850d06077c323468f8df2075434786e48d171a4c37541df8b3616540ef85330d0a1a0c32483130e9e0cd43488baf16ee37d437a868b0d6e1d2a572c015083e0f023a5cb3d0d0e1a142cf859b07460e6c2fe85ff16e20b5424a82c103362c4c2648e05020a061c57446918d0a1a0c324874f066a0c4c2cd859503be14cc28186890d0e167c1d183a1073617f42ff8b7105aa1254160819b09920e9c3488e0504b6172419a8b95168e37cc5728b7b0e9608cc370c68b0dc20762702c6890d0a0e841cd805f002a107c2e3825d01492e561898df50df21a3c3a68df28d232df45a886911c0a08bc563c1d91c4a1bd2383c6890d0a1c1a3a7c74f158d2c3e0908111000d2b1e0188b828e9f077c2fa874e942f061c0ad47518bae174c50b474f80622e62394c7650ea11c263c2874e8e0f09142e446918d121a145db8b9505c710742e341df8d0a1a0c32485290d220cd434481df05c6389c5c442e3966a140c2d982e30e521c22171cb850d0e1a14573840b07e21cdc34586b70bfa17fc4908495058238b458741df8a521a1434186490d220cd40ef41ed802e04a20efc6910a0607b42d983130e121ca434386850bfa17fc4908495090a122416081df1c56003417182b10e0e008c3458ac3158a2b1c35b8e2d830e0412171c6870d060b8c30c4e2b83ca087c00341df83b6077c715822500c600a40188afc9c57088400347298d0e1a142d0859b0e5210d4714c4b50bf907b6344868503da2e94713c5c9048a1c22712c7a70dc107b618986890d0a07b420285c70e121ca457684091726006c70847298b360e8c1cd805d0026090c0f480a50336043400347098d0e1a141cf839b0bfe248417041ed8d121a1c34283f10e6e1cec345868f0dc21ca438481ed0b8e17f424a84b5075e2e4a0f6c9210b42166c1d183a107360e540cd8e25087610d458b805d002a07b4112809d0502036c0118ad283db08ac1218b4f0586074c0f682b09c4b1a243438685073e0e6c2e482451c470b842ff4e1f8f4e1a82490c6870d0a12e42fe470b8f0a1c2a348c3130a061a2434283a107360e5413d833b12422df45d38e1f0b8e2edc3488b7104b9388606d805901891a462cd83a30736388410b86fb0d221cfc1f8840b080e382c5778b9504d200541e08b07096e01640cd80a49c43166c1d1839b046208bc5778b51002607a4168819b014a01640148b069c3f2e9c3448685080a0fc439f86910df6085c11585c9176e2dc4702492187360e5419d83130a061a2434289210b8e0c4c7068503080a37d437d86910e7e0fc40188b969c1b00c45b9492181ea24845b8c6870d0a0b4c2ff492192422dd45b88b7a924338344a889209c1b37d437d86910e7e09ac1cd83a104ba0e5413d83f107e6110c5ce8e0b8d121a147068e0a9c3b38541d54b4b8df62bde3b2873e92a32d2c0fb8ba29247101c1f84921872a0e8413d86890d0a1a0c1cf839b04ba082c491826b1bea24cc49b893912421bec2e885b70d222e9439f83f292470e7c1d0820b073609741ca827b0d121a142d0859b16f62d1c5bc85e312de248c49985bb046609c44a88ae515ee10d470dc0151c052dc634386850bfa125425a8b711c33101c70bc3f1075e385639b8e138f4e1ca2708c4b50781383e24285fc9c1b1a2434285b90b7627e2705c9830b6a2602704c2330816381e0c3807e9c0b37d410b822f16a1380e02c80069c03101c1d74dff8d0e1a142ff4dfd8f321be26fdc2310816266a6fcca930ba62a326fbc02d00622c92376c7a90dd937d613582189be737c426584829be31a1c34286830c3237be15985fe9bdb2ebc1358b629bd7119414985a90bcd37a62d0859f07c5) (q (ReplayFast.packedGroup 6 0x181e5658ac907a22b421d4c3a1073e0e2e105820d03a7003400341af8d3a1bca0d4c59f07460e7c0a34165835e1254341868914521a1c515816514261694275838b0d0a28b42d0859b176216dc2da898b142a0ea421f806f0126026c3fd88ad03520bec17b894503a628021d4c6830d1228a43428a2d07161a1c5158165142616945d885b5142a16dc4c581af09d6167c1d1839f098e0ea4037809301361fec45681a905fa3a121d4c6830d1228a43438a2b02ca284c2d28b150d0a28b41c58bb10b6e262c2cf859b07460e841cf839b04ca067c4568e8503a21a0c3448a290d0e28ac0b28a130b4a13ac33c82fd01f6188c50087a303b61a644a286f10526010c10141af8d061a2451486871456059450985a507161a1451681af077e251c4c585b7176106be3418a210b3616841c586830d0a28b43448a2902ca284c1d48a15087e01bc21a805f0d0e28ac2d2859f07460e7c5d885b71316024c04c809b0ff622b40d782fd05ee217450080070212051a1d4c5b507522e4a2a1c5d5176d05962d081650066167c1f344e18d0e104e34285fc846f04ec59541a98d0a1a0c51683510a8e1a245148469052a071c3438a2b0cf20e8c0d441af8d0a1a0c51683510a8e1a245148469052a071c3438a2b0cf20e8c27381a98c461e743cf86950d2e1b3c357876d031e03542c6814d035202a472988fa82cb0e2c341868714561a245148685145a16842cf83a1073e13842d3894502ca2b4c1f4820f0b6e16d44c58a1503b60ec430341658d061a245148687145613842d389450d0a28b4741804d0096011442e87fb038a11a40b28a150a8616d40d7806f01b21ab434a874308260e9c6f441af8d061a245148685145a16d41c5859b07460e841cd8aed00e601d4456898b1cd20674733826082cb1a0c3448a290d0e28ac27085a7128a012c3fd804d10ba01147438e83071616842cd83a30736059421f843b076206bc11b898b00e222b4734819d0dd701a400342378d061a2451486871456169c4a2838b0d0a0e841cd826503b6181a0d7c6850d0628b4343838b0d1228a41d0839b15da16dc303898b03b609920b2c6830d1228a42348687145613b40e2838b0d0a28b433c859b07460e6c03780d90d5a1abc35886950d2e1a6436786ff0f5a1b14390876f028204fc07c81af115a026c043819b1316001c07881650b6e0d3c11b8b8914120c6432b41af8d0a1a0c51686790b2a0e8c1ca854706a216340c7838d035e05340dd88fa89c30e2c341868714561a245148685145a16842cf859b1d1216dc2da898b142a3a3c7458e75086a10fc02f806f0126026c3fd88ad038e0a542a383510dd61ab434a86cf031e064407c878d099213842768a2310ba121c4a48e809d1f1a0c3438a2b0b3e0e7c17e8e8702922172746c089000d3a2e56886830d0e28ac51084e70d0a28b433c86230f461a64378879f0d2e1abc3448a291d1216d450a85b713160e2c1d0839b1d061bac13281d10406181c0ed89448dd701bc04987fb038e1baa744c38b17613a1e17d82fd128a013442e4e8385260a544a2804b0ff53a061c586830d1228a43428a2d0b42167c2cd83a3073e052c5698117021616dc2da800713162854044843e9ceb0e2c341868914521a1451683b1142a16d45d8478d829a0e2c341868714561a245148685145a19e42d0859b07460e6c07c819b115a188c74081870f3e16dc2da869713162854357843f01261fec14a86eb88d203621c5c6830d0e28ac34486850b3e166c2e386eb0716139c27584ed1442284c42e83b1099204642ff438b9d0e03e473a85b30d061a1c515868914521a1451686790b420e8c1d08e83115a070c2a383511d0219741c582fb05fa1eb43da894510ba1a5434d878d0daa17a40c8846508d201bc50987fb009a03a2741ce8701f21a2434285c70b9239d42d986830d0e28ac51486791d12188c3ce879f0f4a1a5434b869b0f5a1e3c3638e8b10ba07140a080331d061fec14a84690bd13a2e3428683145a19e408a81131442280429f834b0cb93a2617e82f710ba044c5004e878d121a142e385c90d06166c1d1839b1d0e22b404d819e9d0f39d42d986830d0e28ac3448a290d0a28b433c859f07460e7c2a383510cba3a043d6838b05f60bf434a894510ba1e340a585e9009a11945094e8186a2151c311865d0f3a39c63d787ac8dd71a2434285c70b9239d42d986830d0e28ac5148a2d0cf2166c1d1839b0dd6251417d82931d0203e474386230f3a1e7c34a86970f5a1e3c2f4858708d219743fd8351012639c2743ce8101f21a0c3438a2b0b3e0e8c1cf84ed1d0b051c42e4e838b420e8c1d08e849d0319e43428683145a1a1c5158e7508fe1bac4a282fb1d063a02742c09301d13a0e273853f0c4612843b8879c9d0339d43418a2109722c5273fce7b075d39f616085fe9cf71ccc73cc68b03b11bae34486850b8e10142e4822b1cea1a1c0f985fd0bfe125425a82c103a7076c5a68b910dd6074a73bc6e915571d9439846eb8dd62aac1d74e758d061a1c515868914521a142d0859f0b4a284c2e385fd07620f8a739c7a10f6139c60cf88ac9cdf076c1054e6d898e17f2735c1530c722d125bdc54703212d3e5bd8aed045a2d3a734c59b07460e6c0cf80eb0339399e03380069ca30cdc7284e6596f62edc1358b669cc72e842218bba9cc3) (ReplayFast.packedGroup 6 0x1a143418a730b6a29ba0b0c6890d0a1a0c0b082c515751c7e343868505aa17fa35ace770759195e074881a869716842cf83e90d121a1c341834b17622ae4537853d8b5625c2267c6870d0a08e611c820e869716842cf83e90d0e1a0c5d88b9315a60f6c53883158b4e253a08ac6870d0a04540898600835b1a143418595072a0e8c0df891f0d0e2af433c85a10b3e0f8c5818b9117362ca453981ad079e16343118e3f0ed90b162dc89b484730b7c2ff41618d121a0c0b041dd87a62e6a0d5c6890d0e1a0c55c887712e229bc2d5804315a106a626c861882c316d42dd89b2821f131c270408f9cee075a045c69d0d6901160b087fb0d0e1a0c542868915060e841cd804504ca043c4a985a7011e3984004808b14b62b44020880c811f023c0b087fb008a1c84003408f8d0e1a0c54286891506043c4a985a7157e0a4c17d87fb07360e840b0804504ca01bc3428a870b2a0e8c1ca8003035206ac07c80eb167e2ca40dd8905034a133c45b808f020e20340278863007a2b420d5c6870d062a143448a83021e254c2d38b8702c22d341cf839b162a0b840ee41a980061a1c3418a850d122a0c08789530b4e05843fd80450e420e6c1d082650b3616541d1839501da03c40d48b1503362cfc59481bb10c6027c09d8905058a2b42087c1610ff60114390839b074209943418687150a1a24541859507460e7c1ca820f0012001c0d58a5b0b4a08e459f810f170e03b40d48b290376014448282c581b60a460d18b02821f08e43438683150a1a24541804502c20e841cf820f0356296c2d28abf08ca13ac3fd839b04ca0024390800700de1a1454386790b2a0e8c1ca82ab021e0b8408480f9022204340288a7b116e2ca40dd80db0a820d4471e8905035a2c0a087c1610ff60e6c1d0804504ca01bc1cf820f0d0e1a0c5428689150606ac52d85a5157e2d3427580090e42001c3428a870cf2280c300834b05ee0b0c3118b150f3a043c34a88b70d9e2dea11cc1610d0e1a0c5428689150601141d0839f041e06ac52d85a5169a1fec1cd826500121c8400380eb01e22c541708b8703bb0b0c50141ab8ff60e6c1d0816104ca1a0c03780330d0e2a143448a830cf2012c026880d10c6071c14a846901b213b417e83150d5d01160b087fb0d061a1c5428685150e1a24541859b07460e841cf839b133e16dc5d885a50b4e296c4a9820f0066012c022880d0de622dc0d58b4f1cd2399c0ce41ab8d121a0c541880d08d21fec3428a87133e16dc560834f052219e403780a101b2017402f805b0d5a1e3434a87ad0cad05860ee801302c207945b881dd04861a1c3418a850d122a0c0b089530b4e1a141cd8395170e06ac32486470bea0cec2968baa83572e1c5bc868307360e545da833d063228e20b0c1dd00de07443418687150a1a145438689150619e40b08a5b08ca16940d5899f03b637fa0d5c2910b6e0d3c11c85e916ee1bfa0b0c1dd00de07443418685150e1a2454181ab0066012c40681c7052a11a406c86ad0d2a1bfc0b08a0303b6267c2db834f0471058634181ab009a218c0258161101908de2d083a30742029c052805901cd06ae0ee801300de07443438683150a1a1454385a10b3e0e8c1d0839f035620340738059046e22dc052854706a2076c50182f7058a03e407d8948858b070c71742378746077400987fb0d061a1454386891506167c1cf808f133e16dc56981e905be052c58b823710c506ae0ee80130b360e8c1cd80cb0356076c05380a100b60b7c0cd41ab8d06071c0ee806f03a21a1c5428685150e167c1d1839f14060d2c17b816110c6052c07c82c70e1e1a5c36881ab16f622da0d5c6870d0a045430041618d0e1a0c54282f70d0a2a1c1a5868915060a540e381dd0026074433c859b07460e6c27681ab01f203ec45b819b00b6251c34a870d0f5a0b140b0838d0e3e0c5634b81638f3e18820b0c6830d0a2a1c33c8a09120a05840b18a3915020c5429e865894131a0c1b681691471251e3438683150a0bdc3428a8706961a245418295038e19e438e838d02d2001c51c815f06da24120d5c6870d062a1427682f70d0a2a1c1a58689150611a414a81c703ba01bc0e886790b2a0e8c1ca82c70e1a1a5435686c30e3a035409e838d015206ac0df890483bb07443438683150a1a145438689150616842cf859b07460e6c4a385a50b4e296c4a9898b101a071c50481dd03b6280c1a58a13033e22dc1f382f70066013443184ed01f605041638e370d85284e3438683150a0bdc3428a8706961a2454185a712a6169452d80f9058e1c3434a86c3142600cc026886309da0502509c5a10b3e0fa426383c094131a0c3438a850d122a0c4a385a514b6169c4a9898b101a1fec3428a870b360e8c1cd899f0b6e2bb403888b7033e280616f801703d1262e2d083a30742012c07449498296218a4a3c39b0ff60e84341868915061a145438bb10b6e267c1308aeb0d0e166c1d18b71170e17fc0f082df033e2c5445b8187167e019c2fa8bab01e6001a4a2c3ab115b39dc0ea47af8d9e1ebc36147fb8d0a1a242e347918d321e423c6c62d0d061a14543859b0b2a0e6c1ca83410a6e28e431c8a808e870e841cd874303c2002413247438b420e8c1d0839b000e1c840ed80530102039403182608e430e841cd826500ba0972379c185045616dc03880a715d9))) (q (ReplayFast.packedGroup 6 0x1c343aa86cf0a8e070c3038411094d1c3634486830dff03f438642358356003410786950f5a1a14341868915760d442a380470d0e19e42d0859b046a19742d983bf087e01140b0860103b61bfa380c43b02c2011211ac6830d121c0437f8235140a03ec386c87707460e7c07c859f028d1bfe34486830d0e2ae418a8b28846b1c0407c81ab001a074410786950f5a1bfc34286830d122aec1a88547008e19e42d0859f0b360e8c1cf839b072a076c4d9823516e2196432e862d0b660584022870d087e10ec00384b50e860894113833f02ea051c20180bb00a11d0e316820f0d2a1b3c34286830d122aec1a885470386166c2ca839b072a0cf452a8639156614d40a6818f04622c8211ac6850d061a2455d8351008e16841d183a101ca206c038828f15c608d456c8211129d1c363428689008e16842cd80650b9210ea380c1ab0b420e841d180470d061a243428abb0a8e070c10786950d9e181c3438ab906a21c340e882c7140a1c0440d80e50f5a19e432e85b31426076c3a1831502222c52509c6850d061a2455d8351041e1a543d685470cf219742d981ab0d0e2ae438681d1058e281400680470b42166c0b0804508760194003811116151c063448683019601c438089b2858f0bdc1634701801a076c02941ab8d121a0c107869512a62a8c2d083a10746011c074881b0f5a1b3c3428abb06a2151c33c859f073e19742d98a1301f2052c43b80fb140a06ac1f483b1008a01cc0b08ac303b600f44b841ab8d061a241d1839f0b3e03e40a5887701f628142d083a1008e03a440d8a6f03561c040ed80711365284e34186890b420e841d1804701d2206c3428abb0a8e070c2cd860700e6011421f83b114de131c504c6830d1216841d083a3008e03a440d859f073e052c562803f10ed254e34186890b420e841d1804701d2206c3d687550d9e1a1455d83510a8e070c3438ab90cf2166c273865d0b66118c30384a700e60e9c21f804488c71a24341859f07460e7c07c80fd08c51c0634186890b420e841d1804701d2206c3428abb06a2151c0e1859f073e064456180f9007e118e0a58876841f1a14341868915760d440e180470d0e2ae42d0859f07460e843618953140a282443b84ed05fa04fc09e803301fa03a4551881b007a00fc4b88a6f041e07440ed89b300e20fa414783a7076201142318700841f0e841cf820e94131a0c3448953140a1a1c342859f07460e7c0a381190bf9254e36186830d121a1c55c895310ee28242738aa31426011c2cf83a3073e051c08b8239120b131c48280069427167c1d1839f0216051a504c6830d121a1c55c82f70f3a280e33c8620933f1a0c3448045077a01cc024881a92a70bdc0e184ed01f604f24a3c6870d0a38a2362c7a10d890f9600880eb000d0b161d1805905890ad62cd83a30736057c0cd420986362952023c2090d061a240238877128e0f944a98007056a121e34486870d0a1a0c2cf8595073e0e545b882ef0bfa05940998aad090e136215ac047128e1a0c344887707ca254c1048007133e37fc34486830b2a0e8c1cf839b072a0b8415a80f102ca06ec096891c933f1a24341859507460e7c1ca80eb01da06ec177891d025a0592104c04707420e7c0098009041239840d549538d0a1a0c3448abb0b3616541cd839500ba016402d805f15ea077c1a085371612295431c8ab287cb251c3418689008e21dc2d0859f0b2a0e8c1d0839f072a02a40df891d025a068c0b282ef12a6267c00380130012005410483e50355267e02e805b1666253c59849538d121a0c2cd83a307360ad407680f1140a066c58680fb1195253e344868307420e540548269129d251e6fb8b1e8eb316842cf83a1073e08341f381aa8e231a6c3ac46ad84de2da2146c7b90e21011e1d0839f07360e547188009008e001c1d1839f0b3e051c34286870216042430041158a6a18b432c404787460e7c2cf814701f21a0c3448595072a01640df891d008e045446540478382016402e806f0d0a1a0c3448abb0d0e2ae433c83a1072a151c1a886070d9e1a5438e86ad1366011c4b882fb051a0e341b9894e808f1a0c344804d008e29bc40d828f128d1ab634286830d122aec2a381c100de181c36786950d5a016402e803307420e5404080891036011423180d90512253e13c89fa929316cc32e49478d121a0c23381c30d5a167c1cf80d9006600fc0a48876920b1a2434185a10b360e8c1d0839b086e0fe4032806907ee2acc072819d1ca62a6440d88cb123a02c40a88af2916f0bf431081410f4a1dcc363486396be2dcc1358b9e901b019400347fb97362e8c2218bb28c0f0d440c844cf81de123a209c6870d0a39b434386830b42167c1f281dd082629c20eec1dd0c0e2e3c1ea8b908827104c1d0839f099e1a0c2cf85a107ca299425c871f062a2e1c29ec5f517550c563448683062a169429e43158d121a0c18a8a6e8d631b143d0876c8d331a6435844138d0e1254209478d8f721b62390ce730ead0d2e00c83c0847308e427042c580b6394a11cc10f0b42167c1f1810f04721fec0228dff09720b54088874302c22eb42fa8b888473011434486850e4207742e3859f0b420f9416286870d0a0e841cf82390695077630383db03b91c862cf85a107ca1a24343868307420e7c5648b8f17220f545378a710b4e133c4a742c58d12) (q (ReplayFast.packedGroup 6 0x42e01f80cf00d203ee005800681a300fc06786890d060344559852b00d205340d5868515760d442a381c3008e19e42d0859f0b3603ec3a584c901f208e40c6843f0daa16cc34d87b50cb903ee29786890d06167c1d1839f129603ac0b78147123a03ec43b403f819e1a2434180d1156614bc0d583a1073e0e6c1ca8e3110ee00fc4a5816f123a03ee096811702c900fe3448683019e053401f80fb154500fe34186870d122ae41d0839507360e7c718887705fa13b42d083a3008e03a440d868515760d442a381c30b3e03f44a9818d0d2a1b44361869702821d5c01f84a714de0e9c1f440fb819e01a400386830d120e841ca839b073e38c443b85a10746011c074881b019e0344559852b0a5e03ec537803f15ae17c456740fb8b42167c1da83e881a3033c03486830d12167c2ca83a307420e7c1cd839501a216042c185610ac6157c54c891d155a06fc05480b9017e206c4fd84d9051203cc00380fb1c621d6207dc1c30d061a1c3448ab90cf2167c1d1839f0066002c06b81470d5e21dc34b82fd02c5034634286830d122aec0688a550c720452068c503019e011c344868507420e6c08580d101e20ccc07d8b7104b6172207dc0cf00d2011c2d0859b080210fc1d9800681a3033c034814d07360e5419e840101f6034407580070016104a068c0470d121a0c2cf83a3073e051c56d80d110ed03ee0d580470d121a0c2d0859f0b3616541d1839f073603e40a3887701f603f45028aa305c21c1c21f84b5022e059409984d91559045e1cf839505dd0456067814d07d61a14341868915760d442a386790a261d7c34f87ab0cb1042e28186850d06191a069c14710ed033e1f581ab008e1a2434286830b2a0e8c1ca81bb123a033c55981510ac62b840698877025a059406880fb140a042c3238b4482171a14341868915760e6c1ca862d0c722954159833e81a31a0c343868915720bf4276868515760d442a381c3008e19e42d083a30742063436786950d861dac0a0858d0066034432b40d38d061a241ca8595074606ec48e856302a21a1455d83510a8e070c2cf839f0736051c07c818d0d9a1a7c3af85130c5a18e452a871f067d033e34286830d122aec1a885470386011c33c85a10b3e166c1d1839f019e034c43b814701f2063436a82390d361ed408a865c81a71a0c3448687157213b4067868515760d442a381c302222a8c07e818d161a180416a86d1166a1a5c2fa87570941033e3418689072a16540d583a3037624741cd81a7029e295408581171546069443b80fd01a618b41a0806b019e001a0d2c6890d06045c55183950b2a06ac1d181bb123a053c52a81a70b3e0e7c1cd8149028e002c07c81a501a601ac3168340822f1a0c34483a30b3e0e7c0888877028e1a0c344811110ee045c0d283f904710696085800682231a0c34483950b2a06ac1d181bb123a1a1455d8687157219e42cd84ed05fa04bc55684850a6a18b41a885470349042e3418689072a16540d583a3037624740a78a55034e1a1455d83510a8e1a1c55c86790736083c19f862d0a5203dc07c80d3154604440858a0510ee0bdc27681a58cb2048671a87ac81a71a14341868915760d442a381c3008e1a1c55c86790b420e8c1d084e70cb21eb43d887b50d2a1a5c34d86c30ed61d5c36a858d094e181c206804507ea2a6422f845b103629bc074898b009200cc4b8887705f60502067c6830d120e542ca81ab074606ec48e814f14aa069c0d281c30d0e2ae433c859f073e118c0908aa309ce034c0a380cf10ee00cc07e88b681a71a0c34386891572139c3428abb06a2151c0e180470cf216841d183a1073e0e6c1ca80f9001603a47188953103621dc34a82fd0d861c743b58141071a034c2c641218d0e1a1437f81210bfd1bfe3418689072a16541d181bb123a1a1c342859f0b360e7c1cd814710ee04bc55684850a6a0cd4711446383561a24341859f0b360e8c1cf8017001a006c0a38877025e2ab40678aa3090a1322067c6830d0e1a2455c83a3073e167c0a3887705fa16841d0804701d2206c3428abb06a2070c33c895308c61a5456d8ac50e3a033c1c643b38d121a0c00c800f07660edc5378aa308c62822107c6890d06167c1d1839f056e03b40b28147041d04562d9843f06a2151c33c859b0b2a251c08a420f825a21da0d5c6850d061a2455d83510a8e19e410786950f5a252450986ff0d061a24023839b074206ac13289b304662c6a37fc6830d12083c34a87ad0d0a2aec1a885470cf2197211ac07715d906ae10786950f5a1a14341868915760d442a38679129206aa104c0f5000d06ae11a820f0d2a1d5434286830d122aec2a380470d0e2ae42d0859b035610fc1d383b11546139c37f84a6835706ac006820f0d2a167c2cd80450e1a0824509894f142a08e42644a1581de03cc58581871631284e0238ade933f01ac003494f808e1a2434185a107460e841cd807300ee206c4d980e504c21d0e0318006841306ac1078695001a1eb436786850d061a2455d83510a8e1a1c55c86790cb208244cf887709da1d0a104c62d0d0a1a0c3448abb06a2151c0e1804707360e540c7814d16e20cfc1048ae68e871a0c34486790356003401981c30d0e2ae44cf887705fa04fc363869b0f4a1882386c0450f5a1a14341868915760d442a38687157219e455184e70cba) (ReplayFast.packedGroup 6 0x1a243428a77090f17444cc85b714f1119634486850862171a231c9cd14c6174c52f411d823a0d840cf446185420392209c5dd07de0fa657b878687bb11cc2a585a286db1a042f3434d851617920cfc1cb033d05fe10d817e85fb0a8413042fb81ea124a162c3510cb504ae3c686c0824b04ac0018124856b163c2c9843a852313c42bd846d0b4506460e1834d00e2064211bc0ef1c09080e2c686b1027906b65d9826b16c9062e2d0859b07420e6c130843b00e905a6592813b1595058e45683ac82970044087c05d000d029e3ca80838ee61aca040c10f0d0a1a0c3438abd007e0e8c2cf839f0102052c43c80830b3e02042d083e681030e6c087859b074602040cf819b00b6053434286830d0e2af433c859f0b2a0e7c004800702d203cc15a816714b2247c55a814706da07042b1887905fa13b4310879b0f721b640d9812f090d02063418685021e1a1c55e803f074616842cf839f05f602040a583e910f2020e53985a508c5020617d86830d0a1a1c55e803f0b42167c04085a507c629ca040c6850d061a1c55e841309da0bf401982fb119a070c0878679074616541ca8b1507ba188c07e87a5154a1dcc363813f01020024041800701e612240dd8b3f156a054448f40838d0a1a0c162805b00b2247c1488b3e8103020434286830d0e2af420982fd119a070c08782fb07ba2e4458a85a10b3e058c57583e3173603cc0c58a73079a06b403083a881031a143418687157a104c17e84ed0cf2188c3d187930de21e7c3d0878f021e0bec1ee8b91027200cc11b8a07007e16842cf859b073e0e6c4ba82930406074417080f501022bac1f18b9b14e60f342f485b3082210fc54340818d0a1a0c3448009009e001c0408083136a173c05344138d0a1a0c08783a30b3e0e7c0a3887887bb1a14341859f0b3613242098aa485f71a0c342810f0d0e2af401f8679074e0bec53984650b4a13ac230803307ba1cd43b987a50c39118601f86850d061a1c55e85a5162a0e8c2cf839f02962b44230887885f71a0c34288cd0b42167c17d83e688c72c54568846182762ca217dc6850d061a1c55e846105f60bf44ba804d10f1118601986850d061a1c55e803f0cf2118c43c84ed08c2169c4ba804b103a188401f8469052a1a143418687157a13b40e1879f0f4a1e843b986af0d8e03640a0807301fa2a1c1d88aa488c31a143418687157a118c43c84ed0066251c0e1810f007e19e42cf8595162a2eac31180fd0f3e1e9455287a10ee60ec43b686c7150e04fc2308545099a121e26c8aae88c700cc0e186850d061a1c55e803f0cf20124026881d12ea0a5423485a70c3e1e7c2fe87a107621abc543807301b108de34386851cf9029e11586850d061a1c55e803f150e08dc05385b9176216942d38a73009625d2209cb151722126c5d5410f8d0a1a0c087871f0d0e2af401f85a10b3e0f8c53985a5170e138425c853c876b131c00c83be87671a1c341859f0b2a0bde26c82c7822e186211cc5470c0e06ac32e40d18d121a140688044841f151c1a8865d031a06ae3da81a78ee61b520d2c3b7087d063e2f18b6682df2d0c2f18b3e82c72bac59f81871629045608a816306360c745b7416396fe0c5c5c6412182aa2d1208fc69d0dbd04565998b4506322cd203ac6890d0a01142e7816100e9034e34180d31149044618e821681a71a1434189ff13ea39ac4e540cf82a62d1203ac68307420e6c5768261008f011c3ec80770fd1011e0398075113100fe06780470d061a2401f88cb1cd20e6c2cd83a3033e1a1434380d30222241430041118d061a2401f88cb0736011c2cd83a3033e047c27040d38d0e1a1408d811d0c01033e34186890746011c2cd839b007e232c11c819e807f011c34186890b420e8c1d0839f07360e540d580cf01d238c440d8877007e01140398ac3027608e456d40d18b9e0584576403f8b42011c01f859b087616cc34186870d122ae41d0839507360e7c0678e3110ee0bf4276868515760d442a386790229033e01f86850d061a2455d83510a8e011c3438ab90cf216842cd8033019e2a8c069887709da0bf40688045024210ea068c1c30d0a1a0c3448abb0a8e0d4401980cf15460344088818f01a621dc0d580470b420e8c1d0839b00e601dc40d89b301ca058c130826500c60034243800682c71a0c34486851576151c1a88033019e2a8c06988770d0e2ae427682fd0cf204862d9811582421972088c6cf0d2a1e7434186890066033c55180d310ee1a1c55c84ed05fa280a085cb3b08162b82069c0d1007e1a14341868915760d442a381c3008e1a1c55c86790b42167c2cd83a307420e7c1cd8147023203e4502818d0da21b5434b869b0e1e1ed4163865d03a216cc132870081a300fc34486830b3e166c2ca83a3073e0e540a681bb123a05445598533022221dc4908146819f00fc34286830d122aec1a885470d0e2ae433c859f0b3616541d1839f072a139c067814d037624740a88ab30a6e14cc316847f0cb21ec434b8757094203e407e80d2819f1a0c34386891572139c3428abb007e0d442a381c3008e16842cf859b07460e7c08a8877028e03e40c686d10d2e1d5c25383a7086e08e201fc6850d061a2455d83510a8e1a1c55c859f07460e7c067814d007e00cc0688aa3022a21dc0a380eb0215045627381c305fa03f40a087af0319)))) (q (q (ReplayFast.packedGroup 6 0x1a14341821d03be192432383130a0608d41f9873f0eca1bec3568218846b111c5b4421d874202a41ca827f07d6166c2ca839b068214dc10e8235138228ec13784cc846b0fac2cd85950a6e0e8c0548e53088e133447e80b5138508761f5859b0b2a14dc1d180a91ca61a14341822104de111c2af89e513c62774090c6330241011e10e80650b42011c10fc59508a10876023816101a2139c34486850d060e8c2d0859b07420e6c1ca8aff00be01a41fb83fb01ca2b640ce8af30b8e191c1308b0516120d0403a8231063a16e4318899482c316842ca83eb08a101de2d0859508a9011e03b804700c201940b081df16c105860328ba700c2166c1cd83a300b2067406884e707420e541a0827b016f2cec5d4831d0b36165429b8685016e2d84135814f938618c44e440b78d0600fc06985d51481011e03b80d109ce1a243428683074616842cd83a107360e5413f8b0715fe017c03480e515b2067405b85c9160a08c4023814f0c8e0fe403a84871339053e579868307360e545848341063a25dc4cb85d7131d011e3448683008e382c2eb85d3134d02de0348af30736017c06884e70d121a1434183a1045609842e3841d080a0fe457d864716120c7410b86fb0eca1cc45818afd01130f441d5407781a2139c34486850d0616842cd83eb0112172410e805900c210ec05b81df0c92191c189850300ee01141f8873f0eca1bec10b8219017a175c2e98a76817b2bbc1188bb680ef166c1cd83a3033a03441d0839504f61a2434285c90216034427380bd029e05845128e0b0ba22bb403b88a082c31a242eb85d3153a22fc2dd8234829f1a2434285c902c22d9a05ec689042e1bec3b2873f07e602f42e885d71301042e577840b176d02f6341803f02c2150c4c240b78b360e6c1d1805900c2067434486850b9216841f5843b01a2139c0008595072a0d0429b810b043e133428980cf016e02f40a745138d121a142e485a107d6166c21d80450a26158a10fc0450d1229f451a8a750ba20882085c3eb0b36165429b839b074606743448683043e042c18e85111476292c4578a4f1322174403b8aee829f0fac2cd839b074606740c585a108761a142ca8395068214dc0a785450bca179c318863f146d179e344868514fa22cc53f86f3101517964c6863f133515161f5859b0b2a14dc2d0843b15e22d145dc8dfb046226340aa88de829f0fac2cd85950a6e0e6c1d1819d0b4210ec3448685043e053c085831d0a22292c4578a4d0de61ffa085c10b1681053e1f5859b0b2a14dc34285b907da1514288814e8b73264431989b0843f2bc42058bb8843b022406884e707420e5413f8b07043e016c10e81df15e9087606884e701120e841f5839504fe2c1c10f805b15e6166c2ca839b0439087e34486850b922c141f585a10b362bd421d8ad904d608c420589788113034434486850d060e841cd8395043e016c04485c704ba16e43248b71067516e610f805900b62bcc1f580d109ce166c2ca839b072a08761a085371612087418e85111475087e11580d109ce0fac34486850d0616842cd83a10736096c13085c7080a10dc10f85b90c92191c18985030b9f2c4c10b45b9874203441ca827b0b3601842ca839b01a20e541a083a3033a1a2434283a104c2171c202822b09ce160c39f87370eca1e9c37d86a1042e06ec06380cb00fa2b8418e8af08b070fac2cd85950a6e0fc41f784cd019f033c2b0c5d70baa00fa067c68901a617444e288a10c7e033a266cb430a222eea110cb43063a2eea10fc0d107d601b42758b09043e0fc428589471601087e06884e70e7e1d9437d821706322dc457c414f968a142c4a38b3c81a316842ca806300d611540358067029e077c5b086830d0a053c32482210d12018c035805d00ce077c10f8af50b42166c2e4843b0746394c1d080e5099a15842c18aed15de034470584470ba6204a2c1c05d07420e8c2d0806301ca019c72986830d0a053c324822100d6166c344821f0b9210ec0ef8af5099a15842058b668ac31fac40480b50fb913363418685029e1924110868900c601ac02e806703be087c57a85a10b36172421d83a31ca6160c5768aef099a111c2b08e0a8b071a0c342814f0c920884344806300d6017403381df043e2bd42d0859b0b9210ec1d18e53073606745b484470abe02bc4eb807311391586057855e899b111c266414f80d6166c03385950a6e0e8c0318e53073601740ce83a10b4203941ca8455029e2cec57f8ba705021a24341856116c209c43f987ed0ba21fd22b0c6890d06158405880b311da1744478414f80c6053c10e84ed888e11145cf421d960e110c57e414f80d6165403185a108aa166c03385370746394c1cd805d033a0e8407286850d06053c5a18aef160e2eec2888a91117a2a4c408890b0c6601c40578a3b134a086c4ee414f80d6166c03385950a6e0e8c0318e53073601740ce83a10b4203942768b09168a158c10e821f0abe15843fe814f0fa9158e57886890d0a16842cd85c908762ee420584cc8ac3157c057889d02a227722afc6890d06244448685d311cd13b602e806b00ce13b4288850b167a251c2a2c51115c21a142d0859b086e2cdc20480450a2718c453c44ed8d121a143418a8d15222a4c2e9863313ba088451d44eb8d0a1a0c32481770c8d139e7068b5489c3169454744cd808a) (q (ReplayFast.packedGroup 6 0x2d5a022c6870d0616842cf803f14ae01142f185a51cca28cc11ac41d07c505c65b5816f80622e82040c6870d06167c2ca861901020afa0a7c14f16c9058634386851c1d020607a84d8808b00fc04086890d0a171c02285b51cc9034e344868701a61be450685a7141d053e0188b9a81a71a24343893f1282169449d406d80da034c5be8b75008e1a2434385a10b2a0e841cf839b072a2d4c13d8b7916e61144221816501e20ea4067814f02c10596590868907420e7c1cd839516da045c17381650ea226e2069c06d02de2e9c02386890d0e0e841ca827b16c209ac5d1817101e20ea406780d3124e24cc2d2893482e32c9c5d4839b072a0cf45c2811706320b9c4db416f80da16842ca83a1072a09ec2288171046a03c4067816f07da0fdc2218df716bd0fde10f8b9e87db1a1434189e513c618cc3188a24846b0e841ca827b0b42165422886870d06167c1cd833d022e186426c80f3019e05bc5c5823502c2110c13fc5f3170508d62d0859508a21fec5c38319138105c602386890d0e06b4431817101e20ea4067821f0ac2053e0a782218ba6256454a85ab14bd087e0188b68842725644ad85a51299062e3438683062a25ca0bbc3a30b3e0e7c0fb81f916a22b54168800d028e01520b8c087035a011c1ca86890d0e1a0c2cf859507360cf408b861909b203cc1d480cf171609ac2b08b57029e0c642e98a3c82df2ed473181618d121a1c4f089df0b4a27320a7c6870d060c5454d41218f521e0a085caa70c662aa2069cba3008e25440fc81d31599034655b896f0b5629b2067c0470b42167c1f1874b07cd02de31f8639010101de31e8637010101b62cd859507360e541a0853700da01dc5bf8b75166614445be8b750d0a1a0c2d0859516e6114422180b7152618cc54840778b36165429b839b072a0d0434280cf17522cec18e80d1029e01da068c3a1072a09ea067c39b072a0d0434486850742033c2e385c9080a38ec11582150df61d9439f827b0b05033e068859b0b2a14dc1cd83950682168422880cf0d060e841ca827b138618ec4e540cf84420c745a08b39088605bc06740d18d121a140688bb90b8e1724202822b042a1bec3b2873f1cc60fba068cbbb0b4216542288e63019e178c5da40cf8d121a142ee8413152e1e0c2dd868c80eb10141f8406d8b36165429b839b072a0d040368b7f16ea2ccc2888b7d0ac2033c03a8a3a819f168410f40758ac21a0c54e8633152501b6133859b07360e541a080470d121a1c342859f074201d403685c70b92101471d822b0b061cfc3b286fb042e04542fe85ff05aa2dc412d8465013208242644075974e09ac5b0406d8b36165429b839b072a0d042d0806d010e01d4067856108a202da067c6890d0a2edc2668991149616dc52640bd802a0ef205bc6850d0628ec5208631147d01d6110831d04d62cc2036c2670b36165429b839b072a0d041d0822b04ba021c05b82170df61d9439f806d0b0638ec03a406d817a0fcc2858511167a251c03640bd8d121a1434183ed149e292c52685d70b6a2eda05bcb710229021e5dd826b16d501d63428045146e18c451a406d9682101c59b40478d121a1434183a30b42166c2ca83a107360e5400080d109ce011c054827f00da192432384eb02e2021c02f83fb07f203940ce85c704c201d405b806d09d6077c5b4406d80da01a4043c047021600a45b040778d0602044fa8639139501b602380d109ce16542d080a902421a2434285c900da115c2cd839b0746017c0ce80a90742168407283950682394c13f80010d121a1403b83f9017a09bc06780d3010e1fb444e89c1042601c457840bd8b360e6c1d1819d1686088405e889311ba05444c840778b360e6c1d1819d01520e842d080e5072a0d04729827f0d121a1403a8077016f09bc04380b713be278c3f686f3113902de2e887f3016223b2043c9810ba225ea03bc59b07360e8c0ce822115de02f44c6889300e61f9a036c6890d0a04842e4839b01a20e541a083a1008e02a413f810b09ce2cec03b8ba7175201b45d2826f016e0c747058087137d048602380a901a21a2434283a10736048403b805f07ee0582090c177073603441ca83410746011c0548e53074209fc27386850b36062c02f819d046a034c22a80cf0abe278c4ee8121138111563428bbb0442053a067c0d30d12033c2e889f0846b0344023821d89ce09bc1348b6883170e6c068839506820e8402380a904fe042c2738ba700da021405b417781a21a24342859b0b2a0e841cd853707f2017c0b0c5c704c1042e02380a901a2139c34486850d060e841ca83eb02c209fc10e805b09d605dc0c585c9046a042c05e826f0ac627944f1863113b9042e341810b1355062e10e84eb00b6034402384e70d121a141d0839b0456096c13085c7080a062c1f7873f0eca1bec10a826f1cb22eea0c5c4ed008d05de02380a907420e8c2d0821d00b60394275839501a20fac13f816109ce1a24342839b1caa05dc22a85c9031608d408580bd0ac6084c13789c08427084c31989e2821716841f5859b08761a244cc89a712f6174c0854235843a016c2d083eb0b361a2434285c908760e8402380a9072a034413f84e7088e08d408580bd04d225e222ac59b0b2a0fac10e84eb0a62016c06886890d0a16841d0839b04c2171c4a38436843b011c068816109ce) (ReplayFast.packedGroup 6 0x114054839507420a04112803f0d0e1a141cf820b03b617fa03bc3a1007e0e7c5b8820a80db01dc342868307360e5432486470a5a0cea01fc14f07420e5401f8045015209e410e810b00d900fe02280a9072a0e841408045015216842ca803f1bee115c04080b716c900fe03b80450b42167c06980d1007d034e069804504e201dc72f823481a7011c11486870d0a37bc1d180450152011c11483331ca609c4344868716862ecc59681a30216034c0f588d911ae1694468410b80ee16842cf80d1928e0f8a067c52b080502de3448687125627842d389de810f02cc05a87e080ef01dc1d9406d8d0e01b201fc0a9072a0e8414085950b42115c344868716d22d94040827f007e021c2e98220810f1a24343821280ef167c2ca84d900ed02065af844916d101de0228077043a02a41ca83a1050216542d084570d0a1a0c1d181bf0102021c6f88649019e02dc17b40cf8d0a1a0c4f289e3138218cc0b740b7889206b2043c21f16bd020605486890d0e1a0c1d185a10742276c4f589ef13da23ac2e880b117661fc40bb85a501ce012c4e740778b2a167c26c80450152011c1ca83a105020e2a036c18b08aa24d42d28926808b0114342868300da192432383350672140c0ef8af516ae2cc4040852900ed02065b28b6916be0c4c34486850b4216542288b6108860fcc39c873d0f521e143c186c902ba06840858267043617742e4818e80ef17d45b1406d808a011c34285a10b2a01b40b08087066603c411483a9019e01dc5cf8ba1173600fc08c80d10c66174405b8451017e05a40c1407782ca0114036808707f60ccc040861701e201da05bc95d0b522982043c04500da011c3438685016e03d41d480cf062a2e7c5d08b5f173606a404381691c1e37c20b4c0cf008e0ea45cd803f16be1a24342811901a218cc2e885e3173a171c38383f5169207dc4ae408797362e7c07a80cf008e1a2434283a30b3e0e7c17d84910802185c04082bb010e0b1c10d85c9000e2c3c5ce83b7034a051c58885e3001205a40ee8860858f1a1c16341a9807e2ce45d08b9f0d0e16842cd85950a6e11445cb8511035217442708a5c871737c411440779be201da18ac0310715021e01f808701a502de05b82f789162e8205bc5950b3614d40b2859f0b2a136405b42c787ee11540c540b79be2119405b427f8d121a0c231410b808e032205bc6850d06042c05b8a490c62291a0d6cbaf09a22cb20d2c5a10b3606920b0c06d008a011c2d0859b0b2a0e841ca8b0915fa0a04583845704520ccc57981ad1be2058429a42218b562a520d6c0470d121a0c2018aff088614446fc89dc82171a14341810b148506a6344868714d62ac42d5896c80db01b413f8ba083171a2434382c680ef01dc08c416580622daa08cc0470d0e0ea406786fd01a216a42d38a30822b2e341738b2e80db00c41f68b6a808b011403686830d0a191c1d08395073e0e6c5a981df0a5e2dd432483370b4216545b9827b16fa1144221816480db1a0c34280450c921a1c2cf859507420e5413d8115023201b415b81a880db046434186850c920cdc0ef8b6916be2d940c58617043e01b20c5c6830d0e167c2ca81a882e308b410b41198d061a14324833703be2da45af8b650c8e140c18980470d121a1c2d085950a5203d42288b610752033c221803f0442289208ac3950d061a1402286490c8e1a1c2cf859507360cec29682f6808b0114273406d808e1a2406783a9090e00fc2e9806c81a300fc344868701a218cc37e8a510b5628ba068c6890d0e1a1406840878d121a140f585d312de18c44b6406d92ce1adc533403f8d0e1a0c01f8315031616a4538404587420e5413d8115008a03c40368047075206b430b8119010e05c40a78487091717c45cc448782ee11966fb821f963e13445b141778d121a1c0bb4087810e17c46f641ad81e2033c02383a907420e5413d86890d0e1a0c2cf85950c3213642958171043e0fdc0a78455035a27da22ac5a70b52274a1fdc03116c90fde3428683127224dc3188930843f218c10f826b071700bc58f421f843e218a163c9f7126606b62d589d0823314ac2494045822e01b408a839b072a0cf41d0827b046a05c40d686870d0a1a0c2cf85950c32011408c89cb139218c416389c282331a2434280b70632046431989f913e617442f189e317120fd42e341198d121a1c34286830b42167c01f89fd0bc6169408c8b88808b1a0c343861900da04541cd8395067a0e8413d823502e206b434486850b3e16541358b57063201142e98a530c62292c163c52b09b106b63428683170e06b418c89cb139218c44e1852b0a79046608c89d4846b2e2c5dd417793da24bc2d389ea823308d42e34115829e0e6c1ca8341008e1a2434386850d060e841cf827b02e2045403b81191392271c4e289cb0c62169c4e1892512960e2a08cc14f02e204541cd83950682020403b8595074606ec30b806d0d121a142cf839f10c605dc1358045163e174c5298a4511fe18c4268812f14962d8c42f894b091e051c08c82bc82ef2d0c5968177129603d46f6850f09a2290a0bbcb69008e0ea406782bd02ee1bf208ac14f02e20e841ca827b07360d0402386890d0e1a14341859b0b2a0e7c08a83f71392271c4e289cb0c62169c4e189250a6a082c106800d000e122c16343f782e22e2c13583ed8be6))) (q (q (ReplayFast.packedGroup 6 0x98e62381a31965097e12f839904c51e3e14a846906d91e2e18182990419007e014801f17d902f620f80bc8f1309541278344849b093412983448eef2aac3bb478787161cca3c2c57508ad1df63be8785088e11246dc47859b8a11146e047838a9a04623becc91191a110c647477384861dca3bac2450b951dce11282270c461a7a3b7c38706fe1a8a3b6c4fd09f206a23b5c38106f21a8a3b4c01b00d61d3c0f481e5044e0d4c3ac476780d61d8439247658ae60e9427884ef03511d8e148857b035213bc1d2476180360f04200867909ee15d42a4846d07491c4e2b987128ebf178c2df475588120eaa34fc01304861a7c39c875503d11d5e113822503ca07a43a783530ead1d561a987548ebb10242b0c561075d1d6635382250eaf0dec3aac29906891d462ac819e8e9f07a418481e48e93003410381e48e8f0cf43c0473f801a081c0f347398486004c34f830903d11cd623c818a8e6315441d2472783ca0d6c0f3472580d60ffa21ec35303d110e621e85990871069612081a500260d740f4472386ae027238fc3d307551c762bd84928e370f441d647198a52124a38ac22906aa0892389c4f107b91ac61248325864a089a051c24b008a028c358835702da00440cd470f86061c1a386c229044a1c1e14f835506891c1600c81228e0717342e48475031505be23c816e8e0313bc37fc57b07491bf629484008df3101c1f746f380b2036c00480b7013e1bc61b0819a8ddf019420046df883a0ffa36ec03500f51b661b185c502311b5e16782b88dab14040a344e78462179c27382148da710c405e462380ba08941bd82268b4f152c2a88490807f00fc31145a3807e169a193c03f064d0f7601f83dc852300fc1484453807e114a1d2c03f0b450d1601f83a486870d0c1c783448da3062c0b7829d0d9f08fc112408f811e0eb21bbc56f06ee393a15bc2b71c551b2e442812d104d1b2643e812f10451b1e06d80508d7f0ce411346bd8d321b4a35dc01b03c91ade3bc87368d6708bc20389448d63017405040b7801202da0c9c011032603ac09446ad843a16fa354c06501911a9e03582268d4701ac11446a180be107c1ff469f8486004c0f2469d86ee0ea2298c53103991a6e1b883a88d2f1d3c1f7458d8b1a0fba34ace7b07551a36125805d04491a2634782168ca739c40e643a380ce0ce4114434d866608a2068c28b069a1e2c3ca87970f6e03443a2865307451a1e02f842507fd1a160cc819d06ba049a341c5550cff0d5c0ce42d181da0b4415e467980360ef233bc36104c119be011802d17a919b629680f3092119ae14d80e88cd3008c0168bd68cbb110c1f7465b85a635d232cc57d08a1195e03f8655867a1d0231fce711c8d18ee20383af07e2125428184908c7314b407984928c670a7c1304631831e0322311c35b052e0e92310c44b0e8e0db230fc02317fd187620584071859181e166855e8bdf1c6c1d1451387b6144a2f6c69107e117ae16b81e68bd3004c70145e7846201f22c6c58d0e81179607a82be8ba31a4c3c445bb875e125424845b981ea0af22dbc6e51bfa085a03ac50300e916d604f829706c209722d5c0ef096612422d0c5a10921169e28c85210b45169625a848f0b43000c1e0459f81ba02722cdc5e30b61165619e87328b1b1a4c10a458384de08522b8c02517a1158e20284950781158670a83ee8abf0c8c15e4327864e0cc41d245458a02049a2a1c2d903d114f618982168a6339c41cf442f80260e0e21783c083430e0c0d04513880e0eaa287c22f09d513b6203849b075d13ae0fe81d487eb085c0ec831307e9139e17b86fa89c31a3c10a44cd858208ac0f4448b86aa0982243c2d308c5119600d83c088c70cdc230c0f10579115600d81e887f7102c1f743f7858207621fac2c105790d2e263834a8473070c11c420f8386083a1f6ce4b1c91033e03480ce869b1a041a642c58cfa0b121f2c1c30c0d016e02d83e4876719fc30e418d838606321d4c67b0cd90e8e33d866e874319ec33540d9838e036206ac1c701a905060e28140827b071409e413f838a04fa1cfc67d0cb10e6e33e8654872b1c9c36b438d8ee61b721c5c7190d7d0cf638c86a883771d940dd43158eca1b2a17fc7650d790bde3b286a6858f1e4c3a442838f261c1213fc7a10eb909f63d0875684f31e8438942358f721d7a110c7850d91087e3c286ba843b1e643be42138f321a8a0efc7a90ee907763b7858c839b1dac2c641c98ed216320dfc7670ae106f63b0857083771d8c2b841b98e460e320dac71505fd06ce0e081b2836307040d840d7838e035a08ec1c10369025604a811c835b073c23041a980360efa0bfc35502fd06960098b4a81d3073c07440e7839e039a0cdc1cb033503960e780e48333072c0cc41978396065a0cec1cb033906860e481be831f07240dd418b8d1217ba0bbc6890bd905be34485ea82d31a046f54147839a051a0b2c1c9037105860e481bc829f1a0c33b41198d0a19a2022c05d0089045e2a78e4c822b0d8471d410b80d6100a069c7a10ddd03461c687270e4902de02c80db0141020606d80c280ef09c41378d6880db09f41c98282808f1ee438140458496089a01fc077008a02a42d0859507420e6c1ca803f04f201b419e811708ae087402380290101011e3428683138227944f189b90c6604545b5403f808e) (ReplayFast.packedGroup 6 0x29421e4a5985a610f252bc22504ea1c0a52ac65f11c9292e12580450d7a109432185cc91cb18142ff88d1149509c632f86048347068c13888e494a7102461b4a518006001412b882700960282527c409045a173a3abc003000a09143ab4a4d83de0862525c4f9099129260168d0a91db23b40ea418f880a063a523c0f119a1291613589fc92ef000c4bb4a4399fa03b46544a4199d603b465345438482150a51fc5f519d51f0e0a6847f01f203da266c0030999047e338811d023e1f0a3c3c5f50be228fa266c787099a27aa51fccd901e2344251ec24303d128ee28883f09143180c45085fe9473180c2ff8661099128de1a287af065a088a51ac5f31a4928ce2ab843e83971dcc12181ca94630b6c0f44a2f805a340a515c7a11c4e0bb41a24a29829a03da3bbc1f30eed288e68d80ef195528560788cd4942717d46864a0f99aa03cc68d4a0d880a17b2504c50d1c2d281e2868e1889c309ac2704a05875a1dde3bb859a832f0d5c0cb490b968e16fa215c42b1215280e31785bc93fb08bc10a49f983fa26343f5c7eb0b3527de1d285a3096212324fac26f043127ce1ca875a87b30f6424e83ac8b6b14bc35e418f800600142da80b70de6036c2c7809f01820d840c7839304b927c60c2810493df14bc20049ed846627ae20881870b2b16541d749e38bc6061c20882330b7e1d1c03f49e18d5a0eba4efc02d1a6527762f88dc293b727444a049d7862e37d24eac31b1b69274e4a0846d07c527462cb859d086a1bca491c50d1245273e67380f519bd0f26396872f0d221c2424d850d09060f241f9416f82ee05bc15482a700a527362058e09139719541f849c999ce03cc66749c7880a02da4e2c0f31a29270e67980ef194d270670a80888e471c8c4864787882238b43c383ae937f00bc67849b9805e337a4dbc23100fd26ce11882168b2b165403f49b1855a085a4d5c2331cf1269e2f98d2a934b15fc0c7499d882208cc03f419982ce06623cbc3c7075908060cb835706c2089a0d7c503080105a60b48201035e1e5a4cdc41101111b1e27b84fb0d8d26660178cda932f14bc2014995805e33aa4c8c02f19ed263e0178cf8931b0b0c0eb498b806200945f849858be6354a4c0c02f19f925ee18b8979845e1fca4bbc0db009d25ce06d809c92df0c5c10b496d806235f24b3c1f70b3525762bc818e92b70f445f24959804a00c44a9c02f17a125460178cf2929f00940178bd2929b17d4646494587b607f44a248ed91da16fa49bc5f51aa917b606d8003000a208c49b86f28a2717b4289494181b6000c4a0494b866a089a4a4c38f0726251e12e890c92831b1c186c30d00a516d606d8003000a16d405b493f8b1e1664228493b828a013a356c6ad0e5924e60fb81fd17e124de2a7809e926b178c11784ea926700b46c8492b800a24aa498c03119e924be12383351be61e843d7492b81b638840618927870a063a276c50d09da17b620385ed0e5924960f9859a924300c464b44ff89fe31fc48ec02d18b913fe017803118ad05160a2814709fe014a488c4ef0991243604e80a10ab2066a485c433074913d62358434839f13d40a441cb8396073c04e490587fe15d429a48ff86b60d4c35348fd83b21704476c21d0dc9045e1c0803e814b045c05248eb8ef216fa46fc16d11bd239e1bc8344917b106445e48df86ae066a37fc4030fe21bfa46ecc6f18e6110c63640e78536039a12cc25904a20d1246cc50d07e1235e07a82ba91a315242a884009197004409348bf8a521bf4230c5a708050c961998460829703bc0a5408f83ee0f440474247848e0c9245ec423074922de10e872c833f00340cf414189d205021bbc1c106ed1d66035875881470174051469f86f61a7a3b0c76107fd08e61a8823890ff11ac43f47a3883a1e8a363c0090d8d083e33e820e8f2b151c3ca401f8056007a459c23104290d36033834c858b151c16243e58a8e0f92361c37f0d851afe03386be8db303d424746d586221b522aac5570db102562aa8094915f0f6c1d6430d861a051a456c06b080122861b188998aa60462449c2db03c521fe23683bc90c712d4247886180060efa42fc393073a0bba29dc3210f5d14e629d858f0a71209e009825703c90db6145836c851b07ac09f82e9051a1b023b8c415077a11b41ff46c38c8a15dc0a7414181fa050425387710d85208e02f84008d7b017c212840081b31af406c458d888e09bc2c6461581ea0afc30a82fa903703fc1d74265852e0992131c26319491bc62a786f090270c8415e8005044d204611681d4901700b4018802317ad20260e181c703821f44024887e8bbb09bc2ee47ff8a9e06723fec2a101d11fee25d84c107491fd620e84008fe72b1c10b47f1880211ac20147ed8cbe19321ddc00f077516c62a5843a89d70f6c0fe84eb0b621fae0ef86e28fd311bc0c547e7892a04a236ec6dd02051f7619986a68f7300343a147af84ee09d41a24383802a0e0a3d6c5fd06161812387c0f1057a0c0415f470186f207a438781e68b4f11ac2d384930e0212423d4c22d1c5a07643d3c21f0dcd1e960048e028f471b7c2ba84008f430bac16582b88f3f08cc0ea479d85a6079a3cdc6370b811e6616986048d9b06340d9878d0d991e561a8839e8f270c8c324443d8026095c0f4419f840e0d14120843d044d05e60bc854f033d)) (q (ReplayFast.packedGroup 6 0x11f40c5455b8ab606722acc5590339044e089819a8e031c0415e446188c2100237fc4ef0dfd24be674802f1ad11dce3b983be8a8b1514301492588120fc23e1c4790b8d1dde3f88e5708050c1e18083070bfd1c4e389841b0522100a3b9c3c10e261242398c3bf077a13bc398474d883e0ef2134c26904de367a3a1c2df03cd046e1608a54812f025c08d87508e5f018451b472b80c624ba0cfc205033d05062a0814086ef19ec1bb41cb80ba072a38dc9c519a508e633e82388a87005c2a1470980d227ba35cc069132d034633e80d08d630e14140468f853e0d8c130465b86aa0cea2f6c65f0c8d16561228a0089db00345f644eb80162fb2266c05d0ee50fce00587428793018c113418f8cbe1732047c65b011e05de2fa81630062291c6754163942a3432047c1770bea196c047849b14e9023e0bb8163011e196c5038a7882ef058c04785f50cb629bc2768d1882c7023c32d847f07e6126c0b183c902ee063c001893107a20eb4018872b19f2077c492879c831f084407c85b3029a24c41e883ad00621ccc67c8cdb0d1600ac2f1822f13da143c62b89e11836063c5e843c982c60fcc24d8a67011e196c00183c9164633bc6908d1d0046091c5eb8ce314c6133460f43c98cb6284a123c22f148a07dc347416387e6126c533808f0bea196c001800508fe058c12384cd079213ac6828d0907a21e743bb83ac89d7072c19a894b15ba1ac21e4c003000a0f240e58980879300c4615424788fe299c32d85f5011e0fcc24d8163048e33746848ce91a0a07dc1e88a04848f11fc533865b0bea023c1f9849b02c6091c002894b045600ac01889eb18362c744978c56848f1f0c1f9417781f228a20b1c00519fe0f2407c85b3000600141d38247066a37cc4a58cef19c6348468e87a104560a5c0fb85e30416058c275817712c60f2c5eb88d1099213ec02a42479aaa35d46e08dbd0bc603e40a68003000a008c0148bff191a27b461e82470bda036c202890d045627821f9c65b0bea29d453743c983a21334384408f87e6023c32d86b914f20f2424d850d0b291ae638d83f28b2b0eb41e283c714b61d3424143f394ce196c2fa8a6f093603e40478d191a3e143432f8e17080a102467785c70b9a307c014802305461cd462e8bd7031616744a0408f8bea196c533847f07e6023c53a849b14ea03e400283a70d7200c42ca46b994ea03e400283a712da029435c83d100620eb45368c2a8d7300c46bd40a5800600140524595949633da047c3f314ce023c2fa865b000a11fc1d38a6f01f2126c2ca80f9074e36fc6ba8dc10cbe29ac52a826b187a0b0471686b9043e37f4397821514be0eba2caca4b1a3d0fce32d85f5011e0fcc2ca8a7501da29cc4bb803119b525de24d8a670cb6001423f83a7006229ac52a8a711835165632d85f507e629d44b689b90936299c04785f5000a11fc1d3803101f229ac52a8a7118550fce533808f0bea196c002847f074e29bc07c849b19c6347c52a8a6b05821ea460f408f811e17d432d8595148633fc68083f31a11165632d859512ee29e424d865b14ce14341e48e17075a101420483d11a5a29dc6104a79806233c24bbc5950e3717d432d8a748b2b0014533871b129608ac19a85f50cb634645378d1f0936011460f81870812165238dc9770bea196c38d8a7494ef197c0eb471b893617d40188d771af60f2438d497794ce17d432d8db914de36fc286849b1c2e1014204865f187a075e12585cc811f17d432d8a67000a11fc1d3808f12ee290c07c81d71a0e292e1698a5483af196c2fa897714ce023c4c081d692ef299c32d85f5011e075c0e8897683af001467f81d71296091468f41d79b7e2e043ab408f94ce17d432d847f03ae292c521849b148603e400283a719ba33a46838a551a0a0b040474a4b94ce196c2fa8a75093611fc5398005149629da4bbc03112ed29de07c83a712620f4401883ad183629b63998a55071629b253ac031148129ce0188cf683af196c67f865b0bea29bc24d8a67000a11fc1d381d7066a37cc4a58b2319de347c3d082490f5e00a462e41d781f235546df8d751b7a292c52a81f703ae30f2537cd0d01da32aa530c2451457197c2e4470384561c0a506c32914c1196e01785f50cb600b46ba80f11a651e9e11787a68d6308ec1208a2a8cb700bc2fa802d14ce000c6ba8b5b01da32f424d802117da1ac46a3865b14c607a439f8c2f099a363432f87890656239633a86488d6300b43588d690bea35d4076802117da29bc65e849b1b1e0534533847f11ca361c2868a071c2e363420284090cbe171c2e68c2f054629740c548e5997a362c0a68005074e23946c6822f13d6178c6178a0d13c1239665e865f14d623946178a7185821ea2358c5f5005a299c0028d7501da252c65e822b09361ac4537c02718fd1ac619a87a11be62d6c49787af185e1ac44f58d8c94db0b047164a6b8d0e109432f85c70b9a0a8c3f4497794d633da0a2c0db028a25da3d3c4070b9d1c2659187a719c50fce24d850d0792110c1d683f30e7a0f1c384848294cf299c499c02f14ce17c44994a678be2299c6914a6b963a1d5c66d4a67806233ea3d3c773183d075e1608e2d0f4e075a532c65f0b8d298e169879d03d2081c126832b14c30bb47134a5f845610142e64a5d8b321bca52dc50d07e5029635e842504ae) (ReplayFast.packedGroup 6 0x1fec1e04a7d81e20ccc180477580b2036c498459b87a2166a39aca7d0e6a1dd2579c299070209ea4f5c33513d637ca578c65f0cc210ea577cc3d00563042576c65f077a063c4e285c6924f030c49380c490bb001400087728ba309bc2c185d11c8902560338095000d1f9e70f8e1300fe0ebc0c287e683eb07d40fe8cc29077217409b883a87af0f341eb8dda91ef04bc09988f68faf071c0e187d69537370c2f88dba86e70dcc08f4a218c4a0e924adc2a704150f6e510895b07b60f4c6af4a2197c235640fc8d44902b2f3c54d8bca8bdf19ec2f747f78aca159c4af47df8fee1f3405985d70fbe328c5e481f911a51fde4b281eb14411f7e1b985d7023e328c5e481f910551f3640a87df0f9a1fdc1ba812d023d2bae0fa81f717f92a9e5758aa717ed2bae0fa81f7181104f607e813c850707ac14149578ace255a573c6430f05025e1ae8096815b00e414480ad01ad2b8e2c9859d09b12b8639686910cb92b2630485fc8e9b10541d246c38d421d34572846d159117962f286c30c312b7e28f8aba8f471e8c03287fb089a1b7a533c2df14021d0c5338602890b12140b681248de3019445f40d9851e0362050c09f0de20282552c64315492b7622683fe876f12d41dc83b7077d2b6e2a883a4817711c405d4ad985aa0aea56bc02d177d2b560028a0105be12e404281ec95a715cc29b4ad181da130a0d2c1a51219167e02c859e86af03d426142f386ae05b42ad413d85e604cc09e48e786a6239a567c57508d60e92566c23b068a0dfc1c382288e1b0a641ce83930e192b2e02f88be87630ec43794ac98ff60ec42918400958f104411885c0958b0cd4180c2bd06020afa3a8c491091e145c26a83a482f7060c0bd83570ea1039e208871e817702ec073430186021a8c353876b007d1d0e00b8742958701ac45f48fd882208cc47e45bb8a0616ea04ac0670cda14b435f8339012a0602560c41104661a5255fc4b90cd91a163428122957b14a42484abb85f61bfc4c0470f81e20af4387803e93bf019c72881170649268e2b383a892fb0c0c1a240d9832201c406c456f854e062a174c2f103d60ba2101c1c50a8203f4101411f8ade02d42eb811e8c4311743104343867e0d0c1bd82248b4312bc2d0478f93be3352053c78f014e1c02261c4c3172924f6187834486ab0d541a2832f04c1235625c84ce8ca7070c2a3865305891cd61538734810f268c043897c862304b4179813e82930c442808148919f11cc1d2483d88ee1ff2415c82b119e20fc09b883c919f04b4097893c905723544158133119d112e2b2844a8d9b15a409b86cc8e0311a43804ab795762adc6d8823318712aee6b08c270462353a55ccdaf1b62178c6d94ab7845e08b46214ab588d63902134cc8304d235aa559c35306f60d12558c5e311d929c636f87f508a629c2254c4a907491fae29783390c99143e0fe87eb0a1d2ab620f87609553110c1358a24954f368c0fe8d48954b12143024aa3996a07e465b4a9d83ee2fac1e88bec953707dc5e6495b97c6256c5f04a998972123a25ec4bd077d1ad635a81d8835706ac0c64a978a36100254ac6fb062a056a380c29501ad12de0778019096e1c02549c333057d1dce25a87018ee6123a261c4c30e011dce26187728e63130c39844bd898612f22a9c4c30aa51bfe26186fe8eef130c3bb44618986118208bc4c3022d239e26188e6946f130c51b471389861c4a531c4c314c510ae261842a8eaf130c3ab472f89861cba266c4c3099927de26189f6917f130c45f48bd898622f212cc4c304b11cae261872a8ff7130c3fd453b898614ea126c4c30499067e261819e8f13130c3c447af89861eba2d3c4c30b4d1c36261870c8eb3130c3ac470789861c1a3b2c4c30ec91a7e261869e8ec7130c3b1476989861da23b3c4c30ecd1d862618760807f130c01f45a38986168a193c4c3064d0f7626183dc8523130c14844538986114a548c4c31cad0e9626183a4868b130c1a24a8f80020ffa4e2c2a30e691ff604987fc8f4701943d141ad81ca06b44e24a8d8d9622a2543c41d0dbe00041de4a85801e2032541c44507dd0ede00183b6950312d42d0481189720b5430245b7845a16dc40843f7845a0fda370c6e10e6d1e6e37d877f0f36085a53fc0f11cb529f612281e494f70cd415f4a79888e296a53ac4b5087d29ce2028e1694e310741de43b7876e1242536c5e31215282e5368a0b025e23ca536c133025a2402535c4050b9d130e2618b5b005e2c72261c031005a2c8a04cc0991d1912f625e84c30749299e1878a5f853e0832525c59907cd291e2638602948b0b4c3014a438812385a51bc01b132e1c1c0f44a298f060c1408c4a159902321c2218c7e940b076c302455389de154c1d249ef87020dec1c8838f057e0b82338c6711bc2144469f46718a1a142c6a0428384e60a0c3df867088970f0c225455980be001a0b5c475086d059e0b58167000d0246048855893d7001415e49c5853608924dcc23b040a0792380c2d30e0119de14f8676860b12c424841cf860a073a473c30111cd045e180894b022e37ca4d2c65f0fda19242bb85490a65242e4858214932f006c0f3449389ae124a4c0c0f509211bfe46886fe92ef00040f2496d80d6089229cc54b0a6d078e16981e28a6b14e429a854b0e49258e1208226926303044d280c488fb))))) (q (q (q (ReplayFast.packedGroup 6 0x47c06a8049151a13440138c4e809311d43168541025e162c26e84e509d2012442287cf00e208e2097c3a50aba04bc1d3818881ab035447b8833026e2152097c82b07c610dc02b812f00de205411c81f504c6246208fccb11952329c6558aa91959021e0c781750bda152c06c8acf0cbe172423a83a50af217f4138830b03160a7415480c7050a0e4c29185270aba1834307864906a602442d9862d04d20cec170868d01f205743ff8437027205241d383b500660f2c0d18087031209f40d38541094e1d4c3ad87b7072a07ac0c88989136a238c4d4811f130509f629f84a70e420e6a0d3c8c1119a221c45188ab023f0dc408f4087874a157431685850b161374024839b0f561ecc3da87b70d32069c13e808711921a6c454427d8fc21a7440c40878322021c06b41a38bea1df457788b9101e01c44d0418983122a642a0853f110e04dc4554189894e1d4c3ad87110f6e0e543da839b0312068c0f58191119a1a6c45541eb903a1a6c3fc41a3931204dc4714189935e205c0c888c682eb197c56440918cbe17f404881138c121922048c65f0bfa172404884cb031e11d4138811305aa133c0ba85010c12062c30785ed053a0aa42a58acf074a149c2bc80c7031200bc6ef8dbb1a7e325c6c482e70345062668d802b18c105d6089865f0b92063c23a815d0726062a0aec27105aa0d4c32f85fd0b92063c1858345053a1d9423a854b02ba05d40b687051449057619d8a510d1a00040028684822709c41a983130cbe17f42e480910996063c23a85e10c360c2c31687650a06152c32288df04fa1b641598337066a0cac1a282a7053a0aa436a895d05ba031c08981eb195e34a46938d0319ae31844fa826f0dee1bec0ef8121062a16b42ee85db02ba056c26f845b03120dda0f5c4cb105604dc09981eb1059044e265895d0db2140c32f85fd0b6618b416286c9069e0e942ae852302260dd441d88550f92214c42d867b08be1374329437581fa23da1a7c4db09fa04ba16ec54b0aea38e2162c6d912ba031c6308caf1a52340c1378847137603f444d427d84e2197c2fe876506a60c2c170862504d104be0978137026620c4417881f04fa20e2097c6c9051e15a4097883b10a2214c42d867b08b6194a147c8f511e623e413ec56508b619f43294269831e152c13883530cbe172423a83a50a4e15bc13e4091831e197c2e484750bfa09c418585b301221d94281854b01b22b3c2d183a50a4e15dc2bc85730a4619241a988df031615bc3078285053a0aa413482e104fb25dc5284269818e0c4c3168335028e0354089826901fa232444f88bb115222141ba86cb023d09a64268857107e07ae0f58268822733046628ccd19922aa466540d98cbe18942fe40d5953e1f5c55089ad12c2279c43688c30cfa0d3c17c83750c7e0b12048c65f0bfa1d9425185850b02136c13882dd01f2063c32f85c908ea16cc316854b074a15dc2bc857301222a7c4898aa107361eac3db869c812311d426d854b074a148c2b985790a4e2b3c2c585850c5a1394274804907361ec43d987b504fa1a640d384a5074e10dc03783e501b2044c0488845106a21943e780b1051e035206cc3e31161012653489af10e60f9c08980490066231c06c8816894709c416f82d505ba03e40c7865f0b9211d42fe830b0b6618b4465855d0b221d3c1d383b5086200641e586730bda256c29385790ae615d43ff83e70316183c142829d0552013c40485870bde128c3a987110f6e1ed41cd89190d3a2aba2f7ca1d13ce2a7c5448aa112c226b41b885d7069e162617885ee8b0f16242c38a99153e194c46148cb831e197c2e484750bfa232c2a58a209533150429f88c694a3062c1c986d1067528962a5817502da14bc0918011086d232e32f85fd0ecb18242f6474f8e9e1d8e33985ec8e9f163c0c7865f0b9211d429385770a46192421b818b07260a74346833a8e1f1d9c20a841b0eca1d8c08546d381ea1d0434987371c4a08bc1fa467f80ce0ccc1a6870f044d18560058e5c890b0b2c1678344885f14b43368463066e17ec30a864a87fb0b5415e8a99097208dc09288cb090a153c33f41cb8a520ff20d4c111063a2a520a2c1450f4a315c0158cee828b06a40a28cec835306a467985f1039633ea0d4c0f5096a33ac21781a907be0f841d285f309ae33ec34bc5a30919166e369843114a1072e00685f514c633aa052c05f00260294003414580262bf467585f50be633cc67d81cb19d233e40a28acb19e22b54512874f03d20b6c2cd8bd10f4a081462b83450cea1a5c189831719a214b433685fb0c9528960098afd19d617cc67d81cb19d217d46798145159633c467c822b04ae289256ac01315fa33ac2f98cfb039633a42fa8cf3028a2b2c6788cf903ca209c1158a2599ee101c2c68c570f4a2f442cdc02519dd05160098ad50b3617ac677802b004a315c0a28bd08b37004c57e8ceb039633a42fa8cf301e6334467c81f3144a08ac12b896f19ee1bdc0ef8cef0b3633d2512cafd19d617d467980f3000a004c56a874f03d20b6c48682a5041a33bc06d802b18ad1a5e223826f144a1a5c28184070bda33da57ec01306ae130c0478cf295ab004c07c8ad519d629042614ad5994e17d467989c315aa1cea34fc0450d3e1a3257dc5f119f52be616582eb057507b616f81ec82d316a40b44af58ee2) (q (ReplayFast.packedGroup 6 0x152c5678115007a10ac1d2825b08ee0b7c30686d5015e0344013811e807b09c432f85fd061601242e38625019a02cc1ad83450cea1924197803d06b61b5416f81090132096a01ec2710cbe17f4024835b0616171c31280cd01660d1433a85ed0c920cc42b9855d0b2639bc08a854b159e0df455988e706d216cc3168091007a02c405a83a912d6210c4ba895f12e2138c0e2812c816b1eec3de8e710d8a07ac4b481a7108204f44a140b192ca234c496837312a900f631680b1038a02d40198043007a0f9c41e88031002201c402813b027102d617c80b501ca04fc36087b7075223ec14688f081cb138c2748912816b0be405a80e50d3a1ef4362813f09c613a454440e585f22a2c4f28a1b09c60a3205ac2f901ca048c05a811d0db61b1413c813f05d2138c2748a1c824722944ff89e913f619f4274845d0405039634e83730f7a1b1409f84e309d2279a058c0b1103e20844128373105102c609780b1109621bc1b988328163070c2a080b10246039426e887506e62132097c1c310d221ac424885310ce0d442e982870b11048e22e887706e6213a072c15d06ee21e2058c14110690246138865f0bfa01241ad830b0b8e189406680b3068a19d42f685210c920cc42b9855d0b262acc08a854b159e0df4473832f06d216cc3168071038602443fe809301ca00cc7198437015220ac1d380b1024604dc0978141907220dc418813b88ba035209bc87510e2215c426886505161754141412f826e1374429885b10b204b622e815c824721544368137106502c617c814111ee244c0968a1c81230124138835b0cbe17f418583450c920cc408a837d11ce01c42f6854b159e2acc197812302660244502882703c220ac21b83bf074e0f9c01980b08123096c10584311056024402b8a0b07b6010c54e81b2824709c432f85fd06161924559804906b60d141be80c7066204542f6850311ce0cbc18984050456034416f825b041610c4008882b0122048c02b812f0b9e31dc5758c7a825f32540478ca081a3031c189822b02ea02bc62885cf1895033620b8421074a148c3b140b380920a5c150829f047e093c12883930cbe17f431285c704e203441d3842d084e0e9433986490bda0c4c2818527159e03342bc81150cb6031c15982d50daa04ec1f38033015e047c41580710162312462381f718a502c6099814905f20502057c0c702da04bc0998149015e03f405980b082db031c03881890392237450a8187183230546098aa9181d04ee063805702da04ec057812f00e206260c488651c8620c20c4c37501fa2a22057c133029203f444087d5015e227209dc0c7027606240978133029203f4058c87b01621f4a0c4c0c700e206240e4c13301fa05220c4c02d142904ee06380b3025e04ec41540b38266052405a80b301fa1f4209dc0c700e206240d9813b026631c40c38c16836700bc6024189818e06240d987df03ee03f40998bc283672f145fb844917d90626063813b03fa07e40998c7482db047c415881503ea2a8a068c65f0bfa034408940d589ba0572068c1b301aa012414f8297049e094432f85fd0c4a171c138835b061616cc31686090c1e18342f68091031214740b68acf029a0cdc21b82e108b203e40688a9f14d22abc54c84e506ed03460e0820f111e22c445d88a91186231444f88c905e213942b6836f0baa03420d9c0d50092094432f85fd0c4a171c2d9862d0c1218342f68091031214740b9816d159e10dc48b8909110a246c480891912261164340856b09ca194a06ac65f0bfa171c26581890c1209c4024835b0cbe17f4185824f066e0b8407c866d029a0a8414f8297050a18942e385b30c5a17b406a851d0a4e05b41d28acf07ba116442f81cd09ba06cc13181c904720dc44d187bb0f7e39c416381eb120623bc48787e30166175c225426389ba07042b4813702ba28444a18a19137a289c3fc8a2d0786175c05785a90c4106ce26e81b3047207042b4815d143226f41b98a2c84730a3c43e41b3836607241b889a30ace13743dd87bd1ce209fc26981eb12060f0c48741eb8a7e0e6a0e4c91f041e22220d9c4dd038215a41b7815d0366069c3c685410d9a0e240e441cd839a15a40f5813706de06cc36d838d04f21f044d1896505d227a20f5c8a7041e287a0e6c883041e24520aec67d0a7e05720c4c049047e09441c9865f0bfa196c36c81890ec9068e2cb859d086d0646151818a8123024423987c28313152c2998593086d05d61ad825704b20cac170415d839a39c41cd413d89ba04f206cc65f05460c9c472834481ab197c32485ed0a9615e40b98532819b152c2b983a4812313f41f140878bea31f2024c18f02ea17b42a5850304e2197c3248353062602442e484750bfa16cc31680d9159e0e940c5856f0c1e18342ae85270af2148c142829d0552031c04382d50f320cd446f86d50092035409781330292071424b849901fa069c33e839b0f561ec43da87b70d8a1d1406687d10d3a1f62066c0cd08be04fc17c888c829304e40a48907015e27620a4c0b1016623a209cc80f0f9a1fba099c3ed0f961f1405a87c6825f317c6328c5718ba2aa462c40d581aa125c24c807101fa04cc43a887310ca1f3c33d812e826720ec33d8133026e0ddc3e4845f10a504ce3e28839106204be22f865280e32a3436481370266207a024c0c70c5a) (ReplayFast.packedGroup 6 0x59432786470d060d6419d855302a20e4c159825b039611bc2e5415184be054229cc52905f6260430b861111ae17ec32345318a6200a46454531805232646098527845a12920a8cab7112225fc0a888da8a3b00a464e451b8862063a1fac22d07e914662188aec8a0b00b438d4501897200f227bc78f006211f2153c22d08120a9a278c0f5102208dc15084f106b21e0a23ac06304fe11d42dc44f1902208dc46a866715a5139e2a4864a89c708b40ec44d180b21342270c49b115d137e570808889bb33540138c6c89b7017426cc009000d134e28c85aa89a3004400344cf80c6045e08b8a7a899711f469944c7805e34ca257c7fb0bf912a62cb85910a6e0712253c22f0d161a4c4d881d8894b07dc27044a3805a335a24cc5e3045e23b223bc02308ed125e016803119a9122e0168cd488fb00bc66843b7896a0edc43183b90ae614e223dc407150511e60148c6c88ef31b45ee87a518490ed611784070769045e19a811705790ed636982a707e2045624a85031301013616f8a01076a013408a4465898e299a08ac01b098e04542324475807e08a213fc53b065209fa233c00d09850d5e006835688bf003c10443f9801e1dca182c51906090eee00785230a360d4c1dd886107f2001a1a9c3e106a5082642e820888bb08b43f9445b88021fc4519430d861a014222cc4fb09ee0142225c46b15b5033635380cd021510de2f98d90886b17cc67d442d8be6342a215c02517d1054e205823103aa1ba434482f715ee01fc0a983f087fb09141e443ed86c609843c188ac86cb0d942ad43e988de1c921f2c39905010f763a8851f0921028602f80a087b70d6444c43d388de11e454343c3896a169414883b8839311340e44091818215fc228407780ca01ac03b8090877b145c2d043a980060ef21d0c0050e3106064f881808737122443043958aa212a21c3c603070e17f21c6c00f1cb90e2607a830086bf178c13581f88233155408c835f08a90c6e18d8da713aa34e218dc38906360c746e143899a760c646a0438786be04621c1c18703510dd625a848c817302e4028437388e60f8a18dc31b062e36d21b8c29f09150b9e07982e6847308e4180436f874a23443a8423984720c8419487070eb10da600a84b51c220d6c46783be86b712bc1c1435387be0e92132c25f04ca08a21a7c85d15021c4c1db415d802a0572074c92701d219ac1c98630866309ac536430b83ee23b2184c41b0e990c0e0328adc85f30ee41e0846d151d0bc621383df001e0ef20c6c9f303190ba625a803c84c71d0413142e780d214ac23042c788221ab41d542c5846225ba0c4c51f03110ace210841707490aa620e87a307810a9e1d78e7f0e5a0b046fe853d0b710a8616a82bc851f070c2a38530851b198c2ff428b853e24f2143c00d03c9067e181878b05320e04579820b0502018c0cf428586520d1201fc27504ee00fc55983c881bf0d143d7806301be24c2141c22f0d1109fe19080630d9e0d1213ec06b1575025e0018001066e118c384852f012e060213cc06901e622fa138c3c507dd09a6004855884c71ccc31d424f86c61714132423986060c2446b420f8716061c36e420389e213620d9c3930365027e04e809f045629aa0fcc231121507d62058187136d07ae0028ae5017a1a840e6c8d109ee072622783a4838f2b9420f84891159071625581c189aa12320d9c2a5126106ae0d9802d035506ce00f8c5700462efa0d5c02700422f120d3c44714f2062e1f48e44829f08bc2e841278006001439141258ede053a08ac127024a03ac08a41898a2e0e920bac495007905ce14b829b121905b64d2803c82c312fc2a2415d80be1b0a0a4c1d1154d05061208acc827f03bc1fe40ad88ce02b209ec0f1152504ee2a58ab482730b545234137801a26e2099c32112c504be1ac8ae6825b018c52b41238026298a08fc317056104263ab800681cb00344cf40d980361cd433c40d5880e08bc70b8e010a0a1cb43998dfd043a1a2c10b82150b8207540ec836b050e0d241cf82f50c7d03462fa8d72818f01b414d86230501023623b843b086a02341df40b5862e2a5410c40a787a60f4405340b18822139a057c4f108f60e92048cc7f04d6322a039c46b08ad01261a887950a8e06aa021c02918a900f6024803d05461fa41388049007a0a8c32f85fd06160d6c1a280af11ce0df4039847d008501ce02489c50079010e32f827100920d6c2fe830b007a0a8c1a280870086031c057837f0bda0cbc1b480d90b8616cc316818b0b3211642c98e6f01221834072817511be1b5441580b1016a034403980d507420ea42eb895681ab25ac4ba87f701a901ce494888b00e61f92068cc0d0052306a057c65f11c9021e1c3837b0c91010e0638049007a170c1dc827106b6197c2fe830b05460d1406c818b0b32164c33a860d0c9217b4189832b065e140c072817511be1b540218087015e047c01380d118a2302c2048c4c810f07cc02b80c70396007c04381f915ad021e0438c8281cb0d6c16f84cf04b61a1c2994043818e07cc02b80e50366010c099802d1909010e0218a0a81cb318c0158d1c819b15e41be817302c102ce32685770c9102662358acf152217b2048c1c1038e1f6a01ec65f0b8e1014138804906b617f41858625019a02cc1a286750c9217b41898331065e239c559837d0a06))) (q (q (ReplayFast.packedGroup 6 0x263437482ff05ee0b0c080856e823b02a40a981f7131a1b9c38586e51bfa1ba417f82c300a2025c08f811d09ee07bc030852d0cda0ac424a8313030102a60168163015104763728dfd0dc61bb40f882af043101460168163085e010c251802d02c6014427b80f3015300c468d405182a600b413b82c3004600c467f81f7131a1b9c38586e9062a0bfc17b809717ae02a40288c1f0203382471681751a3d01460a981f7131a1b8c0ef80f90006001404b80db0496347c6908967079601444a040a997ae053407c80a907920c4c0938c1f030e38b408084e90239049e06d8126823b0ac40ad815705ca141c08e812b062109de016816304ee10be0188a2284ef054c0fb898d0dce1c2c3728dfd058600b40b18031141e047e18b8a4d023d054e016803102c615742b082771a1a10bc27b8097099e347467f81f70ace04540a98d1305d2347a13bc1631a35091e61e87a517fd058e0168162812321fc04841638bea00c4229816308a6091c021809714de03e40a6800508fe09dc07b42478062114c68e857d19fe34842528247045608b468f851b183d15f60478d1284ef37cc13a827712960cd4395816d090a099415c860f0519114e2fa802d0062025c22984cf1a19114e2298cff012e15b470d8c1e8adb08b42b6457780c21d2a2b3cc1f0046159a229cd131a1a158467f802308a6025c2b7cc1f0acf1e945eb445388120aec2298aab090115860218d1888b311644a0455d9a1a03d468d455b8062187a29ec02d183d149e11684091cfd14660188505805a3432251c03103991266011802d17b1122e2028560890312041d743f58aa2132215dc6fb0dd20fd2153c485068a0c1c15d4115854e0454229447987961ad223bc02d1a3d114e49287370e82389434983f4830700c42b2417982f2060a1d4c18f145610142f0841280eb1fb403a818e874717842ee43398886296a12dc23711aa0a8416a8aa4839b00b468c41398272183c56c409780620cea036c0150a31010e02180970382025c294804300ca100c37886ef0fe2071403b404380da010a0e2c529000a000c37e84030752106c2468291077d05f60168c54812f025c03680bf80623572036c09700da1ae4384852f080a05f405f81c50b6a00c46ed8ddf1bba07dc24c41c5817e01b429786b90e1205f404b80311882376c2938dde817f01b429786b90e1205f405f809b012e28ba036c06d017e07340e0c529038a024a036c1cd017e1bc403285290806113c3f886fd00da025c12d8505072a0704184425b817e073429480650fe2100c37e83a700ed073603680970945026e29787090d72026c2b540bf812e02fc384852f0d7205f40d0c029124105f607985a6817f00c40368478812f00c404b409b86720e8c35f80bf013605f204bc1cd08a61c2420f81a1012e14f404b808f04b5114e0e6815d08ed02f600a8453017911de01885671a7a073424580a900de159c04784768917159c0e6802918d6023c134856e839b00c424581cd0ab6025c49b455b839a159c697448b839a122c26e85f50ab9122e0e68567005231a20e6c03109161c242ad841d0ad62adc2bb81a1091615ac04b81cc8ab700c424581a10afa156c04bc09714fd16060118bfa8afb1564245856b011e1bac04b81cd045a15de016856d9a3a1294690448b8062159c24541a18062068226ec06901e215b20d0c5f509ba1ae42978069034215da26ec56709b9068607881a08aef00a40168c5a83430cdc0d0857d0c9d068672883370342060a2b7c023178115ae2b587088adb025c003456b87461afc12787ea8acf00c42b3456980462f7a2b3c06d0ac700b4671455d805231e2021c02d0085151e29481c488b3036c22c409380be024c1ff84030a4622f2049c05f089e072445e8a9680a70dcc186809300a5028635e84250141046e08d8e2c8a6303bc56143a9882a154420e8a7480db00c403641438126249a029c0c704490146028805302861c3410541eb883e0c0c0f5436380462f1a12dc7a50a8d07362fa8da680db01b41ac40879c0e158c082406d839a01b404380650a62096c2ae85f506c636dc61e8dbd1b7e07dc28e8405115a2a5c291861f150a0d4c1d44363866a252c13288ff06c61e4c30982b88abb14c4043855d04b614c40438065039a159c36f844d0da2197c1714567958a0194036847f187e36dc6e581f70046300407d8cc70236263437482ff02ea38b22b2c02d19fd157601680030552344a2adc5f51879154e0fb854588221472298c06d011e096c562802d1425096e0e6802d19fe307c11684a51a39021e0e6806d0a6215140358335129637cc14b8281071e021c32f8264839b01b412d81cd0ab201b412d808f0f4a19a212dc55304b6023c011802904d22f1a2acc02d1a25073600a81cc8aa702f400a841f0d42114c411454b805232320e6c05f017a2b9435087710399151e2fa861e8a8b00a44a6453d8bea36da29cc0df0f5e0cbc114451d84662ac2036c06d069d094632f818f0b8e09443f4443f8052325a1a7c02d1a3501b629c852902ca01b402f882308460d3a1acc02d1a410d3e20181c503920cee014891c84b700a46494165869e0dd2036c52900da001437e815188061fc403bc1c500ee163c33089f7013318443234077813210fa036c6f10a3a14a40a686f10e3222fc55e8ac30926184426a807700da) (ReplayFast.packedGroup 6 0xcf40fa4151868a1e241f940dd80b2004c12680dd068902d61a2824d07e5013e0c1804f101602d40068151038a04320a8c0310bea376c2878c4105e200a46ef8ddd192e09ac03284af03f1013e042880b0be602d42e6802902a200c4609839b009e31120a8c80b0b9a00a405a810d00620e6c006808505d238440278405193632741af8c98809f0034174885d1c2212d415a83bf06a6198449f85fd124e1b54025804e821b00c41b840b59016043401880b500520dc4294802d18ba01940a886ee816b17cc2fa800d010a37246208cc90052377c64b826b005a376c406806505b20c5c0c389d7016a1bdc37d850302420c5455586ef0806055c1ec840508820ebc1d585df093e0f5c1bb410d87ea00c429e810d1b9a371c6e78dcb0462102c198410d86b209ac016842f1baa04346eb442f881234740fc8d1e87eb202c2e68031085e00a42f983f5193e134e296843d8c7218442f6442f801a397401883f58a7a15641b8803d092a00b46908d1908120ebc24b872d1bfa275a1b8c5f306c300b4691435187820efc1f0830885b3023c50742558346063a0e2c1c50ee5078617484b50ee638441df81c508e610ec2cb83e68323197c01e81a3031e29940f085ff09f213242cc819084a7000400188be83db17cc60341a383460fd2042c0850a0a059e0f681670a8603bc2ca8a2905b1013e0f2872705fa013a0f6c25305be08dc16c843d0f05059e00b823703da059c12a42d989720b7c3024255940208dc0f682d904aa1ffa16cc01705be0d440f642238476079414c822284a7005c16c825303d102160428504833b2aac57b85c8810b134c55f8a0103da0d840ce8085085d09862fa834e82270a7c130868f06e2044c1464505806217342e385048b9b17d4018834e83db03bc25c81ec8b9310242ddc5bb1249171e00b8ad08b5f1de42d740a986aa02a22d7c5bd0b5e194430d85fe8b0b017c55644bb89760144026812a8a0f16442c244bb896e04e425d802d083112f601f8224897704e4018850686c700a401883628033006420d841506a612f2257c4050ec1129603284ba88d70e9c252428f8cfa0a3a0f5c591095d02f60f580bc80ef11ac03b45518aa229d22e1c2310f3514e6031853882fb17c4601417582ea05f463a4175805205d21e9c8b3168e2b1a11cc65f04710b8e19a89df02d908e617183d30471170622485d08b6b125411586b48b5b039c45b8ac68b1b071c0b245838be6141c6f0441f8466104403e43a98822107a1d1c44704de0ea411585830b1a1bdc2028121074629922d5c0150ee516a618b845c883f09bc0fc42f185e2197c11c40bd800a1a8420f80bd0801169e2088233133a1d1c3af45a59356098a2d1c5f31a45168620487e6876317cc6ec40dd81ba24321b2c3b102a506661b28197033219321d8c4c10761163e20384de8b17190c22d45898aaa353a059c03d0cbe02cc3fd448b807a063c24a848a8b0f1d7c35b865c898b110c1fd44bf807a12fc262854f0b0b148c2b3423984720644171457d938e0fc22bdc0db001224ea2b0c0db0012013a1c1c22d070514d6283850f9b7617cc6f045078bea277227ec3d50a1d10664d38d0e87870b6c302439b81e60fe21b4c00f096a384443083df07c2168c34b84d70c220da45788646870f1bc40f581c4819f019c06742a184fa147c28b854f0a0e11d2125c419060507c61f0835309ae1a5a0e3cac3038e07120b2c4b5078605940f882a10ac2092c1cd410f802a043a125c51f074a13f41c340cf81e614ac06787f10e3a115a063c6bd0496109434680c70145042e29a810a8adf01ac1c7839905021c52257c625095d159e03281c9080512ee25d84c10ff6072429184028553000c00282a914e10f0e20e885d03e20f0a283c4ab059618ac30141d7884a075a256c4ad07b90f0e1e186de89e317c46b1425b84b613c2095c12b0a0d158625a82a107b9155601885068a9f01940e482b307fd146e17582cb11ad141e4cc8d4689d32fc40108cf281531ebc05444338be636821aec22b1cfd043620881f8813b001400680db04ae10f405b809d08660d74086819a83f3178c0fc418b8316296a252c61d14a5045607a811488cb0e7413d4459846208cc6a140e181c2249a0d2c00d00c6090c06d81a488a7004c51e442f81de1cea1f9c205050d0fb62048e1d12490f96035896d0d4e0dec1f28342879717cc68b40698a5601a455d43bd99ca014467841e783ce297c0f4435183ce19dc0f443118972064a17ccc89004e33ea172c01309850ac62048a3a851f0d4414742938aaa0fb20d9c299036505ce1cc817280e715ec0394169852605a2026c04d08c90a8620a82f88233155c08c42778bca0bea09cc0ed0271096e07a825a809b01343a14239883a173210cc0f5047107c620d83bc8333153c0cc41ef81da2b620c0c0ed054101460e88050827b04f433f8381069905d60138cda82c717cc6d240bf80a202fa0a9c00308b104ae016803119c5047e07780fa823b0dcc52e83e28203189c301409581e60252054c063045101460188051005a3472028c03101520404028802d012e008c6558cff07e62f5a054c09702a607dc0168051020202a401880230ade32ac5eb822d0c2a1a2418b84f6820300b4080804300623462080c15300a200b40fb8097015204740188023020213dc04a8cfe8203)) (q (ReplayFast.packedGroup 6 0x7e60178cec83e300bc67a41eb84660fca0f3c4370be6075e0178cfa839f00f46c841c58bea367a063c2c30b1a330205dc02b1905028e34681d7084a1af4343854d0146031c06d80ba835313541b7419587ba12ac1b7409f81b6002402c8511063a027a0c9c05106a500460088193032a04a20d2c80b0f4a025a0cac1950681066e018819b034704dc0198562833700c403985190336025c07a87a51015066e016856d183d06360c684a0827f07bc0cd813f11aa002c0e7419b83020b540768811097208dc179812882d70b54188825a82b708b40b885a10de904de1a7812380a20dda04fc09f030a056c0d4822104561cf42be410d84b2063a080c5f11bcd02160288073806604aa025c1c100e500ce042828d0066012c26681f900e60402042c04b101600cc3d28013040e048c042810d026e024c31286c70c060b6c05a83930cea03dc29783270c9d04de086828d024605aa086c03300960a340e0810c80e7017c56582790a521bf42a387f10806108c03986971522193c32386630bee0adc30c404b826e0214019804b05da048c08e815102d700c42c14151848a1da4353896d00d6298452a829d05ae2aca09bc04b024600cc176824505b2156a08ec24505b21a9c035875715860b9c1a18399072e083444941198bda0dfc3f640a9801a081c0a84055807a197c2948141096217b43bb86110741012e02582ed0066015404c828d0bea06840b5849880ab00c401982ed00960a3409180850be6160c01181ed00aa0dc2025c03305da012c054828d020317d40d0404b8ed2090411d87670836105400d81010096046410381eb068a04741844055801a0b64103813704820a4c3d7834502821a8c1be819b028e1aa41b98055089e112c502419b8e4a22b428b81c88283189425585fc82031d9c20a801b094a01f416b8100823b01ac0e481b70f5e0322025c767082a04640f58769048208ec387801b00d6012c1f382d7077e05041a285f90ed61862054c01b038a0592048c4d706e900ce01984a2809707a405481e6806700c41468261006200cc02580850cd2042419d4033809600cc146803104c2202c0098e11096a0d6c21481f1077d013e06d805901223882019c04f006200cc04ec5f306bd013e01880330246160c01880330096021402780db00b2004c1038e5d0af602740848e11096a04641e18a05121900ce0258123010a00c40d1803308a60b6c08e854a8067048c0188a9b0062048c0d1804b010a152c6d380331b86004c0378059048e397406d81090b360d9469d831b1c220d6c2888119013e0f0c0cd41a38062068a08ec1370e72090c39781a48213004c72e80db013a274408e830c809f008c0f6404b83f20a34042804b0062048c02781090246013c011802d17ae0034103807d012d07e6086828c82a31e24518815082d700341784109848a00f412a80cb8eae0914530830502d6063a054c6271141012e00d80a905da00c4025810900c617d40fc40a980360bb4018804b0eae04243b98063087d012e025803108ed012e01881cd051a17d4025407d80c60c3a025c097003616cc176803106aa048c0258499026e081c054850e80970bb4031840b0b66006c70884b51cba0ad41df8473087611442ab80e9124e0f0c10385390196012c143822b00fa387c39b83611476125a1aacc411c2212d41df84730b6210ec1ba85570c1a17f2187c0a904761c340f242f1826e081c054c06305e2090405442f1897a07a2103c2070bd50bb6091804f05190b6609b800d12da1a9c3a48ab303d102660358098859b10541ca8350857308ac47540998a521bf43f8855100d614a4246845b01310a962f98c44851b048c28c428b80b225ca04ec09d0f4907e6091854a8347187c091c08503f20bc4091819185a606441cd8a5500020014261419185a6197c2ff803d14b2121c0b6832b06460a340d1818f051606443ce428d932e0c3c51b4223859205443c48323059a19941b3417f8592181c0d5815082470bc40bf8123066a2b14035828d0006088c713879d0ed625f2091c2f102fe07e4042811305a6048c15281e70002000c0098b95057a183c2c585fe854b0b4c3d082eb0c4e29142ff8a3909de190430c411385a6057422a8113132d05fe178817f066a0a3416982bd1c4e27ac00280030702088c4be879c851b0b34120881283570cac16c417f851a0e9c178848705a607e404282b902460bb404784c3172a0af43038af90002004c1a2817f15e60a920bfc1e302fe0bf40d542ed85e202140fc83a702460fd2146c2f1010a07e4146866f02470b4c15c800d02460b243ce81e90d1e1c1c3cc85ff1c4e189430584e709910a3617882d3057211544cb829f04f6006c2618005090e07e4405812305920d54319868f1c4e0a343cc860b0982192c29985790aea032404b42b986560bb415c43f583f212621f9c40b0b0d0f6e16983f507e6000c5ca82bd0c1e29141ed85fe87e70b4c3ce83f303d10a9615281aa87eb0b4c0068137059207a41208a0d06890fce0f3830f114106ae49881aa87af21fc228420395c6080c398439b80360aa426143778be20d86018836086e300c41afc029193d0d6631b89b286a717c419842c985921cfa178c03105e217c41b04331804600b45ed42f1806207e41a742d985da0afa135c2d30649093628883ec83f30d5c405418384c6) (ReplayFast.packedGroup 6 0x126c0488d47075e17c43968d910d22118c19b89df058235a473f80d5045601d46c64091890e0ae2029c0330bea130c65d40098012024428c805282cb00bc6ba40098be600220a1c80b0283253c6ba413b801218b40b240dd8be635d2048c0090c5a02440b2813d01b90246048845f12b1037625a89810db215cc22f80090c5a0edc29b84a91495024622f82ab0122066c0d9409199fe00b46b4408d85e2066c6d5400981220024007c1d71b2100260488009096a003a004c009003e0a4a004c08d001212d400a83bf1c2211cc1c3866d10ba12dc1f3813b02821db4331860305ae037209dc393072211cc1f3820d0b221aec22881428013023400a820905d204ac0048052815f32f41618d74811b12d4336885d03c2000c574848f060a14840468291015e249a046c1e100062ba42908387096a19b418282e910ba0ee4046813b124d09566c68c2f197a27346a34091810a0d82007c00f0ee621841f083df01220952158c4091c0e19541584311833635d2187c02f19d10c360308bd101d6329a11ec345045308f4114430980ca058a168c31305a105ae0b5813e85e704e402682d885e326fc6c342b7856e364a176c02f1b110bae1758d87088e363a175c449088a3662170c5f51ae908961128d7885b3021c09542cd8722119215cc5f11b210ade2038d9c856b1be411786e0853f00ac0b1429d85d60d1214cc027005a058a14bc1190151024670882cd03120242149c17502c50a362f18231082227820bac03300a205d2142c37b05320a0211bc2371ad109de03586a30d9e0a120d4cabb031203d40d4862905d609da145c8ff05c10a1e1558018849308a413f82490f5e1a8a114c96d0a761a9a01fc06304fe08a401f82bc84f336341198c2e84c300cc021425d805e096e0af8c7e84b30214019898484a70aac0cd40eb81d603ea059c3130165090e0198d5700a23742120c5f5033508de0198d4f00a236d20e3c1c719ee0aa40f8ccef02be009462b8a8517a1071e0ae81c718ae090466d822f046e33ba0e3c1f119d61374668838719e633bc03285b30482084412f8c1b19b608bc67a81c7194e061c67c85e309fa2f443a5800f033205bc44b4241848233ac2d98211022509062c28c1b046233bc0f88c57046f33e42e08cf483e310d41c381c4838f17d409c8cea838b17d46794009801201640d9ccef020f00845f640c7804a2fd202cc02512a5002602c808703a2041c0e08009018e06cc027410780b2002408380ef0ee501660e8808700b207060af816398fe00bc62b415f8056009c677410581de0f7425684b3020a0e92096c4010f0a0ffa083c5f5018104160c48492818325446c440b7920a100202cc0c7020a036c02c8009016e3884060857f08a21674236830c816f04b406d805904f60e3c1c2825d0186041c05b410580b60412083c93f09e9041608287a4818f041c004880d018e03dc0838009101a036c02c81b30182057c1458163073a0a7c2bd416384ba0e5c0b141b3825a09ec1c88163841615ea096c39d053215ea083c009101a016c082c009020e1dd41c7839107260412083c009020e09ec1c78391020b097410581050515041e02c8009052e06cc2cf8105820e1582063c0db00b2002472e811f018e25243ba40c782e609ec1c789468177099c027409b80d61c94456857515e9021e00c8053932a35d200cc08703e200646cc805300aa0712043c01900a607c46cc8087038e0712043cd8f03820712029c163003307c40f3801900a6361c04d82e9010d026e6c180871b2a0f440158c810a0232fc161865f007a16d409640538032079c04d805300aa090204dc1e704720062029c1e70032028c02a81d10ad6014c2fa8d85186634d401e83d1092a00ac1d68c830e6612fc1c581051981014e2fa8d9a8033079c0f880191b0e365c02980871b2a12dc65f809b04aa2fba04dc3d513f1014e6c18d971b0e36541e88053197e0b0c5608c3100ba17d46c98095005632046788d831b0e36541e88d97158230c40108bef13a2090c4e987a480a7014c043c5f51b25014e077802b1902018c07d802517dd00660f3801900a6071c1204053848201ac29882530a521bf4677802101322fb421185470ace014a00cc1e703a2026c0e385f51b3a366c0ae856b186634d411980191982031c0c381d90dd2262c17b82ff001e021a00cc15d18660d2c202841b0a3a00ac49c8c830a0e006204dc1d103ce17d40e0823719820b0c12c809b017509666c28d9b07a236745608c330056320c679802101ee1e945f8423780d603e401782371315070604c802b005e070462b4237938603ea112c5f5086507c60f8898f1b1d07c60f3822503e208dc6c082e9048108de0f3822503e233bc120822503e208dc0138c7f0c5a073c32f8501092a32f409682c306b908de202840914ee30ba0f8c1f105d208ea0f8c23b012a07c40178ced004a137c204803d0a0212c45e8802b080a306c3798c56820b061c1618104844b08dc1208237044a33bc1f5802117da09561b483f8844b09046c08cef1b1a101c0138c7f00c60fac04a84f71b16178c0108bed044a110408f8cbd0486278c617424381b61e944ed89d1124e164c1f1422588260fbc133873705720892120c5f51b1108de11b823b8bea254211bc23703e200bc67b81eb07d6306c2d583690ae108de4c881f10b1e)))) (q (q (ReplayFast.packedGroup 6 0xc0f2872712760bf401380db02c5001600280091b0100161d380ef01e6010c00180051ad2351c6998d8d1b1e362c2f184cd040230bc010818708222fb40b788b50872026421b40198032023e02781650085006605c80f30086131c0278019125e02e418b821101de03cc021804f00060a64010802f17da02bc22e8979185e363406d80a105e2027c6c881cf09121fb408c808e8187008402140b9818602e405e40c38172362402880b9009e14d205ecd5d017700cc6c440b9805e010a047c65b024d02160168042810300cc29a80511ab901f60c3803900f501de0128bf680db00cc12c8d4a8087021403b803319da0214019808f00da0214021803305e202e404080030be633ec67c8443004a2f440a28207183610243ae865d005612543a08163007a1a4c03e8cf7058a33a205cc085016700cc6774085810a02046718cef013701442d14085810201dc0428ce119da01441e540858102010c04283bd146902160478081025602140188cf319d201b44e18cf901de0b0c221802512f616a42f98bd119ee306c67d803d09160e8c149849502a608ac23c40858102013c01880188103013c28c8cea80ef00240278085097603dc0a6808100e200cc03b85f5139101de027805100ed02160e2804f00e202060278081010a11fc07b84bb05e50216040804f001203dc07c84bb138502060a680f30102013c20c808500d902060a6817680e333ac0cd8cfc8087010c038804f147e33ca038c261009e01c402180778bea1062021c13b008501c602184bb04c204ec02780f71a1e05343c3406d99a203cc6794043809e01b46868cef0066010c2d1406d806200ac027800519da33ac0b1808f0be633cc67d86fd0a52151c201809300ed013e038806d0246013a038c07105561574018804f80e233e407a8cf3011e33b40278cf5010233dc15485f105c633ea040c06d00e233bc07a8cf3009e0204678802b03d617c462b8c1b0e5633ea040c07101ea33cc0478ced00da07442f8809b19f501b6095803300e202040368afa810301c407a82ab19e600cc4e74071805a01c407a82ec80e303c427b893300e200b4047808105d2026e0278335000a37cc4a580030552057404d8265049e035436b4081809e00144998df304ce01c401680ed01ea0bc4171850d010200bc6c682551b16069c3958162810300b40178d8e80e317c4036802d005e3642036c0030f3a013c0028df3066a067c713404f836e24bc07881b709960c8c18281b70006013c038808105e202cc0178cf906721d04349806d017502ce038804f036e0204178832701720c8c1828003005e306c67c81f5067233dc39e81e1044202cc50b408180e2013c19181b7010102e6038804f06460c140db850d05e2020601781c680e3013c18281b70be2075a027c305036e0ae40db80ed197a33bc19180f1000618b402782a903c2005461781990532061c04080710ff6073a038c0ed036e33bc00285910ec615e42b980c901860a6c166827b028e0e04038408183c219641eb85750bd9013e0db80ed197a33bc191830501e203d400180051b1a013c281850d05e202f42018401185e0664202841b030e08c4703829900421a9417b8567089e2fb410f86fb04060d441f089b3092a13ec05c8155020604c4442404f836e363407a80ed197a33bc191830501e2000c002804f185e06640c38231004e07d40b182f10ee2044c252825f078222541dd82dd0a4603a2027c1b71b1e33bc1918305000602f4178829900422fb4040804f1b161104133818a864f0aac0db802f148102ee02c82f119f2110c67b8145025633d40a789fd0176058a191c1b7060a023c17441f58a1a07d420589ca863733b40108bea861300845f34305836e03d406041b781ea0aac0cd8a2f00e60144155819b02e717c4524408181da03c40018005010224ac71081b702e609ea174cced005e36020b3c62d02ce08ea16bc22d1c4a0fdc2d041af835e0a42164c60f0bfd06ae1f581aa841b34cc10682b883570bc400a8d81052232f424d8a7303550a46178805b1a661434148818105c10a4612d82f1052200546c0808f05c206ac16a84051c2e125401e801085230de40f782e0835700540d58d8084b700546c0808f00ba13640d941ab811e06aa128cd33041a364200ac431002a2bb46c88009047717c46c441ab8be217d46c88d75021b06ac57c810c8447088c0d78d8884471af42948d910be635d4104c19704b506be34384250be209446c8419799de03d43d281068237046c05f847c823700f424a822302360bc42868a42823711fc047823b007a12541d3811b025617d40cb81af1aca32ec3d482c114aa00ac18441af811e0c3c15d802b15561ca40b183af0f2e019420281af0905046e0cb847f007a12541d3819104120f4401583ad02c61ccc2fa80650716046c65d420988fe0644104423b958a0b640a8c59502a1065e25f829e817f134c0cb823b041a00cc0288937017d08360cb820d1ae908ee042823b032e265211dc085047502fe01980be847717d411d843d12a2083211dc52d04760832111c02f183508362fa84d31b1108262fa8d7a83c3109c57641979ca20cdc32f80d58c26192205ac40900e902a632f86490cea02a2048c6fb1a6602446ba865f01520e4c1978d690e0625ba048c32b04460b2419180b5032d01d61708b5916ba) (q (ReplayFast.packedGroup 6 0x1ac0ca40c588ee005205ac0b5013a021c033806b018a03dc19483210be234fc13e851f038e06540258344818b29f404340b5802a021c033826114fa350204ec0b509fd021e0338087018a0054130809c818b019c0438c8d016b00a400a408780ce0054019812b002a008c00a80871b7e2ffc6de8dc1036e05940fb85451b6d021e00a82610a6a07b42f980090262378c6f38de50486154c622407d8332147c0ca407b86420ca411e4075802a098422b810a8097167413e851701c6012a033c0310029012e03582750392031201cc0230029007e00a8031005a32aa00ac039002a012c007801f0bea038200fc2d900720054015801f02c5012e2f88038808b006c0b04039808a254400a401f834e03b200ac0451b1203b400a8d8d00ea36040228d89007232f400f82f100ce351c043810f13be30bc699840b0095019e00a8d8d00ea36040228d89007232f400f82f100361334617840b009634cc0338006802b01d46c08045003e0054202807b05c6036416c407b808a03b46c44015807232f403a8d81002a30bc0228d89041a012e00f82f10a1a061c46c804b0e6e1cf41158e1f044201ec50b8159062602ac1e4816280eb00e465e80451b12007c178849b00ba363412d8c2f081202d45048d3280bb126c2038a0700ea34ca01cc0451b12007c178807d1b0200e42048407185e06bc6c64039803e0bc40648d33008a01f46c08039185e01740f281b28073362446c87371c2614345218755092a037401c8d47002e0b7c500822b031503766c4850d1486125406f403980de389470f8d8d04f2267420f81d9030a00e416084eb0239032606480dc81bf17c40e740dd808a36242fa83251ae903260228d8905aa0b8203ec0451b12016609c82e0808b00240e080591b02007c031804500fa032408f8bed01ba065c04340dd85e236342038279128a362a064c07d00b20324007801f05e232f40438197185e09e406e82b11a65037602c801f05e2363461781db05820c94057407d80b23634064800f003e0bc42038d4702662fb406e8d7501be32f40028c2f03220cf403e813d1a6501f603e824c81bf01640b340dd83ce032602c81a71aea0a1c6a381330365011602c801f008a069c6ba82871a8e1a7c064404580b2362c02c8d8100c6007c17880dd044e01141fe822b185e351c20480e9128a1a2c5f681d901f60b042dc80ae81bb016400780dd0a3609fa04ac1d90d1603a203bc9c107dd016602c8095001e17cc03b813d00b101de16c805900ce074c02c826b0855016602c807701be007c17880250056058c09980690812197439b8e1301122fca03bc0590056058c099807680b304ac27b80e5001e021c00f816b05e200bc653802b02c6144402c851b026211d460d89cd19ed03960958087034e0a7a06fc02b004a037c0b140e1805600940b18133034e2fa206fc0630266001c00d8bea80d300940a88bbc803f03bc072827d0a3e01a41c4806b003e0ca419081c101be06a422680e081cb0b64072801f826a133409a80ef01e604ac00f81630496021c13e8389031204bc19484ab025213cc3008485059608a209ac14b00d603bc09a800f01e60514004801d028201ac09a83da829703bc0a5813f03d603bc0358135001e05062f9814083d703bc0f4c06b023d052e0a580ee8007000c16b410d80060432029c00300a5079600184d883c7000c153403f800600fa0e9c00303a5069600181a482b7000c0ad41e1800607c20cec0030339065600181948023000c00841df80060aea072c00301c905fe001817e82f3000c0bc41838006060a087c003021d076e00185a483af000c26841c780062be20e2c0030aed06de0018246834f000c267419f80061d2a07dc00301f5066600184608323000c131418b80061f9a0bdc0030de105de001817a82df000c565416d80062e520b2c0031509058600184c282bf000c4f741558006157a0a9c00302c1054600185e8828b000c4cf413b8006203209ac003117d04ce00187b88263000c3d241298006123a093c003092104760018128800f000c003411980060afa08bc003057903be0778d8901de2542079c0ef018203cc04382a10381044e00184ab0c0613cc24740f381e604aa084c38906520a7446b40f381e60474122821903c503ce12280f3000601ac09981e315f21d62079c0ef044a000c03588bf02a103be001806b01e603bc16c40f780060c0207ac00314fa01ac08b841d0fea02dc2cc85490cce04b43d6803e81df000c03580ef01e7045c07640f1802e2f32077c0030bea35d4012802b17d21ee40b140ed8be2003a075cc2f08223632074c00308121d0439985ba81b7000c13440cb88122aac57b82710ea9032600480ca81870bac50a40b98b8e0642050c0bf02d9018603080ea813f00a40af409980660bc2047c00309b5021619e820e809f000c70d404b8cae0fc2021c00319f60be401087a517f100660018466800b0b94001c0050bea000a002c085011d000e021802d008602e400c802f009e35d40778cbd0006351c2f98d91039e122414b80c317d9000e0028d471b1636340798d33042203bc02180030be636440048d8f0bc6030c5f6820702de0264102809f03d20b6c1a280a1046230bc025810904b9028618b899306f20df44c3813511c1027e0f9822b03b625bc37b86f503be16ba04cc2110086) (ReplayFast.packedGroup 6 0x26cc2df83fb06d60db428a81b10ba606f202fc23100be1bd401587790e0216fa02fc0ad1165009e118841100be179c01385bf0f021a4c1ac405f85ee1bec1ac40278cfa15040e18411052a11a401380e707560f3c31b89b30dee1a4c090802f00560f141e380d7014e1aac34c86350c5e1e340ee85df037e09b40d840558a820632013c72d1bfa0d62010c23108220ebc4f0872d042637f410e85e700fe26cc563829508d218dc3ca87b30d3200ac01280d68023004404b800303360e9c003802f010e33ac03b80630196060c37d8ca705a226ca003c0970006066c003401180aa025c18e825300de11fc0088231082226cc37d86f505ee2aac3bc85e71c0e01fc07383af075616fc2a084e509421d6c09f808b194e009c380401184a6001e4c8800180020184008813e80030184036825300020bc4004800700c20d5c4ac806a800301ac0008417060601c2000c02100c205840008adf03290086010806105ce01b4129805f001e01ac095807b09562604281802f1836329c1c18cd080f701840c4898105f61bfc032808680bf1af428f805f032a092c043404f809e021a038c02b09fd01b6035801f061e00c4035c06100d6094c00f856480230184010801f03020b540f784b906f20042035c0610556007c6b4806b1a8e01b465e84b7013e01c46178115011a04142cc85930b3a153c043407184120182036c06100da0824617406d80d6351c00f8d6916ba2d640108d9100c20aac1168009013e04540ef808d05ee0c5455582e71a66362c18e81871c0e285c1ec85b702ae01e4206840f0a1207740fd81fd01561a6406b406b80c233bc1ab810680c30154001807c80ab000c00f80748043002402a80210cbe0b4c164816c80ab0084019806b0a52140c030805500060bc46bd807d07a20fb4615813100560a4a035c021052e0186001814280ab0084019805502fe000c6b9405580660c6a010c12b00a201541788003004200bc0038d748043000c00f8071000f021c031806a8007000c0168003005e0184003816f03cd001e617801f1ad201841f580030556021c010806500ee2fb407d8007063200346a380af08b90186001806d00f6026c17880611a8e02540488d33010e00842768e5c812300840a68c2f17da17cc6c880091b02067437d82c51b1a02a42808090812b01b404d80611a8e0544043406180f6026c178806d000602740138163020e30bc15580611a660c5c2d482c1015e0024005815b1b01018611682ab00c20e3405780951b01027604d806d000602745f680a382620a6204ec021000501ee036801f00f5026e016800280db00bc001c0030166000c677809b0007000c2f9802b00da00c403bc2f102f6003a036c29318cd000e0018033016e028c67c8443010e054460d840900ee33d2001c003003e0aac674806d00a210b2001c0b5018a02dc1d382ab0146336c6538959013a021c0eb800b09ee306c18b80030dea05c2062c2ab016a336c16180b7074e028c4ac809d010e04c427b85a9183502de05a800919d902d601880a399de00cc04dc09b19c5027e00f8da904a6360204ec959005e00940188087026233ac1868ced18360b0c06586e909c5025e00f8031061d021e04f84fe80fb007c1888da680f717cc11b406d803e01b203ac02f00e101b60368d4280d7007c6a38d69032e360408a8c2e80c7007c018855512b200bc0988ce919da045460d404b80620bc200fc0150062007c01cc04b0072026c00a401f80963434025801f07d604f427b806302d632aa031c0390096007c0048d13002a01446918097034a071c23a8c1f1a3e08cc158405780c6067a025c02d002900e60398014803f0054018801f039a005200fc0c9003e36e400a80331ab601441d8401f803a007c0f4803917fd007e00a801d00d6098407d803903d9007600f801d00d6015c025809c80af071c124404b8332145c28f854f0b3a065200ec04b002a15bc00f80a300d600cc03d86a70d4608fc140839102be0e14105817900ae0664004851f02260654159872508e211b400e4057803e01ac00a8261010e01d4096859100ad01ee00f804b00f6167420b872508e211b423785cb047e01f404ec01504c2019c29a407d803e00542b780a304c200cc0678009067e0e44105801c80f701ac03e801f00d604b4210841d0096005413080570b2218940928075065a02741ce828112da17143d6830700f5027600a803305160bbc301807b9222186202bc01f0842107400a80330566132402b85c50f5a0a2c3024057802a007c051806b04c20f9404e852502ed012e00a856f003e028c0358261009603dc194807b01ea021c09681ad00ea164405a896d050a071c1b9801d802a00cc0a38057003902d611f85c503c502762bf80cc810f166420b80b680f7007c03d856f00d62b7c07b806b038e065413b84170436172a03dc07b082e0fa203dc06b0da1012e2b7801f014601ac3ee8333069a08fc3588178803b00740a2401f810e019c04e801f00f6012c6ef407b802a0984080401f803e019c0438015006604ac04e80b5018a036406e80df00f6061c2f88dc90b4e376a03dc0f70be201ec62040df802a0594011817c81bb005413080dd1ba2059419840dd802a09846f080f7093627b4622807b838e01ea06cc08701930274025c38906420ca4064804b090a0422064c27d0a3e))) (q (q (ReplayFast.packedGroup 6 0xc23d871f004500ee37486fb03b2002410b40398b6600e400a892f0822074400a84590076084c6fe821d0bce267410a8171158e18dc02086950f2a1ecc34c80ac80830c4c16082ad022e011a01dc1d1002a116401d87810d261dfc17b841103a21cb41d78495002a116437281d905820eac0ea85e702e2129c4ce80410626061440d811719762fa4005811c80771b940ec81d505ea104439683ab0b7e00ec0b440398072000400380030822077c5558af7011213141788029001e17c46cd40398002000c20880151ad617c4007802905e2137c010402984c2000c014803f00060984015802f12b2058c06d813b001600e201fc03504c20ba201cccf719f2306c67a89e3194d00de1678154806b0984001802f03c100a600384dd08f9008e5f8813102c500760008950800f00040018951000617d44ca40038002008c6c482e10002008c014801d1b02001c01f8d89006e00d418980031ad2351c08b8181058232f424d8526806f008c01c81b2806b00a40118d47000e00fc0018d690b6e00d401c8bed03fa362a01ac0010052001c01f8003004635a46a381710df62aac00e8d811b1210242408a4e803b00040118d8901da00040118d890086000401480231a8e001c01f80031ad208b46c4801d1b1a02fc01e804b1a661254189818702e21bec17b82ff062a01e40818a17006a143401c8bec803b000401480231a8e001c01f80031ad208b46c4801d06220134189833702e20a0c69986fb03ea061c17b803900f200dc5f6401d80020072026c0290046351c6c78007007e000c6b4822d0622045c08c82c109c61b9410e8d8b0bc616f432880d48097000411c80a0804700040d140078002001c01480030046353c1208d5c8047000409b80078002008c1f580290006351c6c48d69009636340278d8100ba32f402d800709ee0c4c18b81810621010e02c8cbc8047008c1788043001e01340ae8d80809b008c1788223004600e45f680291b1a351c0018d691b1624d46c74043800208ec011c0010006008a01fc003187200a4617819b184e01441524029806600fc2fa8d75005200cc0268055008630ba02ac03f0be200cc243800e809b00fc2f88049800200cc05c800e808700fc024804300660bc46998d8d0b8e07d465e403f800202ea014c001008600cc1788d89009636340148cbd00ba00fc6c040298066016c6998029009a3602014c0010066010c1788d890a1a362c0258d8d0a2600a45f6404b8356142c2868250809300cc0018d6880870fac01c8033036500e600080030072008e0218023000209841298534808700040018dd30bea023201cc2f1007236040b28086807f01141704039807232f400580488073000401c8d331b1200fc00784dd05c100fe000823a807300046c4849b01f20e9c0018d690052351c0e0813100ca30bc4f687a91b1a0b042f88a55001d00a60008d8900320b82011cdad0be208da00ec2ab0bea02046c440038006000400a801d0052008c64b8057180500760008015007200740478498807317d42f8801d002a00e40988193002a00cc6b181a71aa900e600e8015011e0d8a00ec01d000700540918039002a00cc6aa800309e100760008015042200fc6e981a10046007201fc001002a310402180391b76071c02589250e6e389402a8ddd007e068202ac001017a1e7c0fb8dda8097000400a80bd00a200e46dd813d0ce1010e0008dc9002a17c41214027801a03c200ec00100ca36b460180fb0039008600a8d6c803f04ec0b1400985820c4c08b400780023624178805b052234cc6c6850d0f4d000e0d381748003002400180210336001c000801f00fa027c6c58d8f1b1a178c0138c2f01d60ea4118828d0b7e13fc24a877f0f0226040ce8693011a01dc088852b1a65009e03e819b032e066c03e84ff000a363c13780011b1a178c6a389fd045e053c37b86f51216110406181210ef210140e580431406176a010c007003e008427f80291ad10086003801f004230e40988d69003e1602010c007003e36a46d780011b622ae403784111ad200cc6a78ab70615001e0038021001207e2010c021012d00460198d66800f007c0138007006235b2003c0030022009c0cd8d7b000e00142aa40078336009c6bd8011000e0ed4178802501b62fca008c011004e000c00f8c3b033630d2013c04b004e004401780031839012e0138011005e012c1298c1a8097007c0188c28804f009c06d8958809304ec0434047833635fa013c007004e007c01882f10b1e35c2013c02b0096009c0108162804f001c0088131004e15540198068804f101c1e886b309be0522010c003033500460038097082200441188021004e01fc17b877f158e14fc37d88b313660dac1a485c3073e1eac38b8003063d009e01084950822004423f81c30a82009c2d683d3158e1dec3bf8781043a048417b8aab0d26179c4cd83ab13660a241e783cd068e0dac02a80ff01fa00bc47e802b0062035c1e283c70d561abc04186990f1a011c38b8e3f01a606c413981ff024e140c02485d90cf618f40dc831f055e0ecc0da40498d02174c0dd81dc804f15041188411004e01243ca849d0f66009434c805f07560b1c396802b04261c042f3405f8f2a1ecc3c886990f5608d43c68411004a08c41e683d1051e017c05885e705ee387c37d877f0e6e00ac01783c5078e) (ReplayFast.packedGroup 4 0x350a008c00900e600246a1800d002600040048d43003600440108cb917ce30a424d84e10e6617c42fa800f1aca02e42438d6f1a621044042401b8002002400d401180020024008801b9aa200cc6b54011803600240088d4c8037006c00485888037006c01985f5004705846b2401d804a000a004c009000e00b40008d02802b00c40014009800e01440b94007800e002401482f1003a00dc01a800e801300a41788003003a008c27b8015005e013c67c8c1b067200243a04015802a0c3a011c023003a02fc0764023804626440014029805200e4212801d0be2043400740398052000c01180db018d00a600e80390be200a40074039800600742f8800f023600fa004c6930d16138c0048170806f17c400ec01d000500d617480030046264400083eb017e13dc28680370142197c01e832b03c6125470b8405031e0a8c5324023806a008c1744035800600044a88039000e17c40078139006a0bc4027808712b200bc0e28ca719a207d460d4039802a24ba011c039002a008c614801519d2028c1844023845e008c003804100860bc427b892315ee00ea021c0230be2003c2d980288083001c011822f0be2003c23184dd05820bc415a84070d2a0f140014023800e000401c8c3300460bc406d84e88047000401c8c33045e101c01d8aab15ee)) (q (ReplayFast.packedGroup 3 0x11c1158153000635ec1e885e300560b1c0b1809318550076019801d00a50086019800f01320034052811b000500160958011000a003400585f5003701d4001400580920034019800f090e00cc0b082d3000a045c189801b0936007600e8026803700242358e17075e14343968d37184637f44d9400d8066003c006800100660bc400d8405056e10240c782571865006e001800100660bc400d872d0112366a00dc00100661a44001865d1b3d0036019801b001a04ec0e0401b8002262c0014011800204ac01985f10be635e400c84e880130024005c067000500260048589003617d401980230012004400b800b0ad2) (ReplayFast.packedGroup 2 0x15000e002c000812b000617d4022801a8003000409580330181000e001812b000200cc6c280d10066006418d4003825600cc008800f001a001404c80210006002400c8959000500260048017003a126c01985f51afa011c6bd828d185600ac009801e802f002401985f5002e171c50082df1afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25928 : (runProg 6 (evenMask 217) (s25928,get4 s25928 0) p25928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h75 h115 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u123 (R u115 (R u113 Z2603 113) 115) 123)
  have u119 := (R u123 (R u115 (R u113 Z2612 113) 115) 123)
  have u99 := (R u123 (R u115 (R u113 Z2615 113) 115) 123)
  have u83 := (R u123 (R u115 (R u113 Z2616 113) 115) 123)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s25928 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1014,Z5597,Z1014,Z1014⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6839 u99 99),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z276,Z5065,Z276,Z276⟩,⟨(R (R Z1199 u83 83) u119 119),Z5810,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u57 Z2089 57),(R Z7099 u83 83),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5271,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z6144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z7335 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3533⟩,⟨⟨Z669,Z5427,Z669,Z669⟩,⟨(R u96 Z1603 96),(R Z6498 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R (R Z7588 u83 83) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3817⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4907,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1082,Z5692,Z1082,Z1082⟩,⟨Z1958,(R (R Z6926 u75 75) u116 116),Z1958,Z1958⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z296,Z5111,Z296,Z296⟩,⟨(R u96 Z1241 96),Z5842,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2159 u58 58),Z7145,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3372⟩,⟨⟨Z505,Z5313,Z505,Z505⟩,⟨Z1497,(R Z6248 u75 75),Z1497,Z1497⟩,⟨Z2333,(R (R (R Z7366 u75 75) u99 99) u119 119),Z2333,Z2333⟩,Z3617⟩,⟨⟨Z724,Z5481,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z6600 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R Z7617 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z4950,Z160,Z160⟩,⟨Z1126,Z5731,Z1126,Z1126⟩,⟨Z1977,(R Z7002 u99 99),Z1977,Z1977⟩,Z3135⟩,⟨⟨(R Z347 u67 67),Z5170,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1307,Z5934,Z1307,Z1307⟩,⟨(R u122 Z2179 122),(R Z7220 u83 83),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3432⟩,⟨⟨Z591,Z5360,Z591,Z591⟩,⟨Z1516,Z6332,Z1516,Z1516⟩,⟨(R u48 Z2361 48),(R Z7460 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5534,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6733,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7701 u99 99) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5017,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1145,Z5766,Z1145,Z1145⟩,⟨(R u48 Z2044 48),(R Z7061 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 Z3190 122)⟩,⟨⟨Z386,Z5218,Z386,Z386⟩,⟨Z1354,Z6044,Z1354,Z1354⟩,⟨(R u48 Z2248 48),(R Z7310 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3488⟩,⟨⟨Z647,Z5397,Z647,Z647⟩,⟨(R u96 Z1559 96),(R Z6420 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7534 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3750⟩,⟨⟨Z926,Z5563,Z926,Z926⟩,⟨Z1859,Z6796,Z1859,Z1859⟩,⟨Z2840,(R Z7781 u99 99),Z2840,Z2840⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u83 83),Z5662,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1931,(R (R Z6870 u116 116) u119 119),Z1931,Z1931⟩,(R u123 (R u115 Z3030 115) 123)⟩,⟨⟨Z283,Z5072,Z283,Z283⟩,⟨(R u32 Z1209 32),Z5817,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2116,(R Z7106 u83 83),Z2116,Z2116⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z488,Z5286,Z488,Z488⟩,⟨(R u96 Z1450 96),Z6168,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,(R (R Z7339 u75 75) u119 119),Z2311,Z2311⟩,Z3557⟩,⟨⟨Z678,Z5452,Z678,Z678⟩,⟨(R u32 Z1635 32),Z6516,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2463 48),(R (R Z7598 u83 83) u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3825⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4920,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5704,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1963,(R Z6959 u83 83),Z1963,Z1963⟩,(R u123 Z3088 123)⟩,⟨⟨Z300,Z5132,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5856,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,(R Z7176 u75 75),Z2164,Z2164⟩,Z3380⟩,⟨⟨Z510,Z5331,Z510,Z510⟩,⟨Z1503,(R (R Z6272 u75 75) u116 116),Z1503,Z1503⟩,⟨Z2338,(R (R Z7379 u75 75) u119 119),Z2338,Z2338⟩,Z3632⟩,⟨⟨Z739,Z5486,Z739,Z739⟩,⟨Z1723,Z6628,Z1723,Z1723⟩,⟨Z2647,(R Z7643 u99 99),Z2647,Z2647⟩,Z3868⟩⟩,⟨⟨⟨Z185,Z4971,Z185,Z185⟩,⟨Z1130,Z5742,Z1130,Z1130⟩,⟨Z1996,(R Z7040 u83 83),Z1996,Z1996⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z352 u67 67),Z5182,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1335,Z5992,Z1335,Z1335⟩,⟨Z2184,(R Z7258 u99 99),Z2184,Z2184⟩,Z3446⟩,⟨⟨(R Z616 u75 75),Z5369,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),(R Z6368 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R (R Z7497 u83 83) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3684⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5540,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1783 3),(R Z6744 u119 119),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7734 u99 99),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5034,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1160,Z5777,Z1160,Z1160⟩,⟨(R u48 Z2050 48),Z7068,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3208⟩,⟨⟨Z405,Z5228,Z405,Z405⟩,⟨(R Z1385 u59 59),Z6076,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2255 48),(R (R Z7320 u75 75) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3495⟩,⟨⟨Z652,Z5406,Z652,Z652⟩,⟨Z1572,(R (R Z6436 u83 83) u119 119),Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R Z7569 u83 83) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3758⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5571,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1870 u116 116),(R Z6807 u83 83),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2866,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5670,Z1042,Z1042⟩,⟨Z1943,Z6890,Z1943,Z1943⟩,(R u123 (R u115 Z3042 115) 123)⟩,⟨⟨Z288,Z5088,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5830,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7124 u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3326⟩,⟨⟨Z495,Z5291,Z495,Z495⟩,⟨(R u96 Z1458 96),(R Z6200 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,(R Z7352 u75 75),Z2315,Z2315⟩,Z3572⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R u96 Z1644 96),(R Z6548 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R (R Z7604 u83 83) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3829⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4929,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1105,Z5714,Z1105,Z1105⟩,⟨Z1969,(R Z6963 u83 83),Z1969,Z1969⟩,Z3108⟩,⟨⟨Z309,Z5151,Z309,Z309⟩,⟨(R (R Z1275 u9 9) u17 17),Z5863,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u122 Z2168 122),(R (R Z7184 u75 75) u119 119),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3395⟩,⟨⟨(R u3 Z521 3),Z5335,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨Z1508,(R Z6300 u83 83),Z1508,Z1508⟩,⟨Z2342,(R Z7411 u83 83),Z2342,Z2342⟩,Z3639⟩,⟨⟨Z745,Z5501,Z745,Z745⟩,⟨Z1749,(R Z6656 u116 116),Z1749,Z1749⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7655 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3876⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4992,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1137,Z5747,Z1137,Z1137⟩,⟨(R (R Z2024 u99 99) u119 119),Z7045,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3158⟩,⟨⟨Z366,Z5198,Z366,Z366⟩,⟨Z1341,(R Z6008 u116 116),Z1341,Z1341⟩,⟨Z2204,(R (R Z7294 u75 75) u83 83),Z2204,Z2204⟩,Z3454⟩,⟨⟨Z622,Z5386,Z622,Z622⟩,⟨(R u32 Z1535 32),(R Z6388 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7505,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3704⟩,⟨⟨Z883,Z5547,Z883,Z883⟩,⟨Z1821,(R (R Z6766 u75 75) u83 83),Z1821,Z1821⟩,⟨Z2795,(R Z7740 u99 99),Z2795,Z2795⟩,Z4751⟩⟩,⟨⟨⟨Z261,Z5043,Z261,Z261⟩,⟨Z1167,Z5787,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R Z7076 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z449 65),Z5234,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1418 32),Z6100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R (R Z7324 u75 75) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3512⟩,⟨⟨Z658,Z5414,Z658,Z658⟩,⟨(R u32 Z1579 32),Z6456,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2427,(R (R Z7574 u83 83) u119 119),Z2427,Z2427⟩,Z3762⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5577,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6811 u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u57 (R u49 Z2910 49) 57),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4893,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5685,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1954,(R Z6897 u119 119),Z1954,Z1954⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z292,Z5101,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5834,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2143,(R (R Z7139 u99 99) u116 116),Z2143,Z2143⟩,Z3335⟩,⟨⟨Z501,Z5301,Z501,Z501⟩,⟨Z1484,(R Z6236 u75 75),Z1484,Z1484⟩,⟨Z2327,(R (R Z7362 u75 75) u99 99),Z2327,Z2327⟩,Z3613⟩,⟨⟨Z719,Z5473,Z719,Z719⟩,⟨(R u96 Z1649 96),(R Z6576 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R (R Z7608 u83 83) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3854⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4935,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1121,Z5724,Z1121,Z1121⟩,⟨Z1973,(R Z6973 u99 99),Z1973,Z1973⟩,Z3115⟩,⟨⟨Z335,Z5165,Z335,Z335⟩,⟨(R (R Z1302 u81 81) u121 121),Z5870,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u122 Z2172 122),(R Z7215 u83 83),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3415⟩,⟨⟨Z565,Z5339,Z565,Z565⟩,⟨Z1512,(R Z6316 u99 99),Z1512,Z1512⟩,⟨Z2346,(R Z7425 u99 99),Z2346,Z2346⟩,Z3663⟩,⟨⟨(R Z772 u75 75),Z5524,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6688,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2750,(R Z7697 u99 99),Z2750,Z2750⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z5752,Z1141,Z1141⟩,⟨Z2030,(R Z7056 u75 75),Z2030,Z2030⟩,(R Z3181 u58 58)⟩,⟨⟨Z379,Z5205,Z379,Z379⟩,⟨Z1350,Z6032,Z1350,Z1350⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7306 u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3460⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5393,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6413 u83 83) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z7525 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3713⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5559,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1832,(R Z6772 u75 75),Z1832,Z1832⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7775 u99 99),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4767⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5056,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1195 u83 83),Z5794,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u112 Z2073 112),Z7084,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3264⟩,⟨⟨Z459,Z5256,Z459,Z459⟩,⟨(R u32 Z1430 32),Z6128,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7328 u75 75) u83 83) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3521⟩,⟨⟨Z665,Z5422,Z665,Z665⟩,⟨(R u96 Z1599 96),(R Z6472 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R Z7581 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3810⟩,⟨⟨Z999,Z5582,Z999,Z999⟩,⟨Z1906,(R Z6817 u83 83),Z1906,Z1906⟩,(R u122 Z2988 122),Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5624,Z1015,Z1015⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6849 u99 99),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z277,Z5066,Z277,Z277⟩,⟨(R (R Z1200 u83 83) u119 119),Z5813,(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7100 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5275,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),(R Z6148 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7336 u75 75),Z2295,Z2295⟩,Z3536⟩,⟨⟨Z670,Z5429,Z670,Z670⟩,⟨(R u96 Z1604 96),(R Z6500 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z7589 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3820⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4909,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1089 u81 81),Z5697,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1959,(R Z6933 u83 83),Z1959,Z1959⟩,(R Z3078 u58 58)⟩,⟨⟨Z297,Z5113,Z297,Z297⟩,⟨(R u96 Z1242 96),Z5849,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2160 u58 58),(R (R Z7159 u116 116) u119 119),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3375⟩,⟨⟨Z507,Z5323,Z507,Z507⟩,⟨Z1499,(R (R Z6258 u75 75) u99 99),Z1499,Z1499⟩,⟨Z2335,(R (R Z7369 u75 75) u99 99),Z2335,Z2335⟩,Z3618⟩,⟨⟨Z735,Z5482,Z735,Z735⟩,⟨(R u96 Z1657 96),(R Z6608 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3862⟩⟩,⟨⟨⟨Z161,Z4951,Z161,Z161⟩,⟨Z1127,Z5738,Z1127,Z1127⟩,⟨Z1989,(R Z7004 u99 99),Z1989,Z1989⟩,Z3141⟩,⟨⟨(R Z348 u67 67),Z5172,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1315,Z5956,Z1315,Z1315⟩,⟨Z2180,(R (R Z7221 u83 83) u116 116),Z2180,Z2180⟩,Z3433⟩,⟨⟨Z611,Z5361,Z611,Z611⟩,⟨Z1517,(R Z6336 u119 119),Z1517,Z1517⟩,⟨(R u48 Z2362 48),(R Z7489 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z6734,Z1770,Z1770⟩,⟨Z2776,(R Z7704 u99 99),Z2776,Z2776⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5028,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5767,Z1146,Z1146⟩,⟨(R u48 Z2045 48),(R (R Z7062 u75 75) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u122 Z3191 122)⟩,⟨⟨Z389,Z5220,Z389,Z389⟩,⟨Z1360,(R Z6052 u83 83),Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R Z7311 u75 75) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3489⟩,⟨⟨Z648,Z5399,Z648,Z648⟩,⟨(R u96 Z1560 96),(R Z6424 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z7538 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3755⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5564,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6797 u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2841,(R (R Z7786 u99 99) u116 116),Z2841,Z2841⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4871,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5666,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1934,Z6884,Z1934,Z1934⟩,(R u123 Z3032 123)⟩,⟨⟨Z285,Z5074,Z285,Z285⟩,⟨(R u32 Z1210 32),Z5827,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2122,(R Z7109 u99 99),Z2122,Z2122⟩,Z3318⟩,⟨⟨Z489,Z5287,Z489,Z489⟩,⟨(R u96 Z1452 96),(R Z6172 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,(R Z7342 u75 75),Z2312,Z2312⟩,Z3559⟩,⟨⟨Z689,Z5453,Z689,Z689⟩,⟨(R u32 Z1636 32),(R Z6520 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3826⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4921,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1095,Z5706,Z1095,Z1095⟩,⟨Z1966,(R Z6960 u83 83),Z1966,Z1966⟩,(R u122 Z3094 122)⟩,⟨⟨(R u3 Z305 3),Z5136,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1254,Z5857,Z1254,Z1254⟩,⟨(R u122 Z2165 122),(R (R Z7179 u75 75) u99 99),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3392⟩,⟨⟨Z511,Z5332,Z511,Z511⟩,⟨Z1505,(R Z6276 u75 75),Z1505,Z1505⟩,⟨Z2339,(R Z7382 u75 75),Z2339,Z2339⟩,Z3633⟩,⟨⟨Z741,Z5487,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6632 u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2648,(R Z7652 u99 99),Z2648,Z2648⟩,Z3873⟩⟩,⟨⟨⟨Z186,Z4972,Z186,Z186⟩,⟨Z1131,Z5743,Z1131,Z1131⟩,⟨Z2002,Z7041,Z2002,Z2002⟩,(R Z3154 u121 121)⟩,⟨⟨Z353,Z5189,Z353,Z353⟩,⟨(R u122 Z1337 122),(R Z5996 u99 99),(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2189,Z7265,Z2189,Z2189⟩,Z3447⟩,⟨⟨Z617,Z5370,Z617,Z617⟩,⟨(R u32 Z1532 32),Z6372,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),Z7501,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3697⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5541,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7735 u99 99) u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5035,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,Z5779,Z1161,Z1161⟩,⟨(R u112 Z2058 112),Z7072,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u65 Z437 65),Z5229,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u123 Z1390 123),(R Z6080 u116 116),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u48 Z2259 48),(R (R Z7321 u75 75) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3496⟩,⟨⟨Z653,Z5407,Z653,Z653⟩,⟨(R u32 Z1574 32),(R Z6448 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R Z7571 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3759⟩,⟨⟨Z941,Z5573,Z941,Z941⟩,⟨Z1871,(R Z6808 u83 83),Z1871,Z1871⟩,(R (R Z2887 u116 116) u119 119),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5671,Z1044,Z1044⟩,⟨Z1950,(R Z6892 u99 99),Z1950,Z1950⟩,(R u123 (R u115 Z3043 115) 123)⟩,⟨⟨Z289,Z5091,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5831,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7128 u99 99),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3328⟩,⟨⟨Z497,Z5292,Z497,Z497⟩,⟨Z1466,Z6208,Z1466,Z1466⟩,⟨Z2319,(R (R Z7353 u75 75) u99 99),Z2319,Z2319⟩,Z3575⟩,⟨⟨Z702,Z5460,Z702,Z702⟩,⟨(R u96 Z1645 96),Z6552,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R Z7605 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨Z1114,Z5716,Z1114,Z1114⟩,⟨Z1970,(R Z6964 u83 83),Z1970,Z1970⟩,Z3109⟩,⟨⟨Z310,Z5160,Z310,Z310⟩,⟨Z1281,Z5865,Z1281,Z1281⟩,⟨Z2169,Z7188,Z2169,Z2169⟩,Z3397⟩,⟨⟨Z522,Z5336,Z522,Z522⟩,⟨Z1509,Z6304,Z1509,Z1509⟩,⟨Z2343,(R (R Z7414 u83 83) u99 99),Z2343,Z2343⟩,Z3641⟩,⟨⟨Z747,Z5505,Z747,Z747⟩,⟨Z1751,(R (R Z6660 u116 116) u119 119),Z1751,Z1751⟩,⟨Z2734,(R (R Z7656 u99 99) u119 119),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4994,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1138,Z5748,Z1138,Z1138⟩,⟨(R Z2025 u99 99),(R Z7047 u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3168⟩,⟨⟨Z372,Z5201,Z372,Z372⟩,⟨(R u122 Z1342 122),Z6012,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R Z2214 u59 59),(R Z7297 u75 75),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3455⟩,⟨⟨Z628,Z5389,Z628,Z628⟩,⟨(R u96 Z1546 96),(R Z6402 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7511,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3707⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5548,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1822,(R Z6768 u75 75),Z1822,Z1822⟩,⟨Z2796,(R Z7769 u99 99),Z2796,Z2796⟩,Z4754⟩⟩,⟨⟨⟨Z262,Z5045,Z262,Z262⟩,⟨Z1173,Z5788,Z1173,Z1173⟩,⟨(R u112 Z2067 112),(R Z7078 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 Z3249 123)⟩,⟨⟨(R u65 Z450 65),Z5248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1419 32),Z6112,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R (R Z7325 u75 75) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3515⟩,⟨⟨Z660,Z5416,Z660,Z660⟩,⟨(R u32 Z1580 32),(R Z6460 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R Z7578 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3763⟩,⟨⟨Z989,Z5579,Z989,Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6812 u83 83) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u57 (R u49 Z2911 49) 57),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4900,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5686,Z1070,Z1070⟩,⟨Z1955,(R (R Z6919 u75 75) u83 83),Z1955,Z1955⟩,Z3052⟩,⟨⟨Z293,Z5103,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5836,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,(R Z7140 u99 99),Z2145,Z2145⟩,Z3337⟩,⟨⟨Z502,Z5302,Z502,Z502⟩,⟨Z1485,(R Z6240 u75 75),Z1485,Z1485⟩,⟨Z2329,(R (R Z7363 u75 75) u99 99),Z2329,Z2329⟩,Z3614⟩,⟨⟨Z720,Z5476,Z720,Z720⟩,⟨(R u96 Z1651 96),(R (R Z6580 u99 99) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),(R (R Z7612 u83 83) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3858⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4936,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1122,Z5727,Z1122,Z1122⟩,⟨Z1974,(R Z6976 u116 116),Z1974,Z1974⟩,(R u57 Z3117 57)⟩,⟨⟨Z336,Z5166,Z336,Z336⟩,⟨(R (R Z1304 u81 81) u121 121),Z5871,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u122 Z2176 122),(R Z7216 u83 83),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3417⟩,⟨⟨Z567,Z5353,Z567,Z567⟩,⟨Z1513,Z6320,Z1513,Z1513⟩,⟨Z2347,(R Z7435 u99 99),Z2347,Z2347⟩,Z3665⟩,⟨⟨(R Z773 u75 75),Z5525,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1760 u97 97),(R Z6700 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2754,(R Z7698 u99 99),Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5000,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5760,Z1142,Z1142⟩,⟨(R u48 Z2035 48),(R Z7057 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3182⟩,⟨⟨Z380,Z5208,Z380,Z380⟩,⟨(R u122 Z1351 122),Z6036,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2242,(R (R Z7307 u75 75) u83 83),Z2242,Z2242⟩,Z3463⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5394,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6414 u83 83) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),(R Z7531 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3715⟩,⟨⟨Z920,Z5560,Z920,Z920⟩,⟨Z1834,(R Z6778 u75 75),Z1834,Z1834⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7776 u99 99) u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4768⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5059,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1196 u83 83) u119 119),Z5801,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u112 Z2074 112),(R Z7095 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z471,Z5257,Z471,Z471⟩,⟨(R u32 Z1431 32),Z6132,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),(R (R Z7331 u75 75) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3524⟩,⟨⟨Z666,Z5423,Z666,Z666⟩,⟨(R u96 Z1600 96),Z6476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R (R Z7582 u83 83) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3811⟩,⟨⟨Z1002,Z5583,Z1002,Z1002⟩,⟨Z1912,(R Z6820 u99 99),Z1912,Z1912⟩,(R u122 Z2991 122),Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5649,Z1027,Z1027⟩,⟨Z1924,(R (R Z6850 u99 99) u116 116),Z1924,Z1924⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z281,Z5067,Z281,Z281⟩,⟨Z1201,Z5815,Z1201,Z1201⟩,⟨Z2110,(R (R Z7101 u83 83) u116 116),Z2110,Z2110⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5284,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z6152,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2300,(R (R Z7337 u75 75) u116 116),Z2300,Z2300⟩,Z3540⟩,⟨⟨Z671,Z5430,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6504,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z7590 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3823⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4913,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5702,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1960,(R Z6937 u99 99),Z1960,Z1960⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z298,Z5114,Z298,Z298⟩,⟨(R u96 Z1244 96),Z5852,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2161 u58 58),(R Z7174 u75 75),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3376⟩,⟨⟨Z508,Z5329,Z508,Z508⟩,⟨Z1501,(R (R Z6260 u75 75) u99 99),Z1501,Z1501⟩,⟨Z2336,(R Z7376 u75 75),Z2336,Z2336⟩,Z3619⟩,⟨⟨Z736,Z5483,Z736,Z736⟩,⟨(R u96 Z1658 96),Z6612,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R (R Z7629 u83 83) u119 119),Z2645,Z2645⟩,Z3863⟩⟩,⟨⟨⟨Z183,Z4960,Z183,Z183⟩,⟨Z1128,Z5739,Z1128,Z1128⟩,⟨Z1990,(R Z7008 u99 99),Z1990,Z1990⟩,Z3147⟩,⟨⟨(R Z349 u67 67),Z5179,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1329 u58 58),Z5964,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u122 Z2181 122),Z7231,(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3434⟩,⟨⟨(R Z612 u75 75),Z5362,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1518,Z6348,Z1518,Z1518⟩,⟨(R u48 Z2363 48),(R Z7491 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1772 3),(R Z6735 u83 83),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2780,(R Z7708 u119 119),Z2780,Z2780⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5773,Z1147,Z1147⟩,⟨(R u48 Z2047 48),(R (R Z7064 u75 75) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3193⟩,⟨⟨Z403,Z5223,Z403,Z403⟩,⟨Z1371,Z6056,Z1371,Z1371⟩,⟨(R u48 Z2253 48),(R Z7312 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3491⟩,⟨⟨Z650,Z5402,Z650,Z650⟩,⟨(R u96 Z1561 96),(R (R Z6428 u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z7567 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3756⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5565,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1866 u99 99),(R Z6800 u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2864,(R Z7790 u99 99),Z2864,Z2864⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5668,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1937,(R Z6885 u75 75),Z1937,Z1937⟩,(R u123 (R u115 Z3033 115) 123)⟩,⟨⟨Z286,Z5080,Z286,Z286⟩,⟨(R u32 Z1212 32),Z5828,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7119 u99 99),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3320⟩,⟨⟨Z491,Z5288,Z491,Z491⟩,⟨(R u96 Z1456 96),Z6176,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,(R (R Z7344 u75 75) u99 99),Z2313,Z2313⟩,Z3564⟩,⟨⟨Z694,Z5455,Z694,Z694⟩,⟨(R u32 Z1642 32),Z6532,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R (R Z7600 u83 83) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3827⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4923,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1101,Z5707,Z1101,Z1101⟩,⟨Z1967,(R Z6961 u83 83),Z1967,Z1967⟩,Z3105⟩,⟨⟨(R u3 Z306 3),Z5137,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u57 Z1261 57),Z5859,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2166,(R Z7180 u75 75),Z2166,Z2166⟩,Z3393⟩,⟨⟨Z518,Z5333,Z518,Z518⟩,⟨Z1506,(R (R Z6280 u75 75) u119 119),Z1506,Z1506⟩,⟨Z2340,(R (R Z7383 u75 75) u116 116),Z2340,Z2340⟩,Z3635⟩,⟨⟨Z742,Z5488,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6636,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7653 u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3874⟩⟩,⟨⟨⟨Z187,Z4973,Z187,Z187⟩,⟨Z1133,Z5745,Z1133,Z1133⟩,⟨Z2007,Z7043,Z2007,Z2007⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z360,Z5192,Z360,Z360⟩,⟨Z1338,Z6000,Z1338,Z1338⟩,⟨Z2193,(R Z7274 u119 119),Z2193,Z2193⟩,Z3451⟩,⟨⟨Z618,Z5374,Z618,Z618⟩,⟨(R u32 Z1533 32),(R Z6380 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),Z7502,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5543,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,(R Z6751 u83 83),Z1819,Z1819⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7736 u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4744⟩⟩,⟨⟨⟨Z244,Z5036,Z244,Z244⟩,⟨Z1163,Z5784,Z1163,Z1163⟩,⟨(R u112 Z2061 112),(R Z7073 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u65 Z440 65),Z5231,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u123 Z1399 123),Z6084,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R u48 Z2261 48),(R (R Z7322 u75 75) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3500⟩,⟨⟨Z654,Z5408,Z654,Z654⟩,⟨(R u32 Z1575 32),Z6450,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R Z7572 u83 83) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨(R u3 Z944 3),Z5574,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1873,(R (R Z6809 u83 83) u99 99),Z1873,Z1873⟩,(R (R Z2888 u116 116) u119 119),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5679,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1951,Z6893,Z1951,Z1951⟩,(R u123 Z3044 123)⟩,⟨⟨Z290,Z5097,Z290,Z290⟩,⟨(R u32 Z1221 32),Z5832,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z7129,Z2136,Z2136⟩,Z3331⟩,⟨⟨Z498,Z5296,Z498,Z498⟩,⟨Z1479,(R Z6212 u116 116),Z1479,Z1479⟩,⟨Z2320,(R Z7355 u75 75),Z2320,Z2320⟩,Z3583⟩,⟨⟨Z714,Z5462,Z714,Z714⟩,⟨(R u96 Z1647 96),(R Z6556 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R (R Z7606 u83 83) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3831⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4931,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1116,Z5720,Z1116,Z1116⟩,⟨Z1971,(R (R Z6965 u83 83) u116 116),Z1971,Z1971⟩,(R u57 Z3111 57)⟩,⟨⟨Z320,Z5161,Z320,Z320⟩,⟨Z1283,Z5868,Z1283,Z1283⟩,⟨(R u122 Z2170 122),(R Z7202 u83 83),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3399⟩,⟨⟨(R u3 Z529 3),Z5337,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1510,Z6308,Z1510,Z1510⟩,⟨Z2344,(R Z7416 u83 83),Z2344,Z2344⟩,Z3658⟩,⟨⟨Z749,Z5508,Z749,Z749⟩,⟨Z1753,(R Z6672 u116 116),Z1753,Z1753⟩,⟨Z2748,(R Z7659 u99 99),Z2748,Z2748⟩,Z3878⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4995,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1139,Z5749,Z1139,Z1139⟩,⟨(R Z2027 u119 119),(R Z7054 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3179 u58 58)⟩,⟨⟨Z377,Z5202,Z377,Z377⟩,⟨(R u122 Z1343 122),(R Z6016 u119 119),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u123 Z2218 123),(R (R Z7298 u75 75) u99 99),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3456⟩,⟨⟨Z634,Z5390,Z634,Z634⟩,⟨(R u96 Z1547 96),(R Z6404 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7513 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3708⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5550,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6769 u75 75),Z1828,Z1828⟩,⟨Z2797,(R (R Z7770 u99 99) u116 116),Z2797,Z2797⟩,Z4760⟩⟩,⟨⟨⟨Z263,Z5046,Z263,Z263⟩,⟨Z1177,Z5791,Z1177,Z1177⟩,⟨(R u112 Z2070 112),(R Z7082 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 Z3250 123)⟩,⟨⟨(R u65 Z452 65),Z5250,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1424 32),(R Z6120 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7326 u75 75) u83 83) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3517⟩,⟨⟨Z663,Z5417,Z663,Z663⟩,⟨(R u32 Z1581 32),Z6464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R (R Z7579 u83 83) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3794⟩,⟨⟨Z992,Z5580,Z992,Z992⟩,⟨Z1899,(R Z6813 u83 83),Z1899,Z1899⟩,(R u57 (R u49 Z2913 49) 57),Z4825⟩⟩⟩,⟨⟨⟨⟨Z87,Z4903,Z87,Z87⟩,⟨Z1071,Z5687,Z1071,Z1071⟩,⟨Z1956,(R Z6921 u75 75),Z1956,Z1956⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z294,Z5107,Z294,Z294⟩,⟨(R u96 Z1236 96),Z5837,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2151,(R (R Z7141 u99 99) u119 119),Z2151,Z2151⟩,Z3339⟩,⟨⟨Z503,Z5309,Z503,Z503⟩,⟨Z1486,(R (R Z6242 u75 75) u83 83),Z1486,Z1486⟩,⟨Z2331,(R (R (R Z7364 u75 75) u99 99) u116 116),Z2331,Z2331⟩,Z3615⟩,⟨⟨Z721,Z5477,Z721,Z721⟩,⟨(R u96 Z1652 96),(R Z6584 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7613 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3859⟩⟩,⟨⟨⟨Z158,Z4940,Z158,Z158⟩,⟨Z1124,Z5728,Z1124,Z1124⟩,⟨Z1975,(R Z6983 u99 99),Z1975,Z1975⟩,(R u57 Z3118 57)⟩,⟨⟨Z340,Z5167,Z340,Z340⟩,⟨(R (R Z1305 u81 81) u121 121),Z5872,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2177,(R (R Z7218 u83 83) u99 99),Z2177,Z2177⟩,Z3418⟩,⟨⟨Z588,Z5357,Z588,Z588⟩,⟨Z1514,Z6324,Z1514,Z1514⟩,⟨(R u48 Z2351 48),(R Z7444 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3666⟩,⟨⟨Z774,Z5530,Z774,Z774⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6718 u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7699 u99 99) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5001,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1143,Z5763,Z1143,Z1143⟩,⟨(R u48 Z2038 48),(R (R Z7059 u75 75) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3184 u58 58)⟩,⟨⟨Z382,Z5211,Z382,Z382⟩,⟨(R u122 Z1352 122),(R Z6038 u75 75),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2243 48),(R Z7308 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3465⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5395,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6415 u83 83) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,(R Z7532 u99 99),Z2401,Z2401⟩,Z3719⟩,⟨⟨Z921,Z5561,Z921,Z921⟩,⟨Z1844,(R Z6784 u99 99),Z1844,Z1844⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7777 u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4775⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5061,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1197 u83 83) u119 119),Z5807,(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,⟨(R u112 Z2076 112),(R Z7096 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z472,Z5263,Z472,Z472⟩,⟨(R u32 Z1432 32),(R Z6136 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7332 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3525⟩,⟨⟨Z667,Z5425,Z667,Z667⟩,⟨(R u96 Z1601 96),(R Z6480 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7583 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3813⟩,⟨⟨Z1005,Z5585,Z1005,Z1005⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6823 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4866,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1029,Z5652,Z1029,Z1029⟩,⟨Z1930,(R Z6855 u99 99),Z1930,Z1930⟩,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z282,Z5071,Z282,Z282⟩,⟨(R u32 Z1206 32),Z5816,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2113,(R (R Z7103 u83 83) u119 119),Z2113,Z2113⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z486,Z5285,Z486,Z486⟩,⟨(R u96 Z1446 96),(R Z6156 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2310,(R Z7338 u75 75),Z2310,Z2310⟩,Z3553⟩,⟨⟨Z676,Z5450,Z676,Z676⟩,⟨(R u96 Z1607 96),(R Z6512 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R (R Z7597 u83 83) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3824⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4915,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5703,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1962,(R Z6950 u99 99),Z1962,Z1962⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z299,Z5131,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5855,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u58 58),(R (R Z7175 u75 75) u83 83),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3378⟩,⟨⟨Z509,Z5330,Z509,Z509⟩,⟨Z1502,(R Z6264 u75 75),Z1502,Z1502⟩,⟨Z2337,(R (R Z7377 u75 75) u116 116),Z2337,Z2337⟩,Z3620⟩,⟨⟨Z737,Z5484,Z737,Z737⟩,⟨Z1712,(R Z6616 u119 119),Z1712,Z1712⟩,⟨Z2646,(R Z7634 u99 99),Z2646,Z2646⟩,Z3866⟩⟩,⟨⟨⟨Z184,Z4967,Z184,Z184⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨Z1993,Z7039,Z1993,Z1993⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R Z351 u67 67),Z5181,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1333 u58 58),Z5972,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 Z2182 122),(R Z7248 u99 99),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3437⟩,⟨⟨(R Z614 u75 75),Z5363,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1522 32),Z6356,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R Z7492 u83 83) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5539,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1774 3),(R Z6739 u99 99),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7733 u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z5775,Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R Z7067 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u122 Z3201 122)⟩,⟨⟨Z404,Z5227,Z404,Z404⟩,⟨Z1374,Z6060,Z1374,Z1374⟩,⟨(R u48 Z2254 48),(R Z7313 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3493⟩,⟨⟨Z651,Z5404,Z651,Z651⟩,⟨Z1570,(R Z6432 u83 83),Z1570,Z1570⟩,⟨(R u48 Z2407 48),(R Z7568 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3757⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5566,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6806 u83 83),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2865,(R (R Z7793 u99 99) u119 119),Z2865,Z2865⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u116 116),Z5669,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1942,Z6889,Z1942,Z1942⟩,(R u123 (R u115 Z3034 115) 123)⟩,⟨⟨Z287,Z5082,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5829,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7120,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3322⟩,⟨⟨Z492,Z5290,Z492,Z492⟩,⟨(R u96 Z1457 96),Z6192,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R Z7346 u75 75),Z2314,Z2314⟩,Z3566⟩,⟨⟨Z695,Z5456,Z695,Z695⟩,⟨(R u96 Z1643 96),(R Z6536 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3828⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4927,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1102,Z5713,Z1102,Z1102⟩,⟨Z1968,(R (R Z6962 u83 83) u99 99),Z1968,Z1968⟩,(R u57 Z3106 57)⟩,⟨⟨Z308,Z5143,Z308,Z308⟩,⟨(R u57 Z1267 57),Z5862,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2167,(R Z7181 u75 75),Z2167,Z2167⟩,Z3394⟩,⟨⟨Z519,Z5334,Z519,Z519⟩,⟨Z1507,(R Z6292 u75 75),Z1507,Z1507⟩,⟨Z2341,(R Z7402 u99 99),Z2341,Z2341⟩,Z3637⟩,⟨⟨Z743,Z5497,Z743,Z743⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6640 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7654 u99 99) u116 116),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3875⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4975,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1134,Z5746,Z1134,Z1134⟩,⟨Z2018,(R Z7044 u99 99),Z2018,Z2018⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z365,Z5196,Z365,Z365⟩,⟨(R u122 Z1340 122),Z6004,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2202,(R Z7293 u75 75),Z2202,Z2202⟩,Z3452⟩,⟨⟨Z621,Z5381,Z621,Z621⟩,⟨(R u32 Z1534 32),Z6384,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R Z7503 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5545,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,(R Z6758 u116 116),Z1820,Z1820⟩,⟨(R Z2786 u114 114),(R (R Z7737 u99 99) u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4745⟩⟩,⟨⟨⟨Z247,Z5041,Z247,Z247⟩,⟨Z1164,Z5785,Z1164,Z1164⟩,⟨(R u112 Z2064 112),Z7074,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3235⟩,⟨⟨(R u65 Z441 65),Z5233,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z6088 u119 119),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u112 Z2269 112),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3510⟩,⟨⟨Z657,Z5413,Z657,Z657⟩,⟨(R u32 Z1578 32),Z6452,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z7573 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3761⟩,⟨⟨(R u3 Z953 3),Z5576,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6810 u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2891 u116 116) u119 119),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4892,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5683,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1953,(R Z6895 u116 116),Z1953,Z1953⟩,(R u123 (R u115 Z3045 115) 123)⟩,⟨⟨Z291,Z5098,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5833,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2140,(R Z7138 u99 99),Z2140,Z2140⟩,Z3333⟩,⟨⟨Z500,Z5299,Z500,Z500⟩,⟨Z1483,Z6216,Z1483,Z1483⟩,⟨Z2326,(R Z7361 u75 75),Z2326,Z2326⟩,Z3589⟩,⟨⟨Z718,Z5463,Z718,Z718⟩,⟨(R u96 Z1648 96),(R Z6572 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z7607 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3832⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4933,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1119,Z5723,Z1119,Z1119⟩,⟨Z1972,(R Z6966 u83 83),Z1972,Z1972⟩,(R u57 Z3112 57)⟩,⟨⟨Z329,Z5164,Z329,Z329⟩,⟨Z1292,Z5869,Z1292,Z1292⟩,⟨Z2171,(R Z7209 u116 116),Z2171,Z2171⟩,Z3412⟩,⟨⟨Z531,Z5338,Z531,Z531⟩,⟨Z1511,Z6312,Z1511,Z1511⟩,⟨Z2345,(R Z7418 u83 83),Z2345,Z2345⟩,Z3661⟩,⟨⟨Z770,Z5521,Z770,Z770⟩,⟨Z1756,(R Z6676 u119 119),Z1756,Z1756⟩,⟨Z2749,(R Z7688 u99 99),Z2749,Z2749⟩,Z3880⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4996,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1140,Z5751,Z1140,Z1140⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z7055 u75 75) u83 83),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,(R Z3180 u58 58)⟩,⟨⟨Z378,Z5204,Z378,Z378⟩,⟨(R u122 Z1348 122),Z6028,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u123 Z2227 123),(R Z7300 u75 75),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3458⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5391,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6408 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7522 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3710⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5551,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1830,(R (R Z6770 u75 75) u99 99),Z1830,Z1830⟩,⟨Z2807,(R Z7771 u99 99),Z2807,Z2807⟩,Z4761⟩⟩,⟨⟨⟨Z267,Z5053,Z267,Z267⟩,⟨Z1188,Z5792,Z1188,Z1188⟩,⟨(R u112 Z2071 112),Z7083,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z455 u75 75),Z5251,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u32 Z1426 32),Z6124,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),(R (R Z7327 u75 75) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3519⟩,⟨⟨Z664,Z5420,Z664,Z664⟩,⟨(R u32 Z1582 32),Z6468,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R Z7580 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3799⟩,⟨⟨Z993,Z5581,Z993,Z993⟩,⟨Z1901,(R (R Z6814 u83 83) u119 119),Z1901,Z1901⟩,(R u122 Z2984 122),Z4842⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4904,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1076,Z5691,Z1076,Z1076⟩,⟨Z1957,(R (R Z6923 u75 75) u99 99),Z1957,Z1957⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z295,Z5109,Z295,Z295⟩,⟨(R u96 Z1238 96),Z5841,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2154,(R Z7144 u99 99),Z2154,Z2154⟩,Z3341⟩,⟨⟨Z504,Z5312,Z504,Z504⟩,⟨Z1489,(R (R Z6244 u75 75) u83 83),Z1489,Z1489⟩,⟨Z2332,(R (R Z7365 u75 75) u99 99),Z2332,Z2332⟩,Z3616⟩,⟨⟨Z723,Z5480,Z723,Z723⟩,⟨(R u96 Z1654 96),(R (R Z6588 u99 99) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R (R Z7614 u83 83) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z4946,Z159,Z159⟩,⟨Z1125,Z5730,Z1125,Z1125⟩,⟨Z1976,(R Z6992 u99 99),Z1976,Z1976⟩,Z3121⟩,⟨⟨Z346,Z5168,Z346,Z346⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z5930 u116 116),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u122 Z2178 122),(R Z7219 u83 83),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3420⟩,⟨⟨Z590,Z5359,Z590,Z590⟩,⟨Z1515,(R Z6328 u116 116),Z1515,Z1515⟩,⟨(R u48 Z2360 48),(R Z7454 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3668⟩,⟨⟨(R Z775 u75 75),Z5533,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6732 u75 75),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7700 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1144,Z5764,Z1144,Z1144⟩,⟨(R u48 Z2039 48),(R Z7060 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 Z3189 122)⟩,⟨⟨Z385,Z5213,Z385,Z385⟩,⟨(R u122 Z1353 122),(R Z6040 u75 75),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2247 48),(R Z7309 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3467⟩,⟨⟨Z645,Z5396,Z645,Z645⟩,⟨(R u96 Z1558 96),(R (R Z6416 u83 83) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R (R Z7533 u99 99) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3733⟩,⟨⟨Z923,Z5562,Z923,Z923⟩,⟨Z1857,Z6794,Z1857,Z1857⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7778 u99 99) u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4777⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5063,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1198 u119 119),Z5809,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2083,(R (R Z7098 u83 83) u99 99),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z478,Z5264,Z478,Z478⟩,⟨Z1437,Z6140,Z1437,Z1437⟩,⟨(R u112 Z2286 112),(R (R Z7334 u75 75) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3528⟩,⟨⟨Z668,Z5426,Z668,Z668⟩,⟨(R u96 Z1602 96),Z6492,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R (R Z7584 u83 83) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3816⟩,⟨⟨Z1012,Z5586,Z1012,Z1012⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6830 u99 99),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25928 ok25928)
