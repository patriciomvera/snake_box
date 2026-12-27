import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s34296 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 7822230222052832739358) (lf 31338833174537) (lf 31338833174537)) (node (lf 112163609419908) (lf 1157554856002420748) (lf 112163609419908) (lf 112163609419908)) (node (lf 892965) (lf 9530359822) (lf 892965) (lf 892965))) (node (node (lf 112709673787525) (lf 9297861653864642740240) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780697969082510) (lf 9371909852132142661672) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122609439694991) (lf 141298250924068) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555110105268) (lf 111060741341206) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1243039680132513813) (lf 7600770210677578252312) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 93694038668630720082395158) (lf 9372026949020989390894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856315822102) (lf 141303619682414) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2105473) (lf 901158) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069845) (lf 8043591149838238384156) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 8855419052257054507084) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 115457848393736) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 13556891722) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319511) (lf 3277175) (lf 319511) (lf 319511)) (node (lf 96218878664843) (lf 8855337962174994251806) (lf 96218878664843) (lf 96218878664843)) (node (lf 181425459003467) (lf 1157562552718147598) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389533805) (lf 11006148628) (lf 8389533805) (lf 8389533805))) (node (node (lf 25840603766799) (lf 9371720687753653223440) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 1157532867782803498) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 93468823470106) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118209782210711) (lf 8855337958876459368472) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 9297996782744185028662) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 7453124191697502322696) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 111062083518506) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 9297996768450533867548) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 9371909876321398472788) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 945832893064839180) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 137455329034356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756688309946753156) (lf 3416479) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318390292621) (lf 9298239963929923944478) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 141297310810134) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957301805228) (lf 11945787412) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 927837190414786698) (lf 7822320286348798918672) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 102816485367955) (lf 7822239238048180518958) (lf 102816485367955) (lf 102816485367955)) (node (lf 118211795902611) (lf 13154656324) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732084845) (lf 90167335764004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161576584) (lf 6862900449926877265948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67623924949035) (lf 9372026953419035902006) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909905995) (lf 693629116787933192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 8707746006181656166450) (lf 3227925) (lf 3227925))) (node (node (lf 8191075032088930599054) (lf 8855392004271011168284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516145) (lf 141296371245064) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 129751768203276) (lf 17114587355) (lf 17114587355)) (lf 3539273))) (node (node (node (lf 1155085) (lf 7379382255796850196496) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7600959370658021179432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1157540563290570778) (lf 130306960629957) (lf 130306960629957)) (node (lf 16174948529) (lf 84672461881366) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850312) (lf 9298239956233342550032) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702591025331) (lf 9371864819434403758126) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 16778535034) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513900345000124) (lf 1062939679395774500) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120407060603019) (lf 8043537106642709839900) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260109995) (lf 9372026955618059157562) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356819) (lf 7748398197666958622728) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473693) (lf 13154238532) (lf 3473693) (lf 3473693))) (node (node (lf 99517413531813) (lf 7895963155152276619294) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 1157503178955145228) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 801718802353274894) (lf 1827033) (lf 1827033)) (lf 3342675)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 7379517371482252951582) (lf 11879653541) (lf 11879653541)) (node (lf 1477229061658451976) (lf 1157562552583929868) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2040049) (lf 8707809036785230168078) (lf 2040049) (lf 2040049))) (node (node (lf 95118293049477) (lf 7379409277394614468624) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465417232526) (lf 6862972516317008347180) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059751022734) (lf 311329) (lf 122059751022734) (lf 122059751022734)) (node (lf 69827109511255) (lf 134150485868566) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3691192343) (lf 7895963151853741735960) (lf 3691192343) (lf 3691192343)) (node (lf 855785096552530070) (lf 7822239241346715402292) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 999917878962176150) (lf 141303619698804) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056881) (lf 115456103563302) (lf 1056881) (lf 1056881))) (node (node (lf 33537050976269) (lf 7379517370382741323804) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 9372062994310682837068) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 9127772168) (lf 8389369941) (lf 8389369941)) (node (lf 3375405) (lf 129756465823826) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266259734699) (lf 7822347315643144585246) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410282221707) (lf 141299189956628) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 107756703236116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985295) (lf 7822203192758487072784) (lf 5301985295) (lf 5301985295)) (node (lf 11879686313) (lf 8043708252224643252268) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1157554858015686698) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 7453367395972985421850) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 8855364980474223640600) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639129) (lf 9371864823832450269238) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 882780298318872584) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 134151828045866) (lf 3178765) (lf 3178765))) (node (node (lf 34636696838159) (lf 7896107269240841109532) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 765688905285812236) (lf 6376087639) (lf 6376087639)) (lf 3350935))) (node (node (node (lf 900812294652559497) (lf 3539325) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130303739125925) (lf 6715398561528040243240) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1157554856673509398) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 13556596756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 9298059812248247402512) (lf 9346855575561) (lf 9346855575561)) (node (lf 100067639189650) (lf 7527109347266800336942) (lf 100067639189650) (lf 100067639189650)) (node (lf 117661972979858) (lf 1157540566109143108) (lf 117661972979858) (lf 117661972979858)) (node (lf 114852675792889672658419772) (lf 107763145932836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648923) (lf 8043699252721969889338) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 8707601867903835865096) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 115460666966066) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 8855419025868775440412) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 1157509775756574728) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 137448349712396) (lf 14967038111) (lf 14967038111)) (lf 3260747))) (node (node (node (lf 42334217805837) (lf 8855121781696298680336) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 9371864816135868874792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1157559254988521498) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867093) (lf 1125982378402299926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 9372080975723843518480) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9298086850338686091310) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1157559258209747018) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243729007) (lf 11945787430) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194820747) (lf 6862963500321660567580) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029098) (lf 8855365006862502707272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356763) (lf 7231925392399170682888) (lf 138003676356763) (lf 138003676356763)) (node (lf 3490079) (lf 7748542345840383574084) (lf 3490079) (lf 3490079))) (node (node (lf 98967590600869) (lf 6420241643651337650206) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 1157509776025010188) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 93468018163726) (lf 1810649) (lf 1810649)) (lf 3473749)))) (node (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 7527109338470707314718) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 1157518572252381198) (lf 14564270277) (lf 14564270277)) (node (lf 2039977) (lf 82465922400276) (lf 2039977) (lf 2039977))) (node (node (lf 6346382602072256233604) (lf 9371657637358869921808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719401) (lf 8855220876281263800364) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 141300800765990) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923153974) (lf 909809596020375574) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 87421443301523) (lf 8855220865286147522584) (lf 87421443301523) (lf 87421443301523)) (node (lf 104465954168982) (lf 9371873829932193398836) (lf 104465954168982) (lf 104465954168982)) (node (lf 122060220809366) (lf 76974940848136) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105585) (lf 134148204118054) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230797) (lf 8855256896282189807644) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 8855419053356566134862) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 9224281838754483224584) (lf 8389369885) (lf 8389369885)) (node (lf 3522863) (lf 137453047332946) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 7896161313535881281566) (lf 1417261) (lf 1417261)) (node (lf 113263389532298) (lf 111061479538708) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315497005) (lf 134148203528212) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 9371756716550672252944) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 9298140892434703007788) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 11946696754) (lf 16174948497) (lf 16174948497)) (node (lf 139105067032763) (lf 115459056353306) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210772) (lf 9298239960631389061144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 9371873831031705026614) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 74774172827656) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 8707773023381373927466) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614550765582) (lf 8043699236229295472668) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9372062999808240975958) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 93467883945996) (lf 6376054863) (lf 6376054863)) (lf 3506497))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 9371729708147047514152) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1157515274522755098) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648379043718479918) (lf 16375513108) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 17248632906) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067245805) (lf 111061680865316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1270064576834273307) (lf 9297870667660967264284) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393243) (lf 9298086856935755857978) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 9127116808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 11946344498) (lf 3162395) (lf 3162395))) (node (node (lf 270353) (lf 9298239962830412316700) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1157532865501102088) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 1098956382188765198) (lf 778329) (lf 778329)) (lf 3457357))) (node (node (node (lf 1207006484530167821) (lf 6420169578360718196752) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 25841409253391) (lf 9298086847040151207976) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 1157518573728776228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528305913909) (lf 7748398205363540017174) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 945853788618670227) (lf 7822122132363240767512) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 9298113871936450363438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 141301337931858) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 115457138711704186634616894) (lf 97863917256742) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043492070650799079562) (lf 6641611578635998052380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227823600260169882) (lf 8855401035659521736776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 9002812823478508863496) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260711) (lf 8707809066472044118084) (lf 3260711) (lf 3260711))) (node (node (lf 30239724216359) (lf 6715398556030482104350) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1157518572118163468) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 9002812826777043746830) (lf 1777873) (lf 1777873)) (lf 3359067)))) (node (node (node (node (lf 188425) (lf 3506545) (lf 188425) (lf 188425)) (node (lf 163830319906859) (lf 9150422816960100646942) (lf 163830319906859) (lf 163830319906859)) (node (lf 972891882211803272) (lf 1157554856136638478) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16174882985) (lf 801725399422943252) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046286980775231620) (lf 8855193839290336739344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 7527109346167288709164) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 141303619682342) (lf 7583965257) (lf 7583965257)) (node (lf 16712114393) (lf 10335076378) (lf 16712114393) (lf 16712114393))) (node (node (lf 118208171548823) (lf 9297978751853001097240) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 9372080995515052818484) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 639585915219591176) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 7822257242551085383708) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9372026966613175435342) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 9003074032256896827400) (lf 14832853149) (lf 14832853149)) (node (lf 3277107) (lf 137454792163436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001391241) (lf 3309947) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 8855419026968287068190) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 141303619682324) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 909820588183601172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198697611) (lf 9371765723749927010320) (lf 113811198697611) (lf 113811198697611)) (node (lf 168229171789875) (lf 9372080991117006307372) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 141299190448178) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144052860663316666) (lf 10335731738) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119307280507017) (lf 6346391615862070296604) (lf 119307280507017) (lf 119307280507017)) (node (lf 67624059232283) (lf 9371900852629469298742) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 7453160220494521352200) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 9003074050948594499626) (lf 3457297) (lf 3457297))) (node (node (lf 105014031999119) (lf 8043708243428550230044) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 9298276037806919712880) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 97865930522636) (lf 6375989279) (lf 6375989279)) (lf 3408201))) (node (node (node (lf 11476885643) (lf 5756068777307456864272) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 8855256902879259574312) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1157532866709061658) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323012656) (lf 1062964968028782612) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 79724190736521) (lf 7896161305839299887120) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 7600959373956556062766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 2105454) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180221) (lf 134151425392676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194837147) (lf 7379454319987958022172) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 1125974681820905480) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326235) (lf 9003074055346641010738) (lf 3326235) (lf 3326235))) (node (node (lf 1319057) (lf 6715371534432717832222) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 88519813742600) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 82472901722126) (lf 1056849) (lf 1056849)) (lf 3195219))) (node (node (node (lf 112710479093899) (lf 7822122127965194256400) (lf 112710479093899) (lf 112710479093899)) (node (lf 61027123585039) (lf 9298113868637915480104) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197556239) (lf 11006910500) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 107762206408726) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801187861) (lf 9297861658262689251352) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 9371909855430677545006) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1157559260491448428) (lf 1761367) (lf 1761367)) (node (lf 140754603163870) (lf 1098986069003108390) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 8043618172539877081226) (lf 8855220867485170778140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 8043708269816829296716) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 8707745983091911983112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506473) (lf 1062957271581818948) (lf 3506473) (lf 3506473))) (node (node (lf 1324087980348211239) (lf 8855220868584682405918) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 10805673996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 9002893891570336563214) (lf 1712289) (lf 1712289)) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 8043591150937750011934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 116561655931012) (lf 141296640311308) (lf 116561655931012) (lf 116561655931012)) (node (lf 958533) (lf 134149948997646) (lf 958533) (lf 958533))) (node (node (lf 95118293082253) (lf 9371648630159615164432) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465417232554) (lf 9298239969427482083368) (lf 104465417232554) (lf 104465417232554)) (node (lf 122059751022794) (lf 1157559255659610148) (lf 122059751022794) (lf 122059751022794)) (node (lf 136355885252788) (lf 115458787917846) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1237015) (lf 8043492068447412797464) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 9298276001523035996206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 17247944814) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056895) (lf 16375513126) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025421) (lf 8855247889082935050268) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 9371927886321861476428) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 129751499767816) (lf 8389369947) (lf 8389369947)) (node (lf 3260715) (lf 134153975529546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 9298059819944828796958) (lf 102815948431499) (lf 102815948431499)) (node (lf 181425459019851) (lf 141297310679060) (lf 181425459019851) (lf 181425459019851)) (node (lf 7584194637) (lf 945846087204503572) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789811215) (lf 7379481334988652527632) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 7600977387255553949740) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 17248370730) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 9002776804577094483994) (lf 2056315) (lf 2056315))) (node (node (lf 819742003801809042) (lf 9298059816646293913624) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639513) (lf 9371783759039157452854) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 7748272096877392019464) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 115460130095146) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 9371783744745506291740) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 9298239993616737894484) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 82472767504396) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 16778215542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900803498022609028) (lf 3441021) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577771) (lf 9372026940224896368670) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 1157522970835828758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554371571884) (lf 945853783786012692) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 927837191354318991) (lf 7896107262643771342864) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 102816619585683) (lf 7896026214343152943150) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 13154394180) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732084797) (lf 1125990074983694372) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878685320454280) (lf 7526983236581629083676) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67623924949019) (lf 9372062982216054931510) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 9224065665972369047560) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 882803390882021426) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 9371900838335818137628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516129) (lf 141303082745889) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 9396142092) (lf 14967070879) (lf 14967070879)) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 7896107275837910876200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1157554856941944858) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011597390000) (lf 693636813369327638) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 9372026932528314974224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996995749) (lf 7822347324439237607470) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 17249026170) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872513899808129212) (lf 801734195516096550) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120409073885339) (lf 9297915703657241051164) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260109979) (lf 9372080998813587701818) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 8707628889501600137224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 134153572876356) (lf 3490077) (lf 3490077))) (node (node (lf 95119098552453) (lf 8043537107742221467678) (lf 95119098552453) (lf 95119098552453)) (node (lf 1515697) (lf 88520081440780) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 9529769998) (lf 1827025) (lf 1827025)) (lf 3375445)))) (node (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7822239229252087496734) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039078920) (lf 1157507577135939598) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974473) (lf 9002956941965119864846) (lf 1974473) (lf 1974473))) (node (node (lf 112710479093893) (lf 7526983229984559317008) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465350082702) (lf 7527055302971760164908) (lf 104465350082702) (lf 104465350082702)) (node (lf 1712209) (lf 1318950) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 10067296278) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5838675991) (lf 8855193843688383250456) (lf 5838675991) (lf 5838675991)) (node (lf 104465954169010) (lf 9371765743541136310324) (lf 104465954169010) (lf 104465954169010)) (node (lf 999917878962176150) (lf 1126034058066739316) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105599) (lf 1098993765584617510) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280084) (lf 7527091322972686172188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 137448081276936) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 14093762642) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 95669055742090) (lf 8043708244528061857822) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410416439435) (lf 141300398063636) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 311316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 8855220860888101011472) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 8855364991469339918380) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 141298653577258) (lf 14027432081) (lf 14027432081)) (node (lf 69827243499579) (lf 7748515301152875118618) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419851410) (lf 8855401009271242670104) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 7822347328837284118582) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9126969352) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 11409473578) (lf 3244301) (lf 3244301))) (node (node (lf 86441664234464075638292494) (lf 8855337961075482624028) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 9371927891819419615318) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 801717702841647116) (lf 6376087631) (lf 6376087631)) (lf 3408193))) (node (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 7379481348182792060968) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323595) (lf 141297311399958) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 14093533204) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 7600977371862391160848) (lf 26939175854093) (lf 26939175854093)) (node (lf 102266662445202) (lf 7600896323561772761134) (lf 102266662445202) (lf 102266662445202)) (node (lf 119860996235410) (lf 1157554859760517188) (lf 119860996235410) (lf 119860996235410)) (node (lf 114852675792889672658288700) (lf 7748515306650433257508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393267) (lf 9298077849736501100602) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 738665113061720072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 129754318340146) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 9150566931048665137180) (lf 270367) (lf 270367)) (node (lf 401441) (lf 738678858701897736) (lf 401441) (lf 401441)) (node (lf 17114587343) (lf 9529622542) (lf 17114587343) (lf 17114587343)) (lf 3293515))) (node (node (node (lf 1206988891270283277) (lf 9297843639466133225488) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1433647) (lf 7822347321140702724136) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 141297579900954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867061) (lf 7231889371298733047830) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 5829873772398985314328) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460773) (lf 9371873826633658515502) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 141300801126474) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243728991) (lf 909824986230177830) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120409073901723) (lf 8043555121041219354652) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 9298086864632337252424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 97865662087176) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522847) (lf 8707773037675025088580) (lf 3522847) (lf 3522847))) (node (node (lf 94569275629700) (lf 6862963501421172195358) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105521) (lf 738678858970333196) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 9002776797980024717326) (lf 1810641) (lf 1810641)) (lf 3490133)))) (node (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 7822257243650597011486) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502109321) (lf 10805690382) (lf 119310502109321) (lf 119310502109321)) (node (lf 1646761) (lf 882787994900283412) (lf 1646761) (lf 1646761))) (node (node (lf 7526974222789667537028) (lf 7379454313390888255504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 9297942734051098345516) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 141303082745894) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 9003074039953478221846) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 9297942723055982067736) (lf 100615582834835) (lf 100615582834835)) (node (lf 104465887019158) (lf 9371900851529957670964) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973401685) (lf 7453115184498247565320) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 97867943788586) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228684) (lf 9297978754052024352796) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 9298140911126400680014) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 8707809033486695284744) (lf 14832853205) (lf 14832853205)) (node (lf 3162419) (lf 15838593132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 8855392005370522796062) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860459298954) (lf 141301337702420) (lf 119860459298954) (lf 119860459298954)) (node (lf 68726792233005) (lf 7919157268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 7379517363785671557136) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 17248436274) (lf 1728595) (lf 1728595)) (node (lf 140204578660539) (lf 129752707727386) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210760) (lf 9372026936926361485336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 7896161326730020814902) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 5682272789415183171592) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 9002920928561263624234) (lf 3375377) (lf 3375377))) (node (node (lf 87421577519247) (lf 9371864809538799108124) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9372081014206750490710) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 7453250294686092181516) (lf 8523604055) (lf 8523604055)) (lf 3522881))) (node (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 7379517376979811090472) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 141297579245594) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648386740299874350) (lf 966676) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072140) (lf 8043708236831480463376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 9150422825756193669166) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995624981) (lf 17248698450) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 115459727441956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1270064576834289691) (lf 9371657643955939688476) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 105015911276715) (lf 9371873833230728282170) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 1062924286098194440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 137450899849266) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 9372026939125384740892) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 10805641224) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 78073244581902) (lf 778273) (lf 778273)) (lf 3490125))) (node (node (node (lf 95117487743115) (lf 6862891436130552741904) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 9371873823335123632168) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 1157522971775352868) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 9002776802378071228438) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 9371900848231422787630) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 1157559258746617938) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 115457138711704186097745982) (lf 13153894438) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8043618172539944263826) (lf 7600842270470639566876) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124085) (lf 9298239987019668127816) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 107761266884616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 945863681269973060) (lf 3408169) (lf 3408169))) (node (node (lf 3154452519) (lf 7379481342685233922078) (lf 3154452519) (lf 3154452519)) (node (lf 5704884293) (lf 1157522970164740108) (lf 5704884293) (lf 5704884293)) (node (lf 2105561) (lf 107761669537806) (lf 2105561) (lf 2105561)) (lf 3473755)))) (node (node (node (node (lf 319497) (lf 3539313) (lf 319497) (lf 319497)) (node (lf 163831125213227) (lf 9297996769550045495326) (lf 163831125213227) (lf 163831125213227)) (node (lf 1663051) (lf 88520216395790) (lf 1663051) (lf 1663051)) (node (lf 16711753897) (lf 10334978068) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980976582788) (lf 9297915697060171284496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288670225) (lf 7600896322462261133356) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 17247944742) (lf 5436416017) (lf 5436416017)) (node (lf 16712114361) (lf 1062934181702844442) (lf 16712114361) (lf 16712114361))) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 7600896327959819272246) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 639585916427550728) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 7748515309948968140842) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224588) (lf 8043618171436002656284) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9298276019115222040654) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 9224434961141814099976) (lf 14832804045) (lf 14832804045)) (node (lf 3309875) (lf 16375513198) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187435657) (lf 3342715) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 9150566932148176764958) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 137449758998548) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 945849385739436052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198828687) (lf 7600896307069098344464) (lf 113811198828687) (lf 113811198828687)) (node (lf 168229171806259) (lf 9371756733043346669614) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 1157559256599134258) (lf 185823505580115) (lf 185823505580115)) (node (lf 138555311210682) (lf 137449289236506) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 119309428007063) (lf 6420178592157042720796) (lf 119309428007063) (lf 119309428007063)) (node (lf 67624193450035) (lf 9371909859828724056118) (lf 67624193450035) (lf 67624193450035)) (node (lf 1794139) (lf 8707538817509052563464) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 9224471008630530801706) (lf 3490065) (lf 3490065))) (node (node (lf 122606218043535) (lf 8855364982673246896156) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 9372063014101892137072) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 107761535320076) (lf 8523603999) (lf 8523603999)) (lf 3424585))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 9297978760649094119464) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 10805788698) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577380161132188794928) (lf 115456640434196) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 97316511015053) (lf 8855391997673941401616) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 8855337970971087274030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 17248977012) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664527069) (lf 11006820388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102814874558611) (lf 7600815248872875294748) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610987) (lf 9150566947541339553850) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139083) (lf 7231889363602151653384) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375389) (lf 111063828348996) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 7379454321087469649950) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1157559253780561928) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 84671925010446) (lf 663585) (lf 663585)) (lf 3227987))) (node (node (node (lf 112711552835723) (lf 7895909104260166680592) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 9371900844932887904296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 17248321572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641074869) (lf 7453367393773962166294) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243022086335823893) (lf 6198817661073102192664) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 65424633258023) (lf 8855419035764380090414) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254355) (lf 141303082827884) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754603163838) (lf 13556596774) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1286173) (lf 9297942725255005323292) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8855365009061525962828) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 882780301137838088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522857) (lf 1098986069003452484) (lf 3522857) (lf 3522857))) (node (node (lf 1384489) (lf 9297942726354516951070) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 17248124940) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 111060204470286) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440993))))) (node (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218129416) (lf 9371756724247253647390) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 116561924366468) (lf 1157559254048997388) (lf 116561924366468) (lf 116561924366468)) (node (lf 958501) (lf 9530425358) (lf 958501) (lf 958501))) (node (node (lf 112710479126669) (lf 6198817656675055681552) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768768688270) (lf 9372026945722454507560) (lf 96768768688270) (lf 96768768688270)) (node (lf 999913480378728590) (lf 141298653020198) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554908508340) (lf 129752439291926) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 30238650343447) (lf 9297870665461944008728) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9372062977818008420398) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 141304022384750) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056893) (lf 966694) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069837) (lf 9371756723147742019612) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 9372026965513663807564) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 9127706632) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 13556957258) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 1677860873) (lf 1677860873)) (node (lf 102816082649227) (lf 8043699237328807100446) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 141297579147284) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 90167335747604) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863553039) (lf 7527055287578597376016) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 8855355984270085161004) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1157536166317735978) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979483) (lf 97866870046746) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664914) (lf 9371864807339775852568) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639157) (lf 9298059833138968330294) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 675614712372822024) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 129753781469226) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 7600959364060951412764) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 84671790792716) (lf 16980353181) (lf 16980353181)) (node (lf 3424567) (lf 9003074068540780544074) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812294115631236) (lf 3473789) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103915460059301) (lf 9372062969021915398174) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 10805755926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399170220) (lf 97864454127636) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837191354310794) (lf 8043681215233716191248) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 837769598330101906) (lf 8855256906177794457646) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 120410953375891) (lf 17248583748) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329235005) (lf 93469494558756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 9372080996614564446262) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909840411) (lf 738665108229881864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 9002893911361545863218) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627843104910) (lf 8043744272225569259548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 1157502079175065608) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 134149814779916) (lf 14967038159) (lf 14967038159)) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 7822104113566684741648) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 8855337967672552390696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 88521021702170) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 9298275985030361579536) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460787) (lf 8043708253324154880046) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785989) (lf 1157554860163170378) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445872510601273245884) (lf 11408850982) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120407194820755) (lf 9371702679952213475356) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001260044443) (lf 9371864833728054919240) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356811) (lf 9002776794681489833992) (lf 138003676356811) (lf 138003676356811)) (node (lf 3359007) (lf 13154304068) (lf 3359007) (lf 3359007))) (node (node (lf 99517145063557) (lf 8855193846986918133790) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515681) (lf 141296639574028) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1062927584633077774) (lf 2105567) (lf 2105567)) (lf 3391829)))) (node (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 12416524453) (lf 8855256897381701435422) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1157509776159227918) (lf 14027399365) (lf 14027399365)) (node (lf 1974441) (lf 9003074035555431710734) (lf 1974441) (lf 1974441))) (node (node (lf 112711552835717) (lf 7822131135164449013776) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 7600842279266732589100) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1056806) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 137449020801046) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 9297915701458217795608) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552530070) (lf 8043618184630142189620) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 118761685926038) (lf 141304022384758) (lf 118761685926038) (lf 118761685926038)) (node (lf 2105597) (lf 129749754937382) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 7822239228152575868956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 7896161339924160348238) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 7748542312855034740744) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 134154512400466) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266125508746) (lf 8855364983772758523934) (lf 102266125508746) (lf 102266125508746)) (node (lf 119860593524939) (lf 1318932) (lf 119860593524939) (lf 119860593524939)) (node (lf 8389501005) (lf 115454224154644) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365067) (lf 9297942718657935556624) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686381) (lf 9371873825534146887724) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1157559256062263338) (lf 16174948553) (lf 16174948553)) (node (lf 1702428837122097210) (lf 9224254827052323602458) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1253401) (lf 9298122867041077215256) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8855364996966898057270) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 909801896485748744) (lf 14564384921) (lf 14564384921)) (node (lf 3260685) (lf 137450362978346) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614550798358) (lf 9298059818845317169180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 9298239994716249522262) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 9395552268) (lf 8523604059) (lf 8523604059)) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884139) (lf 7822203205952626606120) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082829) (lf 1157559254720086038) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 15838576660) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 9371864802941729341456) (lf 26939175854089) (lf 26939175854089)) (node (lf 102266796662930) (lf 7896044228741662457902) (lf 102266796662930) (lf 102266796662930)) (node (lf 119861130453138) (lf 141300398407748) (lf 119861130453138) (lf 119861130453138)) (node (lf 114852675792889672121417788) (lf 882795694300626980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399583387) (lf 9371864826031473524794) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694811) (lf 801715503818391560) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490073) (lf 11946278962) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 9298140883638609985564) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 1157515273314795528) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 945833992576466958) (lf 17114587295) (lf 17114587295)) (lf 3342667))) (node (node (node (lf 1207006483456327693) (lf 5829873768000938803216) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 26941189349415) (lf 7896134297435675148328) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1157562553523453978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121131093) (lf 93468555034646) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 6715317487938654404632) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 7896161322331974303790) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206597) (lf 1157562556744679498) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243663455) (lf 945853783786012710) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120409073868939) (lf 9297933718055750565916) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 8855392028460266979400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 7453286321284087955464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 9002920942854914785348) (lf 3178789) (lf 3178789))) (node (node (lf 98967322140804) (lf 8043555122140730982430) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105505) (lf 1157515273583230988) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 97866064740366) (lf 2105565) (lf 2105565)) (lf 3539285)))) (node (node (node (node (lf 882795696314450053) (lf 3457393) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 8043618172535514284062) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 17248141326) (lf 13490495625) (lf 13490495625)) (node (lf 16712081609) (lf 10066509844) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046280383705464964) (lf 7600815242275805528080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 9371729710346070769708) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 10805428262) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 90170288537626) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118207768879251) (lf 7600878297068635340824) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655849) (lf 9372026952319524274228) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 8707493781512778776584) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 7453286339975785627690) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 9371765730346996776988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091053) (lf 9371927887421373104206) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 945830695921139720) (lf 14832853197) (lf 14832853197)) (node (lf 3195187) (lf 134156257230956) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001325701) (lf 3244411) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 9371900839435329765406) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593516682) (lf 141303082745876) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104396091597) (lf 882798990016725012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113811198713999) (lf 7822239221555506102288) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378133375436881971) (lf 9372026947921477763116) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 1157536166854606898) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654890217690) (lf 10335666202) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 84628054252200188107194376) (lf 9372080980121890029592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 8855392018564662329398) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 7231799291609604079624) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 9224281857446180896810) (lf 3408145) (lf 3408145))) (node (node (lf 105014032031887) (lf 7822347314543632957468) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9372026973210245202010) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8707628891700623392780) (lf 6376054815) (lf 6376054815)) (lf 3547567))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 7822239234749645635624) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629963) (lf 1157518573057687578) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 16778215444) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 8855364976076177129488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 9297996778346138517550) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 15839010924) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 129753378816036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87421711769747) (lf 6715371533333206204444) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 7896161328929044070458) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 1098953083654029320) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 7748542335944778924082) (lf 3277083) (lf 3277083))) (node (node (lf 1319069) (lf 9372080982320913285148) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157540562082611208) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 6051207674188580175886) (lf 761937) (lf 761937)) (lf 3359055))) (node (node (node (lf 112709673787531) (lf 7379400270195359711248) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 7896161319033439420456) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806795) (lf 1157532867380150308) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389566517) (lf 97866601611286) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 8043483061248158040088) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520925860) (lf 9150548926545760272430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 141301337997394) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 115457138711701987074490430) (lf 945863679390810150) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043618172539944263818) (lf 7822203199355556839452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124077) (lf 9372026963314640552008) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 7453367386077380771848) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424553) (lf 9002956971651933814852) (lf 3424553) (lf 3424553))) (node (node (lf 3691323431) (lf 7600842271570151194654) (lf 3691323431) (lf 3691323431)) (node (lf 117111747322053) (lf 882794047046451212) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 7748515294555805351950) (lf 1777825) (lf 1777825)) (lf 3318163)))) (node (node (node (node (lf 188431) (lf 3211639) (lf 188431) (lf 188431)) (node (lf 163831125229611) (lf 9371783745845017919518) (lf 163831125229611) (lf 163831125229611)) (node (lf 50033081294923) (lf 141296774529038) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549610152) (lf 945840589646282772) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1171471) (lf 9371702673355143708688) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 8043618180232095678508) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 141304022384678) (lf 7583965201) (lf 7583965201)) (node (lf 136905641107641) (lf 84669777625114) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100615985488019) (lf 8043618169236979400728) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639541) (lf 8043618185729653817398) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 7231763262812585050120) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 8707746001783609655338) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 8855274910680699322396) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9372062995410194464846) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 3326259) (lf 966766) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 9298140884738121613342) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 1157509776696098838) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168844) (lf 1098971775351734292) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 783713206245908618) (lf 8043618164838932889616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 102816619602099) (lf 6863008546213539004462) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505596499) (lf 141299190513714) (lf 185823505596499) (lf 185823505596499)) (node (lf 139654822838458) (lf 11006165028) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 828750302635278472) (lf 6641539521041959993372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67624193450011) (lf 9371927874227233570870) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398278219) (lf 9224047651573859532808) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522833) (lf 107764085456946) (lf 3522833) (lf 3522833))) (node (node (lf 122608365592719) (lf 7896161312436369653788) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 9372081028500401651824) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 111060070252556) (lf 14967070935) (lf 14967070935)) (lf 3457353))) (node (node (node (lf 13624500363) (lf 6420151563962208682000) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 9371765736944066543656) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 17248239642) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 1126015363751493652) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674566190327676371080) (lf 9298113855443775946768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93091568025198314593222676) (lf 9298059828740921819182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 1319030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664527037) (lf 137449960325156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120407060603027) (lf 7822176177757792567324) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610971) (lf 9298140900131284402234) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 93467615510536) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 115461874925636) (lf 3391773) (lf 3391773))) (node (node (lf 3557138469) (lf 7600815249972386922526) (lf 3557138469) (lf 3557138469)) (node (lf 1548465) (lf 88519813808136) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 9002704740385986658318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277139))) (node (node (node (lf 86321394720901) (lf 8043483056850111528976) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524510351) (lf 8855401018067335692328) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879407095822) (lf 1157536165915082788) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104664330421) (lf 8707745990788493377558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039678521868309) (lf 6420178589958019465240) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65424633258007) (lf 9371927869829187059758) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1157562559026380908) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153061709118423230) (lf 14093533222) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15944730714125) (lf 9371729701549977747484) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 9298086866831360507980) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 9002893888271801679880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 115462277578826) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 9371729702649489375262) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 1157536164304470028) (lf 116561924391109) (lf 116561924391109)) (node (lf 958573) (lf 115458251046926) (lf 958573) (lf 958573)) (lf 3473761))))) (node (node (node (node (node (lf 9799024772) (lf 3260783) (lf 9799024772) (lf 9799024772)) (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 1125988426924900364) (lf 1646665) (lf 1646665)) (node (lf 565285) (lf 137448483930126) (lf 565285) (lf 565285))) (node (node (lf 112711552868493) (lf 6862900443329807499280) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780697969082510) (lf 9372080988917983051816) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378728590) (lf 141299189956646) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135043461982617780) (lf 10067230742) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47830836387863) (lf 6715371531134182948888) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 9372080992216517935150) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060287959250) (lf 134151224082548) (lf 122060287959250) (lf 122060287959250)) (node (lf 1056889) (lf 16778215462) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569883) (lf 6863008536317934354460) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107373) (lf 9298276018015710412876) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749)) (node (lf 3326251) (lf 137452510462026) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 9371864810638310735902) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455051) (lf 141298250317844) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 1098968476816801812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301854223) (lf 7600842263873569800208) (lf 5301854223) (lf 5301854223)) (node (lf 16174686383) (lf 9371864818334892130348) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1157540564364312618) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979451) (lf 107762474844186) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386017198226) (lf 7896134288639582126104) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639145) (lf 9371846809433940754486) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 765686706262409224) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 11409408042) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 7822320292945868685340) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9372062998708729348180) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 1098993765584846930) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900812294652502148) (lf 3506557) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 95119232770189) (lf 9372080983420424912926) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 17248206870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574799) (lf 13153894420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 8855337954478412857360) (lf 1187857) (lf 1187857)) (node (lf 102266796671155) (lf 9150404811357684154414) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 1157536168062566468) (lf 119861130461395) (lf 119861130461395)) (node (lf 114852675792889672658419804) (lf 97867541135396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648939) (lf 8043681238323460374586) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626341195803) (lf 90169080578056) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326229) (lf 111062620389426) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627843072142) (lf 8855401011470265925660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 466993) (lf 141296371138568) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 9396207628) (lf 17114587351) (lf 17114587351)) (lf 3244363))) (node (node (node (lf 42334217707533) (lf 7895891089861657165840) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 9298059825442386935848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 141297579835418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389599349) (lf 10066640918) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 9372062961325334003728) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 8855364992568851546158) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 141300801060938) (lf 134705007206611) (lf 134705007206611)) (node (lf 2089087) (lf 1062942977795899430) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776331) (lf 6420241642551826022428) (lf 102815008776331) (lf 102815008776331)) (node (lf 7010609527555859234970) (lf 7896134315027861192776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245001371) (lf 9224137723566407106568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408159) (lf 137452107808836) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499013) (lf 9297915704756752678942) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105529) (lf 1157507577001721868) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 7231889366900686536718) (lf 1826977) (lf 1826977)) (lf 3424597)))) (node (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 9371765731446508404766) (lf 11342749833) (lf 11342749833)) (node (lf 114912455598217) (lf 141296773939214) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040009) (lf 738672804676943892) (lf 2040009) (lf 2040009))) (node (node (lf 112711552966797) (lf 8043492064049366286352) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 8043564137036567134252) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 2105382) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 7748542320551616135190) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 7600842268271616311320) (lf 47832447049751) (lf 47832447049751)) (node (lf 101167352135830) (lf 9371864822732938641460) (lf 101167352135830) (lf 101167352135830)) (node (lf 122060287959190) (lf 5534653800828964536328) (lf 122060287959190) (lf 122060287959190)) (node (lf 2105593) (lf 129750291808294) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 7896026204447548293148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 8855392031758801862734) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 8707773004689676255240) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 14093828178) (lf 3506477) (lf 3506477)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 102266259726474) (lf 9371873817837565493278) (lf 102266259726474) (lf 102266259726474)) (node (lf 981897982156300426) (lf 2105364) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8389500973) (lf 129749620146196) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 9371729694952907980816) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 7896161321232462676012) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 1157562554597195818) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936633724986) (lf 111061009776666) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 13745439023113) (lf 9298140881439586730008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9298086854736732602422) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 945830694041583624) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 7748542331546732412970) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 9371846795140289593372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9372026971011221946454) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 1062926485121449996) (lf 6376087583) (lf 6376087583)) (lf 3473729))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 9297942731852075089960) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 141297311465494) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740367253550) (lf 901140) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 26939175837705) (lf 7822347307946563190800) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 8043618181331607306286) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 13557309514) (lf 1744981) (lf 1744981)) (node (lf 114852675792886373586534460) (lf 9002893903664964468772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064574955225115) (lf 9150296715071022415900) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393259) (lf 8043708259921224646714) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072629275) (lf 882780298319020040) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 134152364916786) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 9371927859933582409756) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 882794046778015752) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 78072707710990) (lf 778333) (lf 778333)) (lf 3391821))) (node (node (node (lf 1207006484530069517) (lf 6198808649475800924176) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 34637770743847) (lf 8855364989270316662824) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854107422429315212) (lf 141298250334244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131061) (lf 7453250300183650320406) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161436819) (lf 6862891440528599253016) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520925874) (lf 8855392014166615818286) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 990910679573217476) (lf 1157554860700041298) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243663423) (lf 1062947375842476070) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 6862900449933387776138) (lf 9371720694350722990108) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224218816401005428890) (lf 9298113886230101524552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855771) (lf 8707664918298619166728) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227943) (lf 9224281871739832057924) (lf 3227943) (lf 3227943))) (node (node (lf 98967590576260) (lf 9371720695450234617886) (lf 98967590576260) (lf 98967590576260)) (node (lf 9445588753034933305504) (lf 141296639721484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 8707664921597154050062) (lf 1810593) (lf 1810593)) (lf 3359063)))) (node (node (node (node (lf 122889) (lf 3482023) (lf 122889) (lf 122889)) (node (lf 32438747504683) (lf 8855274911780210950174) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 1157536164438687758) (lf 14027399305) (lf 14027399305)) (node (lf 16712081577) (lf 82471291109396) (lf 16712081577) (lf 16712081577))) (node (node (lf 7527046286980976582794) (lf 7895963147455695224848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 9371765739143089799212) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 17247879206) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710125068344) (lf 882790193923670042) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 100615985504407) (lf 8855256894083166552088) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 9372062981116543303732) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 9224002615577585745928) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 107763548586026) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224602) (lf 7527109337371195686940) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 9298239990318203011150) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 9002956938666584981512) (lf 16980353243) (lf 16980353243)) (node (lf 3227955) (lf 15838658668) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187370117) (lf 3277179) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 9371909846634584522782) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 17247879188) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 11408850964) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 9297978747454954586128) (lf 96217938911371) (lf 96217938911371)) (node (lf 168228903354419) (lf 9298276000423524368428) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 1157554858552557618) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654890217658) (lf 134150754304026) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 101715094462601) (lf 6198817663272125448220) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 9298113876334496874550) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 82472499068936) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 9002956957358282653738) (lf 3440913) (lf 3440913))) (node (node (lf 122606218076303) (lf 7896134290838605381660) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9372081016405773746266) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 9002776796880513089548) (lf 8523604047) (lf 8523604047)) (lf 3375433))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1157522971104264218) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279995991998988336) (lf 945866977925742612) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849055752) (lf 9298086833846011674640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64324987297813) (lf 9371783754641110941742) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 17248911468) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180253) (lf 11006754852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102815008792731) (lf 6862945485923151052828) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610995) (lf 8043735281518988918842) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139091) (lf 74774709846024) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293467) (lf 945853785665323058) (lf 3293467) (lf 3293467))) (node (node (lf 1319065) (lf 6420223629252828135454) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1157554855733985288) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 7231799294908138962958) (lf 729169) (lf 729169)) (lf 3162451))) (node (node (node (lf 95118293049483) (lf 7600761199080276983824) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 8855392010868080934952) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330891) (lf 11007172644) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104933028053) (lf 7453286328980669349910) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801155093) (lf 8855139800492854706200) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9298122879135705120814) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 141303082762348) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578693311) (lf 107759522054182) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 8043618171440365453450) (lf 7895990175650529263644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 9372081006510169096264) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 7748515291257270468616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 9224317900536851087428) (lf 3457321) (lf 3457321))) (node (node (lf 3691372583) (lf 7822203200455068467230) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 1157532865769537548) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105553) (lf 8707745986390446866446) (lf 2105553) (lf 2105553)) (lf 3375457)))) (node (node (node (node (lf 319503) (lf 3252619) (lf 319503) (lf 319503)) (node (lf 102816082665643) (lf 7600959365160463040542) (lf 102816082665643) (lf 102816082665643)) (node (lf 181424653697099) (lf 141296774594574) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941613) (lf 882795691481792532) (lf 1941613) (lf 1941613))) (node (node (lf 2080514063) (lf 6862963493724590800912) (lf 2080514063) (lf 2080514063)) (node (lf 7583703057) (lf 9297996777246626889772) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 1157522972178006058) (lf 14027448525) (lf 14027448525)) (node (lf 16711884985) (lf 7231889373497756303386) (lf 16711884985) (lf 16711884985))) (node (node (lf 118208171532435) (lf 7822320290746845429784) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 8855274924974350483510) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 9002893906963499352106) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 9150422815860589019164) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 9372081009808703979598) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 9395404812) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 16375529588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 9371927861033094037534) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1157515274254319638) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573168812) (lf 882803388063301652) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 927828394321764490) (lf 7600959357463881646096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100617462112403) (lf 7379517380278345973806) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953392339) (lf 1157562555134066738) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 945846087204519972) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454294) (lf 6715326497336932417564) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 32439015923739) (lf 9298239977124063477814) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978075) (lf 84671522357256) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178773) (lf 7453367409167124955186) (lf 3178773) (lf 3178773))) (node (node (lf 7010483411371519295630) (lf 8043735265026314502172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 9372081032898448162936) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 115458116829196) (lf 14967070927) (lf 14967070927)) (lf 3490121))) (node (node (node (lf 7453250302387237781643) (lf 6715299469142098378768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 8043618178033072422952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1157536165243994138) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 7919747092) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674638256168252850316) (lf 9371900831738748370960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 7600977388355065577518) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 2105462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445872513900345131196) (lf 9002956954059747770404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102814874558603) (lf 7895963154052764991516) (lf 102814874558603) (lf 102814874558603)) (node (lf 102816351084699) (lf 9371927876426256826426) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7453250292487068925960) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 129755526299716) (lf 3440925) (lf 3440925))) (node (node (lf 1315079681447624741) (lf 7822176178857304195102) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 1125988426656464904) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 90169483231246) (lf 1827037) (lf 1827037)) (lf 3293523))) (node (node (node (lf 95117487743109) (lf 8855139796094808195088) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105904783) (lf 9298122875837170237480) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 1157554857613033508) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105300) (lf 9002893895968383074326) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1243039680132481045) (lf 6862900447727854010392) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 65424633159703) (lf 9298239972726016966702) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 134151224066158) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754602934462) (lf 15838576678) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 33537051025429) (lf 6862999529118679597084) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 9371900864724097204300) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 111059801817096) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 129755928952906) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663433) (lf 6862999530218191224862) (lf 26940786663433) (lf 26940786663433)) (node (lf 954875284611965060) (lf 1157540562351046668) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 892997) (lf 129751902421006) (lf 892997) (lf 892997)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p34296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19245cb4c1184e609dc60841658bda17941f683d902ca15dc07481c2986f1c44386870b160e2c043138ae0980b17b42f280ef01d615da581c5f70bda001c006800908e11f1e1f583e100260044134473f80961c5a38dc71b0f0d1c562118fcd04391c4e40f87c6856b1c3438582b50d6919ce17d82ba8cdf13c459c42b58bda179415a85750e1a1c2c35b83370cde0d843398cf1194e3ea43be87130e7e1c546798b0319de1c443868bf29607180c66447818022114c202471598c21c3c38685f30bda0fb41f0867f0d02331c26782cf032e30cc2778781020205f45ff46738e1a1c2c35b866f06c217b42f282b50aea14ec388870f0be60fb41f583e10ce619fc66384cf032e13bc1f88b030f02097c31f83610e2a31c43008ca88f031c4438683eb07c2014400884530c7a098404c4715866e3ea43c087150fb612ea581cc810c023012339c3370a7619cc6808cab160612ec3ed87150f021c44386821b046217f431f8cf6960713542fe8c048ce7336c19b853b160617f43394b038e1a1c4431e84510c063312339c3d907d60a0c387870d19523ed413987810e2a1f6c25d866d0ce62c0a5dcc7110e1a31ca337c66f196520c60be815102021d4438cc8310e7d19be15a853b0e1a1c2c35b83370cde1c646694b9b82fa05423efc64d0c922cb238cc70f0e1a1c6425d84cf0cfe336a38cc70f0e1a1f7c38c879b05760ae417d82cf0d0234225c3c2cf11c919be3378cd8956f19ac33488e58572260c25d46758fea1f7a337c5ed0bca15d4669853b0cde1e5c3cd87150e321e043ef84bb09aa133c388870f0e1a1c2c2fe86050cda19cc61b8bb9177e332c63f864700262e6c21284048cdf0acc1f083d906ce0cdc2f685e50aea1c44387870d0e160fac15c8fcf0cea19bc5dc8bbf0c92191c5818b9b043e0a2405a84250c7e2adc4728b8700ce18ac6008fc718fd1f7640487dc98eb1c44387870d0e162eec3358bbc98e7092431f4c378e221c3431e863f08a208c463a8249194230a61398218980b1c443868cf7199a2fce228863c931712f415d89838fbe1fd43cd47178022001a15ac70d0e161adc2b58cad06c21c4415a8717196e18fc1248c73184e181465d471798ae14ec30f871718fa309c2fe8cba8e2f32d4387870d17e610f421087c30e261cfc2fe8cbb0cfe1a0426782cf1faa30a215ac56b0e1a1c2c35b8cad06c20ad429d8c370e2e3efc2b5870d0e161adc6568361056a14ec61b87170c3e260c63e83e707b20c2c30f85ed0bee11b41f083ed033217f46348ce9180a30e421e817d13153f4e07b8c389f7f0bec7df4fd18e221c3c2fb85f308321872605c5f30bda004c27b4bc9800e088c0f742b5995a14ec61b87170c3e0cdc4c18c7d0e1e1c342f983ed07ce19fc34084cf097e130c1678c0b1fa2002c0a18fd3056a1e4c00d8713178a2f1c5e4873f1fab05f40804fd385ee0bec17c8127189d3f460f58223000d302e2f283ed07b207840f28fd1045601540e283e707b20c2c095801f0042302a7e8c225000d320e17c8c4e98fb1c3c38685f70bda0f9c1f08fc7001e091c23381ef05de3146274867e9307309c2fe860119051c5e388870d0e2e339431f824918fa309c3028ce892e31e4c3b6c8310ed91c5e19b87110e1a1c2c2f683ed07ce0f8438b84370c7a318c6288fc70332300421d8ccb002610142748cf9186a0bbc0be82d503de260c4c2821f0c9225c27e3c5ed07da0f84027800f048e3f42628cc7f184e181467c4c278e1e1c341f383e105da1a0238bc7110e1e1c3421087c30f8e1f2438987150e2e1db43cb8755184e18f46288cf90d020b3c15c4c518e1e1c3415c866f0cea2e1a613c5f70bda0fb41f583e107b2065c613846d08ce30d4027801118a208ac048828901b2006c5eb4c518462091c63f82d103be07d415a4c278e221c3c38683e707c218fc124824f05da1a046138c510c0a31a2613c1511f8e30e46138fcf85a60ae27e3c17d180a3ede16a82b8986f32b419b853b0e221c346338fc7086e30dc7db8cf70c7e08c41278c0302fa054403887510e5320c43944fc78e221c3431e8cf71f6f1c3c3868fc699a320243cc4cad866e14ec388870d07d60f841ec828306ce32b46558ce71f6e18f467b8fcf19a209827e7c5ed07da0f847e7821b0f0a1c643e58421087a10e45498c03199a09c40088c1d00963f460cb80989f9f17b41f683e1046e08d46018c81001e065c04c804b003e30727dbcce70e221c3421b84210f961c643c2821b046218fc67b8fb719a3331c7e14cad87c20f641b383370a761c443868cad0c7a0cdc651853b086e3ea43c287190f9610846684fad8d1e2c12656ccad1f5a331e387870d05ce1a02656ccc7195a32a27e0cfcb0845331e6638fa90f0a1c643e5827307c20fac13083d90506108466b8a938e221c347e08a929f9b1e147e5c7f50f953f2621c8420995b3f242fe8cac9f931c3c386867f09d217fc6504fc78bfa340433f84e90bfe33327e2c04b01b203027e1c5fd1a013f06388870d0c5618cc57f4cc799ca1c3c38685fd19d219fc27485ff198d2a4e549862715213efe2fe8d089f5b3eb466d4fbd81ce001a7ddc239087a3ee60be80709f6f3ea410d823519013ed66548fa919ed3ece0048fb18096001a7d7c81f0f013eb62fe8cd699df17f46774fab8042311a7d4c2730439) (ReplayFast.packedGroup 6 0x2d0c3868b45167219a48218cda94bb192c67b43c5a0920fc43858711168240f459484950e1a2d14313858d0e1e2d0c38083e707c22cec03084470f9e1f4438e87211022211432d83c505320a743678a9714ba19943358b0b2077078417a4b3b8e1640f45948b3b004617dc1f683eb01c640ec45c50499676008c823c5f30bee106281ecb3b0046184c81e83f51fa140f638587111682184c52e8b3b00461c345a285f307da0f9c8238629207a2a5a823c70d0e162d143878b43167219a42ea8cf920871c3c386867ea0830fd427b4a0f8e1a1c2c5a283830b221c445a0849d053e07443878b430e020fb434b8825104e1c7438f875d0e6e1fec0c680d30bba05140d2809d02be283a81dc70b0e222d043868b450c4e17546008065203e2652813c05b000d2cee2ea870b0e1e2d0c3888b410e1a2d142fb85f30bda41243148627152e2ca481d90472086119c238805100c2021c04788b9132a074414f85910706409c39a871d0eba06340c7904109de145c2928b3b123613045819044a0771c2c3878b430be60fb41f38323209e40ea826c07b000d411e385870f16862ce43868b450cd2411c33f8bdaa08f1c2c3878b43167214743868b450cd21c0434b88270e3e1cdc3888b412092189c5948629152e17542fb85ed208e409c20a8470a04f018404388b903a2409a824c5d50e161c3c5a1871116821c345a2870117ae1054823904910261c7c413904f209a2ce4334851d0d2d4136385870f168617545eb904f082a1c445a090472092204c38f877519964134292891b007e29743038204a09f0c841918a5d007e246a826c5d517ae105438587111682411c82488130e3e209c3878b430e0217cc2f6904b8d2e199427b50498baa1c2c3888b410e0217dc2f685e50cb61254248849d16522cc445c847101b21222823c29d053e297401e88b8a08b17cc1f683e70285410e2ea870b0e222d043868b4507ea2ca4313841517ad41060a285d50e161c3c5a1871116821c345a287010bee17cc2f683ed07c213dc0cb8665132a1a5c80e817d104e18a4313871f152e2ca439b8471010e22e481fc29f204f127406b45d58e161c3c5a187110e1a17cc2f6863d0baa409c28e852116722c9c1fa84eea0730a7c24e865aa0670df436750278baa1c44386863d0c7e1c2c2f683ed07c219bc8138995011e066a813c61f0e161c3c5a1871116821c345a287010be60fb41f3859107061b3c80e883f078e0c84191871d14ba246c40881430cb600fc24c8b268cdf1c2c3878b430e1a2d142f985ed0cca19a4337501d8706164434b86cf104a309e420883e8bab1c44386863d0c7e187c385870f16862d045a287010bda0fb41f0903314ba0c8414e903f184e1a5c41288270e3a1c7c41f88130cb6175424e86cf11720e0c043901c984f40e40ed87110e1a18f431f870b0e1e2d0c2f985ed07da0f9c28b851d0a42149459d8b39164e246c26083f5028613dc01b8007184e01ec1668223204d40e681f870b0e222d048198a5d053a1c3c5a183210c3e1c042f983ed07ce40e434b85d70a4a196c48d881302861c7c0118775040940fe386870b0e1e2d0c3338b44a07b40dc45c80272077050c48d50378bee0fb41f59036a0731c2c3888b41053a1c3c5a183210e1a18f431f861f0e0217dc1f683eb104e20ac38f872110261ddc32d8205093a008c45c9037810e038a819c7110e1a18fc38790330cfe1a0427481e1206b31ec662c607198940ce385870f16861c345a2866719b540c64148842a05f1c943a7502d853a196a815c14b0d5231b2814c19701d6001a813c70d0e220fac1f0902584be18fa811cca9180208cc63f50218e221c3431f501f8bda0fb41f0819aa03b066c4ca501b87c20f6415a836aa0330d8c07582cca02f32a467b8273192540560298178a0270d8c0b75011836605c2807cfaf0fb5403600180010bda0fb41f0817100fb01f40cd500b8e1a1c2c35a856f05694026076900780a6001a802c5490975400e388870d0c79400638585cb0bf53ffe2cc81610331059e1d8816703893ff615481e1042525b67fe837906ea25b27fec969070226827fdc7070a2e16a42ee4ff3894e3fca0afc3d90bca07120adc15f02b6001a7fcc1d5032d3fde1c781d502ba065a7fac4c90ae923f605280a311f93fce1fa841882eb14bc278417382ea00140b94a1f894216fc7f78a1f0bf610945fbc52f08092fd65fa8bf707dd3fc61fa859b08d13fbe2c985950809243e48080a1121d2b663d583ce922b043c48a4a1f894212124f9ca1f014a028c4f94a1f943e028456c48038e4a200a7f6c71f104d292652e83a914913fae0ea85a3011e06627f4c8410fc91ffe39187ff0bb91f4e2c68633047a111c3c788010fa53f9e3c688171089212e426884a9fcb10942ba4fe390821e7a7f0c1531fbf1f6c3a9c81f0ea52fae5f68beb07dd3f76154838d03c2097a7edc1d71f7e17cc1f747a18c3619fa3afc18f05ba1d7c41487a09fb30e3415483ee827b075c09e4fd78b421b927e3c8090f053efe0eb8140837f074c1d881be9f6b1084680c7130fb533ce3ab8cef8fea20e237ac7030b661bd2666c361045d332638186f4996b0f3c40a88170f5d32b64208810994f1f6c41ac81f10693286027824701211fbe42687ee9903203c3eac84d0fa931f67e6842098e71c44386870b173e)) (q (ReplayFast.packedGroup 6 0x5645a68b830676160c3654a058e160e740ad8b4c93df1c3c3858b89063a246e38082dd904a1a5a0d4c70f0e162e24292831d0e1a2e2c1be8711170a127414f81d104f201840ed87010bca0fb41ec82dd0f3e1c7439a87490f56034c09883cf013a040c0d481c7144d1dde2fb83ed07d600f407142798e1617b41f683e104f2246c0cd89b284f31c2c3878b890e1a2e2c33387110e1e1c2c5c48a69064218740ed870b0e1a2e2c1f085ed07da066c4d983830b2207342f983e70eee233413c8023130b009c3b9c143124909e6388870b170a127414e870d17161c041f583d9040a1dcc3ba871d0e3e20fc39b87ad10261b3c06a83cf0cb2027413c8289186d1dde388870b170a0a743878b890e0217dc1f683eb01c6008c01d8205124a1ddc292872110561a5a48dc70b12362c3c801870d17161c445c285f707da0fac0f081e5041e2a9c07186c31199246e801870f0e162e243868b8b059e19ac48d868119f122e645c8c9292371c2c3868b8b0e2218845c248e785660f9c1ec8c991a1222e618588b185f601ea44ec70f0e162e243868b8b07ce0f84332866b05ea2c3a448c75d10821d2240ac72110291ef61f383e10f77199417a47b787d60f843db81e7001209a23dbc5f707da0fac1f0800704c20784022807301be0154132426187d60f84134804f04c11b0e0bd82310c52018c04d8c008163040c03d8105078a0c5c388870f0e1a1c2c38085ed07da0f8405886650d86291c5218a45203a1a5c4a9882703361c7c409865b05320a7c4f7808311211b0e0588665020601ec08283c5021a0c5c2f985e507da0f640e381c32086101c36180eb059a05ac3db850f09991b0e08183e707c20bb436180530f6e03b400347b78e1e1c2c38085f30bda1794277850b07e22ec42d5c697081620ac40b87bc880f1c3c38686808163040c03d8105078a04342f283ed07b202c420385ab038d101e20387110e1e1c3438583e707c2291c5228a350cd203dc5ed8a050c3a083c17a45ab80f6040c082810d078a02c438585e507da0f9c1f083d9038616ac075815505de1b144e180f316251b1607b80f5130916ae1ec85e502060fb40e1805307ce0f842d582f5000e1b0e0f3800b20422f5a2d5c07b0206041408683c501620f642f283ed03861b0c387870b0b562e9c07b8b168b57040c03d870b0e0217cc2f286c50b56196c409871f0f76102c26d850f17411b161648d0905fa32ea361c0530e221c2c2f683ed07ce0f845d280f701ea2c544e982f5033605540078006878b1c4438585e507da0f6424c849b091e290c4718b990166071a058c5f30bda13dc27883170e221c2c2fb85e507da0fac1ec83c50162071c51b8a4309820a6414f89ef1122038406f80730cdf002400340b18be617b427b84f10e221c2c2fb83ed07d602c451b8a4309820a5414f89fd112202bc003873f001a038a058c5f30bda13dc1f887110e1e1c2c20587bd0e4220ac3378bbb052a0a7c58280b111cd19be2f985ed09e20f642f283ed038603b402987110e161c041f383e10d2e16ac63a8b1505ea302c00345ab8e1a1c2c14a8299053a0a7c2d5866b11d217560588b068b571c2c1f383e10b5602c445888a1207622722d5c70b07ce0f8455d8a95207629421e2c3f10bca0fb41ec85ab078a071a2d5c7110e161c04521840b0cb61eec4148812878b027425983f1062e073c388870f0e1a1c2c38085e507da0f640e1814508161edc3dd87bd0e4e1c7c39087f10e6e204c41580d50cb6238c5de8bbb175e0f140598697097e1b0c3628b99176a16ac2a843c5813a0c5c0e787110e161c0439b87ad01aa0f3c47183a101622c0203dc7110e1e1c3438587010be617b45a28b4116860f1459384990a422cec59e866f152e0a64314865b10261c7c3dd807b141e102a03dc5d500c21c2c03d891b078a2c9c2fb83ed07d6008c01480e311711756385871116820f1459384990e1e2d0c3868b450cde2a5c31487010532196c408871d0f162cf42ea8cf90cd62c2c1c083e707c208f40ed82f48cdf1c2c59e870f16860f143868b4507ce0f84337866b16160bd4388870f03c21872507c3f109ed1dee392877a8cdf1c2c3878b4300f6246c1918b3d0e222d041e28b270a4212642ea870d168a1c042fb85ed19f21a5c313882b16521c843de866f0816283c1f884708cdf1c2c03d891b078a2c9c0118029206e22e203dcb3d19b6413c59e8b3b078a1754385870f16861c345a285f30bda0fac1f383e10cd62c2c27b866f05de1f1c077903d059a100403d822304c9413e59e8b3b0e161c445a0870f168617543868b450be617b41f683e707c22a5c3148cf90cd62c2c27b82f502860034824c20f03d52cf6385871116821c3c5a183c5164e148424c85d50e1a2d1438085f30bda0fb41f383e10cca1a048248a97053218a41c0865b1022204c38e871f107e209c36786970b22160c2c68323132a2cf4594891b032e3fdc0a1816116054126387870d0e220f14340861d0cca175438583eb07ce0f847fe81e100460984134804f0012283c48d903d05d9283e030870b0e222d043878b43078a2c9c29084990e020c8c34b88270e3e283c0e78737132a020c45c829f01ad283e030870b0e222d043878b43078a2c9c290870d168a1c0480e8a0f0c4e22e40438b28a07b17cc1f683e71f7a04fa59dc70b0e1e) (ReplayFast.packedGroup 6 0x2ca459d8b3d000e1c345de870f177617b41f683e116ca2c543358b7f04f330e413c80f301d6065c4e94b7f835a2adc385871112662ca459d8b3d000e101c5b2c7110e1617941f683e707c20f641768b4d857e03ac03d81c3020a290a5a1c3e707c20bd259ec5f70be60fac1f38b3c82b313dc17a8ba502b22c5259dc70d0e161c445de85ed0bca0f841ec804f009601340288c0f056a0db42bc8c2116c21aa45da4b29956e1c2c38881ad126617dc2f985e507da0fac1f383d9013a071c5218105033e01ec1848b291676001c59ec00f00120044109841907012cee027804d18aa2c9c6294b298e221c2c2f683ed07c20afc0758b15032e309407989d2964f1c4438583eb07b20274138828116012c4e07782ee956f3eac62049ef8e9620a439b482f8a9e2ed23f5c7230fd506b658781ad0f4f040c388870b0e1a2ef43878bbb0e02044458981150226039c07480e51486274c5d7807b0a2e1a3418c83a318d633d465e8149028e2adc5b08695203620bc181875b8e4a1e9a0d6cb17161e040c03087110e161c3c38683ed07c20f64003804f0096013402889ef02be274c5218b2716522cec03d811b175e16d40d6814716c20d9c15e8680835b1c343858711177a0e0c2c881cd0e020f841ec818d0eb61d8c39387230eca211c0d686cb073a1a8c1b68b6096771c343858711177a0e0c2c881cd0e0217b42f283a3167606343ad87630e4e1c8c3b28847035a1b2c2d786a30af22ed259dc3a30e161c3c3888bbb06321c345de83830b221c042f685e507c20f640a48147176a2d842bc83670d460ad415986cb060220f43d1c84d0f452ca6385871107da057c52185ed0bca31a40a48bb50af20ad464c4b278e161c441f6815f14861c345de870f177617cc2f685e507ce0f8433286690cd62e9458a84f105de2c9c09584cd057a15e45b082b5028e314a593c70b0e220fb40af8a43097e2ed40a48c5c962f17cc1f683e70012050a589c5ed07da0f8458780e5032d27be2f683ed07c227ba587c3ed07ce17cc09f4b0b905a2b86400874c95770a5432d4aa7991e328c1398cd8952f015c003418f8706063a534c7110e1612542468b98948b19ac8194279997632641f383d9189a0c2413c47f7944e1fda51bc74b10521fea39cc7210e7128d64078a27909a1d92507d0310fcd19b6386870b19f21c3c5df866d1751281609a8891031d26ce3498795103b20cc40e49858972260c15b4925809a057a3c5c20f03d906ae388870d0e1606ac3c58bbc91cf017413248b9996e33ec1f383d91171233607188e2913b1c3c386870b177e1a345d9479f8bba1a5c7f687fa8f1718ac55c41ab8e221c2c0d54773997a320c64d43818e221c3c30e41ab8c4e18cc55a41598cd63f4a03fc7110e162e143868b8b0c42400c03f8cb702b231fc38581ab161e0b4461a41ab87ce0f84176407fa006056463f807f0356181c6658261882a10020d5c1a900fe056480185ed07da0f841c080e7000e0984026819703550e068018bd70e160fac1f383e107b231247ed8925025e30d20d4c07f02b2400c388870b170a1c345c583e107d609a455381a9119a1b0c80f89b284f30be403d41a982b2400c388870b170a1c345c583e107d609a45538629204601fc2fb83ed01be0154003870b203e26cc8018711170a1c345c583e107d605641348aa70c52300463f83e7186a05f463180eb035232da03fc15920061c2c3868b8b0e222e1438785ed07da0fac1f0827900fe09a4553862918022f5c0cd89b300c623341bec0310066187203fc27902b2400c387870b17121c345c58711170a1c042f983ed07ce0184004889d17ae2f040a18629124a2a9c292832300fe1a5c466882f053e127406b82d98e4a1cf213cc02307ce0fac0ac870b04f2084c534427980461c2c2fb85f307da0fac1f3827901c62614466427983f6008c0088fd083530bb41688b0e82b309e4007815903d61c2c13c90030e1a2e2c3888b8507d60f64123828315c2188480b415984f201840ed870b0e1e2e243868b8b0e222e14380815916ca148424c81a9154e0784587866b06fa0c7434b88250e3a1e7c16c840711cd06a614c8629070208f432d8cad0f15056613c806103b61c2c3868b8b0e222e140d48023007a23340e8829f093a035c39a871d0f16056458781e1154e18a41c0823c82b31c2c0d4803f124a00f4466870f17121c345c5866b02b106a613c800f0e161c3c5c4870d171617cc2f683ed07ce0f840d486650cd619a45878b7f03c206ac0cb84f105de01343afc0ef000d06ae2fb83ed07d6026c04c804b01c106a613c800f00c2076c387870b17121c345c585f70be60fb41f583e703522334070804b035626cc04c859107060784587831d0ebe03cc3b9475f839a1d7a0d5c5f707d60fb4070809d04f201840ed90030e161c345c58711170a1c042f985ed07ce0f840418aa7053218a41c08bc317ae08f43c4878d0e4e1c843b28845028630d40cb86cf124a04bc0a285cf189206ac0d98a26835309e400785ed07da0f8406381a903c2026c04a89ef809a065a0d4c70b0be60fb41f38b0f0ee60566387870b17120c743868b8b06fa1c445c2829f03a209e400781db0e0217b41f683e10a4a06a407989b3032e27bc38e879f107e0b640ac833b879e1eb438f88270d2d0566385870d17161c045028a2702ae))) (q (q (ReplayFast.packedGroup 6 0xfc58188e703d50a4e08b80b9001602dc38e85f30bda01fc14983c10a2e0e6c27780e901da308c0be8c3c8a2f0f0405b871d0172045c149807f0016047c2f985ed07d60f9c1f083d917ce2fd46008439035613bc5fe826501d2110602e80068737047c388870b0bee0fb41f583e100ca01a41cd43c18172105408b439b91c62ad406f8265063b0154003429380fe002c41f870d0e161c445de83830b22047c3878bbb0e020fac1f08ba50cd2147436781ab04ca0c742028292863b1f943ae8591039a063c22084de8527047c388870b07d60f9c1f083d901ea24cc08d803b000e238c02e806517fa10e45fa411b87da0f9c2f987a7027d045e05c820f07010456388870b018e018c55a800b03c2011205cc0b70e3a1d74386870b0e222ef42c881cd023e1c3c5dd85f707da0fac07188e3022a19943358b15022e063c0318ab503c20e043858711016e1c7408880b91749045e388870b02222e942fb83eb07da047c07188e30f9e1c345de85910be617b41f38117028613dc49983f107ea01fc03284970236111a08ac7110e1602dc38e8111174a20fc3ae870d177a0e0c2c887010d9e187c08a80b9022d046e0d58bc503c2009c54241178e161c441f683e70be6050c49980f3162a17dc1f5811f01c6238c5ba8381019a07840318ab4822b1c2c38885f707d60fb408f80e311c61c345de8591039a17b40c78065035211c41fa8b7502271c2c38885f707d60fb408f80e311c617cc1f38143178e00a449941118e161c442fb83eb07da047c07188e3107e1f943ae870d177a0e0c2c881cd0e1e2eec38085ed0cd21474367861f0196063c26f806507e211c40d440cb8e221c2c2f983ed07ce03d406540cd8e161c442fb83eb07da047c07188e30be60f9c5e280290197050c49940b98e161c442fb83eb07da047c07188e3016e1c743e7875d0e1a2ef41c18591039a17b42f2904707e20fd403f8065092e06345f78443028a0ad420d8c090af220ba05bc70d0e161c445de8383039a047c3878bbb0e0217dc2f985ed07da0fac3a4882501962c5405b89330a4a0c8c0998131004603d40718ba511c6009c0148a8516ea02e40ed81e1156a018c825829707e20fd403f84970fa502e638083e707c202e205bc5f307da0f9c09f811f0e161c3c38885f707da0fac05b88e301c600e401d861c816f1c2c3878711177603345d780cb162a045405b832102222a1205bc70b0e22032c58a80cd175e1eac0e6870d0e161c445de83830e0220943878bbb0a2e04541e787f90be60fb41f383e1028602dc00580b985ea199434b40b787ce1c2c38787111776145c38083e1016e001c81e811305de199434a40b78e161c3c3888bbb0a2e1c345de8591039a047c38085f70bca02dc52185b5074e17745808497092606a45cc80b9084e121205bc7110e1617941f6811700f60e6c1d08b61160202dc0b3411187da0f9c2f9814300461c2c38787111776145c3fc87350e1a2ef42c881cd0e0200fc01a8b75093617747fd80d50b6a2ed404e8a430222057c0b48006822b047c388870b0be60fb41f383e105360a5c1498a85156a2c040f08fdd0442050c17680352079033638587110f561c345de8383039a1c3c5dd87010232045408d8a4300f60c641d183cf0e161c440658b150e1e17cc1f683e70286033418e88e30072187218ec11f0e221c2c14d829705262a1455a8b01006a3f741108006819b1c44385803b007e238c14d8a8481971eac3b387490e1a1c2c3888bbd0706073408f870f17761c042fb83ed07d60c745a689331236174428b8521175e2dd458781190236290c03d83a3079e06c404e80df11c60334388870b0be60f9c1e0829b01962a140d8803f148604647df40cd8e161c443878bbb123614845ba8517175e17443a48b4d12660c743d587670e1a2ef41c181cd023e1c045f381190236290c03d83a3079e06c414d80cd150a00fc5e2491b8e161c443878bbb063a1c345de866b12352d96380869682271c2c3878711177604540898baf0d1a01ea5a6c31d039a14940798130967b073c2c880f3031d28160e78a0496771c3c3868c5096530394593c04d000d2ade1e781330f5a2496414874a82b31c343858711177a1c3c5dd85f30bda0f9c1f081588d8b17941f683d901ce03ac0e142798f5a0f3a0d6c3ed009624920aac5ed07da0f840aa8196823f1c44385870f17762cf413c8ab7000e039c07281ad1486047408f807b175e1a346358c9b197a0ad480d8d0d06862d820d6c70b0e2209e459e8ab7000e06b449986c50cca1c3c5dd83230a4a1c0459382dd8e3a0b72593c70d0e161c445de83e104f22cf455b800701ca17b41f6819713a60e0c2c881ad12661b1433280e9039e018438085e50eba20fc0c686cb02921a8c2bb8bb4956f1c44386870b07da0fac1ec804f0096013459d828102be2c0452180a111c601d4039807f0c8a06ac6548b2719251b16386870b0e222ef43878bbb0be617b41f683e707c2039c07480e505de13c40cb8b15174a1b143358c3884f32cf43858711035a24cc2f283ed07ce0f841ec8ab716522cec0038b6504f22dfc5a682ee96ff1c44387870d0e1617cc2f283e707b2331c184867f00f604345d784c10a1109e6388870f0e1a1c2c58a86810e1a1c2c3888bbd0e1e2eec33585ed07da0f8413c4b658e161c440d68933156e) (ReplayFast.packedGroup 6 0x2e9406782c312661c3c5dd8525064604442f985ed02b2199427880f3162a0f9c1f082ef01de13dc00683f10ec21c843e8875d0e3a1fe405c81cd023e1c042fb85e507da0fac0b281a100ca238c06f8483000e2e6453480ad0bba16e452141a18bee1794223848314d1059638587110e1a2ef42c883830046032c5d280cf058624cc3878bbb0a4a0c8c08885f30bda199427b83e701e62c541f0800d09e20bbc07780b9023e0fac30f86c10356046c1cd826518120d7c2b786b882b31d7438e88250e161c4416189330e1e2eec292832316c9046e62f843d17d104460e68110819f02dc08187110e1617cc2f283ed07ce0f640a281c3148605240d08bb4819702e405b81030e1a1c2c3888bbd070616443878bbb0e0217cc2f685e507da0f9c1ec86690a3a032c0a281c3148605245da85790aea1a8c25986cb10861c7c3f384dd01ea0562065c70b0e1e1c445dd870d177a02dc08183830b2217cc1f683e7023502e605b81030e1a1c2c3888bbd070616443878bbb0be60fb41f380b9028a033c01180cb174a046e0ac851d039a0c8c07a8111826a22440c540cb819e02e4388870b01962ed42b6805b016e17cc2f6811109de044e0068006822315c408187110e1617cc1f683e707b230140b2813f1486044449940cf81721c4438580cb176a15c405b810307d60f9c1f083d91fb624cc0678c0502ca290c088c105061a01ea067c7110e1604440678ba482231c2c387871117760fac1ec83e107ce02dc0818fdb12660c8c292870d177a1c0433482dd0221033e05c805b000e1c2c38883eb07b20f841f380b702063f6c49985f707da047c07188e30172032c5da856d019e2dd41c08029178a018c0328ab50352078c0898bcd0c0e2f42067c5f30bda0fe427740cb816e040c38587110be6179406585a90a1e2eba065c53b0172016c0bd870d0e161c445de80cb16c205dc35480eb0235032e29d80b900b6051405b8103023e1c44385870d0be617b41f683eb07ce0f84067830901d60d7c09f80cb126603d45d284330782114427b8cc720490f0605c805b023e17dc2f6843308e2044c00343098172016c0a283e107b20da4219830901950c6618c83a1079d032e05b8103023e1c4438585f307da0f9c09f8be5019624ca184c0b70206047c388870b0bee17cc2f685e507da0f9c1f0813f126603cc07a8b15174a0bb41778bb908e213a4149807b021a14245d7429387ce0f64184411b8172051420d870d0e161c445de83830b221c3c5dd870107ce0f842a987f10e4e20f436586650cd60bbc58a40cf8a761c3438586b4817302dc081811f0e221c3438585e507da0f640e18a4301722ed40a485af17d20b0c499810500f6032c0798b15019e1ad463640cf8e1a1c2c3888bbd07c20f6435186a916c20af41b540cb8e161c3c3888bbb064614943868bbd070616440e6811f0e0217dc1f683eb03161d7438e87490ff204d42ee802301a2233205cc0b702061c2c38885f307da0f9c0ac870b0e2202e408d8ba501ea309205cc70b0e220f642f280b702060fb40e18a4307c2068c0a38b6101720a4c5d282c3126603d406786a306da01740658006858702dc0818b0e85271c2c38880b702060fb42f983e70343046c0acc13f1265046e385871107b2179405b810307da070c52185f3023502e6385871107b2179405b810307da070c521814716c20f8405c836b0ad603c2067c70d0e161c445de83830b22073408f870f17761c042fb83ed07d619a428e86cb107e210c423871d0e3e1c8c3a487f90fce1d8c2ee84df031e10fc0d484251732124c24788e316ea038c3bb803b00462a1449983210269032e385871107b2179405b810307da070c521814716c20684386870f0be60f9c0678293174a04fc0658933001a04140ac807b0d0e0af418642938e161c441ec85e502060fb40e18a430be60f9c09f89330237041c5d784bf0a15033e05b81030e221c2c2f985ed07da0f9c0058013027e24cc0838baf01962e9425f84ee81971c2c387871117760fb41f380b7020617cc09f8933064617dc1f5811f01c6238c3868bbd07060734380811101961c745f28bc70f56033c1e741138e221c2c00683f707f62dd45d280cb022502e608187110e1617cc1f683e7058601ec09f80b8819b0f841f5825f0e221c3403f86450356408a05cc105126502de386870b0e222ef41c185910e1e2eec38083e707c202dc38e883f0172033430f8a450d9e1eec58a40cd823602e405b871d023e1c4438585f70bda0fac1f383e107b209a4238846d156a0a4c1e08beb046a2fc402e8517160604440668ba507ea2dd228bc70d0e161c445de80b70e3a1d7408f8be701720f9c1f087a701ce24cc1768b3d16290f06149870b0e22047c1f083eb017209a455a85ed0bee046c23683ed00c608dc11c88e318e230fc071805d160608b407280e7203631ba149c70b0e2202e405b871d107e1c345de83830b221c3c5dd8701148a1b3c3de8b14823702e408f87110e160fac1f0807f200609a455a81ab022f01a460040b98e1a1c4405c863d0e221c2c3868bbd0e1e2eec1c180b70e3a20fc2c887010172187c3678669174a199408b85f30bda410205cc1170172002c05b871d0fca1c343858711177a164408f870f177617dc2f683eb07c20a4c238846d07e20fd45d286690a3a137c07a89330236)) (q (ReplayFast.packedGroup 6 0x20043a6813302060fb42f985e507b203640e38a47006b041c2878bb2806700c405886650e1a1c2c3878bbf015a1c4438085f70bca0fac1f383e107b22ddc30e84990a42083c34082ed006600d449a80430646036434b84890512209c5cf8b071052192c14a88130cb100d6386870b015a17dc2f283eb07b240f401c8051009e06b402588e909060a045238b9f160e02843258c1c80670f841f380b10e221c3c30e820f0e1a1a0417680310e1602b41f685f70bda17941f583d9033627540198935207a00e4474803504be017402a80590446088424181c516c606a45838b9f023e192c63340358e1a1c2c2fb85ed1572408403180b918022fb4236823500ba2fc2019c3e107ce02c4388870f0c3a083c386868105da410c3858b770062008c3328bbf015a1c041f685f70be617b41f5812d0646010c18480df07e213bc077800700aa015c7ee8469019a2ae2018c0b100461994386870b0e1e2efc05687110e020fb42f683e100060024203819b13aa07340198b770c3a12642908035006224d44748323053e1a5c41388290e6e204c06b903900c6187c3db8ab880671c3438583e10bda0fb4004819b13aa073400580230cca1c3c5df80ad0e020fac01b8033126a23a41918525053e127434b882710521cdc40980d72072018c30f8269157102c62fb85f305321064386870b0e1e2efc1f683e70be6050c49a8525064619943808697105a20043a681cf0632040c0998299104e20a43fd882510821f3c2fb85ed07d60f841f88b3b07360c341fa8b8b0702066c07189d511d22d34013806516322a1c05880b8870302b424a870d0e161c041f685ed0bca0f840308b29032e27542c785dd0886106c2ba8bb70a821514630430d8e1a1c2c14c839b0e0219941f683e70be6050c49a870f177e0c64081830d0bda0f845d4840501ea27540cb819b00f203941c0439b87f2410a18cc2990e1a1c2c1f683e70be6050c49a85f70bca0f6420c8b3b0a120b7616e831116890a4e386870b05250a66386870b0e1e2efc33283ed07ce17cc0a1893506461c042928697105a20043a6882710521eb438885e507d60f645bb861d0d02084c7fe8cc703ca2ae4810830b11722d140d58b8b0532143c16e42998e1a1c2c5a280ad05321c3c5df89350a4a0c8c0e7870107da17dc2f985e507d6040c099802911d2038c0708075010a001c4ea80e906fe141c18c85d502510c2624c85210b550a4e14982dd16890636386870b07da17b42f283e107b2017402b842900b60d9c0e2819916c61ae40c689d4831f16440c783090d9d02e6388870d017201fa1c0c70f0e1a0f9c1f08381000e0fec00982ed0d0d0e06387870d01d619fc1fd800685bb1c34385889d05ba2eca186c1cf064614940988b0b0d2d062e2c883830d9e062c184c84710021d8a16ec10d189d0b0e16189cf134605344a942c3823e28740a48b5e82cb05941618343068a327a161ccaf067e32fa0f0c14d18d906a6386870b0bda179435b857883431c943b5418d8e16047c0b2cc5518da0d0462b40b78e221c3403f8645035602da0acccb50cb5047e0a58147147d033e38580cf12f9045664e8c53190a04461a2821a819f1c343858b0715fa40ac56b40cb829631b205bc70b07d60f846008265015f02bc4418069114102be032806712dd02b6388870b0bda0fb41f0811f015a066c4e940ad823e1c2c38885f707da0fac1f383e107b202dc08180ad01c63f6c4718933015e01fc0328bc5025e2f9205cc64503563002058c3eb07c207848018268815f1c2c387871117760fac1ec83e107ce02dc08180ad1fb624cc2fb83ed023e038c47180b90e1a2ef405780b10cd219ac5d28b151fe22dd41c08029178a018c81d8ab4816317dc08f80b90bda11b430f870b0e1e1c445dd83eb07b20f841f380b7020602b47ed8933064614943868bbd0e024072057c5f7023e02e42f6846908da187c385870f0e222eec1f583d907c20f9c05b8103015a3f6c49983230a4a0fb407188e30e1a2ef41c18591039a1c042f985e50cca2cec367883f0e3a1fe441286950a162ebc27e84ff17fe2f5406885dc815b02e4386870b0e222ef408f870f17761c042fb85ed058624cc2928323015e199405681a908da187c80e40ad815e0734386870b0e222ef42c883830046032c5d280cf015a06341618933016e040c08f85f707da0fac1f0806500d2238c55a80df01620994134805500162dfc00340b1886e400a057c1cd0e1a1c2c3888bbd0b220e0c01180cb174a033c056818d058624cc3878bbb0a4a0c8c08880f3162a047c2fb85f30bda0fb41f583e707c213c427b82ef001a03bc057807f00ca238c06f800700a63172057c70d0e161c445de85910706008c0658ba5019e0b0c499870f1776149419181110be617b427880f3162a0f9c1f082ef01de13dc00682f5039a02b40c680b9016e047c2fb83ed07d60fd42368b75022a187c05888e3057a037c5b08007008e014c02a80af03c231545808217156902b638587110046032c5d282c312661c345de85910706033c3878bbb0a4a0c8c08880f3162a02e405b8103023e1c042fb85f30bda0f9c1f0875d0ec61c7439187b9108e056433284f109ee0bbc1f880ad03520fd42368b750c3e02c436682bd16c21aa45da84bf175e041c1e2840a815b1c343858711177a16441c180230196) (q (ReplayFast.packedGroup 6 0x66a0d4c2ab04c9065e1c186cc82ab17341df86fe82830034130411f8bbe178c23640cd8a52171425085fa807b17743fb81b080730b4c16b8e40806b177451b813080630f841f385ed0be60fb4385870d006200d401e81a900aa00e4066893509ee047c0a08ba90336275407c8b1905ea0bbc005903c819b03340a0c035007206a402a803d00620a4c61c800700160a02066c03d00621c3438583ed0be617b41f084f7023e050201cc03d00621c34385870f177e0fb42fb85f30bda0fac1f0811f01c623a40e880390206411449a83230a4a0334414874b026213dc0a0c19b05b900e6385870d0bee0fac1f6811f01c623a40e8803d0e1e2efc38085f307ce050449a83230a4a033441488270e961a5c0aa8b7700522f4401c813482ab17cc2fb803d08310336385870d0bee0fac1f6811f01c623a401e80ad03a200d404e87010e6e204c01980cd2071047e08f803500960274386870b015a0fb42f683e1061a008c06c800711d20afc0e8829f093a03544ea8733032e056c0aa815d109a05145b18a47176e1d941ce85af035d0c36386870b023e00d4025830d13aa0afc003430d80620f9c1f0870b0e1a17cc01e85ed09ee2ea43878bbf061a19c458c82ef07da047c01a804b20510c36385870d07da0f9c2f98143126a00c401e85ed09ee2ea408f83e117b630e407a812f13aa31345948196823f00f4004800f023d0afe01e80310e1a1c2c2f985ed07ce0f8427b8ba9052603e407a8b19126a40f417742938e1a1c2c01885f3007a17b427b8ba90e1e2efc1f383e1187230ac33884d516322c4c61941a98e161c341f583d905062a9c583403d806a0274386870b015a1c44387870107da17dc2f985ed07d60f9c1f08293007a012c029805500ae06644ea81cd057e038c474829f093a0c2430f90391032200439d80d5006601945c581a9028624d401480f516ee3fcc5d443098bee17b41f583e104ca11b405b42bf882a1874200820f204a11b20d4c035052600f40258be5006230e4386870b0bda014c1f083ed0332275402a870f177e17dc2f983eb07ce038c0a18bc711d224d4013802900ca018c5438b7717162ae47f98fdd03510a4e018870d0e161c3c5df83ed0bee17cc2f683eb07ce0f8400680110026066c07182f5028627544748b19126a03cc61c8bc70ce200a45d483f916ed00f6003803d00621c34385870f177e0fb42f983e707c20c2461c8415028624d41498ba90ce22c6417782bf01ce1b145a28c23020a291a01ec70d0e160fb42f985ed07ce0f841848415028624d41498ba901ea275401e819a852700c42f985ed09e203bc26080e905250c26018870d0e160fb42f985ed07ce100c27880ef098203a4149813f12690b765d480f513a90a660278006823f00c4386870b07da17cc2f683e707c20bd40a1828109ee2c6449a8c3901ee2ea2066c0610e1a1c2c2fb85ed0c3e407c23889d500ca2e2a01ac70b0e1a17dc1f583ed006a0384066408588a6014404940838e7a1ed43e0403d80621c3438583ed0be617b41f383e10286065c49a804d000e03b4075817505de2ea407b8b18807703b459340358e161c340668035082a0a6401180310e1a1c2c3878bbf07da17dc1f580df007a00ec0308a87126a0c840e78525010a047c5d483091572020c4ea80f505ba04d41bd874d163220045a1877903b60812184c70b0e1a2e2c01880ad0e2208c431586450cd9047e01885f30bda13da042c70d0e161c3c5df852500c200c42f985ed010e021455c89d506fe047c16ec0f50b16281214cc0ad0e1a1c2c14e829f150e00f4474403980621c3438585f30bda0fc426d811e806b1c2c3868035126a1c3c388861d0072033647485f70bca0fac1ec80cc806b00d4081870d0e161c3c5df8b770a4202b424c80230e221c040e7832302661d343a788010f6a20b43e0869708160fc430e820f050300c4386870b0e1e2efc2f985ed07ce0f8417a84f703532c643388ba8831b15b428340358e161c34587893516ee008c388870f0c3a083c01a870d0e161c3c5df8323006202b438085f30bda0f9c1f082f5163206341848c3907e203dc08f40358e161c3458789350bca0f641f681c7148e00d461f418d8e1a1c2c2f283d907da071c52382d7184600d6386870b0be6179401a411f89ee2ea2066c48905121c343858b9f015a2c1c325870d0e162e7c58380a5183902c640c803f90021cea019c29f093a034a018c6650e1a1c2c3878bbf0e020fb42f985ed0bca0f9c1f083d90162008c066819b13aa073401889350646149434b882d10021d3409981030a1e0b72018c70d0e160f842f683ed019a066c4ea81cd016200cc20a803100461c3c5df85f70be60fac1f3813f007600fc4748a870cfe0c8427780e9000e047c031806515722e2c7f8818d00ba331c12f411f815a127414f87010bee17b41f583e101ae1cec40087791032081481c81db0c3e09a423880b8819b02c401984150062008c386870b0e1e2efc056870107da17cc2f683eb07ce0f6403080cd126a04fc01d803f11d22a1c33f81d1053e127419084ef01ae03a439d80071002013c025877910320a04101865918222c1a066c0610162008c332870d0e161c3c5df80ad0e02073c19185250d2e209c4148737019a40fc47440cd8e1a1c2c3878bbf0a4a0c8c0588023039e19943808697105a) (ReplayFast.packedGroup 6 0x107a1e2c3c500d10c26034809d07d60fb42fb8073009a037c1e083d90172106c143822119461c4438683e11ffe05b4285863f0612130422181170832145c13a8aca8a2f085c3538ae8888717dc20d85ed08da1c445518aab151a192422144c180e601342fb841b0bda1c44386863f08da0fac034809d07b202e41438ca308f21304221811704e22a2a285c0730a76013405c806919461c4438683eb07c208c4132863d086e108427fc7cb0fea1e1410c83f984ea09c464b407387d601a404e83d90172106c143822119461c44386870b00be0fe415a86b70d6a0cdc29d84c108461f2c3fa87850436087411882750c7e33dc3128072898311e464b43f987d602741ec8287083617b42f283e106da15e41fc84c115962d3c13a82228983106c2f685e50af20fb404e815f08f2088c50a80ab159d0fe620d85ed0bca15e41f6809d02be1c3438581ad04ea11e42038aeb15d22b940f0c6a703c101a61fc80570bee01a424ac5e509050fe603482210172328c388870d0e160fb42fb85ed07d60f841ec8c1700a2016c213842b01be2f840cc8c0d0c7a1ad41328c1918420db405b8237068a12543528a9e844317dc2f2841b090506ae21e8237087d01d62fb85e5090d01a6034807500ae014c0d582b5192106ae02b8ce700a617b41f083ed0096066405c8ca307d60f641b68283015f317c67683450bda17942bc80af0dd233aa08dcacf0d4a2b52057c70b015a033c3258b5280eb01a405c8ca30e221c3438583ed0bee17b41f583e107b20a1c60e8c1700a2016c06f8be10332046c31f8c19046e02bc0d586b5085202dc03a8aa48357303438583e107b230841b6834515122a843268a9a815f1c4438580af152619343248aaa8237016c60683ed02be17b41f08051033202e4388870d0e160fac1ec82650c7a10a435a8c2106da0b0c3748c1e80d302e465187110e1a1c2c2fb85ed0836088431f8c150096014c236811b056a1adc35a83370a7601a403f84210f961fd43c2821b043a045c326864916f5045e601823719ed01a62f683e107da066405c83eb07b20a0c388870d0c7e110c05c8ca307f206ac08b87151526191c600806912f1045e388864d0c9231cc4dd8633022d06ae388870d0c7e06ac64943f98e22086c3c287f50f96108c1fc86470c9a2a42221cc03087a33da1fcc70b015a06ac52e8a94823717b41f083ed0096014c0cc87110e1a18fc2fb841b08da02e465185e507d60f641b685790236110c11183f90506032a1fcc7110e1a18fc2fb841b0bda11b403f83f90831110e03f871117022d245bc86470359046e20d85ed0bca15e41f083ed03321c44385844302360d142a78b4f16b2266c5af8a9d0c8e01a4601411b8236318a24aca9d0d4e2ac2221cc09087a33f2110c22100963052110c2310172328c388870d0e160fac1f082650c7a10dc60a82210d6e1ad419b853b087f31f410d422187d602e41ec82830bda014c1f080b907b20db41f681990e221c341f582650c7a10dc118840b0f961fd43c282208817106c2f685e50af2108420f82230197032c112c64d0c9602b2065c711019e191c56889790d56032a111cc670a9e3412110c0b91946086408ac21b022a09cc0d6cc67068a341205cc5f70bca015402e848700ba016411082b519221c2c38682210d6e0894388805500ba013c02c82b50446303c2fb85ed0c7e11b41f6815f07d6037c0d6840b087e300460180b9152611e432488d4887f013c1f583ed0bee015406f805902be1c2c38682210d6e089402e85ed0e22088c31f846d056a303c0d6840b087a324a205c8a5119602ac44541ad8e161c3411086b7044a1c4402a805d009e016415a8223181e17dc2f6863f08da0fb40af843f1802300c0d6847908162a4a21fc70b0e1a088435b82250e22015402e804f00b20ad41118c0f0bee17b431f846d07da057c1f08199192e11e420380a115be01944b9440b8142101a0d6c4790359088602e85ed00b217942bc83ed00aa057c1f0804f03320fac2fb80df07b2121c1108c5f182e339c14487110e16102c64882771156229c32388ae88171c44385840b014602944fc864713f9088602a8221182a0f1623c8cd8844301742f280550bee121c2f680590af20fb40af83e1009e06641f580df0e1a1c2c1108c6718063074682854f172626e45ca88d314561a9c03180a1169e2aa410f8ae4844301742f680590bca15e41f6805502be0f84027819907d617dc06f83c5184231b420c82210446101c20588bb028e21da20ccc090e221c342fb85ed0c7e11b467e843d0359102e20380a112e6052457244078e221c2c5178a2d0c9227d21e2c04f00ba0164387870b07ce0f841e2854f0a9231842038b3b18d2102c0188b9d0d8219ac6318b1117720bd2205c70d0d561a946398b51044a2ba2203c54f17d21c342fb85ed08d2316421d807f07f31a945be43c58e221c343858b9117262e5432486a715ca08945a743c18e1a1c2c35b816d0d6906b603f87110e1a2dec03ac647154618a45be4073835a1c443868ae7145a2e5c05088d500ea01cc5bd863315550efe0e680f5063e04d21cdc39303350e06384902c86430aac06f43198ca20c3620f8fcb10150b762e086fe85af171c28342bf958e3eb457a4293860e0b341d881228503129c2ca85fa84c31c2432c41af8cfa1674370419b83aa))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c1ec8c971a060ad4805836319e20c2c65c82fb131613e427e8077189502de0b48c410ee60bf4643406980d2328a040c6af194e12f2039c67f05e901a61f583d90506020403980eb00d2018c1f685f70be617941f380b7062230540d980bd000e02e4283816d024902e62b6900c816f0fac1ec8283010201cc03485f30bca02e405b850f154e045466f40b781d6018c05b40b980c617dc2f985e5183a303c60f848904e604540c68434816f06cc0b380bc80f31ba4458407781ca06cc095407380d202041f083d906d20fac141807319b20f9c18580b700f232f41a08077044501e62f985e50dd204540c68078816f0f641f3830b07d60a0c1f08369010201a420d8063017209cc3748c0f190e089403d834105fa0884620842501ca06cc0bc4073984201cc2f985e507ce0f641858d0d022a141c2b680b682371e1c35787a9107502061f583d9050606b41f0836d00d205946718081154e1c44387870d0e1617b42f28cdf050e2b5c56986e902361a242128577159a18f41368cf6850f0d1462e426d8e1e1c3425f867f1f85020603187110e1e0fb42fb83eb086a10c460280c1000e02041be80e282cb0fac1ec828307c20db4034841b02ca338c1108aa700ed089605680310e221c3431e807f0c4e405a03bc3d907ce0c2c388870d0e162b5c56a8ad1157a1a9456784250c7a2b24313807684430f641f3830b0e16088c05c8221192e1ba41128b5284471c44387870b15962b5c5698ad1157a1a2c3238d0284430f641f3830b0e221c0405c827304da32e417d807b163e2c6c37584910cb2320423d41ad87c20f641b6870b07d6308460e8287181a0d146078c1f18221ba456b416d962e00bc07141698ee60bec17f8c4282cf018c00383ed0be60f9c091802f0285057e2fb85f30bca0f9c1ec8483019e143c1888114822f1ba432941158e1e1c2c08a406980d23054031870f0e1617dc2f985e507d60f9c1ec82830906033c2878311154e337c08ac2bf022a1a2c3448ac2822b1c2c38782bf00f61a3457c40cf83660312065c833100902e66818273193502de03185f30bca03b426681790366143a03ec06307da17b41f383e107b20b3418881b3000e02fc03e816e80ef324c67d82fb196d01d603183e707b203ac166817903660c42034c069194617b42f2857907c20f641b6807719da339c1f583d9050601d4675407799c617b42f2857907c20f641b6870b07d601dc1418cdf159e2b5c374822280ef0f841ec836d07d606b41a2828318d601d6374807880d317b42f2857907c20f641b68069195e329462a854f1956089403b8075169d01de2fb849480eb08943858c730d4e2e52034c26b07c20f641b687110e1a01d4034863d0c7e10dc7f5823108161f2c3fa8785022901d66738273192101a62f685e50af20f841ec836d0bee01a40398077016e08942418074816f1c443868cf704462a745ac862916b902be008840080eb1c343858b4f16a61a945a8406984d617b42f2857907c20f641b6823100e601dc10d87850fea1f2c03a840b1fd601a203ac0af0846088c2a78074815f1c44386870b083a2d7c5ac8b5d0c9a189c67b4077835a0d1403ac27318a501ce6828273193901a6386807f16961a945a440638e221c3438583ed0bee17b42f283eb07c20f6400080b9194601a404e828700c61adc35a83c102ce01cc028842b0852037c0cc863d04ca02dc184806307820ad464b407380c60f0415a80731921018e1f58069013a0f6405c828700e6328c388870d0bee17b4031804d00b62ff403a8ce704ea01dc31f846d19ca30dc11b81e080ef02e4651807300c6016c673806904ea33b404e807507d60fb42fb804d01be0f6414387110e1a1c2c2f685e507c2099431e846900ee33ac3748aeb115e01e4051816713f901e6385803115fa1aa456b407780b633b404e83eb07da17dc02680df0e221c342f685e502da15cc0b48b3b19d201dc1108ae90d4e2b2a03bc70f0e1600c43338b0480c701a405c8ca30bca17dc04e80770e221c3431f8079091217b41f083ed00a2066404e83eb0bee037c1ec836d02be0a1c00087110e1a02bc214811704ea032c06781e1114e25cc565851700c6302208bc5ed07c20fb40cc8c67035a045c4b489eb02922a72057c5ed07c20fb40cc809d07d617dc06f83d906da057c14387110e1a02dc057830984ea07841108ae715d2229c36189728443191c45580a313f107865488647151902be2f683e107da06640d68c03022e2a644b48065113d01e6388870d00ee18fc1f080b907b20db41f58069013a0a1c0398ca318be01d46738ced00be339413a80af068a2a4c03c8ac880ef01a404e80b90e221c341f583e100ee01d40288427044101de18483e101720f641b683ed00d202740af83eb050e328c38685ed00ee01440cc83c5019e046c065840715d22b940f08aca82371c3468281ad0235032e06787110196191c57d43c5817201a41fc8ca280ef0f8405c83d906da0fac034809d050e01cc6518ce700be01dc057430981721c4438685ed0bca0fac1f0857908520144110c63d04c901ce034809d0172328c388870d0e160fac1ec841b04420a1c039804d07820c241e2863f0982110c08b827508322bac57486a515c9110e385844315590f16039804d017201a465187110e1a0fac1f0823104ca18f421b83c509fe) (ReplayFast.packedGroup 6 0x1c92031c60100c63b4a311c7270c4618c432882190e971c6c406471f882a1c7a04dc09b0002025a189c3130e951d8635d86b707720b723aec6bd0d6a0e2c1f6475986560f9a3abc0ef05951d5610d874f84460ae2189c4cb099214a42068560861f0c4c1e9830e8e9b0cfc339474b89960ff43a3c53b086e10823a2c4e908091cce39984ca8e8703b40778e9d067e3bc22b0c5570ac217ea39ec59d0d751cee274873589921cce00184048e63036c048472b88461c5e68084ba8e1f1b9c34946259a02108a25bc00d0089018e0318601083b17fc76441ad8bfe3b32031c2150dfa180439181ad083a1a5c03187851f96107c210847308f23a546ef802100a6399438781b3019e0d7405f82a50505018e34b82730432087419b8625063211e46ef80630842008438740638f921f740108062883b09cc21b843d0c62188c10c877f0f0a032c33a8651083a369c38b84b6835b13f439587310f0a1e0c7e58cd1083e108423c853b0a96377c74a81ad066e0d8c3398ec68e6309cc27e872b0432087411b8625066e369c18c801108f2377c38784210f921f7400d84bb1a8e133c397c41508051cae21b81410e011c9e20f83190f9a1894392c71b04311c8e3008ed68e4309d410c471f801a100a38ec4eb08da0ff238bc4cf00221012388c2fb04491c3e29d854b0359018e6ef806303591c3600f8dde8e171054380c01b1a8d1bfe00884030802149c2cd85fa8dfb180475e46fb81b201120b6c0130cea3f2c2a5816c8df306cc05e46f386960b2a378c35106ba0fba375c5a5072e066a372c3370435118e23184048193032403746978a963ed434b4279852a09e2371c5530f091b8602687168dbf0cfc15c821b0d9f0b3c366c23103dd1b2e1c382648d930b9c36246c780261012362c3630d8703ac16546c1802607ba35cc05301ca001a354c43d083d1a862f287cc8d2f152c25e46958c4e1a2e40a8494831f07340c746718e0a40720aac70b02a9062e0e6818a8cdb23f4487407980b601e21dfc51f077d0a4e0738292832f1c140cb466b8e122aea334c32d1fb1198e38386968cb71c0c37846598e061bca32bc7050d91035e0e880d681a7074406946498e12196a09ac1cf026904c60e781308267073c09946338e0a1b2a315c7050d9d18a638286c68c4f1c2432b45f78f6a1e422f9c8010f7d17b640087688bcb1ea43ce45dd8f521d622eac7a90e8d16ae3d487308b531fd43ab458f8fea1d122a9c7f50e5d151640b878c8a4320a43f3451d90521e9228bc8410f9d142e404875489ff20243a144c1903e1caa24ac7fd0bb9110e3fd85dc88571fe42ee43cf8f620f3a213c7af079d03560e880d48363072c0d8442589320e021cdc08907350b7638582dc835f1c340d7432183b20c82042c01101091066009840280670744019440b8e1240e2203c00f19410fe63868fd681c7076407140dd83b20372070c1d901c1037e0ec80de832b07540ca419383aa064a0ccc1d50331071e0e981c68387074c0e143f78e22198a0a1c1d7028504fe0eb813e87db1c3437243eb8e161bfa1f3c70f0d4107060e981c0838b074c0e243e18e161bf21ecc70b0df50f1638586f887831c34371437d8e1a1b821b4c70d0dbd02de02780b6861316647fb42bf87263faa15ac05d08690a2e4148774850f0aec111821a850b0f3c2ee88030f6509b61e787b50f65089615d821d04473f1c3cc4221836602fa0f1c04b01b202520d6ce651d2a063607281b3202905b621084bb02d310dc2678404819f014c067416584ee09d4772415f850a0f5414541158d5e33bc3e540b7849e08b2056c055018901fe2a684ba80fb153425e40798ada10d2018c031191d01d6404882080e7202441b406987c20f6415a836c8063007c03480310e161c3435b8365016d00c6034807900623052031c53b097900c638585f30bca00c4283806301d630140738cd919c6337c6698c5d188e1ba42a684fd1755018e031807f06be01f403a822d00e61094003815f02d101fe2f280310e160fb42f683e10aee33646718cdf19a63174374854d02be06645fd89cf02fa30ba039c0630e221c3c38685f70bda0f9c1f0822d0596001c0af816503ce18f423483fb00e500c6388870d00fe045410f863f19b2338c66f8cd70dd200c431080ac822b03bc03183e707c208b4165800703ce0bd459d903480ff03bc03f84cd00c608bc1af80630456001c0af811502d3400c0b241678dd21aba03fc0ef00c61c4438685f30bca143c003815f17f633646718cdf0dd200c4056816704d605a410f863f00fe335a0b4c063000e13e4388870d045a0b34118816505ee048431e8693086e208c41087f510121cbc403865308e601bc06380be82cf03bc03180070e221c34115822f02ca0d7c31e8bb9022a31ec26583fb198901fe0b3862700fd059e03187110e1e17dc2f683eb07ce2c0c23883f70026084c30e41158bda17942bc8425022905961f583e10f8e09a40f1800b1fa1057e031800707d60f9c39f8009001e084c7e8411580c608ac03187110e1e10c4060837d206d02e62a7842280f30f641f3830b19b2338c66f8c8f00f232ca03dc233043501a60348c150e161c3435b86b50a7602e4031807b06c602de15a8c8e80f70fac1ec82830e2217dc2f283e707c20c2c1b385710906033c05b807b0fbe057c66f40b9866e)) (q (ReplayFast.packedGroup 6 0x4842e481c693f30aa41c3836e8bab12ec2ea87e093eb074c0ea835f02dd27b631f8641072216841be49eb8bc617ac3b190190ae907062e481c09373149c4d0c5c506e1262e2b5843292df0ec42e1816b038525a617382c69117012c06c800903c6024c1c98ff881bb038c06e82a5111524fe228843092730e5431d83c0926714e419a8142923714e409f490f8012066a47ec56b0866001426548f388ca02ba3ccc04f04560ebc11646ff8b2a166c265403180621e62378c0310dfd158601885608cd300c4378428180620a02066c031019917ee0188a1e87df00c43344371806217ea1b7c03107dd0bce1b783d106e10bc617983db05e123b6121822a91d3021c02248e78cea12ea450c8a11479238e0a489a09027204c13048d588a60502469c46d0022119a466c949020a23ca465c93f020e23b245dc2ef03dd22e649c89ed029627aa458c365045922be00981ea914f0d1410e48a593c229b405188968443014c11048a196ba051c4e6489f8682089244ec54f068a1c52448c04f0129078e00481e29117015411548838a9612ea040c6e90101214e02d856d0865213602e822c908f0174117484180a2114c218483f848e003c0f5483b801a1002392c365016d107e392841e8237046c10e4837849e013c115483381de1332417cfcb084120a6613842a904f3f043c24821886e133c363481f80b20d94117481786be08ba409c81510a507860f08a949013014422c8430900b0d04143480383a212542218739124a03541e381349003167c1c481988ffb164c2bc47fb802610023fbc3bb03891f0600d87c08edf03a4264416d8ade03b426540698bfa17fc031816d00d23bcc7b187a90016083c3b747f5818a02fc3e9c2a501c51f060108d3480d301a42ff816d04e63bca393c01b0d2f008469b41f981ce0b2a0b6c06900c6004c0b681f91d621a5c39381ed041e3bf43d8c01b1b011c9e2fe8f4905ce3e3234bcefd0c6309cc38841f980c601a40b6801303f21f4c029800701d63d220fcc0130c4607e41078dfd1b021ae400c8e8283f31f0477e416d8e4e018c03485fd0c4607e400987f5041e08243d8827302da086411882370c6207bc3fb80070ff2039c1738e891d6e13f434b47f9803635aa3fbc7f705ce37140258e028fef37b40258db882db1e140b686e48f63018c009861f042a1dcc0f787b11dd2354407387748f633ba43d88de28feb17f400981eb03da08c43b9827304321e140b68ea505ce3ada3b9cee905ce3c0a0fcc7730fea07ec0fc8e988feb1dcc3e08e988e4f018c03480130e4e1f4c02986b9000e03ac3f8cee90fcf008473a47d38c4617f46f686c91c051c9e034862300c61f4c072872703f6083c0fc87e59cce1dde00c8d508e4f03943e0872705fa399a393c01303da0b3c3e087bb056e1e543cd881d1f961ddc733841f09fa1c9a3e9c06300d2004c003805300c61f4c0fd81f91bc51f4e03187c11bc51f460f581ed04620b3c3aa4711867e1c423e3c5cb090507e613981f88f83004c13987c08e8701c42d5c5ab0f991c9e32686928c4711e413a86228dcb006c69f406980c601a400580130bfe35ec00d8ef680d3018c37285ff0bfa1d0c39380691ec11c9e2ff8f610bfa1b9403187d30e4d1d0e2fe85ff00621b940318c951dee3c442748419081a10443e8856105ce132c77887430e4d01a630f82151e9a007c3e380ef0f7a07bc0f687570d8a0aa43d8820d00d20d5c60d83ee8f67029406a47278bfa1b94031861f0f66051439387e5083e1084239853b1f36106c3a284e90832132c2638415081a10443e8800501d20b3c175850f0572177c08f85c90f2e3fe47d7821b043a08c413581eb0122031410480e08fcb17f421b87451f351ece2fe87b31f351f4e7cd833f0f672cec2748419082a103420887d3099603b407487b31a811f4e2b78c650ac11f460f6861b0d051f3e2b780ed09991f2e17e82ba8d9b1b3410d47af855209923d2c1c301891b9603187af0dca1e9478480130bfa3e9c3e5820f003636523e5c1ed05ce1f047ab4799871a0a841f746e58f5e018c78086e50f96002c2ff87988f97018c2ff85fd1ef61f2c10787988f9707b417387c11e851b963728f008f8f3e6c1738f4c8dcb007c37247718cfa1aea3b7c1ed05ce1f0479e46cf85f60ada0fcc01305f607e43b787711f5e334410c86cf056d1f0617d87ba8f7f135471847bd85c61bca3ddc1ed03d60b3c11882b7044608623d7c7af1f151ee619787b78a6604fa3dac2ad07ed1ece00c8e628f631cfc165834b04c91ebe78082710dca17fc7b046e59c02018c37280211d0d1eb617381ec8dcb004c35c8eb502da1dcc3c28f4d0bfa039c7cd82e70dc91eae091852d0a0d1ea600d8d728f4f3fb433146e580261b923d2c5ff1ee51e762fe8f748f33006c6bd46e583de0b2c11886e48f230b9c164478d841a1e1e17481ec8ef312ac1904777886e10f40a08dad1aa22ca43bac0191ccd1dce009876b82da1d9e3c2879b0dbd1d960078fb08e4f1f3438d87c919a2004c36f47238616048a189c4370809018e30085ff1d9217f403186010e461dac31184791db213a418980ed01d203bc74a8e650eca3b1a189cc7b18ee1d9c39383128e4b1c943e6476b8e4618041398ebc8ed313a439947679bbe1cfc6d34765867e0bf4112476381de0b32393c7cd046e) (q (ReplayFast.packedGroup 6 0x40bc21580d102690b6e0ea81d910e623bc0eb88e31436160c3148845102a102c4ce86170c2a2d6c4ab4185834a2dec33286210c3e07640e981d503ae052c0a6886d11d60f3c16186ab030a25441bc8657108a2054205894d0c2e18545ad8936830b074c0eb81d511d619dc33c8947127a03dc61d4183834a068c5bd86210c3e179c0ec81d303aa0f5c0c18903030a199c38483e105860e7c4e4887d053e102c16d881b1022309c4b0837906e623144e649c98e1218844818665034a187c0ec81d30392051c1bb888f053e102c40d881104da309c18d8a030cf2228451e862a92c319940e481d50cae09b44e6831b118b19e44c042db83a6075431081a516f60f3c161894b073a240c33281c906721a9c1a186770cf226fc4c0831b01ee2b647f182da830b060c0d281a316f60612333c1d303aa27240a38a38830b074c0ea86210bce0f5c1f082c3120607640eb86170c2a01240c28667004e00b4462418583a607544b0814713c5060e0d281a316f618840e981d5079e0b0c0c18b9d16b1060e0e98a1503aa18840d281a316f60f3c16185bb0e0628640ec88bd03ae24744cd861f03920a7c24e840b1032206c01f818314be186c5a380290a46035c0c287fe8307009c18f80d7030609b25cec1d9117a075c48e86170c2a297c5adc049004e199e5ef8bdd0dd22f620d1c3df0bde2e741be8bb1034622843338bb3139718844e58b5a97670f942fa83e6914318840e981d51141068e5d883df0bde2e741be86210bea0f940e981d51766052c0a689510cce068a5d9cbb107be17bc5ce837d0c4217d41f288e30cce0f9c47f4bb1973a342c31085e703a607541eb83e119fe0b0c3748d068453092411449cb83a607544e54baf891210b25d5c05108652e9e124801303d61fec5d0c6190c811d2e3a586528c4f0a7c3134695853e127434a4a3b8dd21a4a409c05108b210ca310c1d303aa05cc62d441f81d2143a1e7c5e707ae0f82142c437086506960e981d502e6069462d41a788f209d420f41a58bce0f5c1f586210d7a33820d1c3e7129d04c640986588067068c24e829f050a0f3c0c08185007e2b84019819f0261068e14f81a7034a068c1e7803f15c228ea50cc1d3142a07541d58a1905852e7e3328662973b1af450cc5e707ae0faa310c5e707ae1a8c1f0862091ff074c0ea8a190292267a471c1d303aa238a477c1d303aa075c477814911fd28ee019817d0261272e4e58147147528f60a385911479240e0e981d503ae240c0a388f48c43074c0ea82c30bde0f7c35183c10d4e286c5ae85f907d20fdc5ac862119a91a9e0e981d50d561a9c4504a1b83a6075435288e391c6286a08ac325062102e61a1854f01721ba408a4b99854209a25cacb951c4e135c7674b9589aa136470f434981d60d241654b93868e0b2c002822c97230cbc5c5c5330285194613a8650811f023c54d4b898556038a5c2c4eb09da0dc25c1c45108652e061c682ec96ff0e54150825e80fb01f42a68fe096fb10cc24f843496f71b4435d43ff801a0ffa5bcc59508d92dde1ee83d502d60db25bac003000240425b2c35f10992d8e173868496c3002c18e4b5f84fe09f41b744638022118a5a9c67f06621a125a8c0eb169f0b2c19282cc885f114c217415b849e02dc232801102b6026250ec3ad03de28740f649b9893e1bfc26689b909952d3627084029697135c25d4b438a922cf625d8ca70d592cee49f85bf08652ca63688b1f8d761adc1de82dc96370d6c56186bc963303ac8094b17866e239258ac283017909ae135811696270b444724b1183b2074c05f49f581d627d2587c60718ed2c2e16882b8960f181c5e54b05857a0bb2581c00f04b607ba57dc053036606340728af982de0c862cc819a84cf010402384af0641098e13183dd04cd27be19281ec8a2327bc06a450d8a2217842864af58a52141a575c0a1074e06c2221c4970b0e110a573c01f002e3542572c0ef15ce0b340dfc1bf076207142828ae495cf03bc1db81c7038a2b962e184cc815f114c0574adf8cfa18f212bc25904a60dba128c25104ae0dba56bc3b90b8e0faa0d7c391035d2b56267810095a712bc0704ad18b7e1222567c36907da177c2cb83eb0d792b362cb83c0959712940714ac9848e08ac1168799153d2ad62d08ab4958f091c124847095870ef41d98846957b14d4298841895770ed41d68846948b0ef45224ab98026017454a81ef03d608b41c28aa2956b24e41e0838b04592ac602e8aa914b92ab62de83710a52149c20c4aab819a171420c852706e12aa6009840508661fec29785bf0b2612841b842818b7a0a02553c4ab01c52a961248642953f003c123883f151a2a7c0f7472b8a921caa550c22d045607ac0f78a95070a2a8254fc385153d2a8e426822b15430ebc54fc2a306dd2a6e2d1819a9533167c0cd4a9583de0cb40f54a938016082c0f54a918016082c0f64a8d848e003c41f832d03dd1f36293850e8bbb17743e64a8b8b360dc2544c1eb071a07b2534c24507ba0f44114822d00aa0a2252ec05d086111be2a484bc88d711bc2f5846a948f0914203800f071e07ba522c5cb07d528fe2b584cc946f08bc1c3822a850314a4140480788f2108a03ac075100d28b61268a2b869e08b250fc59508d1025e12780b7012e0e240b18ff8943b0c9c4fc4a05845e27e411541c7876e) (ReplayFast.packedGroup 6 0x23d626a8e3c91df390c0758e1c91c7054c462c5a90f351a2e16a868a917b15c421a48b981b20242458c33f0435228609680c70085223e16a80fe910f0d84116487d8bbe17ac2414873827a0102416c3f90d7520ae26a84d71ca120961dd81c2902f093c0f1413d827a04fc29b80448f4f149c2774095812202542d18ff88f3f16fc3fe454583aa076404840e1871e0e342a283dd071e0e34070809089ef149c27b4749886216fc2bb46c3871a0e1442646ab930612e2353c3b500610c2618480988a8b026425580908a4b0eb41b7444d889a1512222c4450a491a561c48ff88d170cfc15c467d886a2df44d046798bbe178427b46718bd617c427b46638992198c2664667854a0382331c59309ed092e027824a8caf05ec04c4485890a16fc2e2883284bb097412a836e8c4f152c19f88e48c43152c21045af81de0b222d6c3451f51163619b87568b0b164c2cd84328b07140c264458186c21d5a2bec56b131615ee4dc84348a8f14ec41944f586be1b0a279c4f50bd213ca125c24b1455151622b83708a7f0d0c2a688e48a4b373426d8e0a89bf01442b5898b1026115c3ae44978bc215da222c4d509ae37420c3c327030d026e28f809a83071c240c14067839e019a221c1d10d2910be02e8aa2812f013c04b4427875e2a7a14acaa90861063e1c1818e8477127c11d40b1853e02c207bc29501ed0fbe19389ee87c3114459d415b80a6056a06ecb8901b9062e382818a879f1274313439f88222d321cec051085d0e6e02c8816832f16440cb408f8726023a1bfc05913e90dee02c88b086f303bc2644377866a246a1bac5a112710dce2cf839a867707ac000822c8637017421942db872a0b0e2ce83c084c30bac0f4423b894210020e4c4e909920696001840283470d1c5af4187876a0a8c141828906220c2c1b7805501ce0d1c16583ef045902c624e80d30162189a0acc57d0bbe15ea0a5c59706f9051e007825b03d503de325826081e70f8c1ee8b0481a3112420084a10861026e07a813509be3fa43a440678a4a0c8c55b40658b2218aa019c621034a07640e981c903aa075c0d1866516f6034403389cb0e0e03cc0328a15123a22f41e78525058616ec019837f06f6061c0bf8383153a2c345ae867d0c762d5c5a483f30886148426f403380ce074c0328a1503aa18840d281a316f60f3c16183ab01a2272c0eb891d064614940ec88bd0e0e19940e48033153a0a5c19d403380ce01940e4862103a628540ec88bd01e6075c48e80d113961c1c19181d5034a068c5bd83cf05860eac292803316b216ec332861f0c6e18e44508b490b2218ac24b882880cb03cc0688067139606940d186650c42187c48185250646019433888a080cb188403381c9034a187c06889cb01e60ddc481832303b2074c0a3888f03aa068c5bd83cf05860e7c07b86670e0e18d431b8a251172026c0328297180e109c1a28545047503de383829f093a0562079c0d100ce272c38381a503462dec332862103b2074c0e481d503ae266c43e88f51296149419183cf058616ec079837506f20dcc4b589cd130218ec33e89b1137e1e9c22140f381ee074c0ea8067129618840d281a316f60f3c16185bb13360e7406889cb03ae23d4191852503b221f438386650c3e07240a58297053e03cc4b58667114218e432b89b1184e125c2c6842a82971c1c0e4833a81ef074c0ea8621034a068c5bd8067079e0b0c4cd894b073a03444e581d711ea0c8c29287070cca072419c86a7067603ce0ea81d910fa266c31081a5052e0a7c4b586370ccd019e0d281a316f618842f381d303aa0f5c03380f30d5603da079c62100ce052c0e981d703aa053447580d1129e0c8c292870703b221b40d281a316f619942f381c907ae03cc4a184970b02198c41687ff0b5a03de1f082c281e7074c0eb81d511d6253c19185250cca198c0ea81d903a621b430f88251056309c40a818512a218d4205894c80cf03440d281a30cca188430f81d903aa23bc47f85250646019c43980f301ee265c33188251056309c40a840b133a18d447181858b0618a207bc1d303aa25042d781d910e623bc19185250e0e072424b85810f3d03ce0e981d500ce25042d781d910e6188447780d111fe0c8c2928707034619940e4853f01e6265c24b879e81e7188429f81d303aa019c4a085af03b221cc47780d111fe149438381a30cca069430f81c901e620944168c270ffe12744ce86350c72238c4b6862a81e7188447780d111fe0c8c2928b9f0345019e31088ef01a223fc19185250e0e069430f81d903a607240a48585110e03cc47180670a9e151c07b8a110c6a285c0c1c49d0d16102a07bc49700ca10ac28b844480cf074c0ec8887034a068c5bd86650c42187c0ea8663105620542058a170c6a18dc04d8a111172019c60340f38c4223bc06888ff064614940d281a30cca187c33840d1834a068c5bd862103a607540c1818511de03dc0a483cf0586034450d80f3142603d461d40f383a619ec4ff80f3187503460e981d50c4206945bd818501ee05241e782c30b5a1c0c0ec88870b0a23bc33281c90cee19e450989ff0a3e03d418d80d081ef18840c288ef034a2dec332861f03b2074c0e481d510e625041e785af05861c0c16d86770cf226644bf857f0a3e0c6c07b80d19876153c2a68c3109ba204c3f68fe917c6)))) (q (q (ReplayFast.packedGroup 6 0x2df436982cf1faa37045fc8aa08da707bc3698aa293eb12cc7728f2505f61b3c4fa82cf14023ca2563c2e91521266610a879b03b60acc0018be505f619cc36789f5066e0b3c346801b03da2ed41078d82823b181c75e811d0c0e3b1476b88178c623b6a08ec11d0fb3181c75e411d80fa17dc00286070bfe180c76a8ed9023a007c3cd8ddf0cea2d2c29d854b14563b4424084348e1f351c40b8da6823b01f42fb84b31db60bec339811d066e2ed476c46d38da62b1a2fbce2b0bee38dc19f8e530e9a1e5c7d78fa91c9d17de30385f681030204387802113323ba2387c07d0c56135c2ff860300423c147818eff09fa0bf435586d109720cdc3ec86b7103a1c3a4ccc0eb1d311e2e7cb8f9f0ee71b445db46898bfe3c92040c6070c06000c040810309662d6a040c02100323af43b9878b1aa101f603e868901023aec0728e8c8d1301f40108f0680fb020403e89990d121b3675280e51ce91a265fd89990d120204001860717fa2ffc3668bf497ff02044cc868917f60d040028c0101ca3ae45ff8e9898030d040028e8b1cce2ffe33987950f36032c33a8b4b0a7610d4239899f0dd209cc3294bfd9d2a03947324bfb933202044538bde97eb3a040728eae914f181c2ff88a697e337640728dda97df399c0728e98914f2fb445380e51cca31145504bed9d0a03947594bdf9d420394736499f9d0e039475a4999933201f40108ee8933317fc303868909ae00844cc83410d563c124cccbe51dc922ee5ee8f2a8d1b3ca476c88bb1f291a26040862b07bd17de2ff85f687bf386c0728e14810301f40a283df042a0bcc0408003000a12cc1f88f53067e395426b86070bfe180c76e8f991f421b7c5a584b90a762f7c4098dc9086605f47d18455032a266427785e10d32267c344868d1346261c1dc83ea97d70b3c08043df8102051403e8f2d0c0e17fc76e83df1f312f9e2ff8f3885e3093c17847cb8bd2125a040c07d010239043e580811c6e393c71586311ca52f8e2ff8f4a942f33440398a1705711f2e3e580810bfe393250bca170d591f2e30f80810c0e17da040cbe30f96135c30385ff0c06020479247cb80fa2f8c30f854d16961f6c3a98be71736135c303860301023c4c76287cb1b612f9e1a183451e252f8e03e854d16961f6c3a984d700062f8c30385ff1daa3d2c1a1853f17360b3c52f8dc097c701f40a283df0c3e15345a587db106a181c5f18bdc87bf0014550824907bd2f8e7638ed70686059a03ec07d142603ac0108e98914f316c7598aa11d2901f603e827b0c57008471545f7985a38845508e4c84f7039c70a407d89ae180c2ff860700062f8c5f38beb00fa3e8c040c54d00fe0d143ed8b3d0ea63ebc5cd8151114e086c0c0817f051e18ac7f3823c80fb13f4010801d1e0e12e43ed8faf0ea615341a288a700fa2cf40a8821b01020e9c0c0817f051e18ac13d85f710912fae7628f290f5a083c7728be9803635725f3c6070bfe135c5f1802117cb3bfc6458aa11d792f7666e8bdd1f2d2f8e0738e8d188a3994742807f15421f6c7368e871f5e16b47334be1841e051a5efc54d0a963e1a5eecaa11db52f6e2a68f8697b31b4431e42ff89fa0bfa5ebc43b0e2d2f362ff8bcc97ab09345e8c34d04592f363018f589797152c21143099026116412d830916052f1e2e383c485ff0bfc4e54bc58a922d2a5e1c54d068a2f06374811a977f0b9c5814b09803635b2500c6d115450bc622c864285ab093c05b881308b21ac4321411d8566051407884d707e2199416a89f509e60bc43cd8b090b1e19d408e8101169605245004bbb886e1c5a5dcc79b0d9d2ede51585cb0d692ed60028bb3965208ba551c6850d0216145514bb18dba1a1a5cfc2fd09fa26125cec275114d2d767ef8b9a94571b445158b7a93e31b44342419f833e09dc4f84b5b828a0acc0784b598036358a4e5c5491476272c25e4983868601fc4c186728c3318643224b57803634b21efc3d707be0dac1164b4d8032358245dc00311752d2612481ea8d9b135c2a48341169623943ed82cf1f5e1b325a3c6031e6522ee550824907be0f9445d47178a961c5c31047cb8f962c0a59dc64d0d5d2c3612d81e2960b180c7064aa1800600141248aa095b317fc3018e92956f11542ae831a95530b5429f4aa38a6213ba54fce5b01d2385a54ecfaf046222c23e5c2cf0a7d1aae27e86ab0f95068666481b10342215a36fc7db0dbe1f8252fc24703dd28f62a7842085b71a0c16d868094730dbc5af8359044d28ae35a8a2587660faa50dc5a108e1151656482470a89286617581ee8dbf3ebc2f286de942f1afc1678684942b38540748e4a9427039c0758e609423284407280e91d61284673080ed1d05280e16a8ed88e0f39dc0778e8e80cf1c1c03349ff870a0bba4fac2d5056d064e1c4819293df136c71d4657886e195a4f1c5711025042607f8109056d27362b8843280d312cc03449cb8cea208a4e4c33f1f5126c61a18f2c93430bf451d499d9c7e039c70949978a963f224c0c4d9097525fe73b80e91ea925b621e8fbb12c316ac21049579cf6039c79f495181da38624a7c43703c5252e19f88b104463f3a4a1c3410439250611b8070927b08dc10d493982ba06523c9c7190f2524de0c98389123b0e4c11648f589ae23d248dd02f1091240e101877b103523fe77382391b51) (ReplayFast.packedGroup 6 0x2459345f5836601dc2f7c1250bcf0ca40a144c3919a263a242c451127e00042004407801a2a5a1fdc2cf0d810f962a4842087af000c1fd437f8006130c2024299801641220ecc2331295075e119821883ab03ac8034033991600840198c4483a70d84166407186c21d8a019c0330036322a019c3d703b20754019840705320024008871080670f9407383d719162f4c019800d063a007c609403380660f941eb80e703ae074c09182bd1982181c63b800b179100ce66083e50bce039c5fc83d706fe17bc01980710af211040058b0e80e314ec66083e50bea179c07381d703a6049428383d706fe316c2fc856b104e2c442428ccf0002304c21d8887185a08c4038429987ca039c14c83d6962b11e45e54b1187ae179c2fc805509062c421f2c3e519610fa65278a710156279a1ebc1d903a60fa41eb8c63162a2f3a214c429000d318617b83370ec52f3e6308c12962b015c58a4b0785a23f52388cb07179d09c613887108e47114420043fb87f6132a1f2c2b318d2074c07483e507ae075c3914c6985660f940e983d703ae31a4185812898d317d42f38506930b13e44c24c6788f209d408b4c65886e10fa631cc6103b2074c2f385f909060fa41eb82830186304a630c01f1915317e20a88f2904f07640eb80430c260102053c82704310236046904c80e307640ea817d00e21cb4285814f013e029c43b4c5d805a219262cc6110d01315e307867e98ab166c27846958b3e1a52629c2e70d05305e07783b1182d14b6296813e98a314cc0944c4f802630c44fc81ee989b1704419436986d20fb42ab859d185d198e28786629897015c0624c4986d22b3427383c0988f0fac16e85c7106514b6296853309912f6e15780e28ba7149c2ce83708387049c0e143cb87863abc5ed8f7c87870f0c7c8854f1d610f0e2a585491d7504c62ed83cb0786174c3238130988701440034c41895211a20b0c00b03d505760b0815d000d304630e84b1182130fe0278247044d30f611f820703d530ee2608740981f0b9c6074c39871e2a62273c4e709951496192852491630cfc3a788b08bab13642ea8fd48d4f0c9444386a7199930de3688b7b0d6e17042c98574986b0cfc3c2879b1162077415c4aa989b22aa2619cc33186a152c2a68f6e986b3ddc2a78f6898673ab475585491d5130c600981ec985f03bc265467d8b0a19f2615c05d045530962ca857898470b9c0f44c218c721ed208ac763022a1d5a60fc7c50196045a48ec059123a05ba24bc593092e13c23dfc7bf1dea3be426c8e288f7f307c3df8e2c983f136c26b8f0a983b11cc49f4c1b800a333260cc0eb02de305e1db82cc90af091411641998b4a06623adc75b10ad30562cf8ff898230ac406f4c0f943a0b2a606c17b02dd302e320863d072a16741be4c0989d213222bdc57b086519f6293867c980f164c29385bd06e12f7e5ef8402980b10ec2104c038d3a14e40938125076e0c2a600cb7d200210d25ffc32506561a025fdc281089e033421a4bdf880a0a042654a8b880610042938a8a93df114c20044d589aa27ba5eec34111c92f562ff8dc0976f163c07f4b5b8bfe3e4a570c08b153528e60298a388137162c04d418383a2060a221c7090885063e382818e81ef124407b49cd80b6273245ec05b11792b2602c8bd48df7002437d4aa38a760cdc0bc49f58c0e3b124cfc5ff1bfd26662ff8d82917717fc76a48a785520e54132478f870e0d9a3c5c6d10d691e26710800b1a551d360058d508da7002c00346cd809e2b220bfc20f001607b2040c055045901f6040807d0bee020403e817f0c0e2ff40018bef05f6229c5ef899f003609cc3dd820f1a7e039469b468d8da2190a2fbca130d9909be74480e51d6d05fe74580e51d7101f62ff807c823b3d1c0738e8080fb020408e817f09ae01f413785f701ce3a047428e670e2e006c00f8437087634dc6ec8b0d1b4517de1378081023a05fc26b807d1e8e3d2c77487170036007c21b843b1ad637b45868db88613000c002830880fb020408e817f09ae09bc2fb807d0006001425983f10c061b4c0738e850d1a3a22369c3f11e963ba47a78a01059e3d34139801b1ad6083c0f58147046236e410c8fd50e321df22fbc07d010204742fb826e8d1b0b9c50045f7800a15142fb80e7110e092474245f79e9632c455045459e26039c736426f810209bc07385438c0e399213dc6051d1109be08e86071d8d05fe13d8e40823b17fc137811d0bee000c2a186df1696152c77d817f1f09150e08e81db056617dc301868d04de135c03e88bb0a863c9479086d10e2e10dc21d864304b636c22a1c26f023a17dc03e89990cea2d2c2a58ccf15423dfa191c249051f1b4431f426f80fa04742fb82b3028a000c00284b307e217fc30185450da61b7c5a5853b086a1e2c0bf8eff1e061b445bd8aa30d6a0e141b3823d8dee28aa0bfc5f709ae000c08e86df097213ec5a58543067e076c040807d0d460bec3a686310e22006c14387950f360a3c1378231103a163c0f782cf1faa040407f817f047a1e243c7884b15c2196409983230d211b4e2a286030bfe01f42fb84d7000a12cc1f88f2b1e4a3ca44fa86d10f362a8c2c78675059e2d2c7ea853b102636c22a2c6030bfe01f408e81db0bee135c1598003000a12cc1f882150a8a2f744cc868d0b1e19d45a5853b0866)) (q (ReplayFast.packedGroup 6 0xe34121836f06b61adc465822e9453177c2ca8a2a93ef043c07b48eb862a07c41d0830091970ef401845bb862a07c42dd48a98da21adc3c585950b8605ac2ba485b8b2a16f41b8466d8f162dec37b8b8887530ea43368a2901422b8a336c0a3014a27da1d4c8cf075222a2261c66d10c6216c055885c821b130c465810f021a23aa676c41905d933ae3038e7899d303d447a4ce78b2a16fc7f24ce5891e20a2671c5b1091e1c144144ce18da218fc304c6090cfd337e20984190a66010a66ec5bd0a1e17a42bc4cdb80e21a9c2c04b5180b20d7c1cd8b510459336617082e506dd1dc62b7816d0d8a0d8c3b84cd78ad610b25fbc45117ee1c8a610c4a918412d762a68b5d00fd3176088834518c52b860a0871f082a0a640bf820f010e1ee63dc8048949308c414c430980a2003c1848006884f02dc2138836937b0d6c1b7498d8ace0e72298c20f082a14c2412c361199a0014165475b817e209406046f5800a00045e9437380b20dcc0034239847210f406443038d1e0e9418b810d0dea1d6c18146f58d1e1bd248fc49b085523d6083810d1415237e4c689bd0d1e270a0d0c3a703411ece14880270f6516ce2d885b314e522d652483a507422942446c88d18ba2302446c02b004e247a1d4c8df111a219445a83a9020a068226ac4d511ea3cda37ac3a50de91ac63588acc89630e3c57042b189620ac41fb4cd581d600ca378c2810b7a1bc2669c5e30be21422667c5c70f1527be224837087eb21044f7878109420fd2665c4e90995332630c8057157211fc49f4cc780ae15f2662c4e506e1117e12d845f0d193306253846c81e703cc2924cbf8c1a18fa257c4a1095e02fa65ec47f08610f5e27483fd07ae100a65dc9d9031a0e240cd4cb98b360dc205ac4a501692f762a48bdc996f0d043aa4cb59b0617f46c34a47948e0252398c04b0e6132ce07780328fef08240f545778b861fdc2bb815900ae02ec2ca84308fef170c3fb4a0f8a6e14cc2f885e9080611a2319c633141e1372292c3850a4932c62df849f06e132be11f836f07660ef41174a0585460f8c1ea8a04995b01442be4bbb899e2eea1facab907ea15942194cab86c232a61658ca30599199e0bc817107122a6a05ac0b50ccd329640988090b7e11640088723047610142978fef06e1328e1928847109a2aec01842bd857a1d82162c0e7060e0d4c16247b7808e1edc20c4ca180b2327e1248b49045a08ac0f78a950546321a63bc0bd18ee031264ec05d0af90dce02c816d0ade0dec1b2837302ed32062b584ca8cfb20cc33e8c2e96a303ac1658b51006113d602c90190d4e13d2569c2a515a528d6193836e92070c540f88302806b073c2c580f5006916ee212802b120506862dd80ab0c9a068207bc0f701560e9c51a447d8922192c07b8c8108f9148e1ab86bd07720b320d8c3a30b7206c2099c029062e148c09944878b7e121a64dc36b05e60ebc1154c9989ca1cca5bfc63d16fe190264bc6011d6532563028f4e9007006c6bf47378036362a288c52906e10f361c5836e806700cc3c843c990060f241e681358a2204d224ac7370e72249424a83c902650e1e1c3836f06b60992032c38300c91ffe2db848f0ffd20a60e685911052065a649c411080532467b383411e2d323e34c837096eb18d41fb41f9861607e41884a578396124c05185398b7200f219ac3350a723efa4eccb750d7124262538370920f12ac3fa43938012012c0f18393012523ee47d89d91212043c48349d9820a041c52b48fb93c223ec08689d884f31c2413c4c8b991e322c79282391b61323e76a8da7046e3b12645c23504663702643c385075e0dba642c93f170617ec3914c8389c20dc263fc781164e0e7263ec5fb086531ee229829498ef12945ed4c7580aa06e40d980bb045e28dc1b54b3b8a920d0439584bb0fb63ebc41a8b3b043931ce2508370946b28d40d84c718366048a637c2fd05f2355a636c1fd1a4931ae2328404972b10441b844db972a3b2c76f84db1c4531a62ad843289ab135478d84d91c6923d647a8f1e98c71e1462dc5a902a1313e30b8680988b007c6f74c2d846636ba60fc2ad04bd304e1ee83e305dd179e092812b0a66179a607c1b30249301e1af82cc923b0d3448e4c0188f2307c2114bfb8dd20d14139811a97f30d1408d45a58b4a0e5c7fc4bdf881a10023a5c2750dd21d2c10e479f89921e7c2664bd389d22e12378c45d0de12f3e29385069793180c78c4b85970a13225c4c38506dd00ce0198c0e970b00cc5ef4a8b80662a2a2e9c0330ba519f6019867c96bf00cc600457b806615ea353c0330d4d2c9e0198c068a4b00cc2924b118066313a587c03317f52a860198aa0947300cc51c46cd80661b322bec0330af91136019844c84bb00cc12e41878066061a55cc0331709068e01981a284a300cc12842578066095a558c03316bd0a060198280943b00cc50e49b9806626e2502c033140910be019842e93f300cc4fc4aad80662ab2213c033084d2aae0198aaa931f00cc55c494b80662ac214ac033052900c601980308de300cc378456180661582334c0330cd1033601980cc8bf700cc2fd48cd806640021b8c03306e10dbe019836e904f000421847f5810e2e22298c01303d630c43fd84030c721874298867b06620f9a30cc05707c106be0d786188e23014c0db87f48bf3) (q (ReplayFast.packedGroup 6 0xe3437b813306e206840618611006a10dc118866d04aa094c121840b08d21c7c715847b03fa388223dcd2d1a62349c0d38d1888171e2c368863d0cfe1a64514810513e20cc4670838d0dee04cc1e7860f0c2200d45af8001000a0114095862b081338446368e0e830b061467b8065137d0fa60e68705105233ec28a8b6c834305542e1878a826712ac15587f5010e037c1b8836f0e3e11a40de8c4a810727c4368867f0662338437b83cf0c1e18f434c8a29020a184401a861f014a04cc1b885a7010504ce30f86d10c7a19fc34c8a29020a27c46708611006a183c19883cf0dee029424585e3089628ac3b786b3018602c45d68aff167e29045de810f0d1e0682058c29d062e192440c85f3026502965b58b2f15d2235c14f8b9681071b4433f860f0c7a1a6451481050c2200d40588b7311c22e8c57f851b091e00ac14d80a50812020c06a40b18da227c433f8331079e183c31e86991452041430880350c3e0a742488125103217cc18b80b117e6100c3b78001017e04ce09983678c9602946e74317916e22b40f8864b1e0102c614e8125103217cc40787d5092202c4099caf115ee2b74289802b081102c6248864b014a11ec058841b0a3104c635d85c10d6d04962488648820b127c65888cd0f1500d6368867f0d3218f44f88ce1071a0cc430f86650d46041430783cf145204c435b878b0dee058c42d85bd091612ac2878103024a04641d8836f051a04cc1b38a79150e299c52d8963121a1c0c28d831714e216dc01a436799ee01944ae41339086211449288150c922994485889902662962098c61f0d46055446585c705ae0dc4287816d091612ac08182bf024b04942e781311022309c3148a710b72279a098c1310b7222542058a6e8263279433589d6824b04944ad8a61112a29bc5358a710b22146c0c14125826204945418a4f01ee279a098c9df149a03dc53b4125826233dc5c4883d0a36289c4ed8a4b15d6224a082c6d10cfe183c368867f0d3218f44f88331079e28a4082844b024a0dc42b2878b086a0554002812b06ed041636889f10cfe0cc41e7863d19c2187c33286a30ede0d9c24584ab020a232c09883e914da27845318a7514fe16e442a43e987d216c42da89dc87d316cc67d8a711506293c1f4847c8b6729544ef8a4d14d627dc53b413183960744442410586ce122c427876f0da227c433f8331079e18f4670861f0cca1a8c35b86f702c622d409885b3020a214438288590d1e25545298cf914a921664368a7a826329b45408a6314ea29fc53e81310b6e215628d8b8886cf1dbc1b3884f0da218f451489f10cfe0cc434c8ce106e2170435b8cef08d12146543868f14b50d9e36889f10cfe0cc41e7863d19c21c7c4838366909f1dbc368863d145227c433f8331079e33843c58b7b14560ecc2f1866d04ba0aac234871f06cf24cc47d83668edf1b4431e81550d6e1e2c454876f12dd0f3e15e8761075a0c2a1b3c6d10c7a338433f89f10662187c351812906ce1adc3c581630dee0f3c0618dd8879f0f3c73346f7875e00c21e7c665079d1466030846886cf27c4368867f0662338446580c3025218f430f86650d46399c04783cf1bb10496368867f0d3218f44f88ce1071a0cc430f86650d462fcc2258455117a0dc415f85650f162dec33682b5086a055446586f704a60aac002805706ce049415e88fb1cce0f3c6ea86071bad0f3e26188a50a32385442783cf01ea09dc52643bf9a66343c0be8d24820f26ec0838b96826b073c2d88b8913a22bfc2c580f5014a0f22083c3bf1236065a055c58b01ea02ac4638b7116e62da456d8a210e0a0e9c0838a5681571c2409a88a3117e222424883a70156230c0e785b1020e00f209ac29d063e009c4f9849d02691fbe43a89ab134a26a44d689a7093a16c467d4443924603d45b743cf909e0f3c4498a6714c62994530859108850f3e42887ef09361c140328829108a20541e78a7d0b6229ba428c897112a338c44d484f92b62564437895d12be258c2d8848f03a22e223f7ca7914fe29c4541858b0885196e07a88d9119e237446085b119c917b643f80f511b516ee0cb80f51745110e2d884428a3b219c42c886310c2338c435450193121a3c4d7416382c60afa1d4c51319ee20f442587ef0cb614741d4810f0a010ea6382895314860ea4517451d8e0a2cc44ca83a916810a7e14f85ba81a733dc0c78845136e25dc43d894913521ce405582910936034a13cc38d06620dbc1cc85ed10aa0c54427865b13862bcc5d48ba50706240c28e81cd04f1213e4278851184e14744818975032e2bc242acb3914162b040d08b2a8bdb040c1bb41058bda29d452a89df021e04122f6c86d0cb6213c42a8c270bda33dc53f8a5b13ce0fa4538810f036121b65408a8714e62a144b285130e0a0ea62488828820b29ec4ef8a4d034229aa04dc31f013623d451881051665028606189151bb2130c1d480a101ea21b443849158186043467e89019bb605f46ce4877821a21dc4938915120121de67480f51719028626183a901ea251443b80a112e521c649d80a310e133f626180f5075121b626183a90156029407a886c99f7144c5c44cf98a3620a267bc5890c512e263828589171133d62f485f108d133c62ca85750bc611a2677c38d04b609741ab82ec971310ac6138628923f074428a891e95c7) (ReplayFast.packedGroup 6 0x26c05080a504aa097407a80ab016200b44708135175902863828383032e2114424881504da0e04148829b1155026e086818a807f130c01f809a80cb12c40ae82be807f00fc14d802b108a33dc03288f0813702944828931123224b4489810f010716e407b403f8a3a219c2898864804f1b444f8867f06620f3c307863d0d3228a40828ce10c2200d41c6861f0cca1a8c37b81330106023c08c802702aa0ecc35983eb04ae0dbc2d38b81051a0b0409583770092026c01f84c301422054015838110d1028642287f3030a24bc12a88f9120a24b42bf84b502921542015c739102a03541c0802b124100fe04d81cf01ae028401f80a5030a211440a8381020e2e3a01fcd51007e0e040c781f103a100fe40c8811007e309c06a87b3030a028c4fd40a18bda0e044088c27030a0c5c052409b8bb617642eb809b0a3a196c06b812510f1026e24d849d09262da2013c11913e21b4433f833119c2020c677863d011e0e3434c8a29020a1bdc09983cf0c1e184401a861f0cca1a8c3c580c10092009c24585d706e206842b48565018604a423483f10142026c261851d1bb2124c43b409b8252176c06b812511be026c1df41258bb603d43f78499091e041a06bc88d005a03d43f74027811e0cc437b838d0c3e1a8c0c4829d0702049440d8811013a1dec61381c509860c7c06b82ed03b60814446802d004e33dc46440d7a0320d5c351861f06621bdc0478189053a049404e81c5098633bc12b8b8105660b040ff85e30aca11a406b83f1021a04bc04d41ff86e2112c7fa418983120a6c14885ed10b903061bb8933008a000400180c1025607162e183b102d607120c4c18f03120746100897883130c540f88189138e26ec4e988f70c9a0c0a0c4c18910860a2c101888d01ea24ac49889290b620fa20c7c917166a03d44c8411993e21b4433f833119c2020c677863d011e0e3434c8a29020a1bdc09983cf0c1e184401a861f0cca1a8c0b1878b10b616f4245844b0a0e143c0b684c50206063c12b836f17020a3415980d7023206fc04e812503a2062441e87a3040207fc48b80f5166907fe18a81ff03e20c02100caef01ea24420ffc3a1074a2c020e8c9bb13a2274c4d5887f138225e447b85890b6e146c0e8802b092a1eca0c4c5bb00ca24c2092c70903fe0e040e688191022309c03280a504aa110c12e80f50b161ffc49a40d78186062c0e680d301ea162c12980a51202090c2618709024a24cc40788191036008c3d1803f04f2080418a81cd060207c413688ad0312035a13ccb25168a146c3ff4253839a1c141c18197107a2114424884b102a0e04129826d062a2d045968ac50b6e1f7c32c425384022d041d58a0c84030e841d183a513f9063e37b838d06ae0d6c1d882ed0186079c02f800681a709540cb883d108a289c40a838101a5062e0c5818f135a22044e8897b053e264a0b1c5c71449020e0418163033f1e2c2e38a2a82c7020c368867f13e20cc4670838d0c7a1a6451481050dee04cc1e7860f0c2200d430f86650d46216c2de86b302c6122c283850f096605b42628103033e080405282550b16094c08c825d09ba1fb43f482d9102a0e044708aff0f6624c212ec51f0a36248a129c0c304a509565b78ba3166e237414f8af084a70734332858b04860a7409288190fd6137428d8add06ce2322121ca4116e6238457f8bbd074e028c28d87030a710806081861f0b22065c41e8843108a289c3d18521102a08041c080d309ba174428d88c715b62bac51040d3971e28cc59a80d311b50806081861f02320ec41b7828d048619243c782b304022bbc4758b348403137428f851b1241067e0818665033e04641d881bf06de027414681ff137627444e989ab10fe270447b85b70a3600ac2c483c883ff192440788191022212c01f8c27040233dc0ff80a4840321e444680d483ff27544c983a50b6e191c32c419f8cca030c0c5818f014a22044e8836712f5063e3148cf70b9e27044da897501ee251a0c5c83d108a289c40a8381137626444a6887f01a7028c0d840838da219fc4f8833119c20e3431e86991452041437b8133079e183c308861f0cca1a8c04180d30916178c2258a2b0ede1acc0b1818f0316237c67b8845102a067c334828d0c92274c4c8868f138d067e2ba8ff5000603a40228335021a38520c5c6d10c7a19fc34c8a29020a27c41988ce1071a1bdc09980d308961dbc06185e31456020c382860f0c2200d421b82310c3e199435181cd0706065c0c58849028a15d47fa8379000a000c5c08ae3008a095c23d83991c5608040ff826c831f1b4431e867f0d3228a408289f1066233841c681330ede030c51583cf0c1e184430f86651c66063c0c581450aea3fd4259837900062a7c72f8e451ba6005c0228c6f033d063e0618e051f0a3e7413b847912e5034e368867f13e20cc4670838d0c7a1a6451481050dee04cc04183cf0c1e184401a861f0cca1a8c1b885a70342094c2e0856502c6102438f804908d2018412e82550732063c13c83a901a5063e0c7870511be33dc2c480d3108a309c2808815084a247c43f440999c21b4431e8253145219fc34c83710aca15a42b0810513e20cc41c686f70266068406183cf0c1e184401a8437046233bc4998cf102521064676840906c2006423d42538da218f433f8699145204144f8833119c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bde3038ea68de7013c33746cb86ce160415e80708cd719ac0e946958022119412780b701321a542024669882a19a2359c2d1056d084610880408d63008473046a780363a9470d8d3f05a21b3c38f879b099e19d480244ad8e3e12b40a0468f89d20f5c0e483fd0b7a3092345c6051d6d19b66ed8d3f1f663692335c3610d4e0b2a334c00d008e04e41d2465b873208ba1c0c1a306a60e0232cc6f50ebd16be33c87fc8aaf165c2bc44298b5e28743ab440f8aae139a1ffc00d0aca156c20783ff034a10a2207c413081d19362198b7d1435192e238846d09d213845af875c8c93127c65c4647897e1e9a17cc2fb05f23a4206bc5bd01ad14462de85108c6714ac601462b9a2a35e421d8d8e82f32be40bc46298c0e3cf2312c6011b0518261d48c848beb092404044ad886e133c21084a39a0240121cbc24901ed0e560068d7e87170e541328acd063506661cb819886db13ac3c0429d853a12244204083875e020c1b642c387160b0a242c4a3095a12122f9c4e90e7603341fe45ef802202622f6c343057117665f98b830bb219022edc40d07f90a4623f8290853b0a7439f45d9872a052a0ddc0e90a0a06ec2f340ab80ae01740b280aa8baf03a45b045d18a5e14a41bc45cf8022014464245c18bbe178427845bb8aaa32622dcca5d0bf60c6a0ffc4e503fe0dc4219848b000a13322dbc2fb100916d62f7812a8b6703a42f345b1802632822d3c561098d154634185510cfd164641983790ac6320a2c5c00d201116260778ca88aff0dd41e083910d81146628c8f1313623a8228cc57f0a320d147a9457f9d4a0d0475d455187220f02290cc130a3f0e34132451d82fa3172059c4e9098d010e05980428a371b0454a89fe8a330d0c19f8f2c8a2b0ab430e45138a4e3312284c2a90d9514060078c4289bb2bec75343f581da0fd2217cca905ba0d1c1a989f9085d118e2318370898b0044274874508c62424201446389ca118a25ac6bb02c61ad2258cfb91c95103e2078370893b123c2728cd718e6100224dc76919820f5a24cc6f50ed22c3c1eb41ad802206b224ac7850927154c7dc44918eb6038c3e983d50f49123e22789ee891716f42e2842c88fb015c65e447b87fa1014250882688d7116c207883a88d30924360444389d2009a212c46109ca155c3994419873e1024205c45b17bd10261b885610a0a13321fac05b0ada15ea1f4c337023507fe2af81fe879b1154225837087931fdc1b743c7876a0eb411743bf85d60dba1c9c0d907250ea602b845117ee2e0c2028fef199213c21d3c52718a10e962018c5508010e8e1a9836e874303bc663439984fa09fc0188c8701010e0e2e280be87030d1c02a88ed06dd0dde02e867c86d3007c6ce436781de0da41c886f2866b000c00083630d8a27342b884b102ed0c7e61780ed0eae30e40bb43178012310a18ac1950b32139a181c3af0799021e043877886030e5431d8b9885bb0c9c19685ae85b3210423f829c85af14a428440918122024c1188c6485a711e413a8714857f10f40be894084db2df4219845506e109761368ec900060014068825d015e114c420829d18f9097612e870b1d79097612e82699bbe007c75e425d80060014068825d05160afc75e8ed71db618c47628e210006100c26789831dba369c20084370e4600140be801b1a8e0b043cd86730d9e0cdc01a822f045a2ae413e82690daa04c2160c0030aa6163c03688a101f90afe75e82a19d8e0a7e0738278853b00143c080af10820a6e2c2852f052312041b8428d81d209e2145ce9501ca095213cc0211cc909b603e825d9da603a412ace6500423af2129c58f1771088e4e482230d15090e3128980840b152c4c042039cf2039c79e4201993608b20ffc55506e107c6002812683cf165408f857883a311ac236859b0e5d073e15082a501290736025822f04962ac20d8c00d0f6d06be61b8026835b01441fa41a1864e0c420cbc245195d063e07285f48317178c38840f781ee1b020c4c00d19bd06161aa8c1882bb12a45ba413581d6301a099c0e5181d04960058c3c82330d1c42b410f87161ac2083c59519610416479846504b62e840a340f7915e004c20281af0ff503d6005844081bf334c59340d78a560dc206ac69b06dd034e0af82a50f320a22060c3bb076a048a058c33f18c60872055cde304e637a2052c6051e51028e6b486031ae100e601a8f4f00723b1a050c0df0085026e0d68ee081070f7414140658c0e3d7201fce671e0a13f477e4035806a0b441698e50806b280c710402d8ad20dc2015c3bd075e1ada013c0270da21822013c9f119c20e34368867f0662187c33286a30c7a1a6451481050c2200d430783cf004e1aec35b813102aa232c16e837102660e64245844b13d600b416b850f096605b408182bf0316034c0e6806501ea00fc26180830142065c1e38315108a00ac42f4083814a24144988083122501962c58065014a026c26e87e30fd2289c40a838114822cfc0d880a311c1026e2e8851b14462dcc07b8adc80cb162c0e680a10706065c18a8633107a174428d8a27116628245758abe805b1b444f8867f06620f3c31e8a290d32009c098837108961aec4f5848b0d6e0b741cc8ce1071a0414465813302aa183c30880350c3e1a8c016803f871a0cc4176893303ce0112016c0c30cca019401f81cf063e) (ReplayFast.packedGroup 6 0xaf625980ab057a1c0405587b304ba101a15ec7b300ae005415980ab1b4e3b247108edb02fa0bec26d82bd056d136e7648e2109ae1e6c2c78101057b17fc3bc8ed4855b133c01384da802b02ac76387b3002a02ac764825d04bf101c3804015802a02ac769807d1f661c0200ac0ab1da6015c05580211cca3ef41f88145002a015c2ff8ed5057a097c3b987ea84bf01f402b8cab07e2339c3018ed90d1a009c50082e504be0ab456f42bd80fa0fc421884350c06112c22a85651db20dc401386d1140204e429382bd024d1fae3018ed88f6702ac38645138892166c228856b0a26001432545138ad6332c51f85130ebb171c3ae4793899e1c7a3bdcc1100891d6600d801f1a391cbe00f8de68b97180c6db45418036347a18dc01b0a810c0600f8e048583007c701429d8c0a18047ca40ab853a02ac2e5429d81560b0402b829c85830a74397893f08a231a4148860508223e6c66483fc853b007c70042538c023702055c29d0eb2181c3bd80ab04a6000c02b845701a20c6c21b83010c0237047a58f971c9a006c0be82d11b061b3c20a871f0f36133c160431b863631a420085651729094e22b84070fa902ae14e8607015612cc3ac825300060ea46dd877b00ae11fc79e86051ec62ed40138337099e391c3bc82b90f263f5223fc0e70e15094e3bd86070eb2015c14e80ab0c0a1ecc1298619127e1144203847f18d20dc420883fd19921fa600d8d8684a732ac02b84b31b763cf47b18027099e391c3bc82531fa91dee3038759053a02ac3bd84570faa101c3f486011e4a3d2c3188f968fd3039c3f1c6010fbf00847424545804215123eac6010f6f006c6c147b39eca3e7c3d2ccc9004d1dee25987a500ae000c1d4877a8f4b015c25987a50ef71dec6dd47a580ae24fc228840718d20a4420883fd19921e8e00d87998c0a361a3bdcf171c8e08cc614817d0f0a18142c78f63004e28042678bea8ef30b3c50080388eb3181c3ac476f803e37fa3adc6d105e91d66300801b003e37cc68f8dff0e7711440a0473982823572397c6071ec10a76055872f09be0a7430380211cf2039c388cfb30f51150600f83171a3d0a6e14d8710853b1cbc14e85410e67006c6c244df80220a6a14ec72f09be0a743998ca50c0e3c5c3188f648e67181430386011f2a06b47af429d8916204c22c856508fa0a74314472f83c21c46057801108a621042fd8baa8dab35743188d888d17007c6f6429b80a202bc3c0884104760a6a2e5c6011f2515067d988d500fa3d8226fc2d500a211c426f8c6908620a4424c8411015d137e22984998c0e115a245c6011e9511c600f86011bfd115e3008f5e889b180470443f7803e37f21d9c0211d050c061b08887199a0c0458f40ab815609c400d86071b0205047ae42718c0e18047ae84511f1106563008f8881571a2c2b58195038202ac5d5845700a22df421a8813076609c422643b389c61a64263867f0d06033436a82ed07c60cb41fb861c84e312040f0c60703b3007c6f941c1893202ca055c1950ad602ac002898b16fa10d43b9864d08e21aec35a85df144902ae0558194837f1a2478b40ab8ad6051418a8c9d0afa331c0af81d90156070466b87730a8205540df86bc83b33d347ce8e0104e23c9a0e0c56b13723274663815f147e32042938145062a103c2be80ab038214141a78a2b095215041318c8b02aa07820e0c1450382143c6678540832b15ac0ca84df00a2204c5d584350b960fac1e883b310590656353856b03b206540028003131610d45be8b83073e113c466875c832b15ac0a28cc7147e15f46408c9d000202ac29384e502be12740ca848b0b9211442a041d983b2331c07486488e17008473c46e78c0e36ea324c02119d5169e324850f0b4d07662b581d90d56017415a8b7d0912178433c85c50b4d1aae00f8de883b3007c6ce8e0303b237b2345c68b0ad619f400080ef0a461aac32c86e68e13267c6f946e7988e3d843c58b5a8d571a2c353c6051f351a2e2b58c2f0cfa03bc656852307420514572837702be02ac62386bd100215043c5865b0ad620cc61785270cfa0004228848b0939196e303864f8c0a3d8a2a0c2631916259c547814913d114f618282c884ef09dc600440981d21cfa1a7c0e9081102b6006865880633a6475780310e163a54056834f1d723aec75886070d4e3a9a1a7c031069e3a5225cc01118d50d3e3038ea70036007c3588d3f1bb6003402a8fbc815b15047528eb11d721814300853d1d6e3acc19b834f004e1b4433984cf0f361aac70d858f0cea0b4400f84b9097603fc6ed84f90a7604b43b9878b02aa02b40948bff156115061b0853d8c0a180475b81af1d65060e1ba8200823701541c0865b0ead00c675787090e16060c0ac8e951d323ae47508ebb07863ad437482731802376c7508ebb1d6a09cc08d8519066e00847308a130e7e0b341658da5060a0c1c11983d9156600c457e41839d323ae4757870b1d2a1c247508eb504e6018c75981831d4a0bec1128337035e1a2a0c1c68b1d663ad41398eb11d5e06bc0138021066e133c509821d0efe1e1400d801f0196154c33a8d3f0cda12ec25c8141046614ec29e854109f610dc3c5806f0dce060c327470b9d321c2474a868b09d21c7c37247098dee3a52355ce610d563ac21f3c3e70eb20cc4164470582620faa381c5ff1d65)) (q (ReplayFast.packedGroup 6 0x14c08986010ff202ac12e86c520320d8c0fb801b00a6044c01086e1040a34ea0ebc1d70729107600d8d7483ef0c941e787f7083906de0298569036e05c20f9c59b09dd075e24a80ab03ae181c2fc8dba83af137c11986071c8e3cf416881f503ae07cc0fb81df12e20ada0fac77d0f061db466881df03ea0ada24ac25d015619242fc820586c61b1402981b315f60e3c58c40ab84ba081424a8055022602ac258c01b0c0a18046c384431b0502ae12e80ab040a125402a81130f61125610284b1002a00c424a84db0a26196400d86d51ad5144e00a8031040a09740a0871f1f6610dc26784e90072193c28982330d4f3f5461d8fb88a2718146e244db97d21c7c27480a4892b081425880150062097426d851317d2125432cc6011f26110c353449584e6006c39f8d2b1a22125421e8d8308861e62289c00d0cb2144c3538141086e003432c8fb304e6008432784951b461fb41294495846612540eb464f8c0a3942289c00d0cb2029226dc3f10dc63c82258c0150062097405582050f6205047d98f23086e36fc1198fb31b7e3e2c61487850aa612c2102c205072b181c3d442058c0e00540188205015609747ae8fb31b760e5478b82711e7a391c0be864f05a23d9417d82b70c021e6c7af858f15aa009a1cac25d1f6636ec7b08233004230a473c87851c8e154c30282bf1f723d8c7af8437081e009c36884e30c7a19741a7435b8bfe3e52055c01500620d6c1ca80ab0c0a169c3f440ab802a00c41ca835b0156097426d85a700361cfc6c4833f05f618c414382331b85136e1ad801500620e542a580ab04ba006c26d80550422044c31244db8b4e35721cac35b015600540188015072a3e043188f84872b005412e801b1e4201541ca800688af18043038f7886b70814055801500620d6c226c65b0c02152c3038f5f004e30d426788e686b7081405580150062097432d854b09be1264108c4b3004e06bc10884cf066e2e1a108c0550da206bc340835b0d36136a102c015069502ae108801504ba00c405586291e8e1fe40a08fb31e9a10dc6dc862104663f3461440ab8422181c39c80ab040a1f52055c205002a00c412e87a90e7e12cc00a80ab0f45081610280150062169c22b42058046005401882051ec2144c2264205802a00c4400825d0b4e152c25988050f0a16a433a82051ec606bc19b8b9b1f6636ea402c2731f5230a40eb8337046236ec16687610096002406c86d9012920062d38e468497006c12547fd80423a0239cc607002a00c4108825d0dc7200c7248f5b0e7e05046de84371f0208cc18ccfb90dc630a2125c0211a7109060108e6c842309743fe82110482181c78980551e7a044c3fc4241802a0974018860704e23c5c1208717003610dc39c4241899e136430083188423005412e88011e2a01543038f3f02262c220e6c24b00aa036404a8241039a04de09b8210839b092c4de81cc9003097400a82711e411ffe2ff8f308ffb390471b827180aa19aa12ec25d003e09c40108bf084bb007c12e8e048cab006c690425d84ba0bec32a801f03c2005413880311bf6018c6ff801b0dc2347c6ce871f08d608cc30282871c060cdc5bd85691571195600a81e1003e09c4018801b1bd20164003800d1a3d0c6679480271e490a3e346828f086e195418c474796f61d1c346425d84ba1a2a3fdc3651652207a328c6550ca10976238801504e200c480c83630fee007c12e47f78da21d821b3c56f0ee21b1480c83630d760c9417a86d906cd1fd633d80268fe7180472647ed801a11ac2128b8509c20d3a138c01b003e347c00f827103c21c7c274825c8ef3179c26446f797c63cf22fdc6071c8d169e0a0851397761c7a1f6c6b70b2e0fb2226cf610282361220ec6d905e909c6238801f04e2181c6f98c5f0a810d2e3038f5a84e311c413883f68637009c2678b071c9509c600f8145002a37ec2a582711bda097401381af099e0cdc5898dca84e3007c00a8dfb015609763028e02815705140138bbb035e1b4434683610696307c31e4015802a09c466380ab04b90af62b580050006262c21a8513089e131c066840284e302ac38640158156005476940ab815615c445e89cd0636005413840ab857a015c055841d0ad6331c4c5843516fa120430380e90006169c1cf8ea6883b02ac00a8eb0857b005430382bd117a27342b8831b003e37d4228844c857b02ac15e431b81da26e200ac5fb083a00544e685710636022c13c431b8bf60c6c010801f1ba917ee20e8015139a114c4f1849881171ae404589d88637107400a80e50635137e3038f16802b005474a841d09be0a6e008829a8b4700442fd80ae883b1de420e86f7139a15c40108e650d7206344ec83510b46243c3804779883a1c3237bc0151d2a10763bc86f7083a273422784510ae232ec3f147b38c023a123bcc41d0dee005425986e5001a0ea464b46f7883a137c2b889cd00ae181c0108e7901ca06cc33344df802a1bda156c05b01d60ab220ec01503c20af44e6845108e10cd600f80211bb10b560728112857b007c6ed42ad866a001a00ac0150f66137c15e40158966005416a833f0f660af405587ed083a0acc02b84b310260ab429d877911c90b5615e80ab05aa02ac3d982bd0fda10723f7c8bb1d91107620e801b1a910b5616a8ec48fdb3ecc03e8ec889b728b41b78ab111d9) (ReplayFast.packedGroup 6 0x39942ff8ed50e1a2b2455b831715f632ec19b853b0ace2cf4472885f0d7e0b3c01a86330d0e149c19442bb80b20b5412a428b8b7e15ca09cc18d06520cdc27c89b30575030609c8268805f039435c80cf04420a9401780c1050504e602981451d8e3b747628ebd051600841a082731cca1ae438081390449221629d8167194e2d2a440c02117f91f4e3e980ce90ff1c0475e430587a60c12438c3770abe155442f869d02350dae0dc836a86bf03a454b41a58be60d7c0d2482988ba2f7a257c503095d199e2f986668a6b03a402e857b0aaa157c27b885e838301745c183e108a2155442f84e110e1069627481c1105216ec0d2847b0abe0dc429a8550905313a46658c090b76157c287852b0aa10d7e07484e9199630242dd847b0abe140c1b8430587c60c141c140d39026093c22c883701a6025a044c05d1f7a0d7c5b281b302de24740448afa8f9b004423288f3049e20dc56988908ccf24fc1f0859d87ba1214244458380b21cfc0d9818d123a2be2103c829040d022e045866689ef138c2c144b5899a132c0cf84b50b3a13da2b6cc2f0f9a20ca03cc56d09961334293850f0b8a01e2429cbc1066e2bec3ab838f02dd136e26d84ca8ccf015c2b681b30cce214a045c56d0116214a09cc2f702710e0e66c82c8827306cc091812b027200bc1c1850690f7199c21947ab83661eac03b4879939a15c404544af86e212bc1fe88778956041c11043938b4e00c2049c00d0d72119402580d90726024a43ac451131623f40ff80010bc61272438c41107f921be02b8291086921b627584ed15720a442b2843490d70d0c434c54d1735219e22981e290cb114c3c084ed1115218e076856d19952186240898c8c13000c00286088be7114437a85bb0be51a7627182e10d3a1a0a2f9c5f3127d1f4e3e9822090bf015c14883cd08610c4e189842090bb08cc3aa485986820b443aa4857836631da18dcab106352156167846890a3135c427c34316b9212e26b8b5c90932a845b040b988f202e21e3c273113d0ca602a813300ee0ca41e3830a908b0f8c14148438ac2148a0d5c54f068a06aa41ec54f068a2e6a41dc0191cd120b60058055048e036452341cf801e297a015c04b1f8a00ac1418009039d081e3e7856f02da13dc36b84b482c3081c0b047078e0e180c5f3458d85ce1632414c7cf0ade067a413c8270c0617fc7d248279ed617f47b6481b801632ca40cc2bd147d20565e38c4d078920462b6805b0cf9071e16681c702e516be41985af06f1203e6bc85fd1af920164028df70bfa37e2402c5ff1609200656c88008a8f2f342a348019cfe17f473e45479e8a17f47a043fb8f361e141a0821b057208c41fd407580ea09d427c854718011fb600780328fab10ec51e449d89c212720ffc4e103fd1066074841883a312a40e8438b86ea0e2a2dcc5b9080117662288c0a87bb11442ec41cf87ba073a371c5df0dc51df607487ec88f7112423d457f8b4215fa323c5930c8d10be077842e8b77113c2dd473981de254206fc4bf01bd14e62cc893880cb076c03243cf864a0f3a0e5c1cb0a7100f60e5803c8e0f3c7c2fe8f1c873700646ad4135826a2d441da839a80eb11e403a8c610e951b8e2cb85d3185d01d651d807518cd1926172834889cf11e43a544b181da15642734093880a3054049437381da0dca18dc055045d09be2b784db02d90976688873f1ae508461278094840708cc45841f586ca2bea0e6c053022502ae29d854b00620d8c0c6406583ea02ac032820304ba08440108a1505a228440e680e909621c7c274827a839b0514159800301e23e3c17d82b700361e6c30286011b02163c7c68f89039a0c6c6df421183ea02ac01086071cf203a47ae41f5840602ac032864904ba00540fa821100621814300802104de1fec5f642118a9605142d3860500361f541088d86889b006c69541f5840602ac03e80650c92097400a81f50062039438541f580fa1814300854b028a3d8c1088f5e80cb02ac0328015089a00c407282030482008470a8e8705a209cc300801b17da34dc62f8da3046607d410c406581560054226803101da01940558015089a00c407284df80fa1c2a226c2030156113407484df0c0a006c0108d371d121b56274871e89bf137c07480211d0e18c4745444d81561924101844d1e463e2c34bc6311f1d1136226801b0b4e1b546c2444d80fa113478b45f7882a1bea101c0ab040600842fb80ef01ce3a0a2fbcf4901d239d2101c0210156080c32485f70b4e1fe4073801b1a6d080e01080ab00fa080a324c015015619247be80e90ff9192600a825d01561924401807d0d2e3d6c7c280030e3e133c72482d10d9e2e7c3cd8e8117ea163c07281cd1faa36f234bcf211f023e14318802117e9196632c802112fd196607380210e0d192605580150729144e0108956872b008408e41d78c023dfa055c0ab04ba075c1b283950a261f543928ac915f618146c380191d11144e3fd87d4872b02ac0eb825d072a097402981130cb50e5602981130ff612620ebc0ab072a05b42b7825d00a6075c0898ccb0a261a5c00c827a8a271cfc26dc9d90b3e32ea1cac25d0156075c1ca801b00a6044c6c04395872a075c00d825d015618043028053022634ac6c38d8305a2009c01084cf09d634dc6c4818f05f6261224ac01b1ac90e560eb825d0156))) (q (q (ReplayFast.packedGroup 6 0x167c1c4837c8bf317c42e8871c83ff17cc333845100021014605848503fd177600e8e8c893b13942b588190eba127216ac05905a916e620880348b5b18143008d988b47153c5cd45698c063d3a09cc54d068604e20eec7850f360ae40ee821a84731aa42d582388a7313a43c045379f2201f47b3428f9c9601f4723427589fa26820d3c47904ea0a3c1188721034e1dfc21b80cb0ca22f62275c5ff1be5118e0088bd2872317fc7bf437388763d7a19ec45113990ce60158d4a862f001442084530b4610ca189cdfd00fa37ca186c02b1c490b4e2fe8d82858f153c03142a1836605ba06dc45903c5022e1cf846280f3022c03c409581b602520ccc761058d064e0cc81930a721aea14bc0a51d890a3601386d102622ae2145c54b004e133c38b84bb086e1f6c54e868c84f300ac76b425f8aca21ba10ec94f0841044600182b911ca1e6c2678fcb062501fe03f900f0221084643e828a831716fc0c541f785a2217209cc03d118a2e6a07dc2d106821d3c4a140ab8c023e62044c0d9001221ca033c0d900120102031c2330a3900f616885ec806b13ac1fe402f8bbe17a428385b4805700d401580ef005e00f41388268807b3af4386802b005e3af400a8ed11c4200d41b38e951d8a1c040778fb31b4e00847328edb007a3b2445d84b50a76030419b876303ee1d5a01ec77d00c500be134802b1dba388401a80ef005e015443f80230de6044c6d38ec91d7a04d474a817d007a153c21d8c0501821f143e1833706720cf440e87290e3200843b1875700da3ee417b82cf052e3b6c07d86e900ce1a4201ec0ef1da232a41bb8edb066e14ec058402f80563b74710803501de3b140178e95068a3af42d687850b521c047d98da71736008429d854f1cca20cc76885030a0a015c203826d0fdd00be0158ec51dba00d40778ebd04e602240558ec90042399476d87010bf200bc6d38473087600f2055c27300a600ac01a80ef0042399420484db036614ec4298eda811300ac75e803501de3b440458278807b0c3408b40378a6e00dc0a1402b806a00f475e802b0e1a0acc150827080573af43868ed301123b4401a803d1d7a3b140558e950a9609cc710801b1a8e04e476486030bfe3b6476a81af0da20cdc06087151b4e11cc01541399d2a169c76940ab8e1a03ac76882731c420084732801b015604e46a3406380c63b520c0c3910eb5022618b803d9da63b7475e808904223a543868c791c4200f476281811d92135c2ff87171daa10dc21d801b0e1d06062d38700807b152413983450b5a2fe444e82d30f0a1bbc37684750b5219d40a8815300fe060426880210079084675e8e21006a084409a8ec4842303ac2a482730036351c3868139839a3b245a587db1f5e1c4c10c8c05084208c44a78da681133af438680351da23af47698edd1c4204e4764807d09ae022474a854d00fe1f6c7d788350b5a3b1476d8ca9066e059a044ced302723b2403e8ed11d7a00d404481391da23af476282731c423b4c764807d00ae3b7476d86e9004239940d9887f005e11cc329880b101a19d438d8b4b1546087209cc03505663b4475e82a104bd02260448278806b09a409c80351d7a00547688e211d8e21fc1088ec9051a3b141b98e9500aa00843018e651db203a47d98da70bfe3b5425a853b01820cdc5d9428d804239940748fb304de205c74a421182723af443f8ec71c42162c0068e9504223b14146831c842300841118e651db203a409b41f5998e0b6415e413990fe00d476985691d9216e409c826900aa3af42ff8ed5145a07d400480d90e4a08420fac0551c4217fc76a8a2d09ae369c21d871700423a540fa8e6482733af4386887f0ad23b4c764807d1f6600d42b485b91d8e3b147108ed31d923af40108e650bfe3b5413984d71b4e10ec38b8e950fd606cc0298ed31d9201f40138139066e0d441128a9905ee05c43238076827304e476445b9862e3b422b4c2690ad23b44769887f0b4e3a5475e8881039915a601a8317802a3af215dc175080904e6769807d031a15a430187ab0fee3b6207cc4d9111d00d613480351d8e3b7407c8e9510fe04e47628ebd05763b2414683431c423ecc6d380211cca0c5c76885278a9e030218bc6030bfe3b6429a8ed48577015414681128273205c75e40f981f209a209bc00d17a503e601a80ed10fe3b7476381cd1f663b2407c8ec51d7a0fd476880211cca3af46d38ec71db60ca437482fb09f204e451d853b10463f2c60240f986823af4139822505f63b6a060cc05017317745cd40b1973633cc0b34035806a38847638edd1da63a541a1854d10fe03046ef80b11d9201f426b8b4b16ba1f6c6d38713062e2c5476840b19bbe02c476280f91da202e476d40f9801a16e422982ba816315345ce82750f0a1e0c058867519a212ec07c85ec818338847698e950686030409b8ec900fa135c5ae86f31b4d04de769813700aa044c7698e2105b20aee6d38793109d030674a83431da6388476280c11d9201f426b8b3b16ba3b4418b8da681833a547108ed315523b6406081378b4e3b42060c00d1da63a542a68e21075221947628da71916147201ac87f01823b747698e21006a3b442a48ebd05763b245a585ff0fb63b543898ac9180a201c6d38ddf0012036441b8021156204dc73240359da63b1c71082bb1d9201f426b8ebd0042) (ReplayFast.packedGroup 6 0x30440d82590eba3a9a12cc0c11036002c3dc80ef04b23d8c7288dc50dca3e8418c8f8307420b0218cc81b0f72371421d881b0f723714728829904620c647cd46e5868a149c7c18a970581096606086030f7203bc6dd82591ece1b947ad83a103b11b9607787b91b7609647b380ef0f7a391c3dc8dbb001605fc14c82df04623d8461480210f0a39e42a987ef057e0f247af4259801609647ad8a9703b10966723817d0a9e292462e416186de095c0b040c18dca22243d4888700361ee40778d111b0e34ac659879105ce09643ab8d7f066e030429d888d1065223e6c184c1057d223656b878b133122265f486e5110e1cdc39982730f72006c0778d111b0e34ac0be82e7062a1d5c6c4881501061ba44be48878c061ea2441c6030fd1017e02f875e8fdf03bc183835705991ee63dc8be1001e32cc3f7871c8b5f15b466e85ae8adb30bc33c856c812b012c0078251012a0dba3f7c0ef0f720a6404681408f77012c7de47b981de14823cec355059914863b286e2860306dc0d48f3d1c823d247a3807d08761b4c00f8ea5060237b228ac1b7027a06dc0d4851500163cf428fcf4900fa007c54b8dec8a2b06a46dc81b7027a06a479e8f531c823d244208f46848303b42c581371c05088e20284030826123a0d4c1b7044604f6298820f053205fc20a871f0a42147c33d85148083002c107829902fe2a2402081a9065e04f2111c241044606dc00580211cda1e74791835f0d551e761118f17048206dc005807d152e1aaa120c1b7008a00841118e6d0482088c0db8f171c6e36c47908ea10f3a1a2478b8e3708761b4c79180e9096a0a6429d8231180a16ac7dc479d9d4214642938f2c8da7135c38b44dd8f3a39aa249c20f053205fc20a81410e3e021c3dc4241836e088c355800b0d720902180c0530da5088e0db8223008b14c4005820f0532105454481a900890a1e5248286844706dc0bf82cf053208c4005820f1512088c0108e79003e1d544588df3066e1372111c1b70446002c107829902fe08c41678021003e22c43f782730f760bec75c90090601088e2498222910301f4508449d83e61a32249c1b700160084107829902fe08c4167801f0eaa22c419b826709263ac403e85ff1d661d7454b81ae84cf08c46fe8dcb1c02099c26b8c29025a2edc3c244939512014c57d8e8300fa001a111c1b702fe0b3c14c82310016083c5448021003e22c43aa833706823a3475d8afb1c0d06de00d8d6b0036357424e801b036e124c6b980210026214c00f8d851a56361c11188768927006c0db8d731a2234ac6c08883004235fc4408d3f0dc6004c02b83a9052a360c21b823709261d9a440c013028a2202441c02100261dac440c01f10ef34dc69f86b91a3d21a60be854b18b5127600d8d5d036e006c6b9849d1a2200846c5801306820fec2d486e31a5634dc804835f1a7e168c6bf449d803606dc6888d730042004c6958d8b1b0234dc1a0801f07f6347c2d486b910d234fa15ec2bd17a61272429c44310a5127643a82bd093a32023f7c7ef1d6921ce2fe8e4c90db15244c0486581ca409a230c46109da1012429c4e917a61d1420180e9057a047c253c4a716f211b405985e90a1d213e35e815502e51f4e55c8c92878f114414a426f80262f4a12cc001000615f20dbc01b1ad60f1c00d8d5d036e09642ff8d831b02008469b807d07e2007c68f805704de180c6c3426f804e1b445008585079e2e443d3812684b3008469b80e9198e1b8a0dbcd111a5635fc21d826f096601f426b85ff0e2e360c69f86031b0e0fc400f80271a3e07cc3468bd904b2197454c81b70042120c3e98d3684df35fc6958d1107e2360401086e31a6e09bc0748d3f067e030429d85ff096a360a1e3c01b1ad6006c1e34841887620ba40bc0211a790f1e6c58d5d1b0a205c1e3482f89ae128e25183e483e733d40f948239e4638dc7968bc51e41208602d8821086112ae3e984ab0441208622587d2808307ac54481a9008120661da8128902f0bec6c4480d847e07ac1518226901701641228bd0894b092414c435980aa2ac41ac40dd80aa031405e84a501b90d66117835904550fce2a48341057223943cd8fcb07e60f92403c6df0ece152c1f9882e887f0d142a7843e9003180c79d47f7803e37ea2b4c5691e791fbe70086b91d0d1fae12881ea8f8b007c6f547ab870e0c6a3cec07d1ce10fb61f686bc8f27006c6bf8d8300d2360236fc6df11050d6e38d835a8f07180c7c647618c063a223aec6031d6d1d6e3ce8f708e9f007c40247399e52180c78b47258c063e0a390c02110011c7638d835b1ec51c6e30185fd1ebd1c56310882111051c3e2ef825e8e1b014463d46538ca637fa379cf8d0bfa3e222c1c5831e49097e2f0825e8ddf192c0d843c984ae0f22350ca3d0d4217b2376c3990455195600f86548dc7007c2a046a9803e381a348c7c90cd30d0c50b41b1841e10540d84667907e091c1048a388ca717f470146519f9619d421088212009192e10786688b0717f47944359847e0d641b7408b8022022a28dc0e50b05136e07284da88af015c43644258026146a20cc42508310a8607282a0862f17c443b409b88ae026a16cc2d9062d18ce2f586e28bdf1ce4477459b8b36192a256c0eb00610e262a484ac86fb13d41b081ae849f00440278465016e093c20285ef0c86)) (q (ReplayFast.packedGroup 6 0x1c4757443980be10a4005801b1b1910a6159865900651076214800b083910a615985130065086e296831f03b6086c214843900fa00cc00d8788887310a402f8e5d08fe003c5df846b0872396223fc05f1b4210ec235800b003634ba235c2e7056600cc0f785ef046210fa214c429001615b2214c2b3006600844ce421b8a5a0b9c18f842908fe01f401987910596003c0058337075a006c10d8c23064e11ac68b843b0da601c46a1446b89ae20bc2ff8b43086e18ac35f8c4f0c89086e00d807d0f220b9c16583ad066e00cc00584d70462086c3c286750bfe40142358d9b060a095a23fc52d07d3017c1f4800b0f610fa602f83e8885314b418f8429001e11fc01944298ac60b9c02f803319aa07bc0738c33046210a47b3456d803634a2296c51d063e14b42b68725063e14742968f5b0adb15b42c086031f4220bc2ff8437003e006c7ca8e03161a361a2b6cf6300361c6c5f08d728a5b0c7c28e852d1f06180c18f851d1eb614b6296856d0b03180c728456d8c063e844208dc48a5b391c7b1852d0ac7002c3d4452d89b21ea414c82311ece007c03f80211d4e37cc35c8e788a430b7c548451d863e017c7c6805f0c063d720f6c2df041a07b218fc2b300260c7c28e85450065147618f83e780be006c6ae864b15c2011218fc31f00261eb410783e688530084358851d1b450c7e02f84290c96200c214805f0c960c7a284c7530a1613063ed87c90e290c7e214831f089a039c29081030e6e004c00d8d111b0e21b400f87db10ee1d4c41e446b8036205a214c12b15c21c9a18fc01300be0c7c1f4c0330767039c1d943e7802600cc1bbc0e70e4d0c7e1bb8105063d0dde02283498036017c6c0431f80be1bca16ec64b15c10af62fe8d9281ef006c68940df8d82142461840c18b82047c20240a195322a6c202405f8f72017c06080d5026a028206ac0ef06c605b42b787cf063e2a6415e40a180be204406f805f01de035405080f71966206c1738d5d0eae0d54169c0191cda07961828257029701c461140f781be035439c80a180be0284173875706aa32cc000881b01821ee407780f7060a095c1b78c230546215c37140f790361c9a050c05f0f7203dc060800b08520b7c0b083d506aa1d8c183900901de14b42b685630cc617c42e880a081ef017c06087b901ee052c3018fa11f063e7c7cd827300ea1ba41328e0282970b4c3dc805f0182180c07bc0ef1eb63d9c0108e791eca03dc6f984db03661de42b185590296079207bc0751ec1035606a881b01ed035607780df00be030462480d516c61c7206ac0df00be1ee407780d5038e0b0600f8708838f136c0d986470ef1035602f80c10f722a6407780f719661e441738001030a035207bc71d01bf004c21482df00be03043dc80ef170a2a6427281c701be017c0e3801301ed071e3dc804501de004c5c284e119660f9c214805f01821ee454c8b91038e004c21482df01de2e1427280c10581071e0098cb3038e0b4e0108e88838f071c2fe8e84838f006416940df88d616440e382dd01bd03de06087b901de2e1454c842905be03da16ec35502c103de2728b9101ee0f24205835501be164207bc01308520b7c0778b8509ca071c2c8845b01ee0b7412b41c780261ae421482df01de2e1427084e5097e14140e3837106aa116c12b80f685830b042c8840d080212a430e820906de0b7660b830702510b0600986b908520b7c0778b8509c2139406084bf0a0a071c1b88355081a0b041b740df81de037c18f82bd80a6071a132c4db15f614ec1f441e58a060dc432e83170c7903560d0831103d20f8c13240c185c60d22038c1e504120d241b7405f8182004c659805f00e21ee4060801300be0af421482cf01de2e142678cb301aa3adc7948e511b8a3e0c7ea801b00421d046c38e8909821df415f8f9481ab0304009805f08520b7c17180ef170a13842728cb301aa008473087ef069e0dbc1f3840d05831984104861c81ab030402f82c10f720304009805f057a10a416780ef170a133c022887307423f5400d88030e82223c6ae405f8182004c659805f01aa007c3af80550ca5017e060801308520b3c0778b85099e32cc3dc805f1d6e3ca47d08e511b8a0d14418801f0a9e380c54b8f8282570114393405f81821ee402f87b90182011400d82d281c70c1c095405f802632cc0778b8501c614c402f42c18026046621482df05c603bc5c284e10816210c1e440e380261764305872281ab004c2148cb304922d2430689ec80bf004c21482df05c603bc20583c907aa305c07180d502321d8c1da805e8233020c02fc0c300bd03560098b8509ca2aac3cf40c18182035475381190b020b9c3ae411981aa3a9c06080ef0c063adc659879105ce00043ab811906a609641b782dd17fe308c1248c4884b308fc1048c2281ab030416080c104b2030444387a90f720ddc6cf8e5119660b9c000875702320cdc1a985891c9210bc06a45899caa393c2a787d50f9201cc0b38e5286ef16bc2c6858906ee0cdc29d801b1b1636140588d888b1b200c2d7801b1b16361c2c685268b5f1ee41d0c01b1a210c661538c8685831604173807084b3206c12c40d5984608fc12480d505b50966077817f00e2049417182df06de0d4c3b18ca9060e16ba038ccdb06c201c436580010452061c5a440c184b2030440d873884b3) (q (ReplayFast.packedGroup 6 0xa2602f82890bfa006c6b74289803635c2114c22902562f84114812b011a1d3c114812b1f6603a40bf820f05520cbc033408d95c20a640a080e9011908a60958205020a0c7a102c01b196904ae02f81b7035204ac2b441f980be14520f9c43d06e505d68048ea48263017c3fc407180e204ae02f813c80e306dc02fc05f00e204c40ba812b06c2092455085f504520b3419d83b503db0a8c144417585ce05d40fc8a0100020014019417585ce1b443408027177e1b240d7835702ea07cc346869b04ad05d66188333162104ae102812b058605d4038813103da002c162807d152e0cd2162c071026207b4385417580be0814161800b02e90b0e441812b0f510666073819883db148407381ed0f7a0582102c07102620814290829904ae07b4095870b00421d82102c131040a2c0c16f82e3001e01c41e481ed0e4d08160958349040a006c3d48803105634445eb8d3e840b0814038426781d6099a0ccc2df0a7904ae098853106ee04c4082801300e21ef40cc83c903da04aa133c3630f7a2bec0298266849707b41e4419985be0fbc164413180e204c40cc83611956017416188470006203416283ed0496291452e42c592d21eb412ccabb1469092e161836107da0fe45618704833301c4098824b05ce037c0bf81d281bf0b9c0d686c11862037c453819884970964005824b0262007c290880500ae3ef4154425983a6092e098870d008a04c4009824a83a7006c4cc87a8826301c412c8361058604c417382cb12d220940028003076a203451a87ac826301c412c82c306c20fb40e983eb159e04c20e9c3b9077a306c0e942c385c609145c9425985860964173817f17d10b0e12c870704b20f9a15ec00f0fd50966038825900be0b9c0bf821a84b3017c12c85210dde1c72154c20f01120102133c7bd20321b141b1817905be0edc188425980e2017c10d423b8a96054a10dc01b043507b61ab81ec844f152c2ea421b8f263622102c6e3040a1c9a057c2e70436000c3d681ef0c220b6a038c0af05ce01c412c822704922a846118b93059608341d14227815e0b9c0bf807106ee086e12c82e70f220b2c1a9834706de2ffc34d82c318a507c616f831913d902be03880af094a1b8c03880af049217d41c082df018308340f440af815e0fc41ad40af815e14840388125018205fc171836f06a61c2c0f6c0e7060e0b32060c52100be1bba057c0af00261ea2057c071015e0ddc22040af815e006c40740af80e21b340098071015e22bc3608a9505c608241b780c106a6089c02a86e281ef08ec24140af802601c4122823f03da0dbc05782c50e4d02be038823f048a004c0f6836f015e030613f86e2815f004c0f680f700e2017c0608727047e09141b7835300260c1c05781f1045d03de5c88143141e1012057caf5179e100a042ccd305ae2a2a038c21b03ca086c173808500be02bc58180711e4601f4019879105960cdc1d68db11aba38dc79684d716ba0b4c7504071810a017c038821b01ee07e60098609006502be10d82e7010a01c402f81f9001e310c3d681ef01ce0b6c30d80af09ba0e6c03e8b4c83f302143448085043603dc1738c3101be1b0410689690f5e0f440fc421b843601c418480850e0e01c4386821b80e2021402f826704361ce214dce3d0c0638d2133c0850e0e01140428267010a1252133c5fd16b102161338085001e00cc073872703ca099e03880850536003c184801f100a1eec3904085810a099c005873684cf0aa4042826700be14dc01940858552099c173808500e20af4000800300160b2c19b801b0dc61c9c6c28d8904e62f0c5e08d3f0a7606cc43d42bd8066039c26f42a984ce0b9c042807100be004c3608c310066335411882a901ce18241c58b63099e0c9c03f86b084cf0e7415e808500e20fa4005805f02fe083c14c82cf003e099c6f943e98016015c54b8fbd09bd0e7602282bc864f008474642bd857a004c18fc8830f51092e39380e704950af61bb82bc85770aec20042bd80e2092e54b86e283cb0b9c0bf408587d202120bac02107ee3a0c02b8fbc810b021402f8782810b0794038805f06121d6c007805f0f0202bc2e081750bd63fbc2cf839d010a122406c87b083cb017c0f280451eb90796038805f0036079210dc3c700b6004c228840b075210142e08497175d07960f28057003e348a0f2cd771b2e0f1c15e407180be01c410d824b1e5e3cd471c807d09ae0c7c17380330f220b2c00783ad066e36cc5ae8eaf0ffe0794019800b1abe0064737431f843601c45a3824b843601c4125832700fa00cc005831f0036349a18fc24b04360c9c03e8033001601c418f841d0036359a20ec4d700fa1e4417382cb075a0cdc019800f00be15245a190050bfe1afc3ed8b630d022ffc38981f3180a36d412b86450c2e308a193c07100be3c8a125c24b043601c418f832717c21c1a193c6030929092e18f805f00e2147426a821b1002152480287db0e2630142e5421b80e20c7c78b40f78036356a038c31f00be14b410d841d00e2395c03e803300162d5a038c31f0a5a086c20e8071001e00cc03e842880e30c7c296821b083a0b9c21c807d09ae00cc3c882cb00160cdc1d6824b18460c9c07b801b1b222d7403840f7801603da125c52d063e086c20e807d0f220b9c16583ad0066002c00d824b060a17fc12b8d8e80e3) (ReplayFast.packedGroup 6 0x3c026878d0262055c10381d316060bac1e482cf0096017c0c88f231e2e152426b807d104623943eb83370a321c640da8c0d0201081e070872683231ea41f987b082af04c4038800f009a04140c88157041e17da0c8c74509d215fc62b840282af0274010801b0f622fa43b58876812b2ac461f8247084e003c1ea82af0e620254448819102ae081a144c83f084e003c3a284e90afe1e8420141318262017c7a9807105123d2414c838904b61bda144c05f026201c4026868b02eb003c105820f02e9081e233849f018507ce0928a8d048e28e4416417581c2022208fc1410532083c20a88e880e301c408f8f5b00be3d1c1c881a904920a64401411f80e2013402f8175023e0cc40ba81f3040e01c4026817503e61ea4005820b062207620f9c0b9023f07cc0ba8071009a017c6dc8f3d0bfe3d2c08f830083e705d4038804d00be07cc19881f302ea01c405c833b040f081c2ff831e840f006c4cc41f382ea0134038805f1b723cf421d81f3004e047c26781b7040e0a640bf8ea504620b3c35341f380be01c40e3cf3d00be2f8a0bac07100be07cc0ba81c705120a6c05c824905321cdc42082dc8537017c0ba8071038e0b4c0f9428980be05d403881c703e60a2405c41c79b723cf47a988411e9105d60f98071053605d416980b904920a6439b824905320134550801b059a1b8c39380010bea08ac19b85271a7e2b240e3433380363622169c0b904920a641d0417580e207cc14d805f1b723d4c21d817504920a643fc41c79562071c169417580be3c4c0db800b0532007c1188ded087e05d214dc05f1e7a0a240d441f3853607cc5ea85ff1f3221047c4429b80e207cc19985ff0036360c005829a866702e419941f380e20ccc0268dbb1ece07cc05c83471eba1524210801f0e161ea43e18df30016082c14c872900aa08c41228fb900de2ac475380c70df10d1e03880b906771ea401081d90bae39e2199c05f0ded0cc608f81a8863f0134005820b06221dba18dc7a905c637ca0b0c25714320582171c00b05c5030617480c085a70ba434d8682823f0924013849d01472a841248323081e310434640718026028c038811f1efe327c02a87f6823f01c402f81a91e8d01c6009804d023e12cc038831b08d2327c65082cf00aa0c7c1698331066e06bc00f86a90686376a198c2b9003e1e6c4348dda85a7004c1698c9e863f017c345431b80e2047c0518013009a017c7a58dc11f260084742801b0ede360c35c820b1d660c442a58f99068602c47cb411f80260134038811f15422f4c16e411f8146004c0268f8917a603a43ef40b980be06a2051c04d0c3e028c0e888028147028c038861f009a047c0e886e3002601343c6861f013a0e8421e83110036008439b88770a920d0c05c862086230154188411f8c3e013408f87b103a3004c0e843198cf6187208fc013023d0c4616f82ef847e28140f542e3824a082c16fc05505be09143d542df8dda07ba105c20b0f0d028e038861f0026013402f82df1e923d1c09881250f1a0a64107817f0e3e10540518245070e19ec18d877a83a3083c0bf81410e3e105433d81d10c390b7e30f8013009a047e5e9874509d203a408f84a708050b0e02e82c2856304940058c2b109a2a4c64381ee8093083c0bf84150dde0cc4197861d05620122106c20d157a104430e42c38ad6262c15a8b7d0c9a166c26386b50b8a2b0c1f5422980162192051c05f02620e247a9404d8452028c02682c3003e006c7c68f6300fa17fc16f82490532361a16fce0d16c23662161c0a305850b7600d83f71092360216dc00b193d0b4e02a8368814708a405180211d12192c3f440a38026013402f80a3045200842fe8e850c961eda166c727059a1b8a161c2c3009908a611482d285af0d0c2d142d3809a007c00d80211c06361c2eb8e88859b03a418e4229809a08a4161c60305121c6a114c5fd009a017c00982290537008474280e9063a1dba144c01f0f5221246f942298026028a102c013000d028e1248469084a2a5453482ee80cf105410782990282021c25b404d80be01340338309035206dc00582290a3e028a095c01f00be37b41af87e681470134033830900be06dc0d485311e790136026812b1e66028c5e4412b8146013414d812b001e0134051822900be019c581814704b6008419682ef071e0e1410282890c061f12144c12b001e0134051822900be019c581814704b6008419682ef071e0e14397820589aa012c04c8437040a180c79b8e730da60a8475142059e3639ac38b82a11d3d028e09581050b060136095804d0146051c102820f0ca90816581805f028e0cb4177838f04b6003c16188028147028c026882681c303a43b240a38256028c16e80a3011a04aa051c803009b08a409580a300ce051c1078b0300be051c19682ef020a003c10280e1009a1d64301801f088a382c36f8ddc840b2c0c02f8147065a0bbc082838500420e3c12d800f0096026421b82050c063a241508eb7100e3e32102c2050ece3f2c00d86211aed08163e082a11d4d019e095800f00be0814144817f041e2a24177832f00ce1d3a162c7031d4d0a26095822905ba0812051c12b0512051c10780a28587012c45c40a380be041400d80a28513017c2a3828900be0b0c2fe8c448587017c00f8df0851308a4095800f051203640c484150749))))) (q (q (q (ReplayFast.packedGroup 6 0x11c01a8015034900d66658c090b7a13a45e9804704f2019409484e9096202e420886990be200d433f868311a601e636e863519da0cb430e405180be01fc38880c300a2019410a8079062a20546dd8f671c8e3d947538f6102fa0d1413986e912fa020c4d1412b80ae217c2aa826c81871c440288065008e36ec7b38f5b1c8e3d847b286e9058e09cc01080311cf21924132407f80fe01940d28065042a302466585bd09d2118c09b80c3025315e4347859718ad030e2de86f509d2011c25880b90be21744281852b0bf21a7424180350cfe18d4375861d030a084c5ed82a3022a2ddc06140b98b7a0dc428783170bb501fe09b8077803601da02fc07f00be01c40238015080e16ec02b80b908a218641ee885f0c16049627083fc8173006c2d6405f80be01fe32d805080bf011c02f807f1f660264023803100e218147288f831b8a0b1c7d0409980ca09e203fc01b0f3201de0238d4680bf01c403b840900bd01de0e680530e4e136c0d9818b0ab21de425f84ae80e3011c13c405f804209ea028c0471d91013607780e90fcd011e03b80470d9a1aac03b804d00e2011c366805f024a014404c807f1e45026602386cd1e2e01de038809900ee011c18485ff0edd02660928077008e04a404c80b902061d9403e8697110102e6038804706120134007878d0d9a02e2094c047024a01dc02f807f1e9104960268047001e1e3403886cd0612038405cc2a90e4d02660238f8b00ff01f43b2407780ee0764023807111aa1b8a03bc07f00ee0134023807100be014404c8f651ec218c475388790e15026603f805f009a01c4023805100ee1b347b28f6119220bec139822480a3003c3c6813100a21e041b6882909da23545c58ab9052221840de8c7f01322064062409981e2140203fc077008e01c402685391eca3d843188ea7003e03b43b28df280ef017c03b868b009a011c09883d1001e01c402f8f3d1e9206b43c0836d105213b404c8f53099e0dc4118807f10c23a9204cc05108a61e041b6882909da02641488ab9131a305203bc047001e02e2023c07100ee011c12482b10dc601c4023805f009a01dc04a82491856213406083af06160ac44c78aa104fa2ac41cc830304c20d34552863f0c2e11545d884ef0f4e2e2c2f081c302521c9a05ec249131e2134615805d0646280415382e9190d0256124884d00ba2a8464e83f519361b0c36e8c5904c1011e02f81a9009a01dc02f81b7019a01c404a83f1017a009c07a856b0ab613bc299852f0016083c02340f5847a1e2a05ec0bd03f10336005820b02c102f602f81b7001602e60958070812b017c0db813d1e7901de03b8e4d0bfe01dc72380b900e2013405e894b0892025205ec0b900ee017c0d4813d1c7d02e6226807780e202f405c80770586006c06680f500fa049422040f5809a0fdc17187b0819b007c18d804c80ef02e403b8071019a055c00d802117aa03d42ff8f990ede360c742885100160d7c7c440f58042006c0388d3f110203d20abc0cd00e2051400d80211102409c092c00b1331033605e80710172017403b804d1ebe3d946dd8f6705f6055c75383430ce61ea43cd800b0562082c09285531ec209141c5819706de03343748abb1689055e05e80710e1608a43d4411f8366247406e817906b2087c06040bd80e2013405e80b9817201de02f80770ded0336317862d1f7101de026807100ee02f64a58449012a1b8c4c78245047e004c3c6836f1296113c2248ab1012a211c48383b1018612043e9829081132ac4062407780be06dc09e81c680e301c4044807704b6047a03bc08900e201dc124811e811b092406085f500aa08ac13e8ab1060632fc1304077817201da044c0711c9201c472680bd011201c47264089811201dc038808d019a091c08fc299089903360078e4b1c6e1dac72786230042372c1ef8764811b0224038808d089902260388e4d011202f603885ff1c8d0226038804d03a2113203bc07100be3902038c07100ee02240a3820f1005022603b8f7f011201dc038800f009a20a404a8802811317fc7ad407780e21b3403b8089028e083c5f4408980e21b3403b81bf009a01c43668077001e20a404a8be880ef0134038808900ee1b440a3825b197d01de02680710262003c3c6811f0d9a055c0b48299041e05fc11882cf003e05d402582a901b21bec0dc80bf017a21f445883b5019a01dc162417589d61dba0b4c15700e2047c044800f0f520ccc5ad801b0dc618c43c990091a7d055e0448071001e01344148095043601345e980e90e4d04c6007878d04a20af40f78209077d047e038805f023e3cf400d8d6b0532096c5f1411f80be0134007810510521fe404ac299041e05fc38f84150f6a0c62044c0710112047c04a84270581025608f8089026201c404a829902fe08c412d82cf0d5232dc0df411f80e2003c08f809482030f940b49004812b1b8c044c13100e2003c026804b0112109c12381cf151a20fc16782eb156230fc19b8101012a28e40ab83c305720b143cd85a91f96108432b815082af01340e782eb03e6003c1664101809a073c1758a8d156230fc19b81f3059e01841f882890cce0f0c00d825d02221ec2044c071009604c4007804d02ae1e340808299041e03640ba817f0462096c1288089059e06e405f80bd037e08441d788b1031a0b12080c73700e2) (ReplayFast.packedGroup 6 0x360a079c05f09d20de461785bd0a1e05b435181a501de118c172832104de1bd4079812102de1a3c307821081af00d45f4405f89d230bc1bc86850d061d5c31980d700be043a13dc0ad089a38aa0fec0191c2907d60b686a3034905b60b6827b1e0d05b613d86d502da2b9c0fe416d82da10243f2416d90a6000c665853b03ea13a40b680130062110c13ecefb1dfe36b4715896d1d7909ee023809909d21c7c39b407988221a641fe867f00f21a0a136cdad1dd2036416b8e2a8443039c1824219825a3c0a0ffc0351dd1078e032807e83bf08847ae412d8c0a06e2084c87503fd03fe2fe8f0281530514168810917de02a442e8dad0dc202d2054c1091cce0b44781833706823c1c06c8b7b099e14ec25d87db0fae1f847d787130e3217943a3842301fe1acc118812d05ee08640ef80a91bc504261688f0303c60cdc1a08f0701b22dec267853b09761f5c3f087190bca04220f1c2d110ba1d546d68019043a08c46a88fb303c601f42328ef2805b3fbc016426b8dfa3bfa0ffc1ff024b11442dd847d0c320dc42088124846b23fc11a8c2c84cb2f6432e828c82e3179c3d386470b3e05c2024c5310091098602a8013011a0bbc3c682de84a317fc77f416582ca3c02120cefb08f23c0211ec1f10cfd08a600e8de2844b0f4c422422191ca3cf210fc9f51e2d081e1da8206843b00740108de281eb03d406642159c0637846f2817b1a3618040f282688123085470180911bc5086e1b78bff0705085610a881b01de04dc13486071be508563718de2842717cc347421181de13a46048ccb081a19fc3198510840f03ac3ce41fd9bc607ee023806504d107b61d781ec83f3133c01387be82d305a477241f38c063c0a0f8c52f09dd033e02980cf05561be20f4c0171bf5077e0728c70819f033c56586f883a717c42f1848f052907465738de2839f07a461181f0824b114409241c78d860bb20e1c2b3009507060e08381049a2ac442341c19856068c42641bf80aa0e041178399059500560238014837b012c0dcc02b1d8106de0db8671099506de26584cd0cf2174a0d7c0e909ed06b607684628353019403841978c0e09a20c8c2b30069063611985b70069062e1fd85490ca105ee00b8de282eb011c76480651ecd05a60238ec500ca3cb20b0cf9900ca3b520adc847056a291435e41019f9619d4080415795ce346a09ec43315a210c2098c7490865038e0ad87cc80a3354c2fe8d5480973ba478286070c0218140258eff1de63c0477d81db1c560b440988efd027a378c07180511cce00fc17e89ca80a33bf47158ef3191232340288efa81c73bf47818efb1e0e03643fd84cf006206bc2a58b1680a30b440ed838900a21e6c58585ed066e038a028c5490b523f2c33a8423084211bc80284770b0e13ec26786a30846108423a84370856101428b80030022111c02882d7006104f67818efb027a3c1c3fd8031002e05462d38d50827b0e2457341319e0613a438f8d510eea04a627480e90992332c281812908b6216a094c3fd081a182c28886db0c79045e072805081c7146c01840d99e06009c783404b9dd2012c069c6011dfd012e02580b51dfa031e02e893f07c221d42f981c10b39012e06384b300ba02d41f0893f17061144244853b0bd61214250847b00960f7431e8641099e19dc11884bb0fae18743b681fb03be0b4471540c7816a031c3d2807e818f12cc304840700ba114449f83e11aa201fc00c8cc91cce0ff463a841115ea16d205cc821036611cc13580dc816b181c7794097906e0bc422c88131012165c04b80d301b202d204ec01d1ccd01fe3028f02809711442f8848508f62f64278400981b20024025854f068a01fa01ac03500df181c0384035803e01bc01a8dec80df00d40ec806f006a007c04e8dff08a20504371406f806a076401a806f01ce0cd204ec0470c0209a2037c03500de007c6fd8dfd008e09a40328e0700360e2468f406f803e01bc6ce84631c060246023860504d101be023826900ca381c6e58dfb058e00c430282410dc5017e22d85da806b00d402f8091013a01bc79e8609091501be04e8f3d01720274037809081870e246b540b9813a00d47a4409d8122017c01a80e70e16039c04e86090fc502761d9839501ce01943938389064d02460238ec700be011c14f407f812205ec0a88c5d0a1608c43e4821c80bf00d402f807f1e7a3d2403784070ff101be0328f531e8e0e243fc405f806a017c03f80651ece3d7404e8f651ec209cc0108bc31cf23a9c03787111b7501be1398057046630a43bf87850196154c08b8473044210c4063843700dd02767ae80651ece08547ad85491eca008473c8f6104e62fec5e08ea7066e014c0d9818d054208442cc8221019e15cc15285bd01c60a0a041c047006101fe0238ec900bf00d4038873f00be101c03f823300ae019400d87371b0a36241398c290efe18040658d83183a045a03fc04700ca08546e38d111b9207f430286011b8a370466484510c320ff41e28dc30c26182c13986e916fe294202fc065013a017c03f81cd0796020c72485a71c35020e0328047010600c403185a71f0d020e0118dbd0b4e19b203fc44d00ca0e8400d872710061cdc02882c71a7d017e03287b1039a3df47258dbf1f220b1c7584051836600bc65d818b0ae501360238ed2806b013402f80511e7a)) (q (ReplayFast.packedGroup 6 0x3565df87d8805b041475e88f308ca0354016807e81ab3c1c09180d5020a3af477e8ca51df6152408384b9099e004425d807f01ae3a6435c87748247041408ac0cd1d79041e2e78de30482173c77d84b9099e23cc23281071e0600b43958f06820f041409640d7994a3bec2a587db0e26108c3f085e511e61194008814508c238ac0828ebd005a3c1c01e8ee90482378c44587bb0fc9035662f8d50819b02d4060c03700fd02a6781812d1e06109c04cc5fd1dfd017e0d4801780523bcc04c8ebd01523bf40608dad0612096c77d80171c561a3421b805e818302a40148ef30d4603340608efa819b00a47798efd016638aa054c0291de615bc3e78603033e3c0a04cc0b50053033430280cd00520cf404c8efb01ae035477e804b1dca02a471540d78052026477440cd81ae0266066809881b30a3422d826481af03340dc40d5819a00dc0f18278819b004c20580cd051a0d441ae878d079103360238016805b182c5ec4029805200b2050c6430c7e12a450f402da0321b14192802d03020f3a016c0cd0d92011c01682ad01423bec78182670a76378c06a80d70482108a06bc7c90fba26043018e2881ab180c77a40cd81d61ef43629019064a003c1258147005a1b24279804709ea0d8c80c81a1040e07e412d8047007e14345768b55155e085c77240a18d8a4064192836301d62dec35e86bb0a461b5c36c82f50142066c00783c881430d8c0b985cd07d500b61b180eb0ee215bc0db86ba805303ac01483670f7a041406a40298d8a40641928363079e1b4436c80d70dae13d415682f50026041406680a104ce116c31d884f02be121c01681eb155a283c6f18013020a0904024861304120f240ab8aa7060e0edc01f84c311a200a45b340d7808e0bd2066c2bb080a164c39e4017802e03260f98ef2802f004c00b86b91cce006406440179bc6005c064c5311aa1030678388bd0ae207cc2ff87731dfd02ce21d805e815b1e2c781408b81820d540a5803280bf07cc26b84a300be378c3ec807d1e0e022c02c880b0d9a0dec40f836502f208fc1dd801706de2b1c6a8408b80be378c7728f070bfe3bfc0d38f0080bf1f6420d808b00be399a045c08b0bfe3bfc332805300fa0fc425981b3105e05c406c408b8cca022a02fcefb00be3a6400c8d510c0e3af4301808b84a23c0c03e8fb31b5a10ec029882f1e0e036406683d1036a0d7454c816e80bf01f4369843b043a00646d68fb31aa100ee07f803780be00ec01b8079808e3ba201bc03b03ea01e402f8037022a3baa01bc03b006e07d4056805f02da1a8c274808b0d1e0a0426580e90fe1022e01d8037086e02b403c805f0cca03b40d68137199614ec21087c30e52043c281885b08b60c5c134808b1b56353410a82350191022e01d807900be00d4789403b89d21c7c01b843703ea05b4274803b008e09bc0768efb01663a6201dc037086e07d4056807900be05b435184e901ae004401d846308ba1bc4179803101d2022c1a185c70b920c3c0598efb05f22c745038b2302921a944c385a5164102ce2a780b281af01e406b81070e4e3b92083c0d7006e07d4056807902da1a8c07485050a06332c37f81070af212ac5738de881af00dc0fa80ad02da1a8c06b80e90a0a140c66586ff020e15e425586e303a1035e0b6834104aa035c69581f71a21035e0fe82d110ba00646d14037815a13a41fe85290ed216f429d8745001a00441bf86c703ea01e402f816d0a1e1034288859709622d4c33f8685006200dc30a82cf05da2e041e886450616048c0ce812901ae3bec7778ee3035636aa094c5ed0686238a087c7271dd102b60b686a3034a02b2059c691147902b660480ed02da13a439a80b3086e14ec074805f015a00c408787fd147a1f2433487e6822b00d478a410f816605b435184e90e6a16540e4810f0c1e1542087cc0901da13a425c80ad00621cd421b805f02da199477d8a3d0f92142c13640ad82da1a8c2748735008e3bec05682cf0d0a0dd436040ad89d21cd421b8047181203b402f811502d901e602f816d0d4613a405681f500f2072460480b30e6a03b40258279154215fc0a181e680f3043c056805f02da1a8c27480790252177c2f185bd09960f5c0258279154215fc23681438f4220fa03cc16d0d4614a428180790d1d04a60878129015a05b435186f50a1e13141b880e90226116c24f8ccb04de079c25581b91bc63bec1208dad1dfe08e46a841298bd2107c37f410f815a017c27486c7037902b60568143025213a407484c90a061414023805f02da1a8c37a84b106e21544206869b07fa2ad408740ad828603a40fa812909d2132428286f5008e118c02f80ad16a6043e342810f05d9050e274871f0e4d04867a686e91ea101e602f84e901da12c44318bd3199613242de850f0be214a41fe807911a5045677486a11d31043e1c68385045902b60b686a30d1e02b42ab8768815b0a042d0849a80e71b740c1405f89d230bc077846300be0b94190853b06f20acc0b686a30dea02b42f485d10a56140c1fe867f086e1afc1e081a5042604d40c28115066e03cc21087c900e61ab2079cefb006a3c82056c27b00be0b842748c2f0a760de42de80ef04de118c056816d0d46143c0a181a505263364079876302460cdc0ce816b038a2ddc018838104f209f40a987510e52006c4018d111f76) (q (ReplayFast.packedGroup 6 0x10c01f8ebd001200fc001803b02061e340d88d508097010c01d803f000a12cc00481031d86012c6ac817f03620ba4024404b807e0024081883a808700ec01f80050966002478380430c123bec1c48776808700fc069403b807e001403e8ef2803b0024010801d1dd1001601f804300960074774803b1d7a03b474c80050006327c0428ee4810f00dc6c34085867e002400187d10032083c6a8403b84a23bfc01d8ef28097181c0254083808e3bf2025c043009600fc779404b806e00fc03f40439dfa00fe0108009807e03a400480431eba012c0238009007e03a4026c6071da5010e004803f01d23bf401f80e9008600240238ed30c120652021c009007e03a4021804d009700fc07480091df9010e004803f01d23bf4004803f01d200747a48009007e03940ed8031008628540328009007e03a47c882d10d4210dc0a087b08087002401f80e91ef900f605d85770569002603e803f01d200f4021804b0106011c042828f1d9205d47ad82c7003e1ea46dd8009062502160418047009601f401e8043003a07fc01f80851c4202b4724408580e20214168860104061fdc4018f7f012636f2041c04b007a00740ff807d00860cfc0018efb1de638ac2a5876b02220b4475e404b807a00740ff807d00860cfc01f80e90006001402580470ece3bcc71585530b52182477f80831b5a08dc5cd8fb90a760a12041c07d008e3bcc0028c7a809701f401f80e900963af4779860901a5012e03e803d008600740ff803f01d2012c1478e210c121fca025c07d01d2012c76482d10c02007c10188b11ebe1ea41898dbb0462036a025c0e90c1209e41688601040622c43b7801b1b8208c44338d82808700fc07280e9008500f603e803f01ca03a401e80439d4e3a640238e950086182464b4043807e03940418e98807b01f401f80e9003a010c79e8f1719860a3c779804702ea3b242a68343007a0b440ef879b0f2e134426985a91f9620d443586af0d5a36ec35f804b1eb6007c350823b17960eac24681ca809701f40238ec905e21262021c03f01d2007400180050086182402580471dd23b94715898f129608c4123823f03a610dc2278dad1f721cb42858cd110d63c1c043825f05be0dc4610820c810f252c227800503a6263c11f8245008e000c6f1808715ce06241b885651636056c1b7833704163edc781404b807e03a4021860904f2034c13c801d007e03a40218609091600fc07480430c1202ac2a6804a81570054055404b807e03a402186090fe60d0c30482d1007a14fc3cd84cf0b521e045cd8252808700fc07280e9000a010c0258ed11df604747908e4900ca0b441e58f870bda0d0c3cd85a9173636f434a81d68097010c0258279010b0074032801b010a030c7a94085815a152c04282d1022102b60328e5507121132042c0650686169c39b404b803a3af40258ee4808700740018005008e3bec7748ee51c56327c77f81230f36010c0f782cf05720cdc1164043808e08c41238dad087a3ee42d58620807f010c01f4069808e3bea021ce67008e399402186051d02011c73280650e4e3a34744803707123a0a014c029003a00dc07840438086011c7334043807e010c74286011cc9010e00180050c120494642403f9cf2399c0238542803b039c021806900fa1c2c01f808500d2010c00e80e7056604742d38726807f00fc00e80e701de18243d94085807e076c256406981ce03bc00e8e82807f00fc0238043803a039c733403f803a039c732401d80420514010801d00fa00fc02180eb01de3a5c30480308087008403e80ef00863bec3048ef28087008403e8ef30032054201fc02104d6007601f801d154202bc00187ad003a00146668361030e25a201fc0211e0618142fe8be5003b050c772814301d63a640a581470286039c0778e671c560074783854d02ae3bec30482d902a63bfa00ec1431c56039c733814b028e03ac0778003003a18240168efb1b5a064c2a5821d02fa010c0348085007e03ac07780031fde15d2034c003029603bc20581431c56039c7338147000a178403485c30b7a031405f82a5044a0a0c09f83b5021901a6034828d0f16058c01fc03f138901a678185c109b226fa021cefb081611cc3e380f70b7e090c056401d828638ac0738e670296051c07580ef0006001477f801d0a76152c77d82d9086a10cc6d68193086e113c0be82371f72087400c872d0aa621bc2408d5109fe1e140428223082624f426785330086053407e810b129100760a18eff01de38ac0738e670296051c0758003000a17f478180691b5a064c0be8237003a05246f18efb01a2037c22b8263080a25ac1ff8ce70aca1242034c1430296051c16c8efb00d23c120abc1571dfe005c6d6883d058e1d4c28584c11d79055e0a48dad00323544004822882a736b40be823718b9052e0a3807d02863bca0a4c54b057e10f44b04147828605160778efc82870acc01a8544826f011c77941298a4a328a091cfcb0cea265c38a8ef2820f011c7808f05084e011c6d68aa11c56035c74c80590b620b6c7798d510c0600647818e67023e05ea06bc54f016103563ec8ef2802f00b477981f301aa005a05bc017005a3bcc03e804f106e02dc3378d5102f600640d183051ccd005e0168ef31dd21f640168ef30612109c5818efb1dca38ac16784d70c4e3a6400b8bdd1e0d) (ReplayFast.packedGroup 6 0x1c400e402b803a011c13c8097011a3254015809b007a0174040807388a216e202ecab70522217c2b382b4807b00ac04b808d012a017401e8bf30c51017602e801d002a1b6c0398130807b00ac02e801d012a197c01e808d0136025c023808107c21144664850707fa185434381c702520cbc05587e68103023404b8628807b007400a805d00560254040809b012e02342f485e1026201cc04c8c2b040209fc01e83db0d86323c1858687074e1f9a04cc01d002a01742f4813100e61f2c5c186390bd21a6404c8681003a011c19681c6813308f430e4095811a0074015809b00ba0054023809901f20fd42af812b0d32138c04a867f01461b0c0e3832d0a52080431b861c813300ac063865a811b00ac04d808d012621c432d4093811a00ac04d81c107b60f8c1e9801d00ba0054054813505c203dc086809306561b6c341813109de07c40ae809881270f6c1f18259065a024a054c65b011b00ac063873b011a18143f4801c812f181c04b802b018e026c00e865b0a6a1c2a04bc08b0056026c04b80a91ec2007439d873281530174168801d002a02a439d8b830a7602cc17d801b056e1e543cd80cb0b5219d43d884bd1a22362c27e886b1a6e02e469f40b38e760ccc00e40a99eca007417d82b70f2a1e6c40e85a91eba007417d82b302ea36ec13a8a3b10d639e427c83291d4d026e0158607003a02a46f9873b0a8102062f5844b026100ae040801d008e02cc05b80db0136126401540b79b06180419c40b3803a011c13486011bfe02a600f801c81331a7c30e408b803a022c02387f30619022e045801d008e0c3430380990e76391a04cc0811a55022e724806d1c96394c00e8047061a393c04585490c0e09dc7238dcb00aa03a4226408b803a019472a406d80da007402385fb0619020600d801c80fb0034226406d806e0074023864f0619016600980328053042c1e983e307b600fc17080f7021a0cdc19586bf0d06133c59e401d80da3bfc00e86fc800f004c003401d80da3bfc04c8ef300fa3bf4715801d1df6004c3668dad087a00a474c8059000d01b604c8ef3011601f400e8081086e01b41be8ba7037901b60408437003a3bec04c8ef300fa3bf4783806d0002015420284cf00961caa036c081086e026477983971d7a01f400e806d02b23c1c715802d1b5a3a640be8efb1dfa152c0458937000e00346a880430032399c05485a313361d4c3cb8b0b1dd208841c040a981323bcc003800d1aa20064733804300da3a640458337068608b41178ee9049a0884558406d813201b4779409f800e00346a880430032045c73340819c560264779802d1b5a01f477e80291d3201b62d88135037900a600e8efb0a9605f431080290f861f2411887290a1601b45cd814f066e027c0408de2813338ac045807d1dfa007477d85ff1dfe02dc6d6843b011f02cc3698e988117007477d8f03015236b43018ef3011e10f477f808b003a3bec03e8efd1e0602a46d686031de6023c21e8eff1d32152c715807f0baa215475e408f80fa3bf4781808f09b238aa047c01d1df601f477e87171d323c0c04c8f030c063bcc045c5b1025901f603e80370116378c573807f00ce3af2045c07d006e3c0c02a8007002604b203ec07d1bc6022405a8ebd094a2b9a044c2511de501f677982511de6007404480eb1dd2070c75e842700fa07ca044cef301120cdc2fa87d881133bcc783801d1df6041c3ec4085811e021200ec089003a3bfa044c0890bfa17fc78180371de5000e001808a821b000c10d410b800606fa081c0030fd900be001802e81f3000c2bd40f780060e0a078c003096903be00181cc81db000c12e40eb800609c2074c0030225039e001840e81cb000c33540e38006140206fc0030f21036e00184068067000c01940d180062e12062c0030ec9030e001891c817f000c54b40bd80063eca05dc003059502be00186e0815b000c18e40ab8006049a051c0030991027600184cc800f000c003409380060b22042c00302ed007600e8093013a3bb40428ebf0c0a181c781808d1de9024e049860702123bca04ec1c30125025600184e30d0614ac26440938372021602e83c7010a022404980950191024e02e8249045a08ac21781ce8113007477e4085800601741e3801d0afa3bd405e81f2803b02147748003011206e43028f030c02181c259805d0cd604d47838ca9066e3bcc046801d1d3636bc7868e2f0a9a02c4787408d800604d402e866b08a22e0c09885eb0b261b6c09e8b53037d0226001805d012619ac04486031e060b9c16580af0492023411581ed184502260448ef28127021477440898006017410240858006021422080131de6000c04284410016354400c8e6700ba38ac2808dad15ce378c25985ff1dfe180c78180bd023e3c1c4288e98810b070c0dc407d806e028a027c0550111012e1208de28093013c34a4043803605ea020c01f013900fe0018b4e8077000c39f40298e86108200ec78108a61614098400998be038a002c05f1d31000e004803f0eee001401f8ebd00fe000c01d803f0012040c01480d2800b000c01d800509660024081804909262b8429882610081000e01d803f000a12cc0218003003a3af40248d50803b00fc715803f00063c0c025803b003a00142598009025e136407c87190fae17f48028eff0c123bea001c0090032)))) (q (q (ReplayFast.packedGroup 6 0x11c03b803d011600dc09c803105a200fc3cd86cf066500fe00e867508de1b8c39384f9009d00de010803d003a00a4045802b00ca00dc03b80471ea63d347a385491ea2048417f82771cea37b401d805501d236e4036811704fe00c40ac893707b205f44e74037803a00a4023803704d2015404c4037803a0acc03b8601006e01c47cb802b1efe3e4c2a482771bfe006c026403780420074014860500ee00dc049803f1f423e0c1c487e8807f008400e809300ee00dc09a83cb01020f4c1f183db05c200fc34d8221021a0cdc34186bf099e2cf41934081804200740148093026a011c018807702161fdc085801d0b4e1b8a03bc021003a00a400d8d8101360fda038c04702c100a6048802905660202014c021003a011c764849902ea3d7479e865b026a3a9c2a6802903b101be077839280a307940f9404d804200d40288f2300a2013403780210f6101be010805501d23d72026c021008e0132028c05100e201bc03b8f5b00aa03a46bf407780de01440388055008e01dc0748f3d1d9205d42a484990c0a00a47b1407780a201c402a8077008e35ac6a38d8b0a9218146c380290c4901de02380e500ca3b1a038c071006a011c4fa4071806a2fa407980351e2e0e240b4405180a201c403b4087866e0b3c05d40779aa201d605f800b0fb101c60288047006a00ac4fa405180ae014401a807101d200ac5f4407180a200d40158f1680a3014406d8ef280a3353c02b8d4d00a235143028f030c02354c49f845100e633241fe82910c161b6c5f9405180ae0f1c02c805080bb36f405e8d7e8073062c783403781d607ea010c021007200dc023805c806f00dc0108088807300e4023802100bb025413c4039804203fc77f402180e2011c02e802103223b1403a8037007101d6038804700ba00840c8829680e3017477280a11e0e00847828f01022a38ac038806902120c2440880a91b5a3a641a280b10a7619f4000803303e501c601081151e023c1402e8ee501423c1c03a8de300e203146d64071804201c405481151c56028478386031e06206c17380df1aa21d5c1d68019066e399c29381991d32095c00140719e0a0174772802101423c1c78080751bc60454009853101a2102c1cf8d5109ca0dc400c81bb1ccd00e630380a8804301c40238f0500ba3b9404b80a11e0e0d0401c8ef30042180c78181af1e0201dc04e8505010e378c273874b00d211cc1e6842c810f025c0108071008e00e477986031e0601dc04e85051e02028471581af1e0a01747728f07068203840958dad09b63bec06b8e9880ef01c402380391de6180c7818f01012e00840d78f0500ba3b940508f07068214ec0b38bc1107205947e58de301c202cc6d68c051df501c601c805d043e01c404b80a10c0e3af476e8edb05f6227c1398ed680e301c401c80a11ece36ec7648ef3031a3d92038c03900c301840388ef3010e02f400d80ec80e3065c05e860710fd00e6038803700ba029401b807103b601dc04b80c10072028402e80b70a320d042c586a8816f00dc42e860518be371203bc071006e1e8c03f407180ee01c42988ebc80ef028402e8109012e01dc77d8ebd1e0e3b94715802d1aa2004c1fd8dad0b5220f402190091d31028605b827900ca030405040b78142004c08c80a10026011c77484190041028605c80c3008e032c03081f30172031c36882e7016e037c3ab80f117fe0d5c12b80a0819702e4063804701963c0c0818dac8197180c06140c7818e030c05c80470c06083c0bf8f030fea009c27180f50ac2197420b861c818f031c06180b9008e07ca063c0c70042043a063c02709c61b4407380b9069e117c05b80f1097e02842d9805f00ba055435b83b10f1d030e09b80b98172019406a40b99d92181c13c40b78ad603c2059c55f0255010600580be804302dc059802101723af40618e99008200643a69008818700646a8833f1e0a0bf414340b9819a008601080b681670174772805d008e3b1430280b31e5102de02e8e6d1cce011c73280651d1a385407d82731d0d02ce30380371e2d02a602e8f1703223bca051c34b1da1010602083351bc5025e02e808d83fe3c4a043c1d91de501b602a822b045e28dc067836b01b90176048805d007a0074302801b010e1ea202ec03d0c0e017401e801d003e1814701809b1ec5017603682b3006e0234048805d1ec10246303803c811b00dc00e803d0c0e05d2036c0a9007a025405986070146025c20d801d008e04d4018854f00da00dc73c8f651ec2088405b406d812e02cc00e8047083600f404a81350062153c30280651f3e196c7cd824f04ee01b46e2809101ae023408d40b7823609dc04840b3807a181c302801d00ca3e8401b8174815300f405480370c5102a664a803c8147008400e409b801a02b204cc0e90e01025e00e804700563b4430286071f0600dc7ad4095853a00dc24c408d866e00fa040c03d0c0e3d8400e803d00ca00ac04580470102181c79e8f5b1ece0b447b282ff05f6006c4e586cf003e39e46b984f90f3637cc05e85a9065236ec4358030810300f43038f3d003a00f43038175007a181c7ae805d807a022c168801d0c0e00ac0238f6505f6006c374801f056e35cc6f987950f3602f440e858f1b761a4c27c80a30e16133c1948fd50061013e01581b3031e04cc06185f10bc204ec241804e807b) (ReplayFast.packedGroup 5 0x77200cc00f002e0194009801f0076381a00bc013000600ec134401380060182003c007001f000c75e86070c023bcc0168efe800f000c00a8ed1003e37ec01d834a800b36b400280151b79001601080031b5a369c0328dc91b7e00141c483a0800b000c3738da68007003c0238dad0042001400180471df63bf421d808f1c5500160238e2b0042011c002801d03fe3bcc02c8f0300263bf40018efb000e075474c854b0a12089c0438b9a800f011c0e880471de6003c0048044800b006401482b3000e007400180471df63bcc009876b000a005a014c019008e180c78180291e0e011c0018efb003221047154029808e000c77d82b3000e007402f828b1d3100660108082800f001c0238efe800f001c2ff8136800f001c02380031df5001e01080471dfa01e4009801d008e1dac74c80070026011c07786b90fc9005e010801d008e00e477e400f8042011c0078efd1de6005c128400f8042011c77e8003001e002c6bf803b03d1003e082801d008e3bfc00781ff00b203fa007c047003a003c3b580af1d31001e6f186231e01000e02380091dca00a40238e99000e07fc01782e701760d5402c8ef30836002c6a885ff1dfe000c12b80190332399a017c0471e0600a474c805b0bfa3bfc1e380c8805300840178029003a011c77e81ff1de603242ff803302060b9c77f80011b5a02ec5008e2b066e212c783402f804200a400e841b0016011c0098d5103fe016478185fd1dfe00ae1d480428053011c00480071dc9007600480471dc9001e20d800b008e076c0e8802100ae3af407180071aa2006477980c91cce17fc77f801d0e1e280401386d117222f3c1e780aa803b00847828e2b1b5a3bf4783834110a23c0474c81b3005e221465d40158016011c0068701003600546c586011b0636240c68d110c0e32946b9400d801600245f4400b801a00740148efb1de6065c004800b00a20232005c0091dca181c75e800b0532083c3e8833706820cfc7838e9900b615c404289cc805300740238269001a078200ec00d00120074079804101aa00d410f401d801a007477d80751de500760068009008e087c02380bd001a007400a827900471b9c0048607192207dc723401d808e028a006c0230012003400e80bf00ba03bc0798f2100d200c4768820305a2392200ec067003a09a423880d2803b050422887f71df5002600e80290056002400d8d7f001a02b43fb4009805201dc00483890052002400e802b008e01dc01e80650b4e00c416a806f0bba381a004c03d003a019439b801d005200dc01f800900920e82004c03f006e00740148009074100fe01e86010f6e007201bc01d0056)) (q (ReplayFast.packedGroup 3 0x3410c400f8006003475e807f001a38ac0108003001a3af4003800500123b941198efd001e3bfc02f802701b23a64267833702fa01ec3c285530b1e16a403580fd173600942a5800b1aa1003e00186fd001b00340018278801b0034005801510050036003800d006a003c0328022801f00840038005001a08cc01a8065001e3e4442c8e4a801f000c0038005001a006c00f80650836003c703806f1b15003e01a8233196e0074168807c801b00840048f2302d200343038f1707122fa2003c0130012001c00780170c023c9462f8be8800f008400780170026004400380350032007c00e8dfd017a1ec200ec3410202) (q (ReplayFast.packedGroup 2 0x2c029809e80170084006800300123b9475e80011dfa003c7838007000a106c2a482331bc6012c0b280a68003000c0068ebd01a600340018efb1c56004475e800f1e0e00247728007000a004c0008b83127e14ec0318e990aba002c6f180730521002e0058ae680270084006800b1aa200ac77d40118006) (ReplayFast.packedGroup 1 0x1800d1d7a02d40108003001200347728ebd000e00140078f071c56000420d82c70062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34296 : (runProg 6 (evenMask 217) (s34296,get4 s34296 0) p34296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h74 h115 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s34296 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z5240,Z997,Z997⟩,⟨(R (R Z1761 u97 97) u114 114),Z6084,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7141 u35 35) u99 99) u119 119),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z286,Z4766,Z286,Z286⟩,⟨(R Z1195 u83 83),Z5407,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2018,(R Z6388 u119 119),Z2018,Z2018⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7362 u35 35) u99 99),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4929,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨(R Z2214 u35 35),(R Z6692 u119 119),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3264,(R (R (R (R Z7601 u35 35) u83 83) u99 99) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z678,Z5122,Z678,Z678⟩,⟨(R u32 Z1534 32),Z5807,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R (R Z6849 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3521,(R (R (R Z7772 u35 35) u99 99) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3855,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1071,Z5273,Z1071,Z1071⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6168,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R (R (R Z7206 u35 35) u74 74) u99 99),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z308,Z4812,Z308,Z308⟩,⟨(R u96 Z1229 96),Z5463,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z6456,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3101 u123 123),(R (R Z7425 u35 35) u99 99),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z557,Z5017,Z557,Z557⟩,⟨(R u32 Z1431 32),Z5661,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6740,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,(R (R Z7652 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z736,Z5146,Z736,Z736⟩,⟨(R u32 Z1577 32),Z5842,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R Z6910 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3566,(R (R Z7795 u35 35) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3875,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1124,Z5308,Z1124,Z1124⟩,⟨Z1943,(R Z6244 u83 83),Z1943,Z1943⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7239 u35 35) u74 74) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z4861,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1286,Z5525,Z1286,Z1286⟩,⟨Z2113,(R (R Z6534 u35 35) u99 99),Z2113,Z2113⟩,⟨Z3163,(R (R Z7497 u83 83) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z616,Z5062,Z616,Z616⟩,⟨Z1484,Z5704,Z1484,Z1484⟩,⟨Z2306,(R Z6789 u119 119),Z2306,Z2306⟩,⟨Z3415,Z7692,Z3415,Z3415⟩⟩,⟨⟨Z772,Z5174,Z772,Z772⟩,⟨(R u32 Z1629 32),Z5874,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R (R Z7004 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3660⟩⟩,⟨⟨⟨Z247,Z4741,Z247,Z247⟩,⟨Z1143,Z5374,Z1143,Z1143⟩,⟨Z1967,Z6324,Z1967,Z1967⟩,⟨(R u116 Z2885 116),(R (R Z7298 u35 35) u99 99),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z404,Z4899,Z404,Z404⟩,⟨Z1337,Z5558,Z1337,Z1337⟩,⟨Z2164,(R (R Z6598 u35 35) u99 99),Z2164,Z2164⟩,⟨Z3207,(R Z7557 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z653,Z5083,Z653,Z653⟩,⟨Z1510,Z5749,Z1510,Z1510⟩,⟨Z2333,Z6822,Z2333,Z2333⟩,⟨Z3455,(R (R (R Z7737 u35 35) u99 99) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z920,Z5202,Z920,Z920⟩,⟨(R u96 Z1651 96),Z6032,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z7096 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z5248,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6100,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 (R u115 Z2659 115) 116),Z7153,(R u116 (R u115 Z2659 115) 116),(R u116 (R u115 Z2659 115) 116)⟩⟩,⟨⟨Z290,Z4774,Z290,Z290⟩,⟨(R (R Z1199 u83 83) u119 119),Z5420,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R (R Z6413 u35 35) u83 83) u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3005,(R (R Z7367 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u3 Z520 3),Z4946,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R Z1407 u83 83),Z5591,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2237 u99 99),(R Z6704 u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7614 u83 83) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z688,Z5128,Z688,Z688⟩,⟨(R u96 Z1548 96),Z5815,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6854 u35 35) u99 99) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3527,(R (R Z7777 u35 35) u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R (R Z1090 u81 81) u117 117),Z5285,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1906,(R Z6192 u74 74),Z1906,Z1906⟩,⟨Z2749,(R (R Z7217 u74 74) u83 83),Z2749,Z2749⟩⟩,⟨⟨(R u3 Z319 3),Z4819,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1238 96),Z5483,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6476,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,Z7445,Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z5032,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z5679,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6754 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3372,(R (R Z7657 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z741,Z5151,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5852,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R Z6959 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3879,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1128,Z5328,Z1128,Z1128⟩,⟨Z1951,Z6276,Z1951,Z1951⟩,⟨Z2796,(R (R (R Z7257 u35 35) u74 74) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z354,Z4866,Z354,Z354⟩,⟨(R (R Z1304 u81 81) u121 121),Z5533,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6544,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3180,(R (R Z7522 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨Z1498,Z5720,Z1498,Z1498⟩,⟨Z2312,Z6801,Z2312,Z2312⟩,⟨Z3433,(R (R Z7698 u35 35) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z777,Z5183,Z777,Z777⟩,⟨(R u32 Z1638 32),Z5972,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),(R (R Z7008 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3666⟩⟩,⟨⟨⟨Z267,Z4747,Z267,Z267⟩,⟨Z1147,Z5389,Z1147,Z1147⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨Z2958,(R Z7331 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z447 65),Z4903,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5564,Z1348,Z1348⟩,⟨Z2170,Z6620,Z2170,Z2170⟩,⟨Z3222,(R (R (R Z7579 u35 35) u83 83) u99 99),Z3222,Z3222⟩⟩,⟨⟨Z659,Z5091,Z659,Z659⟩,⟨Z1514,Z5764,Z1514,Z1514⟩,⟨Z2337,Z6829,Z2337,Z2337⟩,⟨Z3465,Z7741,Z3465,Z3465⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5208,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z6044,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R (R Z7109 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1035 116),Z5259,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1858 116),Z6124,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u115 Z2663 115) 116),(R (R Z7175 u74 74) u83 83),(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩⟩,⟨⟨Z294,Z4783,Z294,Z294⟩,⟨(R u32 Z1206 32),Z5427,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R Z6420 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7375 u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z539,Z4975,Z539,Z539⟩,⟨(R (R Z1411 u83 83) u123 123),Z5631,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z6722 u35 35) u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7627 u83 83) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z706,Z5134,Z706,Z706⟩,⟨(R u96 Z1558 96),Z5828,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6862,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3543,(R (R Z7781 u35 35) u99 99),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6202 u74 74),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u50 Z2753 50),(R (R Z7224 u74 74) u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z334,Z4837,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5501,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R (R Z6498 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3141,(R (R Z7454 u35 35) u99 99),Z3141,Z3141⟩⟩,⟨⟨Z588,Z5052,Z588,Z588⟩,⟨(R u96 Z1452 96),Z5686,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z6760 u74 74) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3380,Z7662,Z3380,Z3380⟩⟩,⟨⟨Z749,Z5160,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5861,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R (R Z6973 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,Z5339,Z1133,Z1133⟩,⟨Z1956,Z6296,Z1956,Z1956⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7262 u35 35) u74 74) u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z366,Z4877,Z366,Z366⟩,⟨Z1315,Z5538,Z1315,Z1315⟩,⟨Z2140,(R (R Z6572 u35 35) u99 99),Z2140,Z2140⟩,⟨Z3189,(R (R Z7531 u35 35) u99 99),Z3189,Z3189⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5071,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1502,Z5730,Z1502,Z1502⟩,⟨Z2318,(R (R (R Z6809 u35 35) u83 83) u99 99),Z2318,Z2318⟩,⟨Z3441,(R (R (R Z7703 u35 35) u99 99) u123 123),Z3441,Z3441⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5188,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5992,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z7050 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4754,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1160,Z5395,Z1160,Z1160⟩,⟨Z1976,Z6356,Z1976,Z1976⟩,⟨Z2962,Z7336,Z2962,Z2962⟩⟩,⟨⟨(R Z455 u74 74),Z4914,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),Z5570,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),(R Z6640 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3234,(R (R Z7584 u83 83) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z666,Z5102,Z666,Z666⟩,⟨Z1518,Z5775,Z1518,Z1518⟩,⟨Z2341,Z6836,Z2341,Z2341⟩,⟨Z3503,Z7749,Z3503,Z3503⟩⟩,⟨⟨Z941,Z5223,Z941,Z941⟩,⟨Z1712,Z6056,Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z7125,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3831,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5265,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u99 99),Z6152,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2673 116),(R Z7191 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z298,Z4795,Z298,Z298⟩,⟨(R u32 Z1216 32),Z5455,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z6440 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3092 116),(R (R (R Z7414 u35 35) u83 83) u99 99),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z545,Z5000,Z545,Z545⟩,⟨(R u32 Z1420 32),Z5652,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z6731 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,Z7644,Z3326,Z3326⟩⟩,⟨⟨Z721,Z5141,Z721,Z721⟩,⟨Z1572,Z5834,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6875,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3559,(R (R Z7790 u35 35) u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z184,Z3871,Z184,Z184⟩,⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z1930,(R Z6224 u74 74),Z1930,Z1930⟩,⟨Z2776,(R Z7230 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z342,Z4848,Z342,Z342⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5508,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6520 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3155 u117 117),(R (R (R Z7459 u35 35) u99 99) u123 123),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z600,Z5058,Z600,Z600⟩,⟨Z1476,Z5692,Z1476,Z1476⟩,⟨(R u112 Z2287 112),Z6771,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,Z7679,Z3395,Z3395⟩⟩,⟨⟨Z767,Z5167,Z767,Z767⟩,⟨(R u96 Z1605 96),Z5869,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z6983 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,Z5359,Z1139,Z1139⟩,⟨Z1960,Z6312,Z1960,Z1960⟩,⟨(R Z2865 u52 52),(R Z7273 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z380,Z4883,Z380,Z380⟩,⟨Z1329,Z5543,Z1329,Z1329⟩,⟨Z2146,(R (R (R Z6588 u35 35) u99 99) u119 119),Z2146,Z2146⟩,⟨Z3193,(R (R Z7536 u35 35) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z648,Z5078,Z648,Z648⟩,⟨Z1506,Z5743,Z1506,Z1506⟩,⟨Z2328,(R Z6817 u83 83),Z2328,Z2328⟩,⟨Z3449,Z7724,Z3449,Z3449⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5196,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6014 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R (R Z7059 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3699⟩⟩,⟨⟨⟨Z282,Z4761,Z282,Z282⟩,⟨Z1168,Z5401,Z1168,Z1168⟩,⟨Z1993,(R (R Z6367 u35 35) u99 99),Z1993,Z1993⟩,⟨Z2985,(R (R Z7353 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z478,Z4919,Z478,Z478⟩,⟨Z1374,Z5576,Z1374,Z1374⟩,⟨Z2189,Z6680,Z2189,Z2189⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7594 u83 83),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z670,Z5111,Z670,Z670⟩,⟨(R u32 Z1523 32),Z5791,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,Z6843,Z2345,Z2345⟩,⟨Z3514,(R Z7759 u119 119),Z3514,Z3514⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5231,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1753,(R (R Z6066 u35 35) u99 99),Z1753,Z1753⟩,⟨(R u112 Z2485 112),Z7134,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z5242,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6088 u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7142 u35 35) u99 99),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z287,Z4767,Z287,Z287⟩,⟨(R (R Z1196 u83 83) u119 119),Z5413,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6392,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7363 u35 35) u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨Z1385,Z5584,Z1385,Z1385⟩,⟨Z2219,(R (R Z6696 u119 119) u123 123),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7602 u35 35) u83 83) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z679,Z5123,Z679,Z679⟩,⟨(R u32 Z1535 32),Z5810,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R (R Z6851 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3522,(R (R Z7773 u35 35) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3856,Z141,Z141⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6172 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2746 50),(R Z7208 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z309,Z4816,Z309,Z309⟩,⟨(R u96 Z1232 96),Z5473,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z6460 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨(R Z559 u67 67),Z5019,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1432 32),Z5662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6741,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R (R Z7653 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z737,Z5147,Z737,Z737⟩,⟨(R u32 Z1578 32),Z5848,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z6923 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3572,(R (R (R Z7796 u35 35) u99 99) u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3876,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1125,Z5309,Z1125,Z1125⟩,⟨Z1946,Z6252,Z1946,Z1946⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7241 u74 74),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z351 u67 67),Z4862,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1292,Z5526,Z1292,Z1292⟩,⟨Z2116,(R (R Z6535 u35 35) u99 99),Z2116,Z2116⟩,⟨Z3165,(R Z7500 u83 83),Z3165,Z3165⟩⟩,⟨⟨(R Z617 u74 74),Z5064,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1485,Z5706,Z1485,Z1485⟩,⟨Z2308,Z6792,Z2308,Z2308⟩,⟨Z3417,(R Z7693 u119 119),Z3417,Z3417⟩⟩,⟨⟨Z773,Z5177,Z773,Z773⟩,⟨(R u32 Z1630 32),Z5934,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7005 u35 35) u99 99) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3661⟩⟩,⟨⟨⟨Z261,Z4743,Z261,Z261⟩,⟨Z1144,Z5376,Z1144,Z1144⟩,⟨Z1968,Z6332,Z1968,Z1968⟩,⟨(R Z2890 u119 119),(R Z7303 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z405,Z4900,Z405,Z405⟩,⟨Z1338,Z5559,Z1338,Z1338⟩,⟨Z2165,(R (R Z6600 u35 35) u99 99),Z2165,Z2165⟩,⟨Z3208,(R Z7567 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z654,Z5086,Z654,Z654⟩,⟨Z1511,Z5752,Z1511,Z1511⟩,⟨Z2334,Z6824,Z2334,Z2334⟩,⟨Z3456,(R (R Z7738 u35 35) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨(R u96 Z1652 96),(R Z6034 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7098 u35 35) u83 83) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5251,Z1029,Z1029⟩,⟨(R Z1844 u52 52),Z6108,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u115 Z2660 115) 116),Z7155,(R u116 (R u115 Z2660 115) 116),(R u116 (R u115 Z2660 115) 116)⟩⟩,⟨⟨Z291,Z4775,Z291,Z291⟩,⟨(R (R Z1200 u83 83) u119 119),Z5422,(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,⟨Z2030,(R (R (R Z6414 u35 35) u83 83) u99 99),Z2030,Z2030⟩,⟨Z3006,(R (R (R Z7368 u35 35) u99 99) u123 123),Z3006,Z3006⟩⟩,⟨⟨(R u3 Z521 3),Z4948,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R (R Z1408 u83 83) u123 123),Z5597,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2238 u123 123),Z6706,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7615 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z694,Z5129,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5816,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z6855 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3528,(R (R (R Z7778 u35 35) u99 99) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R (R Z1091 u81 81) u117 117),Z5287,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1912,(R Z6196 u74 74),Z1912,Z1912⟩,⟨Z2750,(R (R (R (R Z7218 u35 35) u74 74) u83 83) u99 99),Z2750,Z2750⟩⟩,⟨⟨Z320,Z4822,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5484,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z6480 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3121,Z7446,Z3121,Z3121⟩⟩,⟨⟨(R Z564 u67 67),Z5043,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1446 96),Z5680,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6755 u35 35) u74 74) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3375,(R (R (R Z7658 u35 35) u99 99) u123 123),Z3375,Z3375⟩⟩,⟨⟨Z746,Z5153,Z746,Z746⟩,⟨(R u32 Z1582 32),Z5856,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z6960 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5330,Z1129,Z1129⟩,⟨Z1953,(R Z6280 u119 119),Z1953,Z1953⟩,⟨Z2797,(R (R (R Z7258 u35 35) u74 74) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z356,Z4868,Z356,Z356⟩,⟨(R (R Z1305 u81 81) u121 121),Z5534,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6552,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3181,Z7524,Z3181,Z3181⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨Z1499,Z5723,Z1499,Z1499⟩,⟨Z2313,(R Z6802 u119 119),Z2313,Z2313⟩,⟨Z3434,(R (R Z7700 u35 35) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5184,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5974,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4749,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1148,Z5390,Z1148,Z1148⟩,⟨Z1973,(R Z6344 u123 123),Z1973,Z1973⟩,⟨Z2959,Z7333,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z449 65),Z4904,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,Z5565,Z1351,Z1351⟩,⟨Z2176,(R Z6624 u123 123),Z2176,Z2176⟩,⟨Z3223,(R Z7580 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z660,Z5097,Z660,Z660⟩,⟨Z1515,Z5766,Z1515,Z1515⟩,⟨Z2338,(R (R Z6830 u35 35) u99 99),Z2338,Z2338⟩,⟨Z3467,Z7743,Z3467,Z3467⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5211,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z6046,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z7115,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u83 83),Z5261,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1859,(R (R Z6134 u35 35) u99 99),Z1859,Z1859⟩,⟨(R u116 (R u115 Z2664 115) 116),(R Z7178 u74 74),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨(R u32 Z1209 32),Z5429,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R Z6432 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7389,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4977,Z541,Z541⟩,⟨(R (R Z1412 u83 83) u123 123),Z5637,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u48 Z2243 48),Z6723,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R (R Z7634 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z718 u74 74),Z5136,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1559 96),Z5830,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6864,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3553,(R (R (R Z7787 u35 35) u99 99) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z1101,Z5294,Z1101,Z1101⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6208 u74 74),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2754,(R (R (R Z7225 u74 74) u83 83) u123 123),Z2754,Z2754⟩⟩,⟨⟨Z335,Z4839,Z335,Z335⟩,⟨Z1254,Z5502,Z1254,Z1254⟩,⟨Z2083,(R (R Z6500 u35 35) u99 99),Z2083,Z2083⟩,⟨Z3147,(R (R Z7456 u35 35) u99 99),Z3147,Z3147⟩⟩,⟨⟨Z590,Z5053,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5687,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6764,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3392,Z7664,Z3392,Z3392⟩⟩,⟨⟨Z761,Z5164,Z761,Z761⟩,⟨(R u96 Z1602 96),Z5862,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6974,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3884,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,Z5353,Z1134,Z1134⟩,⟨Z1957,(R Z6300 u83 83),Z1957,Z1957⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R (R Z7263 u35 35) u74 74) u99 99) u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4878,Z377,Z377⟩,⟨Z1316,Z5539,Z1316,Z1316⟩,⟨Z2143,(R (R Z6576 u35 35) u99 99),Z2143,Z2143⟩,⟨Z3190,(R (R Z7532 u35 35) u99 99),Z3190,Z3190⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5072,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1503,Z5731,Z1503,Z1503⟩,⟨Z2319,(R Z6813 u83 83),Z2319,Z2319⟩,⟨Z3445,(R (R Z7704 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5189,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),(R (R Z5994 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),(R (R Z7051 u74 74) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3677⟩⟩,⟨⟨⟨Z276,Z4757,Z276,Z276⟩,⟨Z1161,Z5396,Z1161,Z1161⟩,⟨Z1977,Z6360,Z1977,Z1977⟩,⟨(R u50 Z2963 50),Z7340,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z471,Z4915,Z471,Z471⟩,⟨(R Z1358 u74 74),Z5571,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2186 u74 74),Z6644,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3235,(R (R (R Z7588 u35 35) u83 83) u99 99),Z3235,Z3235⟩⟩,⟨⟨Z667,Z5107,Z667,Z667⟩,⟨(R u32 Z1520 32),Z5784,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,(R (R Z6839 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3509,(R Z7750 u119 119),Z3509,Z3509⟩⟩,⟨⟨(R u3 Z942 3),Z5225,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u50 Z1729 50),Z6060,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2482 112),(R (R Z7128 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3832,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5266,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1871,(R Z6154 u119 119),Z1871,Z1871⟩,⟨(R u116 Z2674 116),(R (R (R Z7193 u35 35) u74 74) u99 99),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z299,Z4797,Z299,Z299⟩,⟨(R u32 Z1218 32),Z5456,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3093 116),(R Z7418 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5655,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6735 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,Z7645,Z3328,Z3328⟩⟩,⟨⟨(R Z723 u74 74),Z5143,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5835,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6877,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3560,(R (R (R Z7791 u35 35) u99 99) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z185,Z3872,Z185,Z185⟩,⟨Z1119,Z5304,Z1119,Z1119⟩,⟨Z1931,(R Z6230 u74 74),Z1931,Z1931⟩,⟨Z2780,(R Z7231 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z346,Z4851,Z346,Z346⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5520,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6524,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7460 u35 35) u99 99),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z601,Z5059,Z601,Z601⟩,⟨Z1479,Z5697,Z1479,Z1479⟩,⟨Z2295,Z6774,Z2295,Z2295⟩,⟨Z3397,Z7686,Z3397,Z3397⟩⟩,⟨⟨Z768,Z5168,Z768,Z768⟩,⟨(R u96 Z1606 96),Z5870,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z6992 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1140,Z5361,Z1140,Z1140⟩,⟨Z1962,(R (R Z6314 u35 35) u99 99),Z1962,Z1962⟩,⟨(R Z2866 u52 52),(R (R Z7276 u74 74) u123 123),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z382,Z4885,Z382,Z382⟩,⟨Z1330,Z5547,Z1330,Z1330⟩,⟨Z2156,(R (R Z6592 u35 35) u99 99),Z2156,Z2156⟩,⟨Z3201,(R (R (R Z7537 u35 35) u99 99) u123 123),Z3201,Z3201⟩⟩,⟨⟨Z650,Z5080,Z650,Z650⟩,⟨Z1507,Z5744,Z1507,Z1507⟩,⟨Z2329,Z6819,Z2329,Z2329⟩,⟨Z3451,(R (R Z7733 u35 35) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨(R u96 Z1648 96),Z6020,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),(R (R Z7073 u35 35) u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3701⟩⟩,⟨⟨⟨Z283,Z4762,Z283,Z283⟩,⟨Z1173,Z5402,Z1173,Z1173⟩,⟨Z2001,(R (R Z6368 u35 35) u99 99),Z2001,Z2001⟩,⟨Z2988,Z7354,Z2988,Z2988⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4921,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1375,Z5577,Z1375,Z1375⟩,⟨Z2192,(R Z6684 u123 123),Z2192,Z2192⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R (R Z7597 u35 35) u83 83) u99 99),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z671,Z5113,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5792,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,(R Z6844 u119 119),Z2346,Z2346⟩,⟨Z3515,(R Z7763 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z989,Z5233,Z989,Z989⟩,⟨Z1756,(R (R Z6068 u35 35) u99 99),Z1756,Z1756⟩,⟨(R u112 Z2487 112),(R (R Z7137 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1015 u52 52),Z5246,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6092,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7143 u35 35) u99 99) u123 123),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z288,Z4768,Z288,Z288⟩,⟨(R (R Z1197 u83 83) u119 119),Z5414,(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,⟨(R Z2025 u99 99),(R Z6404 u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7365 u35 35) u99 99),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z518,Z4935,Z518,Z518⟩,⟨Z1389,Z5585,Z1389,Z1389⟩,⟨Z2228,(R Z6700 u119 119),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7603 u35 35) u83 83) u99 99) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z680,Z5126,Z680,Z680⟩,⟨(R u96 Z1546 96),Z5813,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6852 u35 35) u99 99) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3524,(R (R (R Z7774 u35 35) u99 99) u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3859,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1082,Z5280,Z1082,Z1082⟩,⟨Z1899,(R Z6176 u74 74),Z1899,Z1899⟩,⟨(R u50 Z2747 50),(R (R Z7211 u74 74) u119 119),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z310,Z4817,Z310,Z310⟩,⟨(R u96 Z1235 96),Z5477,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6464,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3108,(R (R Z7435 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R Z560 u67 67),Z5028,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1440 96),Z5670,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z6748 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R (R Z7655 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z739,Z5149,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5849,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z6937 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3575,Z7809,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3877,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1126,Z5311,Z1126,Z1126⟩,⟨Z1948,(R (R Z6258 u35 35) u99 99),Z1948,Z1948⟩,⟨(R Z2786 u114 114),(R (R Z7246 u74 74) u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z4863,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1301 u81 81),Z5528,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2122,(R (R Z6536 u35 35) u99 99),Z2122,Z2122⟩,⟨Z3177,(R (R Z7503 u35 35) u99 99),Z3177,Z3177⟩⟩,⟨⟨Z618,Z5065,Z618,Z618⟩,⟨Z1486,Z5707,Z1486,Z1486⟩,⟨Z2310,(R Z6793 u83 83),Z2310,Z2310⟩,⟨Z3418,Z7694,Z3418,Z3418⟩⟩,⟨⟨Z774,Z5178,Z774,Z774⟩,⟨(R u32 Z1633 32),Z5956,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R (R Z7006 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3663⟩⟩,⟨⟨⟨Z262,Z4744,Z262,Z262⟩,⟨Z1145,Z5378,Z1145,Z1145⟩,⟨Z1969,(R Z6334 u119 119),Z1969,Z1969⟩,⟨Z2946,(R (R Z7311 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),Z4901,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1340,Z5561,Z1340,Z1340⟩,⟨Z2167,Z6612,Z2167,Z2167⟩,⟨Z3210,(R (R (R Z7569 u35 35) u83 83) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z657,Z5087,Z657,Z657⟩,⟨Z1512,Z5760,Z1512,Z1512⟩,⟨Z2335,Z6826,Z2335,Z2335⟩,⟨Z3460,(R (R (R Z7739 u35 35) u99 99) u123 123),Z3460,Z3460⟩⟩,⟨⟨Z923,Z5204,Z923,Z923⟩,⟨(R u96 Z1653 96),(R Z6036 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z7102 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z5254,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1856 116),Z6112,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u115 Z2661 115) 116),Z7164,(R u116 (R u115 Z2661 115) 116),(R u116 (R u115 Z2661 115) 116)⟩⟩,⟨⟨Z292,Z4777,Z292,Z292⟩,⟨Z1201,Z5423,Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R (R (R Z6415 u35 35) u83 83) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R (R Z7369 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z522,Z4950,Z522,Z522⟩,⟨(R Z1409 u123 123),Z5603,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6712 u123 123),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7623 u83 83) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z5131,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5817,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z6856,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3531,(R (R Z7779 u35 35) u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R (R Z1093 u81 81) u117 117),Z5288,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6198 u35 35) u74 74) u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u50 Z2751 50),(R (R Z7220 u74 74) u83 83),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z328,Z4824,Z328,Z328⟩,⟨(R u96 Z1242 96),Z5487,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z6484,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7452,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z5045,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5683,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6756 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3376,(R (R Z7659 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z747,Z5155,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5858,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6962 u35 35) u83 83) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,Z5333,Z1130,Z1130⟩,⟨Z1954,Z6284,Z1954,Z1954⟩,⟨Z2807,(R (R (R Z7260 u35 35) u74 74) u99 99),Z2807,Z2807⟩⟩,⟨⟨Z359,Z4875,Z359,Z359⟩,⟨(R (R Z1306 u81 81) u121 121),Z5536,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6556 u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3182,(R Z7527 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨Z1500,Z5724,Z1500,Z1500⟩,⟨Z2314,(R Z6807 u83 83),Z2314,Z2314⟩,⟨Z3437,(R (R (R Z7701 u35 35) u99 99) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5185,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5976,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),(R Z7046 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4751,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1149,Z5391,Z1149,Z1149⟩,⟨Z1974,Z6348,Z1974,Z1974⟩,⟨(R u50 Z2960 50),(R (R Z7334 u35 35) u99 99),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u65 Z450 65),Z4909,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1354 u74 74),Z5566,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2179,Z6628,Z2179,Z2179⟩,⟨Z3225,(R Z7581 u83 83),Z3225,Z3225⟩⟩,⟨⟨Z664,Z5100,Z664,Z664⟩,⟨Z1516,Z5770,Z1516,Z1516⟩,⟨Z2339,Z6831,Z2339,Z2339⟩,⟨Z3488,Z7745,Z3488,Z3488⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5217,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z6048,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R (R Z7119 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3829,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1042,Z5263,Z1042,Z1042⟩,⟨(R u116 Z1860 116),(R (R Z6136 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2671 116),(R (R (R Z7179 u35 35) u74 74) u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z296,Z4791,Z296,Z296⟩,⟨(R u32 Z1210 32),Z5430,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R (R Z6434 u83 83) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,(R (R Z7402 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨Z542,Z4994,Z542,Z542⟩,⟨(R u32 Z1418 32),Z5649,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z6726,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,Z7635,Z3322,Z3322⟩⟩,⟨⟨(R Z719 u74 74),Z5137,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1560 96),Z5831,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6865 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3555,(R (R Z7788 u35 35) u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z181,Z3869,Z181,Z181⟩,⟨Z1102,Z5297,Z1102,Z1102⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6216 u74 74),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2774,(R Z7228 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z336,Z4842,Z336,Z336⟩,⟨(R (R Z1275 u9 9) u17 17),Z5505,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,Z6504,Z2084,Z2084⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7457 u35 35) u99 99) u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z591,Z5056,Z591,Z591⟩,⟨(R u96 Z1458 96),Z5689,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6769,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3393,Z7666,Z3393,Z3393⟩⟩,⟨⟨Z764,Z5165,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5865,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6977,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,Z5356,Z1137,Z1137⟩,⟨Z1958,Z6304,Z1958,Z1958⟩,⟨Z2840,(R (R (R Z7264 u35 35) u74 74) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z378,Z4879,Z378,Z378⟩,⟨Z1317,Z5540,Z1317,Z1317⟩,⟨Z2144,(R (R Z6582 u35 35) u99 99),Z2144,Z2144⟩,⟨Z3191,(R (R Z7534 u35 35) u99 99),Z3191,Z3191⟩⟩,⟨⟨Z645,Z5076,Z645,Z645⟩,⟨Z1504,Z5732,Z1504,Z1504⟩,⟨Z2326,(R Z6815 u83 83),Z2326,Z2326⟩,⟨Z3446,Z7705,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5192,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6004,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z7054,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3680⟩⟩,⟨⟨⟨Z277,Z4758,Z277,Z277⟩,⟨Z1164,Z5397,Z1164,Z1164⟩,⟨Z1980,Z6364,Z1980,Z1980⟩,⟨(R u50 Z2964 50),(R (R Z7344 u35 35) u99 99),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z472,Z4916,Z472,Z472⟩,⟨(R Z1359 u74 74),Z5574,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),(R Z6648 u123 123),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3236,(R Z7590 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z668,Z5108,Z668,Z668⟩,⟨(R u32 Z1521 32),Z5785,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z6840,Z2343,Z2343⟩,⟨Z3510,Z7751,Z3510,Z3510⟩⟩,⟨⟨(R u3 Z944 3),Z5227,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1749,Z6062,Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z7130,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3852,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5267,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1873,(R Z6156 u119 119),Z1873,Z1873⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7195 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z300,Z4798,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5459,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z6448 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3094,(R (R Z7419 u83 83) u119 119),Z3094,Z3094⟩⟩,⟨⟨Z550,Z5007,Z550,Z550⟩,⟨(R u32 Z1426 32),Z5658,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6738,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,Z7647,Z3331,Z3331⟩⟩,⟨⟨Z724,Z5144,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5836,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z6892 u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3561,(R (R (R (R Z7792 u35 35) u99 99) u119 119) u123 123),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,⟨Z1121,Z5305,Z1121,Z1121⟩,⟨Z1934,Z6236,Z1934,Z1934⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7235 u74 74),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4854,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1281,Z5521,Z1281,Z1281⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6528 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7492 u35 35) u83 83) u99 99),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z612 u74 74),Z5060,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1482,Z5701,Z1482,Z1482⟩,⟨Z2300,Z6778,Z2300,Z2300⟩,⟨Z3399,(R (R Z7688 u35 35) u99 99),Z3399,Z3399⟩⟩,⟨⟨Z770,Z5172,Z770,Z770⟩,⟨(R u96 Z1607 96),Z5871,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z7001 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,Z5362,Z1141,Z1141⟩,⟨Z1963,(R (R Z6316 u35 35) u99 99),Z1963,Z1963⟩,⟨(R u116 Z2878 116),(R Z7277 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z401,Z4887,Z401,Z401⟩,⟨Z1333,Z5549,Z1333,Z1333⟩,⟨Z2159,(R (R (R Z6594 u35 35) u99 99) u123 123),Z2159,Z2159⟩,⟨Z3202,(R (R Z7538 u35 35) u99 99),Z3202,Z3202⟩⟩,⟨⟨Z651,Z5081,Z651,Z651⟩,⟨Z1508,Z5745,Z1508,Z1508⟩,⟨Z2330,(R (R Z6820 u35 35) u99 99),Z2330,Z2330⟩,⟨Z3452,(R (R Z7734 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u50 Z901 50),Z5200,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1649 96),(R Z6022 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z7079,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3703⟩⟩,⟨⟨⟨Z284,Z4763,Z284,Z284⟩,⟨Z1177,Z5404,Z1177,Z1177⟩,⟨(R Z2002 u35 35),Z6372,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2991,Z7357,Z2991,Z2991⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4923,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1376,Z5580,Z1376,Z1376⟩,⟨Z2205,Z6688,Z2205,Z2205⟩,⟨(R Z3260 u123 123),(R (R (R Z7598 u35 35) u83 83) u99 99),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z676,Z5114,Z676,Z676⟩,⟨(R u32 Z1532 32),Z5794,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2347,Z6845,Z2347,Z2347⟩,⟨Z3517,(R (R Z7769 u35 35) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z992,Z5234,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u114 114),Z6072,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7138 u35 35) u99 99),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3822,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7144 u35 35) u99 99),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z289,Z4773,Z289,Z289⟩,⟨(R Z1198 u119 119),Z5417,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2027 u119 119),(R Z6408 u83 83),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2998 u114 114),(R (R (R Z7366 u35 35) u99 99) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z519,Z4940,Z519,Z519⟩,⟨Z1398,Z5586,Z1398,Z1398⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6702 u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7604 u35 35) u83 83) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z681,Z5127,Z681,Z681⟩,⟨(R u96 Z1547 96),Z5814,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R (R Z6853 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3525,(R (R Z7775 u35 35) u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R Z1089 u81 81),Z5284,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1901,(R Z6180 u74 74),Z1901,Z1901⟩,⟨Z2748,(R Z7212 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u3 Z318 3),Z4818,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1236 96),Z5480,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6468,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3109,(R (R Z7444 u35 35) u99 99),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u67 67),Z5030,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1444 96),Z5671,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z6752 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R (R (R Z7656 u35 35) u99 99) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z740,Z5150,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5851,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R (R Z6950 u35 35) u99 99),Z2401,Z2401⟩,⟨Z3579,(R Z7827 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3878,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨Z1950,(R (R Z6260 u35 35) u99 99),Z1950,Z1950⟩,⟨Z2795,(R (R (R Z7248 u35 35) u74 74) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z353,Z4864,Z353,Z353⟩,⟨(R (R Z1302 u81 81) u121 121),Z5529,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6540,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3179,(R (R Z7513 u35 35) u99 99),Z3179,Z3179⟩⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨Z1497,Z5712,Z1497,Z1497⟩,⟨Z2311,(R (R Z6797 u35 35) u99 99),Z2311,Z2311⟩,⟨Z3420,(R (R Z7697 u35 35) u99 99),Z3420,Z3420⟩⟩,⟨⟨Z775,Z5179,Z775,Z775⟩,⟨(R u32 Z1636 32),(R Z5964 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7007 u35 35) u99 99) u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3665⟩⟩,⟨⟨⟨Z263,Z4745,Z263,Z263⟩,⟨Z1146,Z5380,Z1146,Z1146⟩,⟨Z1971,(R Z6336 u119 119),Z1971,Z1971⟩,⟨(R u50 Z2957 50),(R (R (R Z7323 u35 35) u83 83) u99 99),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u65 Z446 65),Z4902,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5562,Z1342,Z1342⟩,⟨Z2168,(R Z6616 u119 119),Z2168,Z2168⟩,⟨Z3211,(R Z7573 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z658,Z5088,Z658,Z658⟩,⟨Z1513,Z5762,Z1513,Z1513⟩,⟨Z2336,Z6828,Z2336,Z2336⟩,⟨Z3462,(R (R Z7740 u35 35) u99 99),Z3462,Z3462⟩⟩,⟨⟨Z926,Z5206,Z926,Z926⟩,⟨(R u96 Z1654 96),Z6040,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z7108,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z5257,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1857,(R Z6120 u83 83),Z1857,Z1857⟩,⟨(R u116 (R u115 Z2662 115) 116),(R Z7174 u74 74),(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩⟩,⟨⟨Z293,Z4779,Z293,Z293⟩,⟨(R u32 Z1203 32),Z5426,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z6416 u35 35) u83 83) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,Z7370,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4971,Z531,Z531⟩,⟨(R (R Z1410 u83 83) u123 123),Z5624,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6715,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7625 u83 83) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z697,Z5132,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5819,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6858,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3533,(R (R (R Z7780 u35 35) u99 99) u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R (R Z1094 u81 81) u117 117),Z5291,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1919 u97 97),(R (R (R Z6200 u35 35) u74 74) u99 99),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2752 50),(R (R Z7222 u74 74) u83 83),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z329,Z4825,Z329,Z329⟩,⟨(R u96 Z1244 96),Z5488,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z6492,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7453 u35 35) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z567,Z5049,Z567,Z567⟩,⟨(R u96 Z1451 96),Z5685,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z6757 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3378,Z7660,Z3378,Z3378⟩⟩,⟨⟨Z748,Z5156,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5859,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6966 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5338,Z1131,Z1131⟩,⟨Z1955,(R Z6288 u123 123),Z1955,Z1955⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R (R Z7261 u35 35) u74 74) u99 99) u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z365,Z4876,Z365,Z365⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨Z2136,(R (R Z6570 u35 35) u99 99),Z2136,Z2136⟩,⟨Z3184,Z7528,Z3184,Z3184⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5070,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1501,Z5727,Z1501,Z1501⟩,⟨Z2315,(R Z6808 u83 83),Z2315,Z2315⟩,⟨Z3439,(R (R Z7702 u35 35) u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5186,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5990,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R (R Z7049 u74 74) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4752,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1159,Z5393,Z1159,Z1159⟩,⟨Z1975,(R Z6352 u83 83),Z1975,Z1975⟩,⟨(R u50 Z2961 50),Z7335,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u65 Z452 65),Z4910,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1356 u74 74),Z5568,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2184 u74 74),Z6636,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3226,(R Z7583 u83 83),Z3226,Z3226⟩⟩,⟨⟨Z665,Z5101,Z665,Z665⟩,⟨Z1517,Z5772,Z1517,Z1517⟩,⟨Z2340,Z6834,Z2340,Z2340⟩,⟨Z3501,Z7747,Z3501,Z3501⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5221,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),(R Z6052 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z7123,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3830,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1044,Z5264,Z1044,Z1044⟩,⟨(R u116 Z1863 116),Z6140,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2672 116),(R (R Z7186 u74 74) u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z297,Z4793,Z297,Z297⟩,⟨(R u32 Z1215 32),Z5453,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R (R Z6436 u83 83) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3078 u52 52),(R Z7413 u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z544,Z4998,Z544,Z544⟩,⟨(R u32 Z1419 32),Z5651,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z6730,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R (R Z7643 u35 35) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u74 74),Z5139,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5833,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z6866,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3557,(R (R (R Z7789 u35 35) u99 99) u123 123),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z182,Z3870,Z182,Z182⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨Z1924,(R (R Z6220 u74 74) u119 119),Z1924,Z1924⟩,⟨Z2775,(R (R (R Z7229 u35 35) u74 74) u99 99),Z2775,Z2775⟩⟩,⟨⟨Z340,Z4847,Z340,Z340⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5506,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6516,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7458 u35 35) u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z599,Z5057,Z599,Z599⟩,⟨Z1466,Z5691,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R (R Z6770 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,Z7670,Z3394,Z3394⟩⟩,⟨⟨Z765,Z5166,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5868,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6979,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z5357,Z1138,Z1138⟩,⟨Z1959,Z6308,Z1959,Z1959⟩,⟨Z2864,(R Z7265 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z379,Z4881,Z379,Z379⟩,⟨Z1327,Z5541,Z1327,Z1327⟩,⟨Z2145,(R (R Z6584 u35 35) u99 99),Z2145,Z2145⟩,⟨Z3192,(R (R (R Z7535 u35 35) u99 99) u119 119),Z3192,Z3192⟩⟩,⟨⟨Z647,Z5077,Z647,Z647⟩,⟨Z1505,Z5733,Z1505,Z1505⟩,⟨Z2327,(R (R Z6816 u83 83) u123 123),Z2327,Z2327⟩,⟨Z3447,(R Z7714 u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5194,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6012,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),Z7058,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3697⟩⟩,⟨⟨⟨Z281,Z4760,Z281,Z281⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨Z1991,(R (R Z6366 u35 35) u99 99),Z1991,Z1991⟩,⟨Z2984,Z7345,Z2984,Z2984⟩⟩,⟨⟨Z475,Z4917,Z475,Z475⟩,⟨Z1360,Z5575,Z1360,Z1360⟩,⟨(R Z2188 u74 74),(R Z6676 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3253,(R (R Z7593 u83 83) u119 119),Z3253,Z3253⟩⟩,⟨⟨Z669,Z5109,Z669,Z669⟩,⟨(R u32 Z1522 32),Z5788,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,Z6841,Z2344,Z2344⟩,⟨Z3512,Z7753,Z3512,Z3512⟩⟩,⟨⟨(R u3 Z953 3),Z5228,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1751,Z6064,Z1751,Z1751⟩,⟨(R u112 Z2484 112),Z7132,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3854,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1070,Z5269,Z1070,Z1070⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6164 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R Z7205 u74 74),Z2734,Z2734⟩⟩,⟨⟨(R u3 Z305 3),Z4802,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1221 32),Z5462,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z6452,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3098 116),Z7424,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z551,Z5014,Z551,Z551⟩,⟨(R u32 Z1430 32),Z5659,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R (R Z6739 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,Z7649,Z3333,Z3333⟩⟩,⟨⟨Z735,Z5145,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5837,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6908 u35 35) u74 74) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3564,(R (R (R Z7794 u35 35) u99 99) u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1122,Z5306,Z1122,Z1122⟩,⟨Z1937,Z6240,Z1937,Z1937⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7238 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z4860,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1283,Z5522,Z1283,Z1283⟩,⟨Z2110,Z6532,Z2110,Z2110⟩,⟨Z3158,(R Z7494 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R Z614 u74 74),Z5061,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1483,Z5703,Z1483,Z1483⟩,⟨Z2305,(R (R Z6784 u35 35) u99 99),Z2305,Z2305⟩,⟨Z3412,Z7689,Z3412,Z3412⟩⟩,⟨⟨Z771,Z5173,Z771,Z771⟩,⟨(R u96 Z1608 96),Z5872,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R Z7002 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3658⟩⟩,⟨⟨⟨Z244,Z4739,Z244,Z244⟩,⟨Z1142,Z5368,Z1142,Z1142⟩,⟨Z1966,Z6320,Z1966,Z1966⟩,⟨(R u116 Z2879 116),(R (R (R Z7288 u74 74) u119 119) u123 123),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z403,Z4888,Z403,Z403⟩,⟨Z1335,Z5551,Z1335,Z1335⟩,⟨Z2162,(R (R (R Z6596 u35 35) u99 99) u123 123),Z2162,Z2162⟩,⟨Z3206,Z7549,Z3206,Z3206⟩⟩,⟨⟨Z652,Z5082,Z652,Z652⟩,⟨Z1509,Z5746,Z1509,Z1509⟩,⟨Z2332,Z6821,Z2332,Z2332⟩,⟨Z3454,(R (R Z7736 u35 35) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5201,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1650 96),Z6026,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R (R Z7086 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3704⟩⟩,⟨⟨⟨Z285,Z4764,Z285,Z285⟩,⟨Z1188,Z5406,Z1188,Z1188⟩,⟨Z2007,Z6384,Z2007,Z2007⟩,⟨(R (R Z2993 u114 114) u121 121),Z7359,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4926,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1380,Z5582,Z1380,Z1380⟩,⟨Z2208,(R Z6690 u119 119),Z2208,Z2208⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R (R Z7600 u35 35) u83 83) u99 99),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z677,Z5116,Z677,Z677⟩,⟨(R u32 Z1533 32),Z5801,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R (R Z6848 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3519,(R (R Z7771 u35 35) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z995,Z5236,Z995,Z995⟩,⟨(R Z1760 u97 97),Z6076,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7140 u35 35) u99 99),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34296 ok34296)
