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
private def s22641 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298140892434703007788) (lf 1138821) (lf 1138821)) (node (lf 168228903354419) (lf 10334978068) (lf 168228903354419) (lf 168228903354419)) (lf 990910679573217476) (lf 3227925)) (node (node (lf 927837190414786698) (lf 9372026963314640552008) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001394393267) (lf 111061680865316) (lf 138001394393267) (lf 138001394393267)) (lf 6241755165) (lf 3473749)) (node (node (lf 102815008776331) (lf 1318932) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 966766) (lf 1548465) (lf 1548465)) (lf 136355549610152) (lf 6198817656675055681552)) (node (node (lf 32438747504683) (lf 1163400) (lf 32438747504683) (lf 32438747504683)) (lf 130306155323533) (lf 69827243499579) (lf 6420223629252828135454))) (node (node (node (lf 110511187435657) (lf 8043708253324154880046) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025331) (lf 1098971775351734292) (lf 134702591025331) (lf 134702591025331)) (lf 8120901719) (lf 3490079)) (node (node (lf 12013756563) (lf 9372081009808703979598) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 9002920925262728740900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6376054815) (lf 3408241)) (node (node (lf 990879889489084556) (lf 88521021702170) (lf 990879889489084556) (lf 990879889489084556)) (lf 112713432342661) (lf 131957301805228) (lf 9297870665461944008728)) (node (node (lf 97318390292645) (lf 1114222) (lf 97318390292645) (lf 97318390292645)) (lf 999913480378728590) (lf 114852675792886373586534460) (lf 8855392005370522796062))) (node (node (node (lf 13624369291) (lf 9371864823832450269238) (lf 13624369291) (lf 13624369291)) (node (lf 105015642841239) (lf 13557219402) (lf 105015642841239) (lf 105015642841239)) (lf 16711884953) (lf 3309875)) (node (node (lf 118209782161559) (lf 2105480) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 137450362978346) (lf 16980091037) (lf 16980091037)) (lf 761937) (lf 3195259)) (node (node (lf 8191210140627843104910) (lf 13557309514) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13490495625) (lf 2007157) (lf 7600815248872875294748)) (node (node (lf 8707709976289488486540) (lf 9396142092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027432137) (lf 140204578693311) (lf 7896107275837910876200))) (node (node (node (lf 112711552868493) (lf 8043708259921224646714) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 9002749782979330211866) (lf 16711622839) (lf 16711622839)) (lf 122610245066907) (lf 3162443)) (node (node (lf 972878685320454294) (lf 1157562552583929868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325175) (lf 115462277578826) (lf 17114325175) (lf 17114325175)) (lf 1712289) (lf 3473791)) (node (node (lf 99517413499013) (lf 1157562554597195818) (lf 99517413499013) (lf 99517413499013)) (lf 119860593516682) (lf 69826975031351) (lf 8043618171436002656284)) (node (node (lf 7583703087) (lf 1098968478562287652) (lf 7583703087) (lf 7583703087)) (lf 119860996235410) (lf 3482023) (lf 9298239969427482083368)))) (node (node (node (node (lf 9463472261) (lf 7379517380278345973806) (lf 9463472261) (lf 9463472261)) (node (lf 102816485367955) (lf 1062939679260966932) (lf 102816485367955) (lf 102816485367955)) (lf 1098999269854716100) (lf 3490073)) (node (node (lf 10035389090458612408332) (lf 9298086866831360507980) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 105015911276715) (lf 134151425392676) (lf 105015911276715) (lf 105015911276715)) (lf 16980353243) (lf 3375457)) (node (node (lf 8043618172539944263826) (lf 1228833) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515681) (lf 16778215542) (lf 1515681) (lf 1515681)) (lf 7584194605) (lf 9371765723749927010320)) (node (node (lf 102816082665643) (lf 97866602315826) (lf 102816082665643) (lf 102816082665643)) (lf 8707854109071898132676) (lf 139105067032763) (lf 7895963155152276619294))) (node (node (node (lf 900803498022609028) (lf 8855392014166615818286) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702591025317) (lf 765702106673135652) (lf 134702591025317) (lf 134702591025317)) (lf 8120901705) (lf 3457321)) (node (node (lf 29139004497941) (lf 9371927891819419615318) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 9002956954059747770404) (lf 8389107765) (lf 8389107765)) (lf 14967070935) (lf 3506545)) (node (node (lf 1302559) (lf 1157562553523453978) (lf 1302559) (lf 1302559)) (lf 116561655931012) (lf 69826572574767) (lf 9297942723055982067736)) (node (node (lf 130303739125925) (lf 107761267228740) (lf 130303739125925) (lf 130303739125925)) (lf 5436465225) (lf 139105067180221) (lf 9372080983420424912926))) (node (node (node (lf 24740957921293) (lf 9371873831031705026614) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465954168982) (lf 16375791732) (lf 104465954168982) (lf 104465954168982)) (lf 67626072694859) (lf 3522871)) (node (node (lf 819742003801809042) (lf 141297311645708) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309039) (lf 129754318340146) (lf 4228309039) (lf 4228309039)) (lf 1827037) (lf 3309947)) (node (node (lf 270361) (lf 1319022) (lf 270361) (lf 270361)) (lf 50033081294923) (lf 66528305913909) (lf 9371720694350722990108)) (node (node (lf 97318524510351) (lf 9002776796880513089548) (lf 97318524510351) (lf 97318524510351)) (lf 14027399313) (lf 2105473) (lf 7822347321140702724136))) (node (node (node (lf 112711552966797) (lf 7896161328929044070458) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 107762474844186) (lf 12416524441) (lf 12416524441)) (lf 138003407855819) (lf 3293515)) (node (node (lf 50029859676187) (lf 1319054) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 13556957258) (lf 516129) (lf 516129)) (lf 892965) (lf 6420151563962208682000)) (node (node (lf 98967590576260) (lf 1157554859760517188) (lf 98967590576260) (lf 98967590576260)) (lf 59928551710733) (lf 1684415537855774774) (lf 9298059818845317169180)) (node (node (lf 7583703081) (lf 11946541106) (lf 7583703081) (lf 7583703081)) (lf 46734814781461) (lf 3178765) (lf 8855220876281263800364)))) (node (node (node (node (lf 13221601413) (lf 7600896323561772761134) (lf 13221601413) (lf 13221601413)) (node (lf 102266796662930) (lf 13153894420) (lf 102266796662930) (lf 102266796662930)) (lf 122609976631447) (lf 3293467)) (node (node (lf 114908697059465) (lf 9372081008709192351820) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001528610987) (lf 7748434241857140441124) (lf 138001528610987) (lf 138001528610987)) (lf 14832803997) (lf 3490145)) (node (node (lf 1286173) (lf 134151224344692) (lf 1286173) (lf 1286173)) (lf 2105505) (lf 7315497005) (lf 8855391997673941401616)) (node (node (lf 102266125508746) (lf 11006967844) (lf 102266125508746) (lf 102266125508746)) (lf 8707854107422429315212) (lf 1144052860663316666) (lf 9371729702649489375262))) (node (node (node (lf 9597722763) (lf 9371927869829187059758) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296319140) (lf 1062939682080129060) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14564384969) (lf 3244331)) (node (node (lf 1243039678521868309) (lf 9372026973210245202010) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107373) (lf 97867943788586) (lf 12685107373) (lf 12685107373)) (lf 14967038159) (lf 3309943)) (node (node (lf 1288081174635479071) (lf 1157559255659610148) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 712783) (lf 1648386740299874350) (lf 9298059816646293913624)) (node (node (lf 130304007577765) (lf 84671790792716) (lf 130304007577765) (lf 130304007577765)) (lf 5436448785) (lf 9445872513900345000124) (lf 9297942731852075089960))) (node (node (node (lf 1207006483456327693) (lf 9371909859828724056118) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639543) (lf 1099008061517758572) (lf 8120639543) (lf 8120639543)) (lf 121510733439179) (lf 3506497)) (node (node (lf 963870386419851410) (lf 17248124940) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 137450899849266) (lf 8523341871) (lf 8523341871)) (lf 1826977) (lf 3441021)) (node (node (lf 1319065) (lf 1319030) (lf 1319065) (lf 1319065)) (lf 120410416455883) (lf 139104664330421) (lf 9297942725255005323292)) (node (node (lf 96768768688270) (lf 90170020970532) (lf 96768768688270) (lf 96768768688270)) (lf 185823505580115) (lf 2105599) (lf 9371873823335123632168))) (node (node (node (lf 7527046286980976582794) (lf 9298140900131284402234) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33539064487979) (lf 10335666202) (lf 33539064487979) (lf 33539064487979)) (lf 9224371956933029675210) (lf 3195219)) (node (node (lf 1270064576834273307) (lf 141300801323082) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056817) (lf 134154512400466) (lf 1056817) (lf 1056817)) (lf 2040049) (lf 7822104113566684741648)) (node (node (lf 1333096279248805924) (lf 141301337997394) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 114912724082829) (lf 16712114393) (lf 7896161312436369653788)) (node (node (lf 11879702673) (lf 15838855276) (lf 11879702673) (lf 11879702673)) (lf 102762974726248130400518164) (lf 3326221) (lf 7600896322462261133356)))) (node (node (node (node (lf 110510650499205) (lf 9371783754641110941742) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412517) (lf 901140) (lf 64324987412517) (lf 64324987412517)) (lf 122060287959190) (lf 3490077)) (node (node (lf 7674638256168252833928) (lf 9298140911126400680014) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001260109979) (lf 9002893903664964468772) (lf 138001260109979) (lf 138001260109979)) (lf 1826911) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1157518573057687578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5167980613) (lf 132507057627309) (lf 9372026932528314974224)) (node (node (lf 59926403964965) (lf 13154451524) (lf 59926403964965) (lf 59926403964965)) (lf 12322920488879407095882) (lf 68727732084845) (lf 9371783745845017919518))) (node (node (node (lf 10403045515) (lf 9371765743541136310324) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508531) (lf 1125990076863430692) (lf 65424767508531) (lf 65424767508531)) (lf 16711885013) (lf 3457325)) (node (node (lf 100615582834835) (lf 9372081032898448162936) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 129753781469226) (lf 12685058205) (lf 12685058205)) (lf 17114587295) (lf 3473785)) (node (node (lf 105014031999119) (lf 17248436274) (lf 105014031999119) (lf 105014031999119)) (lf 14027399365) (lf 13577380161132188794928) (lf 7822131141761518780444)) (node (node (lf 130303739076749) (lf 107761535320076) (lf 130303739076749) (lf 130303739076749)) (lf 14027448525) (lf 69827243728991) (lf 8855256902879259574312))) (node (node (node (lf 112711552835723) (lf 9372062982216054931510) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639513) (lf 7453223280784909303834) (lf 8120639513) (lf 8120639513)) (lf 121510733373595) (lf 3293509)) (node (node (lf 10330573028833030774804) (lf 1157536164304470028) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 13154238532) (lf 12819325087) (lf 12819325087)) (lf 1777873) (lf 3359103)) (node (node (lf 1315079681447624741) (lf 1157536166317735978) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 119860593524939) (lf 138554908508340) (lf 7822239228152575868956)) (node (node (lf 1450033) (lf 11007016996) (lf 1450033) (lf 1450033)) (lf 120410819158163) (lf 3219847) (lf 9371900844932887904296))) (node (node (node (lf 113811198697611) (lf 9372080998813587701818) (lf 113811198697611) (lf 113811198697611)) (node (lf 67623924949019) (lf 1098962979259269146) (lf 67623924949019) (lf 67623924949019)) (lf 8389369947) (lf 3342675)) (node (node (lf 120407060603027) (lf 141303619895412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564849) (lf 134156257230956) (lf 1564849) (lf 1564849)) (lf 2039977) (lf 7895909104260166680592)) (node (node (lf 12416524453) (lf 17247944814) (lf 12416524453) (lf 12416524453)) (lf 130306960629963) (lf 2056315) (lf 9371927859933582409756)) (node (node (lf 16174686381) (lf 16778379386) (lf 16174686381) (lf 16174686381)) (lf 134705007206611) (lf 3457297) (lf 7600977387255553949740))))) (node (node (node (node (node (lf 1204357) (lf 9372026947921477763116) (lf 1204357) (lf 1204357)) (node (lf 168229171789875) (lf 11006148628) (lf 168229171789875) (lf 168229171789875)) (lf 1098999269854716114) (lf 3326229)) (node (node (lf 927837191354318991) (lf 9372081006510169096264) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103916399583387) (lf 115459727441956) (lf 103916399583387) (lf 103916399583387)) (lf 8389369885) (lf 3490133)) (node (node (lf 120409073901723) (lf 2105364) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 16778215534) (lf 1548449) (lf 1548449)) (lf 1941613) (lf 7600815242275805528080)) (node (node (lf 163830319906859) (lf 1114132) (lf 163830319906859) (lf 163830319906859)) (lf 130306960629957) (lf 1702429936701104186) (lf 7379454321087469649950))) (node (node (node (lf 110512261177481) (lf 9150512897748741242926) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915996995749) (lf 134148204118036) (lf 103915996995749) (lf 103915996995749)) (lf 5973385289) (lf 3522847)) (node (node (lf 14161240211) (lf 9298239993616737894484) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 909817292601770020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523604047) (lf 3441009)) (node (node (lf 990895282853224602) (lf 141297579835418) (lf 990895282853224602) (lf 990895282853224602)) (lf 117111747289221) (lf 138554371571884) (lf 8855193843688383250456)) (node (node (lf 130304007577771) (lf 16375677044) (lf 130304007577771) (lf 130304007577771)) (lf 122059751022734) (lf 139105067245805) (lf 9371927861033094037534))) (node (node (node (lf 13624500363) (lf 7822347328837284118582) (lf 13624500363) (lf 13624500363)) (node (lf 855785096552530070) (lf 14094090322) (lf 855785096552530070) (lf 855785096552530070)) (lf 1794139) (lf 3326259)) (node (node (lf 100615985488019) (lf 141303082975340) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 107764085456946) (lf 1564735) (lf 1564735)) (lf 729169) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 17248632906) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14027399305) (lf 8389599349) (lf 7822176177757792567324)) (node (node (lf 8707709976289488437388) (lf 134149814779916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16174948557) (lf 140754603163870) (lf 8855337967672552390696))) (node (node (node (lf 95118293049477) (lf 8855364999165921312826) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622761) (lf 9224110711864247484442) (lf 12416622761) (lf 12416622761)) (lf 138003676356811) (lf 3195211)) (node (node (lf 972878685320454280) (lf 141297580097562) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 129755928952906) (lf 17114325167) (lf 17114325167)) (lf 9445732885817342951584) (lf 3506559)) (node (node (lf 98967590600869) (lf 1157559256599134258) (lf 98967590600869) (lf 98967590600869)) (lf 1679437) (lf 1684415537923154006) (lf 9371783744745506291740)) (node (node (lf 3288702993) (lf 90169483903012) (lf 3288702993) (lf 3288702993)) (lf 119861130453138) (lf 3514795) (lf 9372026945722454507560)))) (node (node (node (node (lf 11074084997) (lf 7600878309163263246382) (lf 11074084997) (lf 11074084997)) (node (lf 837769598330101906) (lf 1098968476816801812) (lf 837769598330101906) (lf 837769598330101906)) (lf 1761367) (lf 3162395)) (node (node (lf 1225023082331373585) (lf 9371873843126332932172) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 105015911276699) (lf 11006820388) (lf 105015911276699) (lf 105015911276699)) (lf 14832853149) (lf 3408225)) (node (node (lf 8043618172539944263818) (lf 1319062) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105529) (lf 9003074050948594499626) (lf 2105529) (lf 2105529)) (lf 68727060930637) (lf 9371783738148436525072)) (node (node (lf 96218878664843) (lf 129752439521388) (lf 96218878664843) (lf 96218878664843)) (lf 8117504253868195217548) (lf 140204578660539) (lf 8855193846986918133790))) (node (node (node (lf 900812294115631236) (lf 9371900848231422787630) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702859460773) (lf 801730903692165156) (lf 134702859460773) (lf 134702859460773)) (lf 5973286937) (lf 3506473)) (node (node (lf 46731190542357) (lf 9298239994716249522262) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 9224317882944665042980) (lf 8389107757) (lf 8389107757)) (lf 14967070927) (lf 3539313)) (node (node (lf 1288063580436160538) (lf 11007172644) (lf 1288063580436160538) (lf 1288063580436160538)) (lf 116561924366468) (lf 62129856700463) (lf 8855256894083166552088)) (node (node (lf 130304812884139) (lf 134149546344558) (lf 130304812884139) (lf 130304812884139)) (lf 7583965263) (lf 139104664527069) (lf 6715398561528040243240))) (node (node (node (lf 42333143965709) (lf 8855392018564662329398) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465887019158) (lf 1228918) (lf 104465887019158) (lf 104465887019158)) (lf 50033349713947) (lf 3350935)) (node (node (lf 963857191877664914) (lf 1157509776025010188) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228309023) (lf 11946278962) (lf 4228309023) (lf 4228309023)) (lf 1827033) (lf 3375485)) (node (node (lf 270353) (lf 2105454) (lf 270353) (lf 270353)) (lf 181424653697099) (lf 139104933028053) (lf 7822203199355556839452)) (node (node (lf 105015105904783) (lf 1098955282677874700) (lf 105015105904783) (lf 105015105904783)) (lf 16174948497) (lf 1056895) (lf 7896134297435675148328))) (node (node (node (lf 6346382602072256233604) (lf 9371900854828492554298) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622825) (lf 111061009776666) (lf 16711622825) (lf 16711622825)) (lf 120410684874907) (lf 3342667)) (node (node (lf 50031738724379) (lf 1163393) (lf 50031738724379) (lf 50031738724379)) (node (lf 466993) (lf 137452510462026) (lf 466993) (lf 466993)) (lf 958533) (lf 6715299469142098378768)) (node (node (lf 1384489) (lf 141300801060938) (lf 1384489) (lf 1384489)) (lf 59928551661581) (lf 2039929) (lf 9371846795140289593372)) (node (node (lf 7583703057) (lf 13154500676) (lf 7583703057) (lf 7583703057)) (lf 64327135158293) (lf 3244301) (lf 9297942734051098345516)))) (node (node (node (node (lf 13221798021) (lf 8043618181331607306286) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 13556596756) (lf 1482805) (lf 1482805)) (lf 122060287959250) (lf 3326235)) (node (node (lf 7674566190327676371080) (lf 8855392031758801862734) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001528610971) (lf 7453367401470543560740) (lf 138001528610971) (lf 138001528610971)) (lf 16980353229) (lf 3514795)) (node (node (lf 15944730714125) (lf 17248206966) (lf 15944730714125) (lf 15944730714125)) (lf 9445588753034933305504) (lf 68726792233005) (lf 9298113855443775946768)) (node (node (lf 102266259726474) (lf 90169081184292) (lf 102266259726474) (lf 102266259726474)) (lf 8707854109071898083468) (lf 138555311210682) (lf 7379517371482252951582))) (node (node (node (lf 10403029131) (lf 9298239972726016966702) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574692) (lf 90170020708388) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16711885015) (lf 3260715)) (node (node (lf 1243039680132481045) (lf 9372081016405773746266) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107357) (lf 107763548586026) (lf 12685107357) (lf 12685107357)) (lf 17114587351) (lf 3408249)) (node (node (lf 87421577519247) (lf 11409825834) (lf 87421577519247) (lf 87421577519247)) (lf 179226167328840) (lf 1974385) (lf 9298239960631389061144)) (node (node (lf 130304007577741) (lf 90169349013516) (lf 130304007577741) (lf 130304007577741)) (lf 7583965257) (lf 9445872513899808129212) (lf 9371729708147047514152))) (node (node (node (lf 1207006484530069517) (lf 9371927874227233570870) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639541) (lf 134150485868654) (lf 8120639541) (lf 8120639541)) (lf 138003542139091) (lf 3522881)) (node (node (lf 1253401) (lf 1157518572118163468) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 111063828348996) (lf 8523341855) (lf 8523341855)) (lf 1810649) (lf 3473789)) (node (node (lf 1319057) (lf 2105462) (lf 1319057) (lf 1319057)) (lf 113813212455051) (lf 138555110105300) (lf 9371729701549977747484)) (node (node (lf 855780697969082510) (lf 1228942) (lf 855780697969082510) (lf 855780697969082510)) (lf 185823505596499) (lf 2105597) (lf 7896161319033439420456))) (node (node (node (lf 7527046286980775231620) (lf 9371927876426256826426) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576115755) (lf 134150754304026) (lf 34638576115755) (lf 34638576115755)) (lf 8191345281055680184474) (lf 3227987)) (node (node (lf 1270064576834289691) (lf 141301338194002) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 96718788214909369626001440) (lf 14093828178) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974473) (lf 7895891089861657165840)) (node (node (lf 97318121808009) (lf 141303082762348) (lf 97318121808009) (lf 97318121808009)) (lf 121509793849541) (lf 16712114361) (lf 8855392004271011168284)) (node (node (lf 16174686383) (lf 1163374) (lf 16174686383) (lf 16174686383)) (lf 119311307530437) (lf 3375377) (lf 8043618180232095678508)))) (node (node (node (node (lf 92919001325701) (lf 8855337970971087274030) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987412501) (lf 16375513108) (lf 64324987412501) (lf 64324987412501)) (lf 122060220809366) (lf 3359007)) (node (node (lf 10403111059) (lf 9371927887421373104206) (lf 10403111059) (lf 10403111059)) (node (lf 138001260044443) (lf 7748542328248197529636) (lf 138001260044443) (lf 138001260044443)) (lf 6376087583) (lf 3309935)) (node (node (lf 85837127663781805736280076) (lf 1157522971104264218) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5704884293) (lf 139104127393965) (lf 9372080975723843518480)) (node (node (lf 59926403964941) (lf 13557104714) (lf 59926403964941) (lf 59926403964941)) (lf 114912858300559) (lf 114852675792889672658419804) (lf 8855337962174994251806))) (node (node (node (lf 11476787339) (lf 9372026952319524274228) (lf 11476787339) (lf 11476787339)) (node (lf 1396149973103861810) (lf 11409735722) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 14564368537) (lf 3195187)) (node (node (lf 118207768879251) (lf 141296640524300) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 11409408042) (lf 16980091061) (lf 16980091061)) (lf 778333) (lf 3506553)) (node (node (lf 122606218043535) (lf 13154656324) (lf 122606218043535) (lf 122606218043535)) (lf 114912455598217) (lf 16175177937) (lf 8855148809891132719132)) (node (node (lf 130304812884109) (lf 111060070252556) (lf 130304812884109) (lf 130304812884109)) (lf 14027448521) (lf 115457138711704186634616894) (lf 9297978760649094119464))) (node (node (node (lf 86321394720901) (lf 9372080996614564446262) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639157) (lf 7748371185964799000602) (lf 12416639157) (lf 12416639157)) (lf 138003542139035) (lf 3211591)) (node (node (lf 101715094462601) (lf 1157554856002420748) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325179) (lf 134153572876356) (lf 17114325179) (lf 17114325179)) (lf 2105561) (lf 3383707)) (node (node (lf 99517413531813) (lf 1157554858015686698) (lf 99517413531813) (lf 99517413531813)) (lf 981897982156300426) (lf 69827109511255) (lf 8855256896282189807644)) (node (node (lf 3288719405) (lf 909817294212382756) (lf 3288719405) (lf 3288719405)) (lf 120410953375891) (lf 3350935) (lf 8855401018067335692328))) (node (node (node (lf 113811198828687) (lf 9298086864632337252424) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 93469494558756) (lf 67623924883483) (lf 67623924883483)) (lf 8389369941) (lf 3375445)) (node (node (lf 102814874558603) (lf 17248141430) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564833) (lf 15838658668) (lf 1564833) (lf 1564833)) (lf 16712081609) (lf 8855139796094808195088)) (node (node (lf 11342749833) (lf 141304022384750) (lf 11342749833) (lf 11342749833)) (lf 130305886871693) (lf 69827377979483) (lf 9298239962830412316700)) (node (node (lf 11879653521) (lf 1099008060980887660) (lf 11879653521) (lf 11879653521)) (lf 134704470319301) (lf 3490065) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 1204363) (lf 9372080991117006307372) (lf 1204363) (lf 1204363)) (node (lf 168229171806259) (lf 882795691481792532) (lf 168229171806259) (lf 168229171806259)) (lf 1098997070630109380) (lf 3408153)) (node (node (lf 927837191354310794) (lf 8043708269816829296716) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001394393259) (lf 129753378816036) (lf 138001394393259) (lf 138001394393259)) (lf 14832853205) (lf 3539285)) (node (node (lf 6862900449933387776138) (lf 141303619682324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105533) (lf 16375529588) (lf 2105533) (lf 2105533)) (lf 8389533805) (lf 9371720687753653223440)) (node (node (lf 163831125213227) (lf 1228936) (lf 163831125213227) (lf 163831125213227)) (lf 121509793800333) (lf 1702428837122097210) (lf 7600815249972386922526))) (node (node (node (lf 110512261243017) (lf 9371873826633658515502) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460787) (lf 10335993882) (lf 134702859460787) (lf 134702859460787)) (lf 8120901717) (lf 3178789)) (node (node (lf 14161436819) (lf 9372026969911710318676) (lf 14161436819) (lf 14161436819)) (node (lf 9224218816401005428890) (lf 9224281854147646013476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6375989279) (lf 3457393)) (node (node (lf 8117414157133615939724) (lf 1157559254988521498) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 116561924391109) (lf 1135039063399170220) (lf 9297915701458217795608)) (node (node (lf 103915460059301) (lf 1114230) (lf 103915460059301) (lf 103915460059301)) (lf 1712209) (lf 139105067245757) (lf 9298239963929923944478))) (node (node (node (lf 7453250302387237781643) (lf 8855364996966898057270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465954169010) (lf 15838920812) (lf 104465954169010) (lf 104465954169010)) (lf 51133398278219) (lf 3359031)) (node (node (lf 118208171532435) (lf 141303619846260) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341815) (lf 111062620389426) (lf 4228341815) (lf 4228341815)) (lf 663585) (lf 3244411)) (node (node (lf 270367) (lf 17248698450) (lf 270367) (lf 270367)) (lf 972891882211803272) (lf 68727597867093) (lf 9297915703657241051164)) (node (node (lf 1433647) (lf 9396207628) (lf 1433647) (lf 1433647)) (lf 14027432081) (lf 140754603163838) (lf 9298059825442386935848))) (node (node (node (lf 112710479093893) (lf 9298086856935755857978) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622745) (lf 93468823470106) (lf 12416622745) (lf 12416622745)) (lf 122610245001371) (lf 3244363)) (node (node (lf 1269787) (lf 141298251186212) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 13556891722) (lf 17114325151) (lf 17114325151)) (lf 958573) (lf 3539327)) (node (node (lf 94569275629700) (lf 141299190513714) (lf 94569275629700) (lf 94569275629700)) (lf 59928551710789) (lf 1684415537923153974) (lf 7896107269240841109532)) (node (node (lf 7583703085) (lf 1125990076326559780) (lf 7583703085) (lf 7583703085)) (lf 1744981) (lf 3547567) (lf 9372080988917983051816)))) (node (node (node (node (lf 13221568645) (lf 7822239238048180518958) (lf 13221568645) (lf 13221568645)) (node (lf 100067639189650) (lf 11408850964) (lf 100067639189650) (lf 100067639189650)) (lf 7986667603) (lf 3244315)) (node (node (lf 10035389090458612408332) (lf 8855419052257054507084) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610995) (lf 137449960325156) (lf 138001528610995) (lf 138001528610995)) (lf 14832804045) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 1228929) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1450145) (lf 68727060930605) (lf 9298059812248247402512)) (node (node (lf 102815948431499) (lf 10335879194) (lf 102815948431499) (lf 102815948431499)) (lf 8707800064226900869260) (lf 139654890217690) (lf 9297915704756752678942))) (node (node (node (lf 900812294652502148) (lf 9298122879135705120814) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846777897163571364) (lf 909817294749253668) (lf 846777897163571364) (lf 846777897163571364)) (lf 8120901657) (lf 3522857)) (node (node (lf 46732801155093) (lf 9372026971011221946454) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 1098968476951674916) (lf 8389107741) (lf 8389107741)) (lf 17114587355) (lf 3211639)) (node (node (lf 10551960982613844549658) (lf 17248321572) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 5839118409) (lf 69826438094895) (lf 9371765728147973521432)) (node (node (lf 130303739125901) (lf 9530605580) (lf 130303739125901) (lf 130303739125901)) (lf 5436465169) (lf 139104664527037) (lf 7379481348182792060968))) (node (node (node (lf 42334217707533) (lf 9298113876334496874550) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655849) (lf 16778444922) (lf 3825655849) (lf 3825655849)) (lf 67626072694811) (lf 3408193)) (node (node (lf 963870386017198226) (lf 738678858970333196) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341879) (lf 134152364916786) (lf 8523341879) (lf 8523341879)) (lf 1827025) (lf 3391869)) (node (node (lf 1319071) (lf 16375881844) (lf 1319071) (lf 1319071)) (lf 181425459003467) (lf 139104933028021) (lf 7895990175650529263644)) (node (node (lf 855780697969082510) (lf 1163284) (lf 855780697969082510) (lf 855780697969082510)) (lf 1728595) (lf 1056893) (lf 8855364989270316662824))) (node (node (node (lf 7526974222789667537028) (lf 9371909862027747311674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622809) (lf 115459056353306) (lf 16711622809) (lf 16711622809)) (lf 138003407855771) (lf 3359055)) (node (node (lf 50031738740763) (lf 2105486) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056825) (lf 129756465823826) (lf 1056825) (lf 1056825)) (lf 958501) (lf 7379382255796850196496)) (node (node (lf 1333096279248805924) (lf 141300801126474) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 114912724082885) (lf 113643749955258445950812216) (lf 7822347314543632957468)) (node (node (lf 11879702701) (lf 13557153866) (lf 11879702701) (lf 11879702701)) (lf 64327135043605) (lf 3260685) (lf 9371729710346070769708)))) (node (node (node (node (lf 84122371432581) (lf 8855274920576303972398) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538661834773) (lf 14093533204) (lf 33538661834773) (lf 33538661834773)) (lf 999917878962176150) (lf 3375389)) (node (node (lf 7674638256168252850316) (lf 8855401038958056620110) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816351084699) (lf 7748515306650433257508) (lf 102816351084699) (lf 102816351084699)) (lf 14832738461) (lf 3539297)) (node (node (lf 33537051025429) (lf 10805788698) (lf 33537051025429) (lf 33537051025429)) (lf 1613893) (lf 139104396091597) (lf 9298122862643030704144)) (node (node (lf 1417261) (lf 11409621034) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 139654822838458) (lf 7822239229252087496734))) (node (node (node (lf 11476770955) (lf 9372026949020989390894) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675520925860) (lf 1098968479099158564) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564384921) (lf 3309867)) (node (node (lf 1243039680132513813) (lf 9372063014101892137072) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091067) (lf 111062083518506) (lf 16980091067) (lf 16980091067)) (lf 14967038111) (lf 3424633)) (node (node (lf 105014032031887) (lf 17248370730) (lf 105014032031887) (lf 105014032031887)) (lf 1646665) (lf 111225898279995991998988336) (lf 9372026936926361485336)) (node (node (lf 103915460010125) (lf 93467883945996) (lf 103915460010125) (lf 103915460010125)) (lf 5436416017) (lf 9445872510601273245884) (lf 7379517376979811090472))) (node (node (node (lf 1207006484530167821) (lf 9298239977124063477814) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825541145) (lf 90170288537626) (lf 3825541145) (lf 3825541145)) (lf 121510733439131) (lf 3547567)) (node (node (lf 10330573028833030774804) (lf 882794047046451212) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 115461874925636) (lf 12819325111) (lf 12819325111)) (lf 1810641) (lf 3506557)) (node (node (lf 1351717) (lf 17249026170) (lf 1351717) (lf 1351717)) (lf 120410282221707) (lf 138555110105268) (lf 9371756723147742019612)) (node (node (lf 104465417232526) (lf 738675010813853722) (lf 104465417232526) (lf 104465417232526)) (lf 120410953392339) (lf 2105593) (lf 8855392010868080934952))) (node (node (node (lf 113811198713999) (lf 9372026955618059157562) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439015923739) (lf 10335731738) (lf 32439015923739) (lf 32439015923739)) (lf 9224371956933029675162) (lf 3277139)) (node (node (lf 87421711769747) (lf 141303083024492) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564861) (lf 137453047332946) (lf 1564861) (lf 1564861)) (lf 1974441) (lf 9297843639466133225488)) (node (node (lf 11879653541) (lf 1157559260491448428) (lf 11879653541) (lf 11879653541)) (lf 130305886871749) (lf 136905641107641) (lf 9371900838335818137628)) (node (node (lf 11879686313) (lf 16375726196) (lf 11879686313) (lf 11879686313)) (lf 134704738771155) (lf 3408145) (lf 9297996777246626889772)))) (node (node (node (node (lf 110511187370117) (lf 9298059828740921819182) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 966676) (lf 64324987297813) (lf 64324987297813)) (lf 5973401685) (lf 3408159)) (node (node (lf 12013723795) (lf 9298239990318203011150) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 8707773020082839044132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6376054863) (lf 3342703)) (node (node (lf 85837127663781805736230924) (lf 1157536165243994138) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1459212463857270853) (lf 138554573168844) (lf 7822122132363240767512)) (node (node (lf 59926403915789) (lf 14093975634) (lf 59926403915789) (lf 59926403915789)) (lf 122609439694991) (lf 114852675792889672658288700) (lf 9298059819944828796958))) (node (node (node (lf 13624270987) (lf 9372080995515052818484) (lf 13624270987) (lf 13624270987)) (node (lf 1396180759832100919) (lf 11946606642) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 16711885001) (lf 3227955)) (node (node (lf 100615985504407) (lf 17248092180) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 134151828045866) (lf 12684992669) (lf 12684992669)) (lf 778329) (lf 3539321)) (node (node (lf 122608365592719) (lf 13154394180) (lf 122608365592719) (lf 122608365592719)) (lf 14564270277) (lf 16175177905) (lf 9371657643955939688476)) (node (node (lf 6936768500368374268044) (lf 115458116829196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16174948559) (lf 115457138711704186097745982) (lf 9371765736944066543656))) (node (node (node (lf 112709673787525) (lf 8043699252721969889338) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639145) (lf 8707601877799440515098) (lf 12416639145) (lf 12416639145)) (lf 122610245066955) (lf 3424585)) (node (node (lf 119307280507017) (lf 141296640311308) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 13154304068) (lf 12819292335) (lf 12819292335)) (lf 1777825) (lf 3408255)) (node (node (lf 95119098552453) (lf 141298653577258) (lf 95119098552453) (lf 95119098552453)) (lf 113263389532298) (lf 69827109511223) (lf 9297978754052024352796)) (node (node (lf 3288719401) (lf 1062939681543258148) (lf 3288719401) (lf 3288719401)) (lf 119861130461395) (lf 3416479) (lf 9298122875837170237480))) (node (node (node (lf 783713206245908618) (lf 9298113886230101524552) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916399648939) (lf 97867541135396) (lf 103916399648939) (lf 103916399648939)) (lf 6241820701) (lf 3391829)) (node (node (lf 120407060603019) (lf 141304022548602) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105535) (lf 137454792163436) (lf 2105535) (lf 2105535)) (lf 16174882985) (lf 9297861653864642740240)) (node (node (lf 828759099802157192) (lf 141304022384758) (lf 828759099802157192) (lf 828759099802157192)) (lf 130306155323589) (lf 69827377979451) (lf 9372026939125384740892)) (node (node (lf 16174686353) (lf 134149948997742) (lf 16174686353) (lf 16174686353)) (lf 134704738771141) (lf 3522833) (lf 8855364991469339918380))))) (node (node (node (node (node (lf 9799024772) (lf 6863008546213539004462) (lf 9799024772) (lf 9799024772)) (node (lf 102816619602099) (lf 945846087204503572) (lf 102816619602099) (lf 102816619602099)) (lf 1098999269653364932) (lf 3424537)) (node (node (lf 1187857) (lf 8855365009061525962828) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 11006754852) (lf 138001394393243) (lf 138001394393243)) (lf 14832853197) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 141297580163098) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515697) (lf 137455329034356) (lf 1515697) (lf 1515697)) (lf 7584194637) (lf 8855220860888101011472)) (node (node (lf 163831125229611) (lf 93468555804714) (lf 163831125229611) (lf 163831125229611)) (lf 130305886822541) (lf 1702429936633724986) (lf 7822176178857304195102))) (node (node (node (lf 756688309946753156) (lf 7896161322331974303790) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702322573477) (lf 11007082532) (lf 134702322573477) (lf 134702322573477)) (lf 5973385241) (lf 3424553)) (node (node (lf 945853788618670227) (lf 9372081013107238862932) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227823600260169882) (lf 945846089083928612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8523603999) (lf 3482023)) (node (node (lf 990895282853224588) (lf 141297579900954) (lf 990895282853224588) (lf 990895282853224588)) (lf 112163609419908) (lf 69826572574799) (lf 8855220865286147522584)) (node (node (lf 95119232770189) (lf 16778330234) (lf 95119232770189) (lf 95119232770189)) (lf 5436465229) (lf 139105067180253) (lf 9372026940224896368670))) (node (node (node (lf 1155085) (lf 9298086854736732602422) (lf 1155085) (lf 1155085)) (node (lf 101167352135830) (lf 1228910) (lf 101167352135830) (lf 101167352135830)) (lf 52232909905995) (lf 3424567)) (node (node (lf 118209782210711) (lf 141296774774796) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 115460666966066) (lf 4228341791) (lf 4228341791)) (lf 106390194915959185433296928) (lf 3277179)) (node (node (lf 270365) (lf 17248911468) (lf 270365) (lf 270365)) (lf 1663051) (lf 68727597867061) (lf 9371702679952213475356)) (node (node (lf 61026184060971) (lf 137448349712396) (lf 61026184060971) (lf 61026184060971)) (lf 16174948553) (lf 140754602934462) (lf 7896125290236420390952))) (node (node (node (lf 112711552835717) (lf 9371873833230728282170) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622837) (lf 97866870046746) (lf 16711622837) (lf 16711622837)) (lf 138003676356763) (lf 3260747)) (node (node (lf 32437673631771) (lf 1163297) (lf 32437673631771) (lf 32437673631771)) (node (lf 9371806279240076607646) (lf 134153975529546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 892997) (lf 5756068777307456864272)) (node (node (lf 98967322140804) (lf 1157562555134066738) (lf 98967322140804) (lf 98967322140804)) (lf 42336231399437) (lf 1684412239320891446) (lf 8855337961075482624028)) (node (node (lf 3288670225) (lf 11409670186) (lf 3288670225) (lf 3288670225)) (lf 64327135158341) (lf 3383707) (lf 6862972516317008347180)))) (node (node (node (node (lf 11074117765) (lf 8855256906177794457646) (lf 11074117765) (lf 11074117765)) (node (lf 102266662445202) (lf 11945787412) (lf 102266662445202) (lf 102266662445202)) (lf 119311441748119) (lf 3277083)) (node (node (lf 79724190736521) (lf 9372026965513663807564) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911211163) (lf 9002776810074652622884) (lf 105015911211163) (lf 105015911211163)) (lf 16980353237) (lf 3473761)) (node (node (lf 8043618172539877081226) (lf 2105494) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 2105521) (lf 62129722466349) (lf 9298086833846011674640)) (node (node (lf 95669055742090) (lf 84671523045402) (lf 95669055742090) (lf 95669055742090)) (lf 8707854109071898132620) (lf 139654890217658) (lf 7600842271570151194654))) (node (node (node (lf 900812294652559497) (lf 9371909855430677545006) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675520925874) (lf 945846091768283172) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564384981) (lf 3195179)) (node (node (lf 46732801187861) (lf 9372081014206750490710) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 9224471005331995918372) (lf 12685107381) (lf 12685107381)) (lf 14967070879) (lf 3252619)) (node (node (lf 10551960982613844549658) (lf 1157554857613033508) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 712777) (lf 1648379043718479918) (lf 8855337958876459368472)) (node (node (lf 97318390243469) (lf 10067476492) (lf 97318390243469) (lf 97318390243469)) (lf 7583965261) (lf 9445872513900345131196) (lf 7822203205952626606120))) (node (node (node (lf 42334217805837) (lf 9371900852629469298742) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 1098971777634041898) (lf 3825655833) (lf 3825655833)) (lf 67626072629275) (lf 3440961)) (node (node (lf 963870386419859607) (lf 1157515273583230988) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228243487) (lf 11946344498) (lf 4228243487) (lf 4228243487)) (lf 2105567) (lf 3416479)) (node (node (lf 1319069) (lf 17248977012) (lf 1319069) (lf 1319069)) (lf 181425459019851) (lf 136905641074869) (lf 8855220867485170778140)) (node (node (lf 104465417232554) (lf 9530359828) (lf 104465417232554) (lf 104465417232554)) (lf 185823237144659) (lf 1056881) (lf 9298086847040151207976))) (node (node (node (lf 7527046280383705464964) (lf 8855419042361449857082) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 129752707727386) (lf 1531963) (lf 1531963)) (lf 138003407790235) (lf 3162451)) (node (node (lf 1270046982769180699) (lf 141300398669892) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 401441) (lf 14093762642) (lf 401441) (lf 401441)) (lf 565285) (lf 7600743184681767469072)) (node (node (lf 162731479400489) (lf 1157562556744679498) (lf 162731479400489) (lf 162731479400489)) (lf 130306155323595) (lf 13872528070710125068344) (lf 8855364982673246896156)) (node (node (lf 11879702697) (lf 14094024786) (lf 11879702697) (lf 11879702697)) (lf 102762974726248130400632852) (lf 3293453) (lf 9371765739143089799212)))) (node (node (node (node (lf 92918464454789) (lf 9150422825756193669166) (lf 92918464454789) (lf 92918464454789)) (node (lf 29140480991253) (lf 15838576660) (lf 29140480991253) (lf 29140480991253)) (lf 118761685926038) (lf 3391773)) (node (node (lf 7674638256168252850312) (lf 9371909873022863589454) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001260109995) (lf 882795694300626980) (lf 138001260109995) (lf 138001260109995)) (lf 16980353181) (lf 3211631)) (node (node (lf 51129237069845) (lf 17248239642) (lf 51129237069845) (lf 51129237069845)) (lf 46734412161093) (lf 139104396091565) (lf 9298239956233342550032)) (node (node (lf 24741897609229) (lf 11946491954) (lf 24741897609229) (lf 24741897609229)) (lf 7449731147) (lf 2072701) (lf 8855256897381701435422))) (node (node (node (lf 13624254603) (lf 9372080992216517935150) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 90170020773924) (lf 1499191) (lf 1499191)) (lf 14564368585) (lf 3326251)) (node (node (lf 87421443301523) (lf 9372081028500401651824) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 115460130095146) (lf 12685058221) (lf 12685058221)) (lf 17114587343) (lf 3449251)) (node (node (lf 122606218076303) (lf 11946696754) (lf 122606218076303) (lf 122606218076303)) (lf 1477229061658452036) (lf 13577380161132323012656) (lf 9372080980121890029592)) (node (node (lf 130304812884133) (lf 97865930522636) (lf 130304812884133) (lf 130304812884133)) (lf 7583965201) (lf 69827243729007) (lf 7822239234749645635624))) (node (node (node (lf 95117487743115) (lf 9372026953419035902006) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639529) (lf 7231862351899992031258) (lf 8120639529) (lf 8120639529)) (lf 138003542139083) (lf 3178821)) (node (node (lf 1261056277933719577) (lf 1157532865769537548) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 129755526299716) (lf 12819325103) (lf 12819325103)) (lf 2105565) (lf 3539325)) (node (node (lf 3557138469) (lf 1157522972178006058) (lf 3557138469) (lf 3557138469)) (lf 120410416439435) (lf 136355885252788) (lf 7379517370382741323804)) (node (node (lf 104465350082702) (lf 10335928346) (lf 104465350082702) (lf 104465350082702)) (lf 118211795902611) (lf 2105585) (lf 9298113868637915480104))) (node (node (node (lf 96217938911371) (lf 9372062984415078187066) (lf 96217938911371) (lf 96217938911371)) (node (lf 67623924949035) (lf 137449289236506) (lf 67623924949035) (lf 67623924949035)) (lf 9224371956933029609626) (lf 3293523)) (node (node (lf 102814874558611) (lf 17248141422) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 15838593132) (lf 1564857) (lf 1564857)) (lf 2040009) (lf 7822122127965194256400)) (node (node (lf 101716168319113) (lf 1157562559026380908) (lf 101716168319113) (lf 101716168319113)) (lf 112713566560397) (lf 1153058410180837560) (lf 8855401011470265925660)) (node (node (lf 11879686289) (lf 1163382) (lf 11879686289) (lf 11879686289)) (lf 121510330785989) (lf 3440913) (lf 9371783753541599313964)))) (node (node (node (node (lf 92919001391241) (lf 7896134300734210031662) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716973740197) (lf 16778215444) (lf 101716973740197) (lf 101716973740197)) (lf 5973401673) (lf 3473695)) (node (node (lf 14161207443) (lf 9372026966613175435342) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 909817292064899108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8523604055) (lf 3375473)) (node (node (lf 846764701413228684) (lf 1157554856941944858) (lf 846764701413228684) (lf 846764701413228684)) (lf 117111747322053) (lf 138554573168812) (lf 8855139800492854706200)) (node (node (lf 90673421238059478307602444) (lf 15838806124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 122059751022794) (lf 114852675792889672121417788) (lf 9371873817837565493278))) (node (node (node (lf 11476885643) (lf 9371846809433940754486) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 13154566212) (lf 101717107957911) (lf 101717107957911)) (lf 14564270233) (lf 3277107)) (node (node (lf 118208171548823) (lf 1319048) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 11409473578) (lf 16980091053) (lf 16980091053)) (lf 778273) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 17248583748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 119310502109321) (lf 1153054011597390000) (lf 6715371533333206204444)) (node (node (lf 8707709976289488486564) (lf 129751768203276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027448465) (lf 115457138711701987074490430) (lf 7600959370658021179432))) (node (node (node (lf 95118293082253) (lf 9298077849736501100602) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 738675008666370074) (lf 12416639129) (lf 12416639129)) (lf 138003676356819) (lf 3457353)) (node (node (lf 828750302635278472) (lf 1157559254048997388) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 137452107808836) (lf 12819292319) (lf 12819292319)) (lf 2105553) (lf 3441023)) (node (node (lf 99517145063557) (lf 1157559256062263338) (lf 99517145063557) (lf 99517145063557)) (lf 119860459298954) (lf 66528440148023) (lf 9371765730346996776988)) (node (node (lf 3288719377) (lf 90169483837476) (lf 3288719377) (lf 3288719377)) (lf 117661972979858) (lf 3449251) (lf 9371909852132142661672))) (node (node (node (lf 927828394321764490) (lf 9298239987019668127816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916399648923) (lf 107763145932836) (lf 103916399648923) (lf 103916399648923)) (lf 8389369933) (lf 3424597)) (node (node (lf 120409073885339) (lf 17248206868) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 16375513198) (lf 1548473) (lf 1548473)) (lf 16711753897) (lf 9371648630159615164432)) (node (node (lf 1400875) (lf 9396355084) (lf 1400875) (lf 1400875)) (lf 114912724033677) (lf 68727731871803) (lf 9372080982320913285148)) (node (node (lf 1466419) (lf 1228820) (lf 1466419) (lf 1466419)) (lf 134705007206597) (lf 3178773) (lf 7896161321232462676012))))))
set_option maxRecDepth 524288 in
private def p22641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc04443af8082001a011c4c10ba2175442c85d710ae174c42d84df09b6135c1d7850d0a161fbc420896300462eac1c48393006e011c03080690e121d7c0a581eb09060ab442485f50bba185c08d811d17461004210842d10a21cb41eb8b4f1759258e2e885d510b2136c188830b04b22ebc5d448c380b2001a011c5d10baa216442785d310b6151401185531189008e2e885d510b2213c21285d310b615142e4856f0d6a177c2fb85d710ae0ebc28588410a1a1fbc26084df09ae008c42483410725212602380610e12052c4b143af898217442ea88590bae215c2e9885b0b92230c1a08023075e1a8c2ef86b5175e21244278545084a15ba424c5d10baa216426088c3175e0d042eb885700460ebc35185df0c4e25a4424842d0e5a00943de84ef02e12ebe12b82590f7a009439648498982230c1a085d10bae215c01183af0d46177c35a85d510b2172426d84d70ade150420443af898217442eb88570b92137c26b84cf0a720ebc1d583b7108221243848393011e0e8a011c1e903d61ef40118708975b136c188830b01c52eae26085d10bae215c2e9885b063e2104285834111852e8e07284c10ba2175442c85d710ae174c42d85c909be136c26b8311060a102409185410ebe15bc31481130d6a143428585df0fde21042fb839300c21c245cec1eb12c70edc04644c18ba2175442c85d70ba6136c26b851d0982258c2128429109e20fc18f8400968f07ac1db853885530aa42d049638982175c2e9851d0a3e174426b8311060a1b3c4b1875f00d2049a4b1c5030ba2175442c85d710ae174c42d85c909b60c441858483055a168431486cd05d6095c12c85dd0f7a1cb435080e30a7200941d9883e8d9f17442ea88590ba6216c26d84d70a8215145a34629855a120c2b785a10d66130e36786cc8983175c2e9851d0a3e140c2e885d510b2215c42d85c909ae0c441828ba30f7a095c0f48bab098615bc35986b50bba177c36686a30a7213041db85a10e120ab40308b9c8987130c0aa85d70ba6147428f85d10baa216426d84d706220c2c2108425085210b4428884f107e1cb41eb831f01c6102400e8007164a0164108818d12c5130e5d585d10bae215c5d187bd03d2175442c82570a061724314856f098614e435185df0c4e05c25d5c5d30ba2175442c854310b52ea6071872c974f137c188830f174d18a62e885d710ae07a42ea885904ae1ae42f0862902e12e9e03080989747175c2e9851f0baa2e8c2a9855507f6056c4968ba589de24fa32cc6870cb12e8e2e885d510b2174c42d8543129d2e8635b86d0973707a429c4b9981d615fc4944b2b8246028400349638ba6175c187830512b706f428f492f92b6236c0cb892e924b175c2e9851e8417174418284d70622049c3af88df120a044c492820b17322cac003803911f1082e2e884d706220c2c1828963173600fc0038905024e1d7c5958931046a082a4b1c8df0ba22e7c4b1875e973f135c1888305024d2e76093875e92c7258c2e884db06220c2c18280a1013608bc0708905107202a4396496392c624925cdc92511be174426b8305062204943af896382262412105c839042e258c14a820a9657174426d831106162cac005884f01c602ac3964b9992be237c2e8830f060a24c40de81970fdd2e5e14c80a104212e561cb897a972700e40874b918266041a5c7c0030002135c1888305020e2e3602d81269717028c01c8006971311241e84b878bae174c28e4b858ba212dc271410185b204040a04b8383ea056c0be40fb85fa133c0a040f781f603dc0034b81829e048a5bfc2b9029e03e40914b7d87be11ca085c43708050426085800502111eae1dd84ab16f21eac271835111af10dc19548d591aa235c1894b7b863e12341c54b79890a121c19547ab87760e82168c7bd05a21eaa5bbc14f092a01a409246918bc61a4426346398c721a9c36946d98db61b62555caab08962a925bac0f316e719cc5b8c6af0c19233646788cd06252dbe0fa82b702b606f25b6c4ff0aa5037e0a880de92072404481831296d712bc2394933926624d41894b698d3218ca5b3c36306952d961a58b1f03092d8e1a68b618cca19ca5afc6110cb71a1c36445bf8b96127c2df45d98cb61764331834a96bb0a5c0c94b5b8b9616fa5acc6730d8b1abc3624b57806a069c035466d8db619b25aacb1f06992d4e2eb85d30ba22284294889c96a3135c26780a5014211d25a7c4df09ae001c006800907252d361878305002600440e14b4b80622cba31bc12901e5176e2ed863696930d3c58f81868ccb1abc3324b478806213a5a2c5d70ba62cd259bc01106ee0caa35fc5d70ba62cda305c11301e202d430585ff8d7e17fa5a1c11301e12d06296852910892cfe2a38545167b080c59983d096771a1c33b4b398d3219d259bc1a90a3d2cd61ba851c966719dc343864096630e5c4bc4b2f8022001a596c5d70baa137c26d83450a012cae26d84d700261022594c11301692c9e1fd85528c4b1afc3124b258baa174c1858305045a1552591c60b0bd31afc2f44b218d3218fa58cc5d50ba6089c2aa47eb8bae174c58c87ea963f18d458ec6870cd1195e35f8656963700740714b198bae174c287851310651fae3f5850b0fd12c5e04e8006962b044c02a4b1380122c460188006961f1b0c32d46318d5e18c2586c397069d) (ReplayFast.packedGroup 6 0x1dc08041df86220c2c26d80e30ba2175c2fa8147004a22041da808a8183030c2eb85d109b60c44185830503ce078c0ef87e3100620d40ad8b6f0316038c116801b0f7902ee2e885d70c9a174c45b82ad028e175445a85c9017e02ec06087a70046094416582f30ba2175c129883b0baa136c188830b01c613042a38719003e14022a3c0c30bae17440f381e303be1f8c401883500362dbc0c580068983175c2e88021004a1c640f387e284a7187430285d10bae051c2ea88b50c921cd412984bd084222b441f80bf01821e9c01182cb0261094e2e885d70baa22d412985d3116e151c26040b98ba217542eb88b5017602e4456855f004519261298147085a02a406a447f8292120c054811c868b17542e98b2683cb026c096c033000d046e35b860681eb193c17940c589ae0c4418280f50245030e2eb85d10baa22d41a2890f0c2a001c08d87a70186031401188ad0abe254a08dc5d10bae243c1a28615000e04b439a81e50a82175445a8259085a172408d85dd08fd046e2e985d10bae22dc182890f068a1854003809b09ae0c44091877d055a120c096873503ca150404f8149008e172426786170d9a046c2ce80e90af211d445841e58ba617442eb88b70baa22d426d84d706220c2c182809d013e026c1178403024620ec45281e50a8e24121a2c4df09b60c3c18583448c2b00c44764345801e0024008817d068a1a9a2f3c6070d6e17da2f1c5e30d0504b641f812d016f175c2e885d3116e175445a85c9016e210405d80b9013a027c04d87a70efa22b401184210abe0944165892712e2259407480e7167e15b435e823d0bbf1794324412d909220fc02385d70ba217542e98311060a0bf40038035006200cc01b85df01f61df43d38851129e214c01180c1115a128409680e710ea0a741038554825b174c2e885d7116e0ab424181470b920c1417e811b0c2a18642f385e30c361b54096859d058e15e4151887490a7174c2e885d7116e0ab424181470b92135c26782cb10a6046c30a86190bce178c30d86d5025a167424d857908ee22c2429c2cb0ba217542eb88b504a2174c45b82ad0906172426b84cf060a0bf407480e7116221d423b829d0af207fc2ce823b0d96191636d864490a317442eb831101f61e9c2e988b70baa22d426d84d706160c142a085450a8e229441d8403045e2144068820710ea039c48b48518ba2175c18880fb0f4e0f5445880e911c5212626d831106160024071484189ae0c44182883f0136048a2efc4d706220c142ef483f86220c2c26d80e09073078429c47ef807a001a08ec2ad02390aa62a382a88d131d5434445f98c0e1adc34645e18bc217e23afc69f0eab1b6c30d472d974219fa384c6c30d591a960bd81668a1f175c2e985d10d4a143c45b46cf8086070235cc5d50ba6174445c855f115d143e28788048d4b175c2e886a48d4f175c2ea85008d4b142c28988028cbf0d04193465d802e006428045fd8bca17f2316c5d1170e174c44885d7111e14144a34629814a001a2efc033024513062e4847f8d6615ba19bc5e10d490c5e1858305037f150411a4057861e0c1402b81610012070a02bc4df06220c3c1828007037e056c0158057012a00ec0e041bf861e0c140e18035037d0aae2b783370d721a9c32f420b8baa174c2aa41e5815a02ac3aa40598012001a011c5d70baa174c2e885c909b6135c42d885710b2008c41f83b308520c5c15580590fde079428685390d46177c32e820b066d01662e882ab0baa216401185d310b60c2c18280590a8e20e411a85d70baa056c280420b862a102202fc5e50c5901662e885d510b2016439682590556175c42b8023107e10a41d984c10ba6216c2e484df09ae25d42b7850b0d7221042f0865f066e017c18a839280b317442eb88570ba6216c15584c10c5225d4285884108fe0c5c26d84d706220c2c204840301c22d3404f800700b2082a314c47f05560c5c01184c10ba2175442c85d310b6136c26b830f06160c142a3883908121b3c1178b4d014a1ef4108832700b206340e0447f85560c5c2e885d710ae175442c84c10ba6216c26d84d706220c2c18287ef0a1a25d42a38839081208d4071800d08f305ec0b242ab8ba2175c42b85d510b2008c41f8429076613042e9885b0b92136c26b831106160c142a085550c521fbc0f2850d055614e435086a30bba177c36686b50b4215bc241847908fe09643af885310821cb40918b7f01c603f45a746298baa174c2eb80230aaa14042a084c10ba20c3c18583051706056c0df81c3006a002402f872d0f7a08b202fc0470ba2175c42b85d510b2008c41f84290766172412c856f0d6a177c31481490bee1d7c02f870903d60232314c0470ba2175c42b85d510b2008c41f84290ba6216c2e486291092142c384806110811ef626d831106162c5c07043178ba2175442c80230ba6216c4278545062e0ca400180111746082a18bc5d30ba2216c2ea8859109e15142eb8857004620fc26084df09ae0c2c182831710820e4c0238ba312ea14343f780610e12214412b825317561ef218bc50b062e25a25d7c52b12e52eae41c815b04692ea626d84df06892e8e2ea85d30aa5258e18f8408909317442eb8857076e07ac0a585d510b2172442448518ba6174442d85d710ae0edc0f5814b0baa21642e48545084a21262b786b50bbe)) (q (ReplayFast.packedGroup 6 0x2dec1548043163206f2046c077076e07ac2e484df09ae0c3c182808d0bf61a4c31586a902e22d1c0aa850303860e4c06040e7875a015c2e985d10baa22e403b804701ce1cdc01080250e361f940a581eb076e095c04685fb0d2618ac0b740e78ba617442ea88b9085a09640a485410b92035e2b786bb0d26182406b405780320eb42a085d30ba2175445c80770bae172426f84cf061e0c2c18282fd110614041d9842902f61554116805701ce1cdc0148259011e15bc1d181d50d6a228441b86b70a560784351853681cf174c2e8807709be133c18782fd0f7a00dc01a8031073e07344508079906e14ac47b4057860a0c2c1d685d70baa14040bd85d30aaa08b400c85d100ee0c4426f84d7099e0c3c17e81270efe015c39b87bd003e1c6c03c81bd008600ec01f818d03160e7c0a08879062e20dc45080e70a56248a03cc5d30ba2137c26b8805124a012406088db119e0e3c0cc804311a5015e182830b075a175c2ea850102f6174c2aa822d1746174444180190a8222e403b85c90622137c26d84d7061e034c12c80290556025418a8401014a001c01d803d16de0e2c03c880480330eb42a085d30ba2175445c80770bae172418884d7060a000c004820b024e1dfc0a38019110614041d984290036005c39b871b04b207ac2b786b50d6e17dc351808d168e01242818057100900662e985d1060a135c1888009024e1dfc0a3800b0a82175445c80770b920c3c00e80190e6e1c6c12c842d03d60edc2b786b50d6e17dc351808d168e012428181c3100902de2e985d1016d0eb62e985d10baa22e42a083110616136c071873704b21724216856f0d761a4c30485d30ba2175445c8737085a09641b5c14901ad0aae1d98429055502de05b83ad10b50aa62e985d10622135c267830505fa010c01e835500820a740a0812510f21644154877e823b120c08e836b0b4103062eb85d3018218b21d6c6b912250e86025862c8233120c15685a102320dae36a86930c3103a607487790ec603b439e40e981ce1e640748872837f06fc1b5827904f6255a1b5c96104ea259a18bc5d30ba2135c267858f08ed0b162f286228553174407381bf923224a413b891a81d7175c2e9862d0a4a143c0df40e781d6039c3d141e38ba2078c3a9425392aa245c49a824384f606120f1c5d30ba220dc4188b991031077e0758928837f1744187830511b60704061c0c30dfe013c38240c3809601343a440778bae174426b8311060a030c03b81270ef90306292850f11b502f648e8369119502ee0068006816f0c2c17e824280f30c1418781bd0bae174c31685250a1e24ba03bc5d30ba2175c45b82ad0906175445a85c906160c1403b85dd0d9a01e405b8503055216840df883a816f02f403c80c30bae174426f84d7061e0c2c18282fd03860e3c40180c103be23340cc88d3008602dc5a780ba816f174c2e885d7116e01dc2ee86170186232403c830b060a02dc04e8735045a11fc41d41df818217442eb80c3060a0c3c03c81c31006067449640c18ba2175c03c80770bba1b342e988b7055a120c2ea88b50b920aa42d08317107502f603c80c30bae174418783050c5a2e1c0e188030a1e02e602788da80f3174c2eb80790a3a175c2e885d3116e175445a82ad00ee177436684830b9201e428185a10a8a22942a080b909b6135c4b14079817201e400580770bba19f42e985d10bae22dc24180c30baa22d426f84d7061e0c140608393071e0c5418f88a50a8a10941f880ab0e6a02f40128b4f0d9e0592060c0b900f2002c03b85dd09b6135c31680c103c6094c0ef8401013e028c47f8113120d094e0f180770bba01e405c80c10c5a002c06184db09ae0c3c185830505fa232446a88db06ca143c20088d90382027c128c043000d077e06185d70ba2137c188830f060a012c02781de83c701e41a080b883bf1c6440180950382040601d8006818318b400586cd0ba617442eb88b7055a120c06185d5116a17241878305114a151421285a10a1e0704080832b0181040633e86170906051c08e836b07e1030606185d70ba20c3c185830505fa02ac39a80bd0042001c38c8043009623641b288d4817b0c4418584db016e038205cc07902f61a9a03cc5d70ba201dc2ee80b9114a22f403c85d10bae0c4418584db01c61cd4054883b09be0c3c06180990e321a9c05d815b0092200a05cc5d10bae137c18783110186026438c86cd0cfa185c2e988b7055a120c0a385d5116a172426b8545084a168428180b9023a0fc40258315072618b205cc5d70ba2136c188830b015602e205dc0c3117502e6071873480f317442eb84df061e0c4406180990e322ea418f862d0096234203bc5d10bae051c2ea88b50c0a01dc39a842d04b2035a03bc4db06220c2c07080c30ba217542eb84df06220c3c03b87190132007c010850080ef17442ea85d7116a094c41d80c100ee095c0ef87e280ef17442eb8253107602ec456864d028e174c2e885d7116e0ab42e486b30baa22d421080c105e61a2c26d831106160c140718077001608d42a0856e80ef0c2c2e885d50bae22d421085c9060a01dc00387bd017208bc2a0856c80ef17442ea85d7116a10842e988b70906051c2e484df099e01dc3d384a1059e131c41a83b1075a18b444f807906a60e8203bc5d70ba2133c18880bd00460b141648875106a) (q (ReplayFast.packedGroup 6 0x82c0b885d70ba6174418884df09ae0c3c18282fd11e200dc020835306ae0254463812511c614742c681c111ea23f415180eb033609ec1d3857b0fe902f626f84cf068e0e7a05cc36903360b92027c04f017200f44a140b9809e082c0b885d70ba6174418884df09ae0c3c18282fd03a623dc47880370082025446381250172147c47a819b017a030c2c6835501d6062c3fd40c391c6174418282fd11fa0a8c13d87e70fee14b43f840bd8bae174406187eb0a5a14a43fe40b98082238c18880fb09ae0c1401b81250416175c2e985d1061e0bf40e0851d06aa163447e82a301d216dc47d404f841605c42eb85d30ba2137c26b83470552147c476803100720e3c05e858f0b1a09bc221804f0c5a0d3433486870c6a06140c380b90a5a14a444340b991ba066c4b9404f89ae0c14188812504160c3c17e81cf0bae174c28f81cd041605c40c681df01722d243f5852711b6013c3a740b98bae14b42948b530ede144c05c41df8bae174c28f850f128d06362eb81850c6a1a1c334834f031a149c29687e8839b23741b48972831b174403b850f175e1fb205ec4d7060a0c440188039024a175c2e9851f09be0d1c1c7820b02e2133c18782fd054611dc05e8317055606340e781de831b175c2e9851f09be0d1c26b838f0c5a07340c643178c5a175c446885d110a149c12c40bd868e135c2678477060a0c4409285d70ba20c5c05e827b089e2184437876110e61fcc293804f11b902f605e891e874f1fcc2be8800862f23841b48976855318540ca820b02e2175c2e985d1061e0c140e0851d06c623b4154858f0b1a09bc22182e596aa0612154c30f04160bf40e784d700720c1410582fd05460c4409285d70ba60c3c0e0851d06c6065416386690d0e18d415442c7868e135c2678477069a0d2c15581df83be078e296852b00ed077e2eb81e30a4e20543a7858103bd0aae491844f12f50aa6105825284b3248c13d897a84af0e5c1a5420b807623b20c6c8e10bae174c26f84d70a3e0e3c4bb8369031907362bd8888831b18b42eb85d3110e062e29387f90a1a22220b8c30f06160c1417e8932825f0af4060412d8b9e2e6a093c52f02170d2c58e869a81ef12b42e340e78966104a06bc24104220b6406440d58782121c27140c58b9e14da060c14f024d02de0fb81c0815f0ab42cf40ad89720b942e340a9801a197a046c4c9099a0e3a02bc43109620eec271404d828a0e9c025c4c70d1204c2024c4c70bf2035200cc3050616135c26d83110ba2174c00c8049011a013401d804b015a1cdc20480a900ae229c093877f015e20f411a822f00161ef2056c0ad00af0124025804d0076023400c80b7120a001c0058056815b023400c85d30ba20c4426d84d7060a102405480ac8097023400c85d30ba2175445c831109be136c26b830f060a02a404c871b02962eb439b8259085a012c35b860701aa1024056c12701ad012e2e885d309be0c3c18880a901321c6c0468077029617242fb86a3173a012c5a3404d809a02a605480490062174c2e880770622135c18280ad011e001c38d80c1029607ac1db808b0efe17cc09180f7018a03e436d80e510f21ea4459861b058e126c09740ad8ba617440548049006202b43bf80c1000d02b600c830b060a17442e984db011a135c20488a70baa22e40568549107a08bc18880a9009200c459540ad80322312054c08d0012003c056404d811a00642e985d1061e0c1402680a9001606f402b88051262237c0cb895e8153135c26f808d01520e2c024803d0ba617440038b9f0efe030604680190ba6174426d84d706160c1420488a7016e02bc055883d0e6e1ef411740a98ba61744187830511222e1c0e088050182013c5cf877e809b174c2e8831109be0c3c18280990e36039c02680a9038101362e885d31122201402680c081cf137c04684d7072602a628180770ba2174c26f830f0622026438d83b703d6052c2e4812c811b01242e985d100ee175c2ea85c90622137c26b830f060a02a40468031007200ec01e81250efe051c07380990e3607ac1db810b0a0604b65a386a90d2617ec045410b89be135c187830503820e3c07540e786821404193817b12b60e3a054c0190ba6174418884db09ae0c2c182800d0022004c093823501c61dfc41e8737015222f2046c007011a02de00c85d30ba2175445c830b060a241405b88a70a9220f4117809d11fd02362e985d10622136c26b830b060a039c1a080e30e6e02dc45380ab0efe023409340b78032136c26b80b681cf006426d84d7065202de20180a507ae027c05b40d7914e02ac3bf40ad8032174c2e8831109b6135c1858305046a038c02b8409107a1cdc48280ad114d012e02385d30ba2137c26b8503173e0e4c3bf804b1121023600c85d30ba20c4426d84d706160c1407181230e6e00cc00380a30142042c11788a7015a20f203cc0a30259012626f84cf061e0bf402440578032174c2e885d51172136c26b830b060a08d4204883d0a92229a024c3a303aa174c2e888a100f201da012c6a900431a4c2fd40198a82174c2e885d51172172418884d7060a039c093877f028e006439b8259085a035a00cc5d30ba20c1426b831101ce049c3bf8147075a015c1a080190baa22e426f84db061e0c2c0708021004a1c6c3f2855304ae100404f8007011a012402588051122) (ReplayFast.packedGroup 6 0x244a061c04f02ba0a5407d80eb0322030c1a8800703a605c20aec4cf09ae006423a84db0826255403d89528187013c2eb85d50ba6137c26b830b060a0644107800703a605740b0851d07160c8c061407b8ba201ec4a54171970e057203bc5b70b0d006605281d3009e001c2eb85d312aa077c14a8953129616dc00c807702e2062428f894703c6142c316417183a6013c00385d70ba6063c0ae851d0d7e05c449683e106462e920f1c04f0bae175426f84d7061e0c2c5a783930642004c0be850082e3135c267847706a205c20aec30f060a2d340e1815d00162cb20efc0a5009e001c0c8820f02c224b427684ef129e0d1449f41d3809e001c187830b16960024007817d165905c6027818f009e175c2ea835d010219745d34125889e0d3a076c8fd0036174426f84cf061e0bf447d812502e223cc20681d511ee0e8c2db80ed03c620ba0b8c01b11fa049447d8023009e135c267830f05fa02941f181d511ee064c2db8295003201dc23b850511ea1afc5a288e509de23ba092c8fb0046013c2e884df09b6133c18782fd0826075447b83a3032616dc137812506c223c41cb889b052a113c47141258032102c2ea85d308860f542c385530d8223e436186ad0a86158a074c8490622137c18782a8803723b401184db099e0c2c17e82450036104c07481bf121d03a626d84cf0826174426b84751296254c4aa807b928a245c2db840d089a22a200dc2fd0616091403d80a3121e013c18884db061604cc00380c901d2006c07140e98bae175418884db06162c6c280407b85fa0c2c122804f0622136c26b807b121e027c066800707be038c005800d164a102203dc4cf09b6106404f804f000e0c1417e82a102e20c2c12285d10622137c26b894b12a6074c1cf807b00ea0324424812512aa24e448b88d10b6e09e407487630e160d441d041d3860a0bf4150804f0baa174c2e889551272245c2db8279003221dc433839712860d841ea855310d615144a7417185fa0c2c122804f09be136c267830503260a84051825308320b1c1f1839f02060212076c5d70ba2077c40f4023804605c205ec1970309008e01188ed0ba2174c2c7858d0886252c18782fd039e09bc02785d703a60a6448b895301da250c2348945081a0f4c33a86730d321abc319860d030a03cc0ca81290a3e02f403e808f118103b61cb80ed069e251c33486870c6a13940c2894f03322c6449641d3861e0bf40e784df099e0c1414e846f073e074a011c02302e1048e2c38b5907a5030e2a9823480470c3c17e81cf0046048c05080c3009e0c4426f84db099e0c2c14f824911da04cc03e8007062e104c15580ca862f11ac5c7429f861e0bf40e78023024623b414f890e858f11ac1f1429f8142094e027813304a601f20dfc09b02660342091c95512960bf418781cf060a0a7c01180c3009e254c2db88ed12720c5c13b82c7121e0d4404d8133021d008e18782fd039e23b4061802312aa06fc18282fd0546174418884db09ae133c4a9894b122e16dc13d831706a221cc2268945014a0f8c1088419018e048c07441bf809e175c2ea831109be0c3c1b0835d16a20204003805d0cba0262011c30f05fa0c14151804f0bae17542e985d109b6133c1858245037e25544a9894b0b6e21dc011855f10da243c209809f000e0c5c4608b4f001600244ad431780ee00642eb85d30a3a18b42858946858f0bf418582450ba20b1c4a9894b0b6e078c43342c78bae17542e888111032205c40a88070aba149c4bc42ab90920aa600a809884b315544a74253809e001c18884db0616032400a80e2841716dc29841df912e14a444a40c3818623b426f84cf073e0bf4027830f039e074e487818d826602120c5c6c30d2d03ee027831109ae0c2c18282fd04220924099800700fe2e3408240ed8bae174c28e851f06c606545b240eb809e0c2c17e80a10422043c09982488187135c267830505fa0a8c23b80c301d625844ac8919089e25744ac85d30ba2137c267839f072e063444d857d113103ae26b84cf08ee0c1417e82a301da25bc4b5830f05fa073c075896c81db03b426b84cf08ee0c1417e82a30ba2137c187839f01f606340e78b31102620642db82aa81f70c1417e82a3061e096413d81cf124e03ae2db80ea81db175c2e980ed12ee147428f8363032a060c31a86870cd22e541a540ed860a0bf415180ed030e18d434386690bae174c26f84cf073e2e5443288630a160d2a076c92909ae133c23b85d50ba2137c26d84cf061e0bf41cf8b95039e25f441188251042156c2ae80ed103e202c3c780c70831030e26b84cf08ee0c1417e82a301f625844ac8919089e25740f180c303162182061c4df0185062e0f185d116a615f444d40fb838a0c1417e82a30bae174c4a180fb0a3a147c1b18b77032a0b1c33486870c6a094a07dc4d7099e11dc18282fd0546137c07d89550316074c0f1839f0319074e2eb85d312e60aac3f9886f0a1a21c20e6c011064d06362e985d110c2219c2bd886481f7071426b84cf08ee0c1417e82a3032a25540c581850c6a1a1c334818d058e2ddc07d418d831a0d3c2278916831b175c2e985d1069221cc43788710a5a142c4b9418b84f6245a07dc5d30c5a217c2bd885c81d7174400c88310afe206205ec8d10336251a027c0bd007a137c02780c3899e0e7a05ec04f017a)))) (q (q (ReplayFast.packedGroup 6 0x1c0508a3c825713942ad40f5868a139428383b1013603d40bd898481eb07fc04d824701ca1394009815502ca059c2fa82b704de09c413989d3088a08e44878909121a242c2068397030607140e382f301ea1304129812b02da04d41738a4904520c4a173c09b000a0d1c0d781f7135e01f40408369026e106c1cf83b90f8d04d604d8005026a02141738789096e106a222c01302ce084c1008641163a18ec58785368763141c1a28013000e158c01c8507076205ec4c043b18a0e004c281817f02ca059c2fa8195056e26b44fa88e711d609c413981c1081a0e5c1b481d901da0d2c22384450cc61984333857d161e17a459c82390b3e014c1e781e508460ed41d845f58026175e0b28167032a084c125456d80aa10b6216866a8a6f10341cb853689ff26c401889d6868b141c1a2800b0026139c4d4434589ca139c00c86170a0e252456c8aff07f60d5419c833d09fe117c11383e11596175c27286170a0e140c1a280e50bea191c1a5834d072a110c32489fd14a6027c5a589cb1446066c08981850ada0152324c3470bba0fec1aa83e107ba0d0419c833d09fe001404f82130456106410184c9011a12d431e8b810c6206140c38195038a0594035808502ea025a323c4e506c602a42ee89aa868b13941a28a79171627f21a2c34507f60d541a08339067a191c1f080a3131d191e236892108bd13fe0b384ff0aad190e23680a307c518fe15b81ed062518de2a885928c5b05ec4cc462b87ce286a1b2c36906ca26e2313c2230501185e30b8aee8c470994310c43b01c1186e0fc83208c33139c56a46178a0e27cc307840d0c2e29c42bb83630152268230bc0130a72291a30ac22702cd184e0648435082505c627389b913d628fc019813302e22662308c25d02cd183e2738ad88c1b089c106460982f2181e11481668c0b004c0c6c18d0c0718d4320855e8bf7003c58845f98cd6176c3338b210abd17d633585db0cce2c84009855e8b230914064450789d2139c2838a7e8a5f0e5c0c1450789d2141c2728a8907f6166c194800d132114461fd85c88a130294108450789d2164454141838a12141c288852f0306176c34e45f3931a09d44cb45af868216ba2f8c5930b1e0b8407b45ef8b2a163415a83168bd7098418745e5814a083a125c18503bf077c101424784960bdc12345dd87f60caa2e4c5c907c1175e05180a514e209d4565445f88a6117c27145d58b260c5c17a83108ba70fec2e8c3df0b93000c19545c787860c822bec6630cce1c245908b390afa159a2e2c34f0b872d841e845bd89ca27822ddc3eb079d15ee225857a8b6b2d841a745a1801a00aa2c8c5a10b2116ce1a083288a130d2c093866b0a12176c0c145b1807205740e8813308ce01f41df839e8b4313a45438397081a16841a586671672166c1e7899107ca16be00683288b43166c1b18369064e00444d9459f872e0cca076c0ed06991676221834e8afb15ac2be459b868226422c8c4e909ce29fa0c6c01316762c74225818c8b0300e4099807c85030a04107457f850e0a4c1894385870a0caa2bec3cf04020f9410985568af70d3c5b085128aef112c5b185128adf078407a456d884a18d22b1c033165d157e13a855d84060614109819502d10136167804c8ab727a44fa8549844e15122a3c0130655151614c85438142083a29fc01302d114e601c809b000d14de199853586960cd41b183268a5312e4335451388960f4a287c337075904760a3811c815b17440564119828e046206bc09d01ad02be2e680ae8a1b173c41c450b8b9616ea282c5cb0b7902260a5808889bf173c29c40d98292036226dc5cd0b39135e2e685a0899f17342cd44c78b9e14d2260c6930c4112e632586428937192c309447f8c96180a216c64b0be110a63438610884b1a1c2f744218d6e19fa1f8c6b70c8d0f5e34c860e87671abc2f543b18d2a131a1d6c68f098d0e9e34684c687431a2c26342f38ca20bca095c1450255022e0a5808a826305140984357876604b2097c063025d03de2e880f686ab004c19443538b9e2d1a1a4c00f16ad02660a980988127054c049409782a6025a04ac153012904860a78120823f053c08f4143829a050a09fc14d027d0c862eb853e81c7054407140e182a2038218bc5d30b690c462e885c6861f17542bb4141829a0502185c5d10b890c162e885c285fb174c2d942c78ba616c2155c5d30b5d030e01a80c28553122c5bf429f857a2dda12cc04306c1094e35b862683cb0bcc32a865283c7061c0efcb690c7d075e099807e83a700c4047806e83a3026c0998b92831b0d341e8836307ca0caa0b8c08f00f9057601c818c81f71034224834f01db2d841e940eb83a20be40eb40e98b0e196c33440c3835a064203dc00903c9013e22683d0804711341e9401b8d321b1a00cc023003223b42e885d30b1e0a5c14d89170b1a110c13784db099e0c2c17e824512a6006c02784690826251420683d30ce6243c35780d10c1a18da027c94b05fa0c2c122804f09be133c1cf8943072e0d3c33386990c1e03cc4878129019201fc0748006803717442e9858f052e0a6c49c89530b1a110c13785d5061e0c2c18282fd003611a44a2840d07a619dc34386411206080c109821b04b1006e26b84cf08e6027c48740198046006c07680c3013a2d4405084db099e0064209895500f6) (q (ReplayFast.packedGroup 6 0x642448c4c909aa0e7a06fc0df004d03860ca81d281bf037c070843f0055223e2178400911b01ac03784951701053e0a7815300d51026217840888eb0d74255847491130adc1578616910f0b7400c42a9855201ca442c2d505491926324806e910709d4101468b86c2201434548818992132c204487989aa1364204487783e2025a0ddc1bb03660a9243ac44b069921ce052820c90e309bc2f2486f890a12341af486d881e0f7a346c4690d12150e3468360880f0a542a14405880e134c202486b84de07140c948678432219613c844d1679216e088819500e5143e2e7850e8d8f010c3634071806a01c2367c6cf06b90476156811c83c30ee442d402583d60092062c1e101891f1e1ba87c68127205404941198b9a04623f5c33d0fd50d6e01b835a85e700fc17940af890602ba09fc2df027d205e15e88168cef0f2c33b464d807e193233ac0a507bd09b613686748cfb124c33e412f892204ba431c04306bd218615f885f891e0bf242ec22b02c5216e1dd832690b30fec1ef885380060ca2263c27d0fe900961db8089004a131a428c489058d212600781b902c9031629580c48f1f0c1c180878e90830db419383bb06b920fe24184d68a1f0edc287835290770e5c2bd4839806e0d7a27ec4fd0a41131e0f584c6906f16dc2b44831806e0dec1af482f813e1062139c2730a0916ee20685ba904b09e422781250b6e03a22ecc39706520cac19a83630bb2167a0e1c1ed038520864108a0b07d22a62411c48b0c9120861f383eb1409207e050827f041d206621d80e2827f031c25a813e902f01a435f481583ee0262409c3fd07fe0a9a408c37506bd202e15b822c900f008c2268b74900b0d7c1dc83609007168c2c94801858e0ad411185e48ffb121c1c747fb800600045c847f9852a185a3fbc00b02011fd60e581c905490e1600883848fe7154c13385588fe302843f6c20f04b608421adc37706b51a7616a81690d3a059a346c3b90c7e0f8c34683e08fd70fcc19447e987d20f423f3c3d116b216123e3c67f09560d7a3dec5a30b26163c17180f68f57073c03e47a9838a082a3d1c26f04051e66277893a8f1f081c1164779801e06e40b4464f890a12a43274761807204cc0e8809b0ea704142f3c48b01810f26016802708620f24153441b8bce022a20bc41b0996105a3a4c2cf026107361bb81cc8aa3154428e41b5836e06c415241af835e06d4152473589560e8a38dc48905f91ad60d3818f0322197435a471985c60b6c302470b887a10e41aa470585ba0b5430246ff8026010c35d816902ca064415786c68dc30ad40c846ad80861b3c35646db89520a9c218842f06a91b5602b84b106aa10bc15346cf80260cac1af81c7086e12ac24283bb054d1b0651e809b14cd035625480d48d6b003c0d385b10d6a1b040b445c588921712361c191031e05940b486bb055e1b0a360c2af0d811b3614d810c8d8f185c0c786c385ae1b060f782a48d7f125406046bd8922030235dc16904c6059235cc00b02ee059235bc00b02ee059a35ac1a7001e16c413181688d6710bc20c449b893619aa357c165056e059a356c04306b90e4622483d2871b0e4426a838c869306941a4800f057205a22bdc40d0af51a9e23483e281ab10c406a46a383560a1614281908187121c1c54071835a030c03882b301fe2e0234ec25d0d2d1a660c98697031d050e16f80c7096a050a34bc1f505620a9234ac44f0b0d11fe23f86788d27147c29082bb09260b1a347c4cd09aa14245cb84728d1b10bc345c4b1054d1a26234835e8d0f0b642578103027d192615e8b808127026404981f10c911a0e01e835e8cff0dd41ae467d857e146c17e4441888209b4071467783fa026233ac44101c119a6234835f000a0f8232fc3870399197601a818f05ae064231fc487091a0f822bfc07300da07dc04b4019803218fa22fc01908bd138e00c857e81ab006406a40578032015a189c0190f550a9e00c84e2854b00641894233854a0bd4153423184660bfc1184333881a0cca32dc1a3031d09ce13980c48cab2ccc101465386ee02a21c4c38f00220e22328c19b16c9193e1ea84728c9b0a6c0c8464b84f6061a0ebc03903ad074e00481d28c9300ec0c7464788960f4231dc5b70245187e020846b06bd185e02181908c0b010c0c945f5806e0ddc1ae45b1834e003c0b2457d801a0c9a2adc5e10c3d14de14d80c28a5f06b401a818e888f02941f144458006058410743b189860e8202dc039020a016c03e43a786c60f942a34345807e0a6c0c942f3852a064a173c44901d909ce19b86e084e300dc1bd835c848f052c1d683a70bc2046c04582eb01b108e62428476838f004c1934183813e0f7a095c46d01460f8207ac0f509ce2b541a2812b0a5d05c6042807f02db07c404c412b868a139c07a8347038a27ac20683970af629a40958a3f02e216c40cd826f16c904ae2738397081a15ec534836902e103d6283801301ea04ac5368183038e05b40b341c789ca2b1c1138af0830705b413a85f48257141c07a812a82db05ec4ce412b802627bc29c8a4281eb03d42818507068a04ac0b6817b068a10341cb857b131905b6272801302ce10341cb857b14ce089c539412b8c0a04ac09ac17b131904ae009860502fe05940b382b713ae26341a0802b011e02da07ac507002603d409580390a72) (ReplayFast.packedGroup 6 0x13ac2738303040a0fa40ff8115079a029c5228a490d4a11bc4824303829e245a102c6ab029f139c0a783e909ad053e1028303029e135c47185c3118e0d9c1cb861d013a291a154c003000a0aa2181c205022a00141e6831509d6157c04e8a45060629222afc115040a135c1f484eb029e00141e6831515922b3446e8921081a084c1e7866f116216e226bc14f11c10816102809d065f13bc5134303844e2482102c14f09de29f20a7c4e7065e053c32a82050006112c181414f865e053c32a820507d2000c57483e7881a157c1e7432f829e08141978ab5118e0e5c55d432f829e19540aa820511be23ca181c55f0fd1053e2738655040a0fa40018005029e157c3f483cf08860d7c1b186030cb20cbc18e414f89d6053c55c81150caa08141f48005079a0c5455f840d079e2af433785a30bfe23ac1098995165205ec42489b4829f13ac00280030caa04540a78155040a0fa41e684d7081a0f3c1f3866f0bfe0c0c36184d11135135e32a815509ad0c0e4df899f06062ca2488c1a911fb168c28f48f78b822342478c2290d6d195610284ef0caa2a044638397150d195608a84ef040a0fa400283cd062a139c27588f104ea2a1454485a3151623ac20682130caa0f3a478c8f109de29ea478c8f109ce13bc1028a8111bf231c1cb88de91e313ac27384ef040a0fa408a81ff000a0f3418a8a8515121a8c2d1889b11d61324265822d08021fca102ca1d040a284c41d8a18840b23c408a88f7143a10341028003000a28342af84e707a6285c221836111a20e744e648f789d6286a478c4ef14050816273817f09de0812403c4f10aa912de0d4864c83b7168c25b411784262ca208ac115022e067e526809b14ed045e08a819f0d82076c13b811707d2045427788070136295409ac00314ea10341e786790972080c109813502cd201e08b81db04ee0fa408a89170d4b000c525840d079e19e425c8203130a0c0e10986a483b7045446c84e7022a067c0ed809b100e0c0c537480789de29520edc4e709de076c522461d959216e64cb8719136d135e55f8a8b15f6254436143e7957a253454486c315f1045e3558115822a067c5688115143e0fa42778117022a000c546855f079e10345844117822a2b04277811501ca067c546830309ce2bf208ac11707ce238427584e709de0fa408a43e7822e067c2778ab109ce045c072819f14fa0c0c5644215881a18ea08bc3e70a82045c277821507d2139c08a42158006280c2af8023081a2872102ca0d11fa280a08bc4ef04f2113447883e90fd22194339821316e22d0c2738117136a2ae43bc8a7a822f09e422687e90cf212e410286730d8a161c1668b71033e0fa43f38865042a0f9c2a080e511ee10342dc8279089a201c0788131022e187426184d691ef2a2c1818afa91e3283450184e711f90f9e1f384eb089a000c50d87e911e2157c54443e792220f9c2758279089a2a3c51083e90fd2219433984e716e22c2c5a188f687cf23c41f38a2091e723cc571491189de13ac4a68a890d86243e2738af891bf243c54348cd835a247a2c2cb2100361614101464b879a029a2c2c8cd0b090c0e00286c303520c0a0cfc19f0c73028404e8a24833f237c04e84ef09ce13ac1f4819f0c96000c31c8115149918e65278639130d192e51481151471067e27584e709de02740cf809d0006076c518898b0c7305ec30a41db92161b0c513419f94a224443618a34822b1134027827b0ce61f9c5b88631168603c43258185022e04540ed84d70c72067a38cc17b10910c2e38c830a92631034011492f8b461472496c3670b8524a60d582830321249e225834e855320c41bd81b905521de2492c4b30609248e11387789243168c475491f86f6148a48ec3630b8512de46884b70b19226e18a80050b46247413788eb0426226c468491d800a1ef40c948eb8ab2155443788ea923713bc545491989d6282a48bc4ef1227289c04d8a54921f25243618af6921b2dcc5a148d18b46234440149098b461562483c367137d24161378802920729ac04d8a40920329d447fc09b149523f650b89010d850c0e17d83030542064247dc1a902c923e627589f491ef084c10d8779139123d62778a828b87112c2e1887491e725043618a8090cf14b42c343e787ce219a478c21707d22192477c1b903a51b0e001800503521b0a22cc37908b2218a476c44b15d523ae21c840091cf290c04e8ac691cb291c04d8a7091c7290404e8ac491c3283c46fc09d13fd2376567809d1495236e31881951131236651d809b14c90b165ad8131058a1b922afc6730abe19e246ac44f0699234e31a86410ab921862ab88610aa923462c6831185b60c420a7c6b5034e053a467c22b02d1157e31884b90abd23362cb82130ab115ae2b5855491972adc04f8a3a919311bc41848c788960d3c5b087e8816b044405a48c588de0d7a459c8b3013e029451548c187d60f42216c42d069922f61b181d2917727fc04f8a148d571aac4ff48b984ee061a45ac3310a2501560cd805491672a4404e8a2e916317fc59448af857a0642355c09b1401017e0b7805f0d55227e19a889f00a5067655c819d136922b607988a988521902441c21b110522862378360913f021c015480784f2201a44dc4431679226613a81848053034c0438028912f28cc04d8a5e88ff11fc05a4895852e))) (q (ReplayFast.packedGroup 6 0xacc0604075877e01d24c5c40d079d261e35781c0911b09dc1254349869222324bec0a5029925ee15281af0e5b05d40b244db89b61cb41f74885855e221234cc4ab07720a9a17cc1ef060e0be434c491d87ca247218fc813063e118c1af4979852e21de107870504211afe087810705661afa03ac07510ed23ee1df82a68e0b096c30286170e0a0062103c2070be11886016862106a91aee0d488fb0322063c0b486bb03de25ba4bbc411054d12fe03e84bf010925d6021868c825f00fc095846d0c9a0a6c097810c8d9b010423786cc918b11a41f0475f888e231448146e18142083c3f880188bef00fc5cb8887080d1656126823c8093052423e80ab0091017e02f8356858b129c29682c4885709a40be40c5818a0b3c3af42e1851a1654170821088370b2c252813086d7093c215836a85430a8411982d7031d0aae15582bf0dc10bc61fb85c885db10c41534247856a0a920a6c14d0c19036612382ed05e2106c06c43ad8bee178408d83ad05da0daa4b9c2b1054a0a440e0483f855a20fa348c4a307521a421d8c14709060ec40574971867a0ca2025c4a5009519de26c84d300ba1eac1c986770a3d1fee3fd853892a70f0415342bd878a1eaa0e9c0090062074c15e806c8adf173c2b743b7876e254a4b7c2af05ae0a924b6c67f10220c4c191496b87e60a9a4b4c46f0536164a4b3cb3711620d6a4b2c31306bd219e1bb86ce897f0efc25f45c5889209dc2e283d10ce618c43628867030d258e1dd82a68ebf1d7c098496187aa15624afca4b081a290a410c38706550fb64108a9515520fb4503495d8c6a10a4078429d85620a744adc2f9037925660cb89be92af13bc561495589de2b6a4a9c1eb011508be1808307045d097e06580d10876097a4a3c133019518ae25784b5088d125e14a821085070a0c31542c1892e0b045c0493786720c9a495c3fb0cb1242e21784128cb319641ef48dd855e0a920a6c14d11b919660a6865885d3053417448c5829a23123f4c14d0fd11a2e0a6868a8a8705342a14887829a221a458c14d116122160a6888491d305344a346a5829a1a92361c14d0d8500d60a680348d1b053434641bb829a06ea409c14d1025131e0a684c6835f05340d741b5829a06d23fac14d0fe903560a680d48d3b053434e4699829a1a62363c14d0d8d1a5e0a686968db7053436d46d5829a1b5237fc14d0dfd1ab60a686ac8d9f05343674019829a006222fc14d08bd138e0a684e280af053402b4313829a0c4a45fc14d17090a9e0a682a6854b0534152481580020d723d5c061102914660098165120a071c19485190a0210e42a78267061d05c601e87c6826f00e409b81708f3304cc0df85918196097e12f80e289c30dd433f8001064d137600687ee89a3084c29f4125872e049223cc44906990c260018308861b000c1ec832a85f7002c23c414d829a242a0a8c2970421053645f814d0016003426e414d82a202740a6810111d105460a8893682a7065c5b2414d82a6053418682fb09c2134447444dd8f3224aa268c03d0f550c8e1ba832686130c8c1f0415183fe13440a6809f06120bec0a8859089a307fc184814d05f605442688245019d134626e84d108250b961b182e489c3054c0a684d109c20e7c18682fb039e020c47448c38682197a033c0671185254627c8554929f04a4077494d891a100a4a5c2270aad1b9605282d90dc92526145803911c124d60ba8934928f004c482869702d125162568446862f0aac18b8453091e240a4a1c03d0109131621a843b07bd12fe0fd809885df27b41cb89f285d310bc24782a684e7131417782e9097e149c1394941806e001a49fc3c3071503f6005816481f303f407c800692770b541244939834205cc0b246018766180246ec22711b924d60fb816492670ae406046bd85721af244ac3f907c1221612d888483bf09d40ef8898910f096c44a888716b924a62d188030b1e12b42428472922f09d431a86411132055c1014915922a298c52d844914b12456555844f089a2a6a482c01302cd23b64768af514da113c57048ed91da11342248a6a91db23b453b4903814a0f82462c86f118923ce021818e91d7121c23b48af844e058a315c03f115e04121f5c62b15aa2b6c1f58a108c5723ac3158a1491d70fb41f48af091c3028408286e585be08422efc5df0dc9237e2488b8091bb1a7410742c78a42147415f848f058d231e1fd83de8a87150c1af48c5885e1a2a458c485085e12a415346598cb20ca2450c3670699226e2748ab88fd320145c283608d83096c13085548d6b021c02846ab89de2aca352c0d506e6015c1b04659865603541f0465586ee0c9a31cc2131241125640284950725187638d85588b73019435f404d894a0132287c14b0a1d016e001805a823b173408e40c5875603122afc0411189135e02088a088af00fc49441f583ea0afc0e043c985620a7218cc5a30b190c0e0058006806b00d435a420582f6002c0b3414f80760642059c20507d202cc0a78901081a0f3c3388673161e19944728135872e167c18c834a816702cc0a78902822b168c29140b38166053c069c6390d8102ce27584e7060608141f48115029e000c00283cd062a240420683cf0cde17fc26b809b122a29bc5398135131a168c490826f02f6163c2c98213095a115c05980d3079217c405680ce89af) (q (ReplayFast.packedGroup 6 0x9404483a5099a0dbc468858b01fe287408c85bf14421b4c19b811d09c6076426f877d0eb615843bb41198b4614742a98571140e032c48482670daa0adc373809501120dbc26688d1004a140c2a0811901ca04762398b7d013e27fa044c5a30aa6242413386d5056e14742b88a0701961b9c04a8025040e13dc27c80490a0615042bc82a70932060c0fb84ad08c603fc16285af0716011c0dd81b3058604741f881eb0111047608e85cd0b7e288423d80890da6130c1d8833706ae107c37d42c58b46147450385530ae20a9c48482670306081c22080cf13fd07de2d1851d0aa615c4503890904ce1b541538183040e13dc2e081b3058a0e2c194800303ed0b1618c85a30a3a154c2b88a071212099c10387e9000a07de06889fe830702b42578318812b0f140fb87ab00c2025415382a50b5e0e2c09e8942804b24242d1855304ce1b54373820709ee14742b88a07019613e4024850304e6060c15384990049060e28185a30a3a154c2b88a070196242436a84f9009213dc13382070dce09cc266836f11a2060c2c58083049e22ac41988550f4a22dc2b082c484e721ec423870f00be2272012c5a30aa613dc012887f065a22aa012c5a30aa613dc28e8571140e032c27c80490a0609cc0128b350652060c000807f049f093c168c52b139d09ce386832d0e2900960f4811b0d3e19b4012824f905a0cb440e4025875614ac1cc8025068e1b8a0a2c593095a163a08dc3ab09bd032e1dc8699117e0c62024c5a30aa615c428e89090daa0adc13385030a8215e406584f7040e281c139858f06321b9c07f86db09520e941e28419028a02fc16c82a503b2046c16887d70fca1f143dd87450e4a172c211824f0f9e128c02442d1944220fc3a1411b8da21b4c08d833709be1f0c391836b0f7109ce2818579015a0b8c25980e7054e04ac1d283c5053e05160a284bb04e61a8426184cf0f9e12943c6427384e6129438183530f9909ce3c5850d0f0105160a287410f7e1c0c3e687c90f9e120c211850e828b09cc0a287e10f6203143c642738f0e0b443d74145828a28841d086cb08461d543c187490f59032e2d1855309ee168c2a985710a3a24241338207140e09cc1b780cb054e118c18c8361015a0014068826c84e7168c484855304ce147436a85030a8215e40c18687074a0f1413982e3028a12743e587890f821f4c3ee84a50ddd127624f849d09421e1224fc49f14521f3c19687c4893f1e1c3d787c905a303143ea4145828a052c38042738d0e0e9436f81830b4624242a98267040e147436a85030a8215e42c786e701fe0b44139849f09821bb42e686f50ac21cfc3da8a230f6d1bd63a387d884e71f2c3ef87c10fa61f743ed827309461bbe21183a08d0f060c34386df0b46147450389090aa6099c2b886d5054e12b42c7871b07151bb63f285610f751a1e2d189090aa6099c103851d0daa16bc15e86868dbf060c2d1851d140e24242a98267040e1b5418c880311a20b6c26685c1037607dc1c585af0d0f110436f41838b461474056858f063223740c18686840f081c2f882d504891b7e2d186d50aa6242413380cf0dbe163c51586e785ae0062371c04707151b7e48485a30aa6099c36a82e30dbb020c06789d28197168c2a985710a3a0dbc1bc82a708c60c641b080ad000a00f406589d28b2b052424e83a10ef611f405580d88adf1cc4055887c8a171bec0558710876b02bc05588a287531bcc37386ef0dda0ea437a43b18eae15843b540ff81fe0a7a0f5c41d14421b2c36c87550a1604c42e6873d0f4e0ec43cf405f83d6017a044ca21023a1b4c3a686f90eca17840ee83b501110fc615b8267054a0b0c36e824d0dbe142c3ba882b114e2294156859507e2051c2b746df8dbe0fc42ca46dd909e1e5440682c51085130651887470a161b7437184c3098228843dd878d08361f3a3a3c7df0fca1f443f18747083a17341d8c3ab076128c63ec87870f5e0b143e44a2b8106274a514c41d0741288e21183b0944311ec26743a18b9a11ec1d04a0b89a613641c5471b856e06e40dd828d04590e861d084c3099d107e0a5841f0e35281e264848711a127f612682c904750b8e171801880bf093402f48dd8b46163c18c8487095e040c23946db890e12a415345c18632200c2e088dc86ab0d5411643a9893a0ea42e683b08dab168c28f84f189e2154a12cc6ad06da0dcc36d86d504b11b8601f829505e61b840c849e184420894152463788da04ac2a282990c6d2436234835891af0dd446b8322809f1134486804e92bb090c13d895c8f6702a42d7834105f608140bd80610c4600ba154c037001e0aa4003477189de28fa3acc1ef05ba073a1adc46506b514660bd83410a31177e0028001125504be01f812f000d162606780cd0136050211ec561059a093c2c485df047916262b085888e370ed41d045bf8eb21dc42b08774858b0b3c16245b983ba022a24fc49d093e1f42168c2d1059a0b243d94589859a16fa1e5c5890e350c8615c85b883fb0f2c0fe8320882b133426c84148cab0db4153431f8bea195459b83bb063d272e00084ab095e02124e4c3fb07c126ae0b8803d10260e6c33f49a9807a1a32411c3f7054d01be036882300dd0e060dc8381022925862c489608f1f1e3c44244f589ea147a4c7c39b06b90c261fd832506120ca2159c7fb03a2) (ReplayFast.packedGroup 6 0xe0c1fb84530b910c5e3f5830106230df449b4301854e117c20883e285cb09ec17242eb808211ac2a142e5889a048a171c211055e083216dc19b1131060e22e818285a70de41b782a685a323d456a42cf8e5a0a92115c22b0549074e04781d2859b00f41ba88d710220cac5bc89ab08050b2e15a855885930ca44a6832683972b7c2248ad4803307240e5801912de053a03fc4b100fd0b1613e803b0cb60a92161c0430ebd0ab60068b168503029418b82bb05010a7e0018001053215142af846f06420432139c9030146179435e810c84db0104051868c84ab00244a041218242122c44a424785ae091a0fac51b03e9007e00f80c884a70afc28d81c2849f09741318872847b17d41cd823c80d701ac036819505c907ae27f8039006626b202ac369022601520f4c80506be0de415340b183d629fc0018005108202c40e683770bea08f44b240b18b3607a44ec402980a200a405841e983d2093c0ff891300060ca41f2832706c60c8c0028841079a03944d98a851516262c33984e507662a2440980a714060e7409d81130d6a01fa127ca7d049b0274513423d800a2cdc0e685f5047721bc21b8209873a0a9a0fbcb3706ee0f6443141eb816607a654181e7813e289a0f2c4e7141107762da88c083b3112c460418388a20a9a0b7c487011a11da0a5c38d071e12342d94149801a18820a3c9290041050601b831e826f0974124413181361e62096c4cd026d047614588e081570b4c055411b8142125a08cc09b128d03fe005893881f30ad41e540f7890e1a62075c65f070e06e427e884881cf002c12840cb89d229fa062c415116102fe21982a6815f03ac0f8865d03a902ae2538130812b13b4573408b839e0202044c3011701017e2748a44809313a457d402589de2b72010c0210b4613c2010c9090daa0adc2d1855304ce140c2a085790a3a15c450380cb09f2012427b82070042164c2c78145015a0b8c07b82a7012a0b0c1d2836f0d1e009407383cd02560a7c02f8089028e031405580f9017e03fc05782eb049a1b4c04586ea818b11f408c8273018a0fbc33d86810eaa0cdc09687a508362152062c4bd08461e7443f80c51039046623e814701fe0ab4057824d09b61b2c25e84230eaa1e4c3a48808804b168c484855304ce081c28e8a070ae200840a282a706de164c34783a50b1e03dc16186d5056e032c1718095015a13dc27c80490a0615e401280f9856e099c116844102c200aa012c0830a8203e4012814904aa017c07f8273023607dc055824f0e2e165445540ff8b9a0ab405786d30dae0cdc0f2812d03ba079c3834025804a02fa07cc32101f20a7a012c02503ce022c3698a21107e1c7205fc2730e421ccc39484a5018900961d486f3083a1bc2010c5a31212154c133820709ee14742b88a0701961b5427c82b70dce025405f8021015a0b6c0da880b04120344136802f0049022e2f0808a804b020c4c04021817e24242d1855304ce1b54012851d056e15c450380cb0dce025410384f709f201242a08319023200841d282a703061b72010c81704ce1b9c281857901fe07a401040ff81fe079c0ee850b0dd10466136844100560004001808101a212bc16c8103028103fe07f8119058a1d3a08cc24d02321ddc3b7877d0e3e14b411e4119823a1b44129816e81ff1cac42580ab0eb502fe48485a30aa6099c36a80250e36147440b82b70ae2281c06586e7012a081c27b84f90092140c2a0857900960c6436d84a9074a0dbc209841902560f6c07f81b5054a202c0ec81ff023202fc010814b023a1b2c32281eb0e5602ac42541eb849a07ac11d42c5905202ac39341eb85920b3441a414b8ede1dec3be87670df61dcc3a7871f08f6128c211814b075a16e208ec3b5107e1cca010c5cf004204b40a386a90d42130c41f8273023615bc0fb80ab08fa1a4439b41198106017c08c82ef04e504660a385cd055a02bc36586d30dae1b6419b812d023207941268857108a203c2518b410a09046608c885705a61e5a08cc2c905960b343c840ff8dce0adc146829105b208b40418161008a001a044c11b015e1b2c3698755066e04b40f5405f811204643b486fd0ef6017c3ae404b89660c42012c0250096036618c84b311a1012e01285a30aa6242413386d5056e14742b88a0701961b9c04a820709ee13e402485030a8215e436d84a90b1603fc1d2841308320f3409580d9023a09cc08d847d009602fc0fb83ef0d0a1a042fe8337025a1c5c2dc883283ef109c21187308097020c025411b90fa228c426805f0e25012e0a3854108fa012c0f4811b0d52178c1f7842305a22072025c7a510fe20cc45b82cf0846172c025411d8a06120c05786cb0da21b4c3aa864508420cdc08e812d03d60fbc25e842310361d243cd41eb91261e8420d884a823b140c05f82d9054a07640d184df079207fc08e882913fa212a08ec3ef084e108c39740d98a82047405f82d9054a0764010876f0ef61df43b386fb0ee61c7c251842308f60362010c4df0d3e1aa435086d90042130c0fb8a2103d609ca0fbc08b0ded07ae3bf875d059a128c2938504823b15040418089023209cc3bd82d10ea104662678a2109761dcc3b6874b018a1ce2044c6cb0da61d5419b812d0ede1d6c20d873a804b168c2a9890904ce1b5415b851d0ae2281c06586e7012a081c28185410af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a042ec838d1322280c04f80bb0bbe2a2444184e50c822a1458e8493024a2a322ecc333132201744ec453584ee16dc074433386662a0a1c3c3dd07190cce4c881d3001a0ccc54541d38d022a02036c00d0a720e1c018808f03a601b2199c397081a17641f2898b0ce219cc58786650a6a0cca334c3750d1219a41ab8001099a0c9a348c33d06490d8601e820906c11a3e1fe83ff1026082423183608d0f09e42268b428d0b103441b46818162197233dc0a308d62722172ca5515060b94545435b873a0d6a336c4ff13210b3600180050599047e15c811e8cbf09ec02742e5881a16dc172441b86ea177c178841a8aeb0fd411085750aad19764ec84dd1321106e20d867e82db05b40eb42d3807a0824169835c8c9b065c12545a58a7228fa2bec4e915d9150610b8a1487db0fa41f643458fea15f20e1c29b068a193428681c3050616942a0465b96862842022c1b90089195627584ef1541193e09980390a7204640df80db002a091416e807c86cb0d9448342e188be0b8205cc44f04f602e2322c44f04f62d0a314c4ef15010d2627789b8834f002c01d81a7011e0d22311cb131349173e2738ac28433086410b85ce8b4f139c4cf412b8c8611b409584090b4e012a310c5b70d2905ce22180d907c503f60b980fc8c03089c43845fd8c8611b406c45eb89ce2b8a2f1c00b12f9178602b86a6860b24944a283048bab11ac020875e8287085c50941098422050c08445d389ca2b5a2e7c21b1511086650182191435173627689a283cb079450244d18c8218d413b81850406065426845cb801e05322e4c4e9144d170655c84e7156516fe27389ea8b7b139c56d432787e60c9a1abc3f306ad0c5e04f831682970f0c0a5459586ea0b1a15fc375057d140e26485948927027c281433786da0cda1d9c493076511ee242847a8b730dd42914399814a0e62178c37305e103161ea80c4840f096c10345b5921e2b6a2d9c4e715910bce08d86e105ba0bca2cdc4ef15ad165624482e9120516462738a848b17028c2c5458d89de27aa2c5c455112901b619588df00d904be051812e8afb00ec0c944fd88da12440954423832e077a148c03b0042168c2868147052213f406d86c1019a108c025456f807202ea2b0c3fb0b5d1506056858e8a672d2c248c7fb09220aca295c48d0801149e59486011629146e01d81508a1f045447e83630a66049a286c29b0f7a0d12140c46d0c6e15145cb82990b26096c11a85a90501142e2a780208a0b0e5c4934503801a0cb418f865907e60c0212fc25f07bd0f76054891d0b5d0e4e2d48234862713a427689fa852f0a5c107405788d20014001868906c20e4c1b983dd00ae0ca2032c53900ca1fea034c55f0d9a01a432641e1802207820e6c0110626073214fc04101420a7a129c55f068a1934129896889ff026c05d429f853e001a27ec6a3054a1fd432d44f18b7a27721f6ca0907ca00841f64097813e1a32037c83106f601ba044c57f0112025a1d4c087005d0e4e1b6848d06ea11a41d4800507250ea623489c90d4e0ea4270c4b30bdd137e0cb84db842e077a267c9ab0041130e006896c8983168c11a44bd86ea02a20f0c1e10477073400883770bea0c4c41c41e1806e073459b85f503c208ea1b5c36b075512ee04f8974896308fc10644af813e2d2a180c09f060112b60068482894f0044410449d80762c5a24bc03b058a125c2f2438d94d60e3424e8a7514e229b4252c0fb14ed12761c6849d14d6295453a8a7114da0e5c2838a6f09da29cc01083e5131619cc4c6866516ce02a21c6c49d094e2954512809f094a0fec25089c9118e0ce427b838d05d9129e52a84ed09d229cc1908a6e893b29542778a68861f0c3c2f5826704190cc6198839081d303a41a74151893a0542164c341059112962768a7289470d8c05444a187f60c2442c8325095223aa07dc39701f5127e2748a6e893b0a5c443820e8933278410742c9801a00b406e82c8892f00640c942c5898e0a241624487801605321e5c2050b5e188c0bd80a9068214643d9808d07960f1401744838bbe18a223ec8730d3a1792229c45311290e0e19f838287270e4c1c783fb07e61fa42f7447b87aa223a05fc4a9017d0bb625482ec88e713bc4cc410f8ea6043a0e5c1cb15a5110648d8adc859b0b344b644378352053a213cb611711108e327848516d60342210c3fd166d01be01b806e883f0ad442f43c7877a0f1c270441b87f6174c02b8324882b09e410142bf966a204415f852087370ce419242098736082215fc2bf10a10fc604f84110276097a1f7c437086219d2178c45105e10d5e1fb8183054e0d7c1ab800507c50f6e2c880d087b3027c12f43cb891a25aa1d8c45f07b907ee2ab83b10aa50266223867508c225aa02ec00d1715005e0fd83c500ba005c04c43b5814a21da1d9c67d05fa0aec29f43b185760bf2117c22f03830adc0e043ad822625721d5c3fb07b907e60fc8500875310bc41143a5801e25021d0c0a305d50e6643b824f04fa0a2434b86c6871b12242a9438580220fec2ee838512a60ca21c2c3f70709012e2c9804b0b190e2e2f7804b0ba90e0e19d82a6864f0d641fb890d12c60c9a1b5c5df0a221a941844141802205021acc3730ca90d5e25484b106b10d4e01e898e866f0c9419583bb10290cb61be833b0af90c861fd8020863f) (ReplayFast.packedGroup 6 0x5402d851b13b1016e4ec8a27002a00ec05583470122018c546805b071a0494333801b0cc6062c1cb8a8b0c4221ac105405b80762c5c0528295080e04cc3f881d1020a115449982b90fea016a055c9d9035a02ac5498a2d00c6024400a80a50caa139c54e849700d30bdc03441238586117422882d30aea125a055ca2700c6005404882c308d606b40558a8b00c6005404883b504de0b0c22181ad014a2a3403b86c90852048c5a18434824707945028123123102ae52b84eb09ce29840918a5c81232a1c031801503e2024414081e7025e0d1c1c6839713b2264409a803b06ce280c12b81130cc61984333818b0bd20f5c58a8051032a063c0a781c504de049c29880ef076e156c055428180c6079c0488063002a25d4540409180c6079c4ec8a7d144e005403181f105022a341cb83470076001c4c88b1313660d9c12b866303162a2c412820b071a0714099830502ba01f404889cb073d0a0651381f1050213ac5444281802a018c140812315010a062c881f084330dc41a941f7813e1fba08dc97503ee015a058c41b0162046a0fdc37f126d07c653f81ad93b2018c00a803b144e027c1e7412b883617c2091c09f0086150c228845d00520b4a08fc04310221f1c1ba845105a60fcc348411b87f60dac08d82f110a60cdc22e82a7087a07ea08dc3fb1392231c178845d083210cc0fd40b1813e0fec4e488c705e20cdc22e840f054d018e54380b1023e018c5414069860e08fc172406380d2005408d80630a362742031c11b00c60a0208dc06300d202c400a848f0256048c08d838d0d3a2a0208dc03b091e0a5409981d1020a122c27584710956046c5508aad01f62aba091c48f072a0e5c5528aa3081a13ac550811b071a2454011863b0ce209bc38486130421046e08d840703ae057412081f113c1018e0348063002a278c4bc89e510ee0bcc13789d5089a0852031c069144e00540318979151a2a2c52a85b7081a1134091826f10ed01a603489d8815f20c40d6837b0a5e02bc038406980d22a0a0e9c03b0d460a6c29b876080d301a4058801503a6264451384e7150a13ac1488a8883a701a45408a8b01f62a32034ca7d002a02c4513803b03a601a452a8315086a12d4501866f07d217fc5948213043224842c84435826a26420e9ca8b081a2a341c98a5503a62cec25a41d38d6220dc2738237150a00ec09981bf0bb21164064843508ca1a2a058c50701622a7c55385fd03a62a5a058c0b10bfb141c4ef8507152e005401d80bb1325018e0218b17052a1fe409981050506018c3b0448f92f217dc1c6851b091d141e28385fd1506187c34f8a808c3f0e3404d8a268bfb02c428345f18cfe1f1c29ac2bf078e0e8a283ca7f002a197429a838d1506141c1e74535802a00fc3368a268a1f00fc5a5813303a20a0c3a945078076123e4f1883b13b501a60348252825704ac4f143cf817626421c9c44d04f20852140ca2f146e28e407d8a2c82571a644ed4015802a079c00a8689023f02cc54140658bfa04aa00aca87002a29ea02ac065079d00a61fa886c802b2764513811f072e0d1c00a80290d12123c4c8850705020e3409a836704ae198433385e907ae280c02a8b15150a06542048443168609bc0c085090bca17c4287823f0725141e1a383970a0e2c4c1cb830508862a3454585b701d213ac1378a890bca08943b045078a0e0e32247c689023e00540148991091e29f41a38b1309fa0e3413a8397068e04d42738367150a2d940ca84eb1512114c08a893f11f9123e08f848f068e0e341cb850795161244546448f93221a2408f8a7d151600e40998b13072e0d1c3278925151a04d42db853506ce110c15986bf1122222a204c3e307c20364025848f081112462db844f0d2d0fb648186b3088d047e08f8a26860b12441f0411f950227644c88255002a00f44d483cf0a0e0c145458a8d0b6e047c137813514aa280c3af844307d9047e2f2813514aa280c089827b023e1d8a283c255002a00f41e789a914fa2a3454582770b6e150c221813514aa280c1f6c58716be2d0a1e7c03d08d604cc35f861e80cb11ac032861e802b2a1c00a8a26826b276458989b2802b005454140dd86ce26ca03fc40d00fd005600a802914fe2a2c07d8a8d081a141c1f6807f879e19c43398b0f0cca04d200aca81005201fc53f80291322037412a89d91366295401e87ef0c7212d45018237042219cc089801504de2dc44a7463984aa2a2c34084eb1366295425a8a03151219bc1f485ff09ce2ca431c8a8481bb264414f83af00822a2c34089d9046e0372340c4b5151a19c4384868485cb278410640dd8266005203fca7b0d022a044ec8029132229fc12a803d14aa280c4d982e5096a0fa4546866f09ce13ac2ff8a85151218e459440158192034406e801500fe104a340c689150229f44c8825513b22a2c25a81330ce21a043848a8d0d0a09dc11b82150bb2110c26482b28d1300a453f46818082157c23786be8c2708dc34245d98266184c0df44b594062a2c1f4898a805300a45434333838a22e20e9c99307ba225a014c68906660f344598681132217641c681d3072e276458989b31406044c00683410b5e02a41f28363069619842f485ff005103160628419096a041a34fc3970d3b15ec545469981f6279234bc27b01d11a562bd838c8d1329ec51381d30666)) (q (ReplayFast.packedGroup 6 0xb7c20982bf0a3a14841f2854b032a068c1e8866f0a0218940b5817d0856056417b825d042e16244ff4093879a02bc16684dd134201c40578093079a0b3426e84cf0b99024e1e682cd09ba26941e682cd09ba010c4088443081a0f4c33889a7130a062c1c98093131902be0388155011e02bc12984ed09de2b6c4dc8a1115ba29a4010821702260f9423f898a815f01c42778adf15ba0e4c51f8a6908ae11643b082b304de110c10a409383ae04cc1ca87a90125023e2778ad880eb02ec4cb40718a5e23341bd883104e2122403880af011e01d216fc37509b20f1c19b892f08050b4e01d80ba80d7023c0048031089e09ec03542bd89d227620d6c4ed13b104461be839a80d701ac08880f112ba0f5c0ca8667079d0346171821101a206fc09c82a2825b04cc0d682b3025a11c2150c5ad0a2a0d54131c2630a0107a601e82d308a207a209ec3f306490216007860902ea00dc59b842103f60ffc3298819102608241ad813d12ce0a842b580848543029c1d241f383521bfc30b88f30086244449081f3045225ba147c1a90c2e010c361897507420a8444485ad12a22172141c8f70631091e00581fd06c106261b682f8821f04cc1418093021e0a3c0c483448457058443040838dfe06940d080130c120a94356837306da1fd417c8605057a0b64041839d0b2208220e4c1a9068a10dc01d818f03921fd412384f510b903f614980fc835f09e4048406180c216820bac00f0c1206bc16f816902ea08aa17cc2fb02f608142d783410c360be21b0c1b5119e03f207fc00b01fd0d16114863a8297004c0a542f98a9e14020b2c1a105f2059207fc0ff03fa099e01d8267034a0d12133c53102d107f60bb8606829705ec10280a90b5e0d042a7814b0a01036e07f800b11e6185c35c896f02d100b637f81a1034a1ab41b980430afe13741b080a7005a0d12017c17b040a0d04299826704ca14040fe802e805b036c016417986b205e4385833d0a0100b60098177070600b230ac00b0d75180613c812e8ab7004c003408983f602a404440678f660bec054809f00cd07560f781d484d7089c135862112420004002814c84d7089c2d185550042248c2a48147051a09ac1b781150ae606d2135c90504d623a210fc09d043d12c6309809d083e189c07e42498142092210fc21f0961092614c86270ec200e412444f9883e0b3a16fc00f0ab509263138b970a8a0a64087821f05be092220fc28d0c710a26113827d000618540b484f910c109f630082270c1a083c144827d054a1b042b9841f129517d610f85f50d2518ee0bc81628c73027412082108c43004c166814c8c3f089c1024613843e1ada305c21f02f2059a0afc8af02be05d440f82a48b2b113c13d860a85c311f410f8223014a19641f9831105c20b3a191c0130b2a13cc1914601834205d445745fd8c0204ba2fac1f312dd03f615281b501f90cfe007847d043e25ea195c41101310ca6145821083f3002c01e88410d9e0d5c1b9836103f108be005817b130e0bea0fcc32b06520cfc1ac41c18a3205ec17d8205068216bc11781c10a9e07e22f8cb4316e6191a2e1c3e90b85037e01c807d0266037a2f7c039060502de28c800b02f60bec1a086af016e00aa2f0c36f0229015e02b892b064d0236190808c864f19a402b8327118917661fb86588783112446043af81360eba046c3fb12561774194809f00ae02341e087fd071e0eac26984188b23204c4b845858b4604544978161100d15fe1ba86ce8aeb004c495452b8002000c346442786ce0fa41e2c42708f10dbe505852a83af01041b7835c80c7018c1e281d686df0dbc031456b85ba033a2b3c7f5054a04e404944b383520bea147c03b0fea0a3a049c03b010a01f41df8092851f064c147818e871717bc259838a8ab706bc0b2434592e60d1229bc5970ad5132e01b886686c3132c1b0453385920522167c1b5059d14a646a8529082914c600c818e8a1f083449d820e8a0f112458645038cce13c613c8584829305ec1a08148874f2c7459d834d074e2e22164c17b05910a3e0d0828f05490d9604d850e860b026c1824357807a1a3a18fc31506c90c5e04d853286270c7c18b423d862613c20e6c23d0399015604d80548637135428142c786362e22095c41b02560dd4000832b058e0f1c1ab44e186d21942193c3f708d217842708326898700fc27f41e7867a079a260c11b0161022604486490afd12d610b87a3028d12ae2278b428577113413c82ba892b18d4320820302ae0612247c2770c99122e02184c288cb0044495446386ea157a086c46f0abe010424a810c839b00142fa8377039a0d7a22ac44f0501082e1cb820a828b00842d18145102510f6225802107ca170c1e883630ce6236c08a42018402159c109856a86c3118c1b04435888623421e7c8bd06990ede04d838c86632c7459d8331069d0ed6001800504f6090c42d80f0875b09dc05e42e786ce0b9a1b8c4ef00b504b6255812c86d7085c32642bb83e222a45a142b9872e124214ac91705232c7459d88b5124d0a060cb83ac83e3085c20a41e787fa0c920f2c819019906b626484d308260f6a085c10b0415007621f801d01c505b615d84c0829f09bc03b4135935208f402b412f889e02aa093c00d125502ae450849b168502465a18b5f00ed018e0b6815c80b72a1c0318091014a) (q (ReplayFast.packedGroup 6 0x27e40e9802107ca015c4f7804113da0a6c141844307a219cc33282ef069d0a6e15681d3048e2602119c269046627aa0e9c26903a5010614d804113f208ce1558980808309a402b89ef046601044eb804313ce001400082ad13d6139c27589f113ea053401089f713d20f941f3423384660a6a156c9d909de0a6e4f58269930202a413489f505360dd41b689f105f20af214dc29b13d90aae02b89ef016613ac27784e713ea27644f882fb001608140ca81a9029a084c4f3888d13d10a9614182468537015c4f789f713e6273414d89eb0b5e02a41f2836313162d8412b429b87d201fa134c4e509da27c428c89d88467260402b89ef016613bc18189d883870a9436082e4835b106c2504121814a0fec46389c90672154c18d82ec82370284194405780ae06b44f840578236029402b89d90092011409089eb0162004c19186588243046c02b89d91302178c47c411b80ae276402489f7008a27e44f4811b13ae09e40d689f1055226b40e189eb09d627d414789cd046627cc08985b70122274c221809f07c604844928762838701240d689f1097a26020d6c05713b2139427389f513d615d404f89d28237028c175804880af012402284ed13ea02c42c64049823627d40d681c313d6015c07589f10236012202bc98100ae27a44e981c313d6003408d89f504d2275c05184e513e20cb432c83f307ee0cac1534057935a070c4f5811b13ea09a44eb804513f2273410d89d30986279c13b864d00ad070e47c811b838609a44eb80a3023627aa0e1c1c313d201144fc84e7130227c427789d905f608f40d489e684d309a44f4829b055627ac0e1c9810bc6070a155c26913d20a6c052811a853727d427589eb09da13944ec89f10a322602134c9f7008a27e44f689f305de209211ec20505f6084c0ca888c80af2764272851913e1011602289d300ae27ac4c08493001a027c495823c84cb027c23486a705e20e2a02bc1c3008b015c02289ea80af274c04f8981092615d402489f0808b0c5402b89810016274c04f800709ce27c417d80650352011202bc9d3013e015c4f5846909ce10244f841d585ae075212ec3e500420faa0b3c26504d2059a129c4d9099a0d6436740578a56132c02b423182c622bc2fa413d86ea04f210ec00d0fd60d6405441ab83fe00920c9c193058a06ac3fa8604832723cc2638616803300ec16281930032083a105c02500b507c60f8887907c107c61f083e311020ba2014c09f0051075e136846315a9074e2df89f0838713bc4ec41af89a211241d341a3930a14e44c6418b831600ec4f7418b933a0ab452141738c4627da02fc2cd00bd05ae274899e82b30d7c39a835c825b11d41af411f824e02be04f8a3c8127183c57b4075933e13944d1404989ca27d2012c049147a01240128ac5159613a45648397159e01d42778ac301262b1c2bd8a6703a627a203acacf15a203ec56384ef158613b403a8acc8127027c4cb82d313d101260128049149605542768b0509d22bec2778add1602024c50e89f7042e2ba40ac8641040609bc1b28a75028e07c45844093949601d61fd809f07be2724207807506fa1b6a03ac325067213cc17685ab0a39012601280491432291c2748af7042e13bc56c84ed15fe2b9403a8aef081a27cc01d80930c82080c137819306ca1ef453881f11605024e59d8291072229c42868b0280eb027c09389a0809313a4276802500ea01245738ae31482284c10b8093015e1904101826f13da0d94535814703e22baa057cae11676262c1f285af1335024e04f8127133501260aa802500ea13a42768049149202bc1cb8a43148a03ec2bd8093149902be2768a4907f616bc4c24049872e0554012807509d213b408f8049015e2bc407d857b160e0e3414d8364815f055427684e900ea01241cb81590c8202bc04d838d0af6209450a8aed096a2bd2057c03b072e05545a580bb015e070c1c6857b133902be09680ae82b32c740ac809b071a141412b84a31339056658e803b072e2d2c05d815903860e34282899c82b304b4476834e809327d41cb804913e227bc2868694823f009403a84ed013e047c01d80bb134613b404f803b01760564364864109d2231c4e4844302d609bc10180770426085c4b08a1e82d7027c01d80bb133e0c841b280ae82b3268c58e83970b3a272208fc09f09da27d408dc127130101d627784ed02aa01c456d8a11042e046c56a8075147d046e569839701f615ec56f80938a1a0e3203acad3013e27ac01d810100ea190434d820304de064c0e287bd04162b7a03ac09f15a60e5c58e8075071a04941a7817315bd01d658e858b00ea00244cc40758b3a0aca024c9f901f627ba012c0250092010c04984e915920b3403a409382aa283c5658acf0086046c260809315a22b3411882ab159216dc10e8599061620f2024c957004b009402484e915ed0126012811f009205ac27684e902b105ae27684e915f229144f88043133e02a42d784ff06da0d5c537839315f9056657684c115f1047e012807189d2166a012c02500e2024e021867f0f8e19a420d811f0a6901c6012809306ea02a44ce4025811e00940388093008613bc56a89b914220e845348a3f013e12ec2a18adf088606ba057c983134e07c44c6409381260f3402181550b1a1f1c33f881106ea122c1d1844309aa13641e383bb066e) (ReplayFast.packedGroup 6 0x2e2c13440b180260c440588145050e0a4c30482ce8163004c01782330a722612050c0b1014102e62768a7e815f148c28f83c3018502865cb854504b602840b68206814302bc05086270a8a2e5c12d800f09f2212405c8549080a17dc14c8b97026e0a6c12e81b912be105c41388690ffe060451d40b98532028431b846d03e2164a058c545172e096c10385a30b5208d407580af849208ca046c3450516057c0a64081802e009c4ff809d09da139402d8a170026146410f847d06221fac32c881904460fdc16782a704821b9420880ce80f319a41324063802e04d4295823b064d012604f85d9060100760098ab1147a00745688acb04d214e453382b9159d00764cb8a3d0026027c32c83f307ee0c0419d81c706fe070200bc049003a0afc0408017011a15e41fd80630942035405783e080c7012400b80a3024e265a024c3fb0b5e00741b182bf011a0fec02485750146050c031898c809300741b182bf011a0fec024801100f20e340308063889e03e2024c01d057e02040468579130a027c208840f139218fc07b804908ed007604083fb064a10c428884a908861774008830d0a8e0afc0318017011a106419c82ed0912162c3f985530ab20e3400e84fb042608b440582f50a4a09140648129016201845648ab1017226da058c41504f222b2040c08d0af202c404040f98a062352040c8c701460fec040838d0ba20d8c1d58443013e005c046806111aa199c27880f8810302342bc83fb0ba2018404082130ab219f429f408187f617441b183ab08860d3458e88c70146027c0318017011a020407cc11f1311020629484d114c9018e00b808d0af20fec15f806310b2231c1d585d10146009402d86c30766040c0b7406381f2005c046857907f6020403184c9099a12a41f08309004a016c36183b3071e040e5b685b0810302342bc8431081e0204250406381f2040c04685790bbe10641c282a7013e02ec1be83b9139205bc024c0630091040e269882f0c7d03e600b83fb0a8e082a040c01707f6028c2c5867b125627241ef84a908321364218832505420e2200bc0f907f6240c0528465044a179c2ef808d0af2040c1f784d30cea10cc2a982fd035a04744f083250a2a14040f784a9016213641cf8483002e020402b410385a603e411083fb1206110c33a84a9014a15d423284ad011a15e420c80e30162041428480c904de040c1c68111934225fc04889a4820b03e41fd8675120612a420c808d0af202c40528465044a179c2ba85df0f1e031c08284a109ee048207cc3fb120619d42ac85570bca0c6c05f811101f10b4e2568982857f02342bc80b0811b02342ef82bf013e0b1605d89a6857f2934046c561008a02342578984811b0234009832102d705ac02d42a1867a15c419285530542155a08fc00d0906047a15bc09d00d10aae0ce80268497009c121c4eb0ba50676276805a825719a4095412589ca009a04bc4ed004d00ae275802795fe009c54484ef15b6268c02e8af10056009c54484e907ba02a41558af880d7049458f824280bb009c54484ef09d22b6c57c8a490466268c249805d160d00ae5248a73004e2a244aa8233013615bc4d14027846601ac0138061033a00f4524809704962bc2013c9a30466067456d82b7004e0d8c1b388ef1385009e15b83970016067456d806b0696198c3308b0f0bd2195c0bd82fb0e3206544e18053010e009c015843f066a0d0c2cf831d08160f941d883ea856f06742da42ab86ea01820cec9a3005e268c0338199016e268a0b8c19b06d2149a035cb0704660aac578819d134601760cc8abd02e2018402e8a73024a09ec227866707ae286c5a1806b138506761558af104662b6c15b8061033a07dc52442b7833a0aac5788233160e286c0cc8abd13462e2c539827b00d604bc4e142ab960a0aac03080fb160d0aae119803d160e2c14524824b00262c5c1d78acd072629ca125cadb01661fbc0cec00b13450666119819915b6268c01d84ef09ce2a2430a8af88333066452480251512004c080809f005e268a0ccc19d151225544d1800d033208ca0cec9a3033a16f42598af8833b08cc0098199893a29220b8c2331346292400681f6825704ac09ec37505e20d4c0b882a7067a04f20a5c19d03322562030c14b00c22b4a0a5c6290287052c4dd806115a613ac57381430bd5052e0308ad313361c642f54143808e01845698143156a0afc57080b313360bec1028487032a0adc1098ac50496077c1378a6b14821d84119414383520bec4cd4095925e14ec0a24061933602540308ab5001a050c54080250466127452041438a32052c57182ab005d025604a8061868202a44618ae309d22a0417d817b00c1025604a8a81057e050c309861f0a65050e04a8a8102fe070204ac9bb09da13a45738ae3065a025456281430c9a09bc13b814515d5025604a8ae11376065c0ff88e3046615bc5358a13015216bc1b183e5162a17b459c898b15d1025604a82c515a626ec4cd82ab15c60c8457584ad158a050c24742c58c520afe1628ac5057e2b9c2f1899a858b266c00582fb040a065410981df148229ac29c8232857f05fc15f80b713350afe2758ad2805f146401742bd82f6175a156c03b002607240b2860904cd0aae2748a8100261394573892b013e29020a1c14315890a6e16e811a846709a44f588f90466)))) (q (q (ReplayFast.packedGroup 6 0x2cc02881cd02aa01a450884e9042e2b5c4f581df06f603844cc4051809e0554059805100d2284426f89b880a305fc051809f00be0b340a584e91592136c50b404f814e016c05980a30136027c02f8003000a013c53482cd14de014459b837709ca29cc1ff808501110146051809b016629a40bf80b71319013e02780b300a2001443380b3000601f613a862d0bad014613a800301aa01442eb817f000a26e4367807d032a056c0fa81df04362544013407d85f625fa028c0030c0610a42128275000a044c5a180ef08860104094868306c62c540288195010e05a403e8213038a03960f1820281ab05fc0028a1110ce02dc4c1404f8146026c04f805f00f6299c50782cd15920394568844d009e0f9459b80d5136d013e13d844d00be0f440278673136e2dc431883770769039602f80a3013e01ec4cb804103f20b22053c05b014e0184069c0a30136017c53380b1813e01ec1ee8996814f0184051809b0166029c53481af033e02c406980a301360184137809f028e29bc07a8a7481a7028c04d809f005e2632058c00311a6029c05980a3013629a44728b1d0146026c12b84a31319029e00180a58522180a051c0a50146005c01384e5014e2912051c0d300c2029c52280a3147602c407a8a4a8163017c51e8a430146029c0698a41148a293451d81af0b91028e051805f0c96017c012805b01a602c452140a381ca028c0698061014e2914523805f01fa009402d803513a60ab409240fd949a03ec47f40a781fa016c02f802501a6018402f8a3d147603f402d80a7149a291c13b84ed004e005c5218507163a125207ec003000a1aec07e80a7814e040c15540a7814e034c058c3cb1309029e02f80b1014d040e058805f002e029a07ec0eb01a6017c0a18a3d147629344d784d1035e10a405186451175034e05280d301fa29142728027130a029400181fd029103f605280d30b92291207bc4e900b5034e0018005059a04f44b640a5947e029405980a3944a028c52140a580be000c0028985147e28f427784e7144e291430a817b1476027613a85d680bf027405281ff11ce02cc51f80d301ee291c525883b00be018207bc24d013a03dc0598a3f0006182c0a4898481ef02740528a4281ab044c0cd895c81970abc165401b95ae006c0cd89b90b96049200dcadd049616dc3068227046e083c13781850c5e18cc384801b0aca14dc2c140c995ae13a41218a7f04fa009a034cac3019201a451f809d04aa2662034c9b9158629fc0348ab301962b7c22682811421032e56189b900d22acc53f84e915ae28fc11983cd083e025c01e8a7f032e00844908a1104ba084c4f0852706c614f42a8406994fe01c451f8a7f013a27ac03481928193018403bcad9072e15ec56e406980d2025a011cac3019609e422680231566035403b8ad88047032459d8023081a2b7206ac44d01a901de13c84290d9201dc56e40d5806a196c4dc40c98c6a0b6c301800f13710286442870480ff005c04b4065879a012c275802700ca29c403f804b01660c545128371079a168c01080a1022a1234200888f087610e406682070aa902861e68233007a1fbc0b0892080ff012c4d88315028e01841c6826f06ce0e5c064819503522d94532406589d6009c01083e500ca01fc496806080ff0dc4059831500fe0f3401085a3149608cc01e87ef10de2484005888f0452081c0f2407f80420f9405983cd062a262c119866f007a17fc49080070426002c594898280cb13ac013802107ca270403f806500c101fe03f89c480cb02cc1b882330fde002c4bf404b80ca012c23788c90142009c27580b1147e157c1bc82b313d50286032804b09ae11bc0ed406581620284561806508de135c27581db1599019605080b1158600ac01083e5014202c4561806100ca2b2c03f8ace80cb019406a40d9804e13ac56140d581aa028456340d5809609b423784d703ae13ac0ed8af080f72b1c0598ac280a71324060404b80c2012c019805301b200ac141807b016601642778175132101ee06c802b01aa01ea06cc02b08da036403dca4300f6267206cc0b108da097422183d10ce61994010845b080210ec23d834d06c6045411981b902320cba029c0b10096014c51f40d581b2190a029c0b100f62662025c0b1009612dc02980d5156627ac51f899903a2002c13780f702ee175a06ac0530162012c03284eb004e168c0648283036a08a42b9855480a702c406a804b00c2110c22d846d04ba03f41b388a10cc2199c27585e90cae2ce4013831d07a200840648335133a10040ca817b08760ea402940fd816211b412e844315aa0f443398665069e03e61cb8ad881ef0a1c07e40d5809603544de80a3046613f42f7898481ab012c05889b9079a13ac4d78027004203240d881b704661d841b784e30b0a1822025c05b012e13bc058802107ca019456a8a3f0b462b74206898b0ce219e411987090972080411b81bf08f6012a032c0b100c903262f080208163028407280b101aa009c010850d07ca032404a826f01ee2b3c50e8abf042e19344e2890102e503de072898b0ce619e431884b901ee2ac405e80d30ac626da07bc203042e055c0c28a0c812b05141be809481930354013802107fa03241198a43007204cc04d831709fe0f6c233890a81ab13b4058c0b100b5032605880c3802e0aaa058c0b10026) (q (ReplayFast.packedGroup 6 0x1b41108119025209bc13085970aae0f943f340438026001a012c025010e00fe02184ef09ce016c01f82330172267a01fc137004e13bc02d81c90465009601282f3007e016c09b8027002e255a01fc025026e009c00b80e71586009409b802701ce00fc09d86150b6504ee09b8027004a265c073c227080d009609b8027004a04ec073898d017208ca073c04301ce006c0308233007602e4011898306ce095c33085e9162a06541a2860101060a143fa818e81cf006c03080e70466020c05c8023132e17f44c1413b804a08cc05c89a0804b016c09b8027002e0094119807109de125c15b8a3e820b04141194137833a04d62758043808608ca073c233017204144cb4043807602e400380131331008e066897e8037008c021801b01ce016c09a82c308ba087403841358416039e073801b8086267c01184e509ce009c00b89988007000c00d408d80060232096c0030a1d016600180588253000c0e1401980060062093c0030b95048e001829681a3000c06840e78006039a086c003021904860018542823f000c12f411d8006126208cc00305c9043e00184088213000c2b740c580060312083c00302110416001851a8177000c05d410380060c3a080c00308a503fe00182e2803f000c00f40fd800626a2077c0030d7d03b6001860c81c3000c26e40db8006053206ac0030cb1034e0018894819f000c26240cd800617ea064c0030fdd02e600187f68167000c58940b18006083a053c0030ac5028e00180cc813f000c1ef409b80060f8a003c003000d024600182108113000c106407b8006041a011c02300f62a0c0218aed0136186203dc0230afa010e011807b013e2b1c0218a8309da13bc01380a315a901ee04884ef013e0224095807b1585027e0d580918086016a044c08900860dc2044c027025602e4021c0430afe18540448091013e0a3c01384eb1331027e02181a90322063c1cc82308123010c30a80231339022600180430afe008c3468ad503e600aa011c09f00b6022427784e900462b0c56484bd132d008e001809f00b613b401384e909de02241e6804302a20bcc041887704de0284051802314de26fc57b8a17089a024457d40a380060bcc021815106ea204409684d5090a16ac0ac87f3003102860348a68813f000c021809f02a202842758027044e083c14481a90392063c0ea88ae8143000c021809f02a2026c06486151331027e04d808900862b0c2738ac90c2a265a04dc0030086156a044c003010e094400580131332000c0438251001608cc02183a509d6261401389a109ce267c032810f010626941c9898c810f06ac02d408589d629a2041c083005f00d400b802709ca13b457e802f151900d601a8a8d0106017c4d340358006020c04280610466013c4e38a1f134e00340808ac1032e00d2042c083010a000c1624085807a08ca041c05115bd01ee091823280ef012c0a34011802207ea036c0030fd9017e001800b04662c4c08080b680a3000c275802709de2a344d3848715a205ec005820509ce2bf417d81a915821c642eb826f042606540ef8a77036e08cc3b08a4c809f000c5a540418ada0d3201ac003068e15bc0548a7711da0d8c2168b14805f14644d34023966e0ddc437812c800b012c53440038006008c051809f15aa23d4051809f0046267417d8195040a084c051809f0046026c536800315aa017c03d84e703be2bb436188ca8007008c051809f00060b34576800515061394013899d031202a2002c0a3013e000c16680230af9000e01a80230146027c0308a830146027c011899d000a232c02f80230146027c563809b14da09d400182bc800b028c04f80230466267404d8a6d00be2b1c45d8003000a1aec0d38aed137a0da40178af504f2235424d84aa805f028c04f8023133a08cc04d81a7000a000c35d80ff005d00d601180a30136027c02f8155071a22ec5638217133a08cc016820b119500b6274842315da01b44de402380be008c012802300a2013c05980a3013e2acc0168061059a226a016c0b315660f744ca402380a2008c03080b300ee0144011806107ba268441d89a48047010402d804f004626540598ab30ca602cc05b8ab28047008c00280030d76074a011c035000a000c35d80510166017c016808315ae008c56f816504ce139430481988107028c01a800500061aec12c86ff0d5a094c0d281a10c36159c0b38083019e04ec0bc408380060284308402d8146027c01a800500061aec059802d010626e2016c0db032a00d400280030d76014405980a30136027c02f808715ae285c356802d06c6021457e4087800a000c35d803500a202cc02f808700462b7c07f8124810f028c04f800500061aec0414085962a2c8c343408381060b22020c051009e028c04d809f00be01ec5078a7d1562034c03086ff0d5a07340ca8363136e2c542f68b39132e01040168ad112622b3a028c0a3013629d402788d9010a0184051809b000a000c0598a6900a2244c35d8a6f013e103427289d70332021c4d8836901da263407f88ec810f02cc051809b14d2014401a8912810b028c04d8005000602cc534805112261aec53781d309ca020c0cc40518146026c04f81550109013e05980a30136027c027815500a229a4042c085059a127a042c3b701450146027805100c20a54028806100be02c40514051809e) (ReplayFast.packedGroup 6 0xbe00e803b044e00a4457824f025900a600e803b0022006401480db01da06dc22282d5036a0a8c15b80a2805300ec00b80a10076005c00e8009002a016c0ca80610022020c15b80290376090408d838d00d6023a014c03b003a002400a81950022020c00c802103da00a406780568053016c030838d008a11540358a188013002402b4021804206f4158811c80430bd44ad4009803a00f43af800909b20462004c01d001200dc008801500b600bc01080830ebe110c014403780420064008801d005e012401d8227025900a64d789ff05022892010c03b003a00a40c1844701a625da004c02f006e20c41bd82710082247c29082c1077a01cc0ac8183001200844c240419062114401d801d036601040c183f50cea02fc2a985171062114400e803b03060fd433a80bf07de0dec01b81270032004401780490a020564059817c80830064008801d005e01240dd81b304e20dec01d812709b208641dd83bd00821474004817d01c6140406b854d025900ee02a803b0056011c0308add012e29fc0058ad90022005404182b900ae169453440558056011c4cc404985ee0bfc151806c808f0074023803b002a004404180610556004c23e80d5042602041f283f307ee012402285950a320c44153805707e22892024c047003a0aac009847d01aa1af4305801d002603541fb83f308fa088c18882cf054e0264145894908c2041a023c04701d60aaa023c02b15ba00ec01580150022020c0138061012e29fc56c800f057202142d28056807700ac00e8057007a1d7c01d812b147d01164e089c5057226c200ac045008e007400c80e709d600542f18026808b011400c8ab2808f00644ca40458032265400c80e70a3229ea020c03706f609c40178159077e01ba017c5d50039008600e803d00421d7a00ec00700390086014803a803b2b2c010801d0032004400a8083132e002c17d8195046603245c5806100d6299a010c0191561007600e804912ad007603f801d0a32016a00ec12b00220064030802f003a264407589950026134413b8429130608cc4bf84ab0345007600c801d14f90046010805b00fe0042010c01100260b8400880130032018c030801d06260272008c0110042011c0158041008a168c113805501da179408786c1051a06d4057402180820114010809b004e049c4bf409b89d60042022c0450043004402084eb02f60814013850b00420fd4152845f0a760d0c2804045808a00ac0084045808a02744c4404580420fd42d1810100820c041c08055021e0f5405783d900960064056858f05b20f22008c04100222b0c51f84b11331010602d84ef147e011400c8ab3032e012c53484ed004e04040148a11021e0c04089844308d214ec030892f06c60102022c371008a26e4045c0b313310156234810e80770aac00380c90026036422881190192004c005840f01fa00f400c88010076034412081b50a46147c1a886770a7a022a003c0110032001c55d83710032265400582fb032a026c030800b013a006411980cd0a7226d4532836704ae19842f48b151419001e04e80190092005400383470466033407780c9007a015413b800b131a260c08884430241027e005809b819208ca003c09d0032012400a823300f201841cb811f0032012400a8233019a0044055800702460bec0bd81950136027c22183e5069e198433585e90cae176c44c81eb06ce227c18e40ab80c20e5c08f80190092005404e8233019a004418a81ff001625fc4c184e70206267c014809f02620fc4055411f8032012400a809d04660334008831500c207fc2088079072e047c005897f13060d9c12b84e70cd6040c4cf85db015613f40678333010502ae4d2898d0be6124405584350105047e04e8233019a14e408f812392fe068c1b385f904ad047e17d8205047a0654109808309ce077c53784eb004e0a941ea802080f3268400582fb040a14e40ca821303be29c2024c4ef0023004402d804900fe2662024c2330022016c073801100b601fc059801100b602744dc8a11042e1934211827714d213f40414011813a0064008800b05f608140ca82130466033429c80b714d2077c55940118032265404e8999002e004c3f58027023e01e4189804901aa018400883e5046613f4011898d1306267c10d8170823f08cc0418013013a07dc29c8061131a269415c89a0823311740f4410580160322081c02709d6090c4cc823d040a0bec0418213032a012c0ef8a6881df018407e8082813b03bc00c8a3b130a028c005817b013a2892077c371144e01fc51f40e78032039a067c58b005205742c080cf11f5039e277807f1565033e2088461013502e63158411023d028e4c2823300162e2a050c771144d02261ba81e6807f022408182628077033c11f840f01450096077835e8037034c08083f90c39006601f820b0172006c0308019004a039c30f8127044e048c058808304de26644bf898d025e260a012c05b05e600640ff802509de028200cc025003601840828083089208cc05c8087003200ec05d816a810f004c06d4025804a021c0c5802505a202e404380250036018407380db024e089c5368013137a048c0588a1515aa020c137812e810f04640038025158e021c005899c823300ec11940b9812e009c05c89d9007613ac53f80bb132102e609a80268033006417b830705fe))) (q (ReplayFast.packedGroup 6 0x2cc000801915da0c7c2e18a6f133e002c478817b045e24d40f680df0465004617d899e800713ac013800313060004030801104d600744cb800d009610f44c6401d80022672008c001010626741f4844900222e2421386730cf21b1425c801d132e089c09380b11382053c4e2401d801a09dc2e2855d001e2702001c001001a13ac013861f00c21c6417d8205032a084c00e8003010622345638427136d000e000800d02f6002c03b826f0bae000a00ec00d040a084c275802705f6065430f8a0f047a077c028804b1401005e02d802109ce007400b8233020a260a00bc003000208cc082899d001a0aa4119803d020a09dc1f48023130a269432f8079131a005c10a402180b6139c028801d055201941198001020a267200ec233020a267a00ac2270161004631a8b1d16760b1c23c400d803226540038a7b013e0184008800d09ce2ae438c89b5141a0d9c1f485c3078a299402580508023000455b400d956608cc027800714f602dc4ca4007802a00642778ab3000e08cc00c81091329001e000800d003600640038ab6801b006c00c800d00220074010800714c9008600c8015004226d415d8a0c804313a400c8ab9094e0f94506821710c9007600d801900390036041800d0021005600d8006801b00540308155001a025a00ac155068e0e3400a8010803b001c55840158036006400a8abf10762aea008c01b000e004200dc1ff0005004600c86aa801b016c00c8011001a000e0018232801b07fc00a800c802305042d18011166a16e429e8020801b006444d4007801a018400a801b09de08cc0128083003a266413782750166001c5344025846609dc00ec999016628441b589b88037255c00ac00d00c2005411980e1132d00560068061002a08cc0708982802b078410b84e9046600f4070897f133e193440882770be611bc041401186ea157c04a829d022900360068001158e00041a38155133a08cc52184ef15aa04241c68541005900361a38155001a004414a8233071a005405380b308e500564bf81090691004600689b7002200c4119401180b2265a006c4ef068e0554006823309d200540418295071a012c008401588920eb4198863480230d1c4cf802515ad00362778ac3132e02ec1ee8a67007208ca001c015003a02cc00c80b7001a018400e80150022000c56e801b159d000e0598003136e006c4dc4003800210340148ac306ce15dc53382e709ce000a014c0010016187c01384eb040a28441f5821309ca16ec56b866f0bfe28fc56c8b290a7212c4252401d802a00340308011003a00960848386803b110400a80b3001a01840088025003a0e32012c40d00d215dc27780dc803b016c008800d00c213a400e808309de03ec56c401d8096166a00ac011001a00544d2800100c22644274899f134203ec41d803500960e3200ac011001a26940308997002a26640218039131a20ec4d0401589d6009c09380db12fe00541b384270b860144124898c80230004006899d00022b1c000801115aa23d40008ad50037187c01540118166006405b8001002202cc00c8a8315e6018455b89bd01ea2bb457780a9072e0d8c0a9826f09da02540134011821202cc00c80b700020064541838d00c22adc4de808308aa2852006c00d0022246c08289a4802300340088371081a0324007800b002a265c1f484eb1316139c0138671133e03b43848065046e26842b485b7010500560058982802300044ce80010192002c47a400d8002003401e80190022038405980c9001629fc5618ad5156626e4206806914d20a7c0418ad9002a2cec1e98a3f002f110c0998024802b18d435880bd0d0a09bc11b80908023266401e899700222644276802709d2267c33f8375011226ac192820909e616ac59a4011807a15fc0438074801b26940708adc8007000c5644009803201f4559400780960432001c04b00690006006800700060004284828d01fe002400c8011002a0cfc05b899e802b00bc1554011805e0492006c02f0039000e017803700120064003800101fe21cc001801701520d0400687eb002208d403380b680230c1c2e3803e8007006c0148083000e00240088ad7000603da008c083007601841cb8001000e1424137800909ce2bec15c85b7002203a41198039088602cc1828014807708cc004802f004e090c27280e1133d00be000800710e6002400b822700e2016a000c001005e016c0048070805f030c000c02f0032000405b8017006f009c2728009133d00be0008017004e002403384e5133d00060038001003a050c0048127044e178c00d80290bca0e5c137802f15ae13844dc402f8012169a000c007003200744be82270a56179416a800102c6023415182b512a100a600480190b81006e00480928003089c2f282d512fa14ac00081270012006411582b104c20a8c00d812d08d6030422380c700f50076004824a800f001c0048ac90b9e001c56580091592005c272805c802b240c223827307da10bc062827f00a5004653780098076005c01780a1007600bc02d8017011e015c01d8009003a006400b802f00520054030801101060e5c01b8add09220e3406781c50536042c0e783630a7a148201bc371005f00a400e80090076178c06d80ed044e049c45780010bca00bc05c805705aa006401d801d0eb2004406784bf054604fc0658239088d) (q (ReplayFast.packedGroup 4 0x6c4c88001132e000c4ce800d002626040d180c9031a0182001c00100b6000c56a8009000a003c15481b90ef20184109800b1586049c0138a1107d60044534804b00662b7c1e083c50cde0d8c2ff80b500e50046000800500162b0c0938a11004e0aa40308ad5089603e40ee400b8002003400282a900c21de4109893d15aa007410180e50c8218f42148b1d16760044025800b14d10046000806115be072c00c400b8896191c28980f301e2249c43a841d09020132002c00d002201844cc800b000a005c5618103048e000400682f500162b542eb89eb147e04e400a8a690ec20b5416b801f0b010056052800c800b0004008806113722b54137801d000a2b0c339866f0cca17fc00a8adf0a0e2b6200ac001009609740588a69022e2842002c00104de00745618015004e00440308ad514220f040ec8004803b003413b8275000b001456f4017800200440308ad501b6009c00b8adf0396006433983c11421006600686310cca1b140c3834f0b0e14b456c40178002004403089b915aa012c12e8a691422112c2f840119332002c06489ea8013000c02d800915862b5c27280270c3e2662004c05b000600240458232801327ac0068999147e002c0bd82bd00121abc137876114d1000e02d84eb004e139c00b800300c20044119899f142e) (ReplayFast.packedGroup 0 0x1c001805b00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22641 : (runProg 6 (evenMask 217) (s22641,get4 s22641 0) p22641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h74 h115 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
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
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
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
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s22641 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7189 u19 19) u74 74) u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2184 u74 74),Z3415⟩,⟨⟨(R Z349 u67 67),Z5785,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1499,(R (R Z7493 u19 19) u83 83),Z1499,Z1499⟩,(R u48 Z2363 48),Z3712⟩,⟨⟨Z658,(R (R (R Z6182 u19 19) u74 74) u83 83),Z658,Z658⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7628 u19 19) u83 83) u119 119) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 (R Z2680 u114 114) 116),Z4768⟩,⟨⟨Z1044,(R (R (R (R Z6735 u4 4) u7 7) u19 19) u83 83),Z1044,Z1044⟩,Z1966,Z3121,Z5194⟩⟩,⟨⟨⟨Z185,Z5561,Z185,Z185⟩,⟨Z1337,(R Z7235 u74 74),Z1337,Z1337⟩,(R u48 Z2248 48),Z3465⟩,⟨⟨(R u65 Z449 65),Z5837,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,Z7543,Z1515,Z1515⟩,(R u48 Z2408 48),Z3827⟩,⟨⟨(R Z719 u74 74),(R Z6334 u119 119),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1751,(R (R Z2783 u114 114) u117 117),Z4935⟩,⟨⟨Z1122,(R (R (R (R Z6814 u4 4) u19 19) u83 83) u119 119),Z1122,Z1122⟩,(R Z2025 u99 99),Z3184,Z5294⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5679,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1398,(R (R (R Z7324 u11 11) u19 19) u83 83),Z1398,Z1398⟩,(R u112 Z2287 112),Z3560⟩,⟨⟨Z548,(R (R (R Z5980 u4 4) u19 19) u83 83),Z548,Z548⟩,⟨(R u96 Z1561 96),(R (R Z7577 u19 19) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2462 48),Z3867⟩,⟨⟨Z774,(R (R Z6418 u19 19) u83 83),Z774,Z774⟩,(R u116 Z1860 116),Z2946,Z5080⟩,⟨⟨Z1145,(R (R (R Z6967 u19 19) u83 83) u119 119),Z1145,Z1145⟩,(R u112 Z2067 112),Z3253,Z5376⟩⟩,⟨⟨⟨Z289,Z5727,Z289,Z289⟩,⟨(R u96 Z1446 96),Z7408,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2334,Z3661⟩,⟨⟨(R Z614 u74 74),Z6100,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1605 96),(R (R Z7605 u19 19) u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2485 112),Z3884⟩,⟨⟨Z926,Z6492,Z926,Z926⟩,(R (R Z1923 u97 97) u117 117),Z3018,Z5143⟩,⟨⟨(R u32 Z1210 32),(R Z7092 u7 7),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2134 u97 97) u121 121),Z3335,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5522,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1286,(R Z7210 u74 74),Z1286,Z1286⟩,(R Z2188 u74 74),Z3437⟩,⟨⟨(R Z377 u7 7),Z5794,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1503,(R (R Z7498 u19 19) u83 83),Z1503,Z1503⟩,(R u112 Z2377 112),Z3758⟩,⟨⟨Z667,(R (R (R Z6241 u11 11) u19 19) u83 83),Z667,Z667⟩,⟨(R u96 Z1653 96),(R (R (R Z7632 u19 19) u83 83) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 Z2747 50),Z4848⟩,⟨⟨Z1070,(R (R Z6768 u4 4) u11 11),Z1070,Z1070⟩,Z1971,Z3141,Z5202⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5568,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1348,(R Z7308 u11 11),Z1348,Z1348⟩,(R u48 Z2259 48),Z3512⟩,⟨⟨Z471,Z5856,Z471,Z471⟩,⟨(R u32 Z1532 32),Z7549,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2428 112),Z3831⟩,⟨⟨Z724,Z6348,Z724,Z724⟩,(R (R Z1762 u97 97) u114 114),Z2796,Z4977⟩,⟨⟨Z1128,(R (R Z6844 u4 4) u119 119),Z1128,Z1128⟩,(R u48 Z2035 48),Z3193,Z5312⟩⟩,⟨⟨⟨Z261,Z5686,Z261,Z261⟩,⟨(R (R Z1411 u83 83) u123 123),(R (R (R Z7329 u11 11) u19 19) u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,Z2312,Z3579⟩,⟨⟨(R Z559 u67 67),(R Z6040 u11 11),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z7583 u19 19) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2472 112),Z3871⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6434 u19 19) u83 83) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1873,Z2962,Z5101⟩,⟨⟨Z1177,Z6979,Z1177,Z1177⟩,(R u112 Z2074 112),Z3264,Z5390⟩⟩,⟨⟨⟨Z293,Z5732,Z293,Z293⟩,⟨(R u96 Z1456 96),(R (R Z7413 u19 19) u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2338,Z3668⟩,⟨⟨Z622,(R (R (R Z6118 u7 7) u19 19) u83 83),Z622,Z622⟩,⟨(R u32 Z1630 32),(R (R (R Z7610 u19 19) u83 83) u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u50 (R u49 Z2529 49) 50),Z4737⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6552,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1934,(R (R Z3025 u51 51) u57 57),Z5155⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7096 u7 7) u19 19) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2145,Z3372,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R (R Z7217 u19 19) u74 74) u83 83),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2228,Z3447⟩,⟨⟨Z386,Z5816,Z386,Z386⟩,⟨Z1507,Z7515,Z1507,Z1507⟩,(R u112 Z2387 112),Z3762⟩,⟨⟨Z671,(R Z6282 u11 11),Z671,Z671⟩,(R u96 Z1657 96),(R u50 Z2753 50),Z4885⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R (R Z6793 u4 4) u19 19) u83 83),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z1975,(R Z3155 u117 117),Z5234⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5580,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1357 u74 74),(R Z7315 u11 11),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u112 Z2273 112),Z3521⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5865,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R (R Z7567 u19 19) u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2432 112),Z3856⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z6392,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,(R u35 (R u3 Z1783 3) 35),(R (R Z2813 u51 51) u53 53),Z5019⟩,⟨⟨Z1134,(R (R Z6933 u19 19) u83 83),Z1134,Z1134⟩,(R u48 Z2045 48),Z3207,Z5338⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5697,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1420 32),(R Z7389 u11 11),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2326,Z3618⟩,⟨⟨(R Z564 u67 67),(R (R Z6052 u19 19) u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z7587 u19 19) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2476 112),Z3876⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6442 u19 19) u83 83) u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1899,Z2991,Z5113⟩,⟨⟨(R (R Z1197 u83 83) u119 119),(R (R Z7054 u7 7) u11 11),(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5396⟩⟩,⟨⟨⟨Z297,Z5745,Z297,Z297⟩,⟨Z1471,(R (R (R Z7419 u19 19) u83 83) u119 119),Z1471,Z1471⟩,Z2342,Z3699⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6140 u7 7),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1640 32),(R (R Z7615 u19 19) u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u116 (R u115 Z2659 115) 116),Z4744⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R Z6648 u123 123),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,Z1954,(R u116 Z3092 116),Z5172⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7102 u7 7) u19 19) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2162,Z3380,Z5456⟩⟩⟩,⟨⟨⟨⟨Z180,Z5541,Z180,Z180⟩,⟨Z1316,(R (R (R (R Z7223 u19 19) u74 74) u83 83) u119 119),Z1316,Z1316⟩,(R (R Z2240 u99 99) u123 123),Z3456⟩,⟨⟨Z405,Z5830,Z405,Z405⟩,⟨Z1511,Z7528,Z1511,Z1511⟩,Z2401,Z3823⟩,⟨⟨Z694,Z6304,Z694,Z694⟩,(R u50 Z1724 50),Z2776,Z4900⟩,⟨⟨Z1102,(R (R (R Z6808 u4 4) u19 19) u83 83),Z1102,Z1102⟩,(R Z2001 u7 7),Z3163,Z5267⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5597,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1364,(R Z7319 u11 11),Z1364,Z1364⟩,(R u112 Z2280 112),Z3531⟩,⟨⟨Z541,Z5872,Z541,Z541⟩,⟨(R u96 Z1557 96),(R (R Z7573 u19 19) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2437 112),Z3862⟩,⟨⟨Z767,(R (R Z6408 u19 19) u83 83),Z767,Z767⟩,(R u116 Z1856 116),(R Z2866 u52 52),Z5066⟩,⟨⟨Z1140,(R (R Z6961 u19 19) u83 83),Z1140,Z1140⟩,(R u112 Z2058 112),Z3223,Z5359⟩⟩,⟨⟨⟨Z283,Z5706,Z283,Z283⟩,⟨(R u32 Z1432 32),Z7403,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2330,Z3639⟩,⟨⟨(R Z591 u4 4),Z6072,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1601 96),(R (R (R Z7593 u19 19) u83 83) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2481 112),Z3880⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6464,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,(R (R Z1918 u97 97) u117 117),(R (R Z2997 u114 114) u121 121),Z5131⟩,⟨⟨Z1201,(R (R (R Z7082 u7 7) u19 19) u83 83),Z1201,Z1201⟩,Z2116,Z3320,Z5402⟩⟩,⟨⟨⟨Z342,Z5752,Z342,Z342⟩,⟨Z1485,(R Z7483 u119 119),Z1485,Z1485⟩,(R u48 Z2351 48),Z3706⟩,⟨⟨Z651,(R Z6160 u7 7),Z651,Z651⟩,⟨(R u96 Z1645 96),(R (R Z7624 u19 19) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 (R u115 Z2663 115) 116),Z4762⟩,⟨⟨(R u116 Z1030 116),(R (R Z6696 u119 119) u123 123),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1958,Z3105,Z5186⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7106 u7 7) u19 19) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2168,Z3395,Z5473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7202 u19 19) u74 74) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2185 u74 74),Z3420⟩,⟨⟨(R Z351 u67 67),Z5788,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1500,(R (R Z7494 u19 19) u83 83),Z1500,Z1500⟩,(R u48 Z2364 48),Z3713⟩,⟨⟨Z660,(R (R (R Z6184 u19 19) u74 74) u83 83),Z660,Z660⟩,⟨(R u96 Z1650 96),(R (R (R Z7629 u19 19) u83 83) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2734,Z4791⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R (R Z6751 u4 4) u19 19) u74 74) u83 83),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1967,(R (R Z3127 u53 53) u57 57),Z5198⟩⟩,⟨⟨⟨Z186,Z5563,Z186,Z186⟩,⟨Z1338,(R (R Z7287 u74 74) u119 119),Z1338,Z1338⟩,(R u48 Z2253 48),Z3467⟩,⟨⟨(R u65 Z450 65),Z5848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,(R Z7544 u123 123),Z1516,Z1516⟩,(R u48 Z2409 48),Z3828⟩,⟨⟨(R Z720 u74 74),(R Z6336 u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1756,(R (R Z2785 u114 114) u117 117),Z4948⟩,⟨⟨Z1125,(R (R (R Z6815 u4 4) u19 19) u83 83),Z1125,Z1125⟩,(R (R Z2028 u99 99) u119 119),Z3189,Z5306⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1407 u83 83),(R (R (R Z7325 u11 11) u19 19) u83 83),(R Z1407 u83 83),(R Z1407 u83 83)⟩,Z2295,Z3561⟩,⟨⟨Z550,(R Z6012 u4 4),Z550,Z550⟩,⟨Z1572,(R (R Z7578 u19 19) u83 83),Z1572,Z1572⟩,(R u48 Z2465 48),Z3868⟩,⟨⟨Z775,(R (R Z6420 u19 19) u83 83),Z775,Z775⟩,(R u116 Z1863 116),(R u50 Z2957 50),Z5081⟩,⟨⟨Z1147,(R (R Z6968 u19 19) u83 83),Z1147,Z1147⟩,(R u112 Z2070 112),(R (R Z3258 u119 119) u123 123),Z5378⟩⟩,⟨⟨⟨Z290,Z5728,Z290,Z290⟩,⟨(R u96 Z1450 96),Z7410,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2335,Z3663⟩,⟨⟨(R Z617 u74 74),(R Z6112 u7 7),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1607 96),(R (R Z7607 u19 19) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2487 112),Z3885⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6524,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1924,(R (R Z3020 u51 51) u57 57),Z5147⟩,⟨⟨(R u32 Z1215 32),(R (R Z7093 u7 7) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2135 u97 97) u121 121),Z3337,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1301 u81 81),(R Z7212 u74 74),(R Z1301 u81 81),(R Z1301 u81 81)⟩,Z2189,Z3441⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z5795,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1504,(R (R (R Z7499 u19 19) u83 83) u123 123),Z1504,Z1504⟩,(R u112 Z2378 112),Z3759⟩,⟨⟨Z668,(R (R (R Z6242 u11 11) u19 19) u83 83),Z668,Z668⟩,⟨(R u96 Z1654 96),Z7679,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2748,Z4858⟩,⟨⟨Z1071,(R (R Z6774 u4 4) u11 11),Z1071,Z1071⟩,Z1972,Z3147,Z5204⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5571,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1351,(R Z7309 u11 11),Z1351,Z1351⟩,(R u48 Z2260 48),Z3514⟩,⟨⟨Z472,Z5858,Z472,Z472⟩,⟨(R u32 Z1534 32),Z7551,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2429 112),Z3832⟩,⟨⟨(R (R Z745 u7 7) u11 11),(R (R Z6350 u19 19) u83 83),(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,(R (R Z1763 u97 97) u114 114),Z2797,Z4998⟩,⟨⟨Z1130,(R (R Z6878 u4 4) u119 119),Z1130,Z1130⟩,(R u48 Z2038 48),Z3201,Z5328⟩⟩,⟨⟨⟨Z262,Z5689,Z262,Z262⟩,⟨(R (R Z1412 u83 83) u123 123),(R (R (R (R Z7330 u11 11) u19 19) u83 83) u123 123),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,Z2313,Z3613⟩,⟨⟨(R Z560 u67 67),Z6044,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1578 32),(R (R (R Z7584 u19 19) u83 83) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2473 112),Z3873⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6436 u19 19) u83 83) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2984,Z5108⟩,⟨⟨Z1188,(R Z7031 u119 119),Z1188,Z1188⟩,(R u112 Z2076 112),(R u48 (R u32 Z3274 32) 48),Z5391⟩⟩,⟨⟨⟨Z294,Z5737,Z294,Z294⟩,⟨(R u96 Z1457 96),(R (R Z7415 u19 19) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2339,Z3670⟩,⟨⟨Z628,(R (R (R Z6119 u7 7) u19 19) u83 83),Z628,Z628⟩,⟨(R u32 Z1636 32),(R (R Z7611 u19 19) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u50 (R u49 Z2530 49) 50),Z4739⟩,⟨⟨Z989,(R Z6616 u119 119),Z989,Z989⟩,Z1943,Z3052,Z5156⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7097 u7 7) u19 19) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2146,Z3375,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5537,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R (R (R Z7219 u19 19) u74 74) u83 83),Z1307,Z1307⟩,(R (R Z2236 u99 99) u123 123),Z3449⟩,⟨⟨Z401,Z5819,Z401,Z401⟩,⟨Z1508,Z7523,Z1508,Z1508⟩,(R u112 Z2388 112),Z3763⟩,⟨⟨Z676,(R (R Z6288 u11 11) u123 123),Z676,Z676⟩,(R u96 Z1658 96),Z2754,Z4887⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z6802 u4 4) u119 119),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z1976,(R (R Z3156 u117 117) u121 121),Z5248⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5582,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1358 u74 74),(R (R Z7316 u11 11) u119 119),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u112 Z2274 112),Z3522⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5868,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z7568 u19 19) u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2433 112),Z3859⟩,⟨⟨Z761,(R (R Z6402 u19 19) u83 83),Z761,Z761⟩,(R (R u35 (R Z1786 u33 33) 35) u51 51),Z2840,Z5052⟩,⟨⟨Z1137,(R (R Z6946 u19 19) u83 83),Z1137,Z1137⟩,(R u48 Z2047 48),Z3208,Z5339⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5701,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R (R Z7392 u11 11) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2327,Z3619⟩,⟨⟨Z565,Z6056,Z565,Z565⟩,⟨(R u32 Z1582 32),(R (R Z7589 u19 19) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2477 112),Z3877⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6444 u19 19) u83 83) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1901,(R (R Z2993 u114 114) u121 121),Z5114⟩,⟨⟨(R Z1198 u119 119),(R (R (R (R Z7055 u7 7) u11 11) u19 19) u83 83),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),Z5397⟩⟩,⟨⟨⟨Z298,Z5746,Z298,Z298⟩,⟨Z1477,(R (R Z7420 u19 19) u83 83),Z1477,Z1477⟩,Z2343,Z3701⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6144 u7 7),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R (R (R Z7616 u19 19) u83 83) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 (R u115 Z2660 115) 116),Z4745⟩,⟨⟨Z1027,(R Z6676 u119 119),Z1027,Z1027⟩,Z1955,(R u116 Z3093 116),Z5174⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7103 u7 7) u19 19) u83 83) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2164,Z3392,Z5459⟩⟩⟩,⟨⟨⟨⟨Z181,Z5547,Z181,Z181⟩,⟨Z1317,(R (R (R Z7224 u19 19) u74 74) u83 83),Z1317,Z1317⟩,(R (R Z2241 u99 99) u123 123),Z3460⟩,⟨⟨(R u65 Z443 65),Z5831,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1512,Z7539,Z1512,Z1512⟩,(R u48 Z2405 48),Z3824⟩,⟨⟨Z695,Z6308,Z695,Z695⟩,(R u50 Z1729 50),Z2780,Z4903⟩,⟨⟨Z1105,(R (R (R Z6810 u4 4) u19 19) u83 83),Z1105,Z1105⟩,Z2007,Z3179,Z5273⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1381 u11 11) u19 19),(R (R (R Z7320 u11 11) u19 19) u83 83),(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,(R u112 Z2281 112),Z3555⟩,⟨⟨Z542,(R Z5956 u4 4),Z542,Z542⟩,⟨(R u96 Z1558 96),(R (R (R Z7574 u19 19) u83 83) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2456 48),Z3863⟩,⟨⟨Z768,(R (R Z6410 u19 19) u83 83),Z768,Z768⟩,Z1857,(R u116 Z2878 116),Z5069⟩,⟨⟨Z1141,(R (R Z6963 u19 19) u83 83),Z1141,Z1141⟩,(R u112 Z2061 112),Z3234,Z5361⟩⟩,⟨⟨⟨Z284,Z5707,Z284,Z284⟩,⟨(R u96 Z1440 96),Z7404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2331,Z3644⟩,⟨⟨Z599,Z6084,Z599,Z599⟩,⟨(R u96 Z1602 96),(R (R Z7594 u19 19) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2482 112),Z3881⟩,⟨⟨Z920,Z6476,Z920,Z920⟩,(R Z1919 u97 97),Z3005,Z5134⟩,⟨⟨(R u32 Z1203 32),(R Z7087 u7 7),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2122,Z3328,Z5404⟩⟩,⟨⟨⟨Z346,Z5766,Z346,Z346⟩,⟨Z1486,(R (R Z7489 u19 19) u83 83),Z1486,Z1486⟩,(R u48 Z2360 48),Z3707⟩,⟨⟨Z652,(R (R Z6164 u7 7) u123 123),Z652,Z652⟩,⟨(R u96 Z1646 96),(R (R (R Z7625 u19 19) u83 83) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2671 116),Z4764⟩,⟨⟨(R u116 Z1031 116),(R Z6700 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1960,Z3108,Z5188⟩,⟨⟨(R u96 Z1244 96),(R Z7164 u7 7),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2170,Z3397,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7205 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2186 u74 74),Z3433⟩,⟨⟨(R Z352 u67 67),Z5791,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1501,(R (R Z7496 u19 19) u83 83),Z1501,Z1501⟩,(R u112 Z2375 112),Z3715⟩,⟨⟨Z665,(R Z6224 u74 74),Z665,Z665⟩,⟨(R u96 Z1651 96),(R (R (R Z7630 u19 19) u83 83) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u50 Z2745 50),Z4812⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R (R Z6766 u4 4) u11 11) u19 19) u83 83),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1968,(R (R Z3130 u53 53) u57 57),Z5200⟩⟩,⟨⟨⟨Z187,Z5565,Z187,Z187⟩,⟨Z1340,(R (R (R Z7294 u11 11) u19 19) u83 83),Z1340,Z1340⟩,(R u48 Z2254 48),Z3488⟩,⟨⟨(R u65 Z452 65),Z5849,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1517,Z7545,Z1517,Z1517⟩,(R u48 Z2410 48),Z3829⟩,⟨⟨Z721,Z6340,Z721,Z721⟩,(R (R Z1759 u97 97) u114 114),(R Z2786 u114 114),Z4950⟩,⟨⟨Z1126,(R (R (R (R Z6816 u4 4) u19 19) u83 83) u123 123),Z1126,Z1126⟩,Z2030,Z3191,Z5308⟩⟩,⟨⟨⟨Z244,Z5683,Z244,Z244⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R (R Z7327 u11 11) u19 19) u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,Z2300,Z3572⟩,⟨⟨Z551,(R Z6020 u4 4),Z551,Z551⟩,⟨(R u32 Z1573 32),(R (R Z7580 u19 19) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2469 48),Z3869⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6424 u19 19) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z1866 u99 99),Z2958,Z5086⟩,⟨⟨Z1148,(R (R (R Z6969 u19 19) u83 83) u123 123),Z1148,Z1148⟩,(R u112 Z2071 112),(R (R Z3259 u119 119) u123 123),Z5380⟩⟩,⟨⟨⟨Z291,Z5730,Z291,Z291⟩,⟨(R u96 Z1451 96),(R (R Z7411 u19 19) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2336,Z3665⟩,⟨⟨Z618,(R Z6116 u7 7),Z618,Z618⟩,⟨(R u96 Z1608 96),(R (R (R Z7608 u19 19) u83 83) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3886⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6528 u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1930,(R (R Z3021 u51 51) u57 57),Z5151⟩,⟨⟨(R u32 Z1216 32),(R Z7094 u7 7),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2136,Z3339,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R (R Z7215 u19 19) u74 74) u83 83),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u35 Z2203 35),Z3445⟩,⟨⟨(R Z379 u4 4),Z5807,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1505,(R (R Z7500 u19 19) u83 83),Z1505,Z1505⟩,(R u112 Z2385 112),Z3760⟩,⟨⟨Z669,(R (R (R Z6243 u11 11) u19 19) u83 83),Z669,Z669⟩,(R u96 Z1655 96),Z2749,Z4866⟩,⟨⟨Z1076,(R (R (R Z6780 u4 4) u19 19) u83 83),Z1076,Z1076⟩,Z1973,(R (R Z3152 u117 117) u121 121),Z5206⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5575,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1354 u74 74),(R Z7312 u11 11),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u48 Z2261 48),Z3515⟩,⟨⟨Z475,Z5859,Z475,Z475⟩,⟨(R u32 Z1535 32),(R Z7564 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2430 112),Z3852⟩,⟨⟨(R Z747 u11 11),(R (R Z6352 u19 19) u83 83),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u35 Z1770 35),Z2807,Z5001⟩,⟨⟨Z1131,(R (R (R Z6888 u7 7) u19 19) u83 83),Z1131,Z1131⟩,(R u48 Z2039 48),Z3202,Z5330⟩⟩,⟨⟨⟨Z263,Z5691,Z263,Z263⟩,⟨(R u32 Z1418 32),(R (R (R Z7331 u11 11) u19 19) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2314,Z3615⟩,⟨⟨(R Z562 u67 67),Z6046,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z7585 u19 19) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2474 112),Z3874⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6438 u19 19) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2985,Z5109⟩,⟨⟨(R Z1195 u83 83),(R (R (R (R Z7040 u7 7) u19 19) u74 74) u83 83),(R Z1195 u83 83),(R Z1195 u83 83)⟩,Z2083,(R u48 (R u32 Z3280 32) 48),Z5393⟩⟩,⟨⟨⟨Z295,Z5742,Z295,Z295⟩,⟨(R u96 Z1458 96),(R (R Z7416 u19 19) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2340,Z3680⟩,⟨⟨Z634,(R (R (R Z6120 u7 7) u19 19) u83 83),Z634,Z634⟩,⟨(R u32 Z1638 32),(R (R Z7613 u19 19) u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u50 (R u49 Z2531 49) 50),Z4741⟩,⟨⟨(R (R Z1011 u19 19) u52 52),(R Z6624 u123 123),(R (R Z1011 u19 19) u52 52),(R (R Z1011 u19 19) u52 52)⟩,Z1951,Z3075,Z5165⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7099 u7 7) u19 19) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2156,Z3376,Z5430⟩⟩⟩,⟨⟨⟨⟨Z178,Z5538,Z178,Z178⟩,⟨Z1313,(R (R (R Z7220 u19 19) u74 74) u83 83),Z1313,Z1313⟩,(R Z2237 u99 99),Z3451⟩,⟨⟨Z403,Z5824,Z403,Z403⟩,⟨Z1509,Z7524,Z1509,Z1509⟩,(R u112 Z2389 112),Z3764⟩,⟨⟨Z677,(R (R Z6298 u19 19) u83 83),Z677,Z677⟩,Z1712,Z2774,Z4892⟩,⟨⟨Z1095,(R (R (R Z6806 u4 4) u19 19) u83 83),Z1095,Z1095⟩,Z1977,(R (R Z3157 u117 117) u121 121),Z5251⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5583,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1359 u74 74),(R Z7317 u11 11),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2275 112),Z3524⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5870,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z7570 u19 19) u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2434 112),Z3860⟩,⟨⟨Z764,(R (R Z6404 u19 19) u83 83),Z764,Z764⟩,Z1818,Z2864,Z5053⟩,⟨⟨Z1138,(R (R Z6959 u19 19) u83 83),Z1138,Z1138⟩,(R u48 Z2048 48),Z3210,Z5353⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5703,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z7398 u19 19) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2328,Z3620⟩,⟨⟨(R Z588 u11 11),Z6062,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),(R (R Z7590 u19 19) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2478 112),Z3878⟩,⟨⟨Z883,(R (R Z6448 u19 19) u83 83),Z883,Z883⟩,Z1906,(R (R Z2994 u114 114) u121 121),Z5126⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z7068 u7 7),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,Z2110,(R u112 (R u96 Z3309 96) 112),Z5399⟩⟩,⟨⟨⟨Z336,Z5749,Z336,Z336⟩,⟨Z1483,(R (R (R Z7421 u19 19) u83 83) u123 123),Z1483,Z1483⟩,Z2344,Z3703⟩,⟨⟨Z645,(R Z6152 u7 7),Z645,Z645⟩,⟨(R u96 Z1643 96),(R (R Z7617 u19 19) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 (R u115 Z2661 115) 116),Z4749⟩,⟨⟨(R u116 Z1028 116),Z6680,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1956,Z3094,Z5177⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7104 u7 7) u19 19) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2165,Z3393,Z5462⟩⟩⟩,⟨⟨⟨⟨Z182,Z5549,Z182,Z182⟩,⟨Z1327,(R (R (R (R Z7225 u19 19) u74 74) u83 83) u123 123),Z1327,Z1327⟩,(R u48 Z2243 48),Z3462⟩,⟨⟨(R u65 Z446 65),Z5833,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,Z7541,Z1513,Z1513⟩,(R u48 Z2406 48),Z3825⟩,⟨⟨Z697,Z6320,Z697,Z697⟩,(R (R Z1734 u2 2) u33 33),(R (R Z2781 u114 114) u117 117),Z4914⟩,⟨⟨Z1114,(R (R (R Z6811 u4 4) u19 19) u83 83),Z1114,Z1114⟩,Z2018,Z3181,Z5275⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1385 u11 11) u19 19),(R (R (R Z7321 u11 11) u19 19) u83 83),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,(R u112 Z2285 112),Z3557⟩,⟨⟨Z544,(R (R Z5964 u4 4) u74 74),Z544,Z544⟩,⟨(R u96 Z1559 96),(R (R Z7575 u19 19) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2457 48),Z3864⟩,⟨⟨Z770,(R (R Z6411 u19 19) u83 83),Z770,Z770⟩,(R u116 Z1858 116),(R u116 Z2879 116),Z5072⟩,⟨⟨Z1142,(R (R Z6964 u19 19) u83 83),Z1142,Z1142⟩,(R u112 Z2064 112),Z3235,Z5362⟩⟩,⟨⟨⟨Z286,Z5720,Z286,Z286⟩,⟨(R u96 Z1444 96),Z7406,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2332,Z3654⟩,⟨⟨Z600,(R Z6088 u119 119),Z600,Z600⟩,⟨(R u96 Z1603 96),(R (R (R Z7595 u19 19) u83 83) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2483 112),Z3882⟩,⟨⟨Z921,(R Z6480 u119 119),Z921,Z921⟩,(R (R Z1920 u97 97) u117 117),Z3006,Z5136⟩,⟨⟨(R u32 Z1206 32),(R Z7090 u7 7),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2130 u97 97) u121 121),Z3331,Z5406⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5772,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1497,(R (R Z7490 u19 19) u83 83),Z1497,Z1497⟩,(R u48 Z2361 48),Z3708⟩,⟨⟨Z653,(R Z6168 u7 7),Z653,Z653⟩,⟨(R u96 Z1647 96),(R (R Z7626 u19 19) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 Z2673 116),Z4766⟩,⟨⟨(R Z1036 u83 83),(R Z6712 u123 123),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z1962,Z3109,Z5189⟩,⟨⟨(R u96 Z1247 96),(R (R Z7167 u7 7) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2176,Z3399,Z5484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5521,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1281,(R Z7208 u74 74),Z1281,Z1281⟩,(R Z2187 u74 74),Z3434⟩,⟨⟨Z353,Z5792,Z353,Z353⟩,⟨Z1502,(R (R (R Z7497 u19 19) u83 83) u119 119),Z1502,Z1502⟩,(R u112 Z2376 112),Z3756⟩,⟨⟨Z666,(R Z6236 u11 11),Z666,Z666⟩,⟨(R u96 Z1652 96),(R (R Z7631 u19 19) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 Z2746 50),Z4822⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6767 u4 4) u11 11),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1969,(R (R Z3131 u53 53) u57 57),Z5201⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5566,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1342,(R (R (R Z7307 u11 11) u19 19) u83 83),Z1342,Z1342⟩,(R u48 Z2255 48),Z3510⟩,⟨⟨(R Z455 u74 74),Z5852,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1518,(R Z7548 u119 119),Z1518,Z1518⟩,(R u48 Z2411 48),Z3830⟩,⟨⟨(R Z723 u74 74),(R Z6344 u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R Z1761 u97 97) u114 114),Z2795,Z4975⟩,⟨⟨Z1127,(R (R (R Z6817 u4 4) u19 19) u83 83),Z1127,Z1127⟩,(R u48 Z2032 48),Z3192,Z5309⟩⟩,⟨⟨⟨Z247,Z5685,Z247,Z247⟩,⟨(R (R Z1410 u83 83) u123 123),(R (R (R (R Z7328 u11 11) u19 19) u83 83) u119 119),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,Z2306,Z3575⟩,⟨⟨Z557,(R Z6032 u7 7),Z557,Z557⟩,⟨(R u32 Z1575 32),(R (R Z7581 u19 19) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2471 48),Z3870⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6432 u19 19) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1871,Z2959,Z5087⟩,⟨⟨Z1152,(R (R Z6970 u19 19) u83 83),Z1152,Z1152⟩,(R u112 Z2073 112),(R (R Z3262 u119 119) u123 123),Z5384⟩⟩,⟨⟨⟨Z292,Z5731,Z292,Z292⟩,⟨(R u96 Z1452 96),(R (R Z7412 u19 19) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2337,Z3666⟩,⟨⟨Z621,(R (R (R Z6117 u7 7) u19 19) u83 83),Z621,Z621⟩,⟨Z1624,(R (R Z7609 u19 19) u83 83),Z1624,Z1624⟩,(R u50 (R u49 Z2528 49) 50),Z4733⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6532,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1931,(R (R Z3023 u51 51) u57 57),Z5153⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7095 u7 7) u19 19) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2144,Z3341,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R (R Z7216 u19 19) u74 74) u83 83),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2219,Z3446⟩,⟨⟨Z380,Z5813,Z380,Z380⟩,⟨Z1506,Z7509,Z1506,Z1506⟩,(R u112 Z2386 112),Z3761⟩,⟨⟨Z670,(R (R (R Z6244 u11 11) u19 19) u83 83),Z670,Z670⟩,(R u96 Z1656 96),Z2750,Z4881⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R Z6789 u4 4) u119 119),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z1974,(R (R Z3153 u117 117) u121 121),Z5227⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5576,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1356 u74 74),(R Z7313 u11 11),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2269 112),Z3519⟩,⟨⟨Z478,Z5862,Z478,Z478⟩,⟨(R u96 Z1546 96),Z7565,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2431 112),Z3854⟩,⟨⟨(R Z748 u7 7),Z6384,(R Z748 u7 7),(R Z748 u7 7)⟩,(R u35 (R u3 Z1774 3) 35),(R (R Z2810 u51 51) u53 53),Z5017⟩,⟨⟨Z1133,(R (R (R Z6919 u11 11) u19 19) u83 83),Z1133,Z1133⟩,(R u48 Z2044 48),Z3206,Z5333⟩⟩,⟨⟨⟨Z267,Z5692,Z267,Z267⟩,⟨(R u32 Z1419 32),(R Z7340 u11 11),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2315,Z3616⟩,⟨⟨(R Z563 u67 67),Z6048,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),(R (R (R Z7586 u19 19) u83 83) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2475 112),Z3875⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6440 u19 19) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2988,Z5111⟩,⟨⟨(R (R Z1196 u83 83) u119 119),(R (R (R Z7049 u7 7) u74 74) u119 119),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),Z5395⟩⟩,⟨⟨⟨Z296,Z5743,Z296,Z296⟩,⟨Z1466,(R (R Z7418 u19 19) u83 83),Z1466,Z1466⟩,Z2341,Z3697⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6132 u7 7),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1639 32),(R (R (R Z7614 u19 19) u83 83) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u50 (R u49 Z2532 49) 50),Z4743⟩,⟨⟨(R (R (R Z1014 u4 4) u19 19) u52 52),Z6628,(R (R (R Z1014 u4 4) u19 19) u52 52),(R (R (R Z1014 u4 4) u19 19) u52 52)⟩,Z1953,(R Z3078 u52 52),Z5168⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7100 u7 7) u19 19) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2159,Z3378,Z5453⟩⟩⟩,⟨⟨⟨⟨Z179,Z5539,Z179,Z179⟩,⟨Z1315,(R (R (R Z7222 u19 19) u74 74) u83 83),Z1315,Z1315⟩,(R (R Z2239 u99 99) u123 123),Z3452⟩,⟨⟨Z404,Z5827,Z404,Z404⟩,⟨Z1510,(R Z7527 u119 119),Z1510,Z1510⟩,(R u112 Z2390 112),Z3820⟩,⟨⟨Z678,(R (R Z6300 u19 19) u83 83),Z678,Z678⟩,Z1723,Z2775,Z4899⟩,⟨⟨Z1101,(R (R (R Z6807 u4 4) u19 19) u83 83),Z1101,Z1101⟩,(R u35 Z1989 35),Z3158,Z5254⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5586,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z7318 u11 11) u123 123),Z1360,Z1360⟩,(R u112 Z2279 112),Z3525⟩,⟨⟨Z539,Z5871,Z539,Z539⟩,⟨(R u96 Z1556 96),(R (R Z7571 u19 19) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2435 112),Z3861⟩,⟨⟨Z765,(R (R Z6406 u19 19) u83 83),Z765,Z765⟩,(R (R Z1844 u4 4) u52 52),(R Z2865 u52 52),Z5056⟩,⟨⟨Z1139,(R (R Z6960 u19 19) u83 83),Z1139,Z1139⟩,(R u48 Z2050 48),Z3222,Z5356⟩⟩,⟨⟨⟨Z276,Z5704,Z276,Z276⟩,⟨(R u32 Z1431 32),Z7401,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2329,Z3632⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z6064,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1600 96),(R (R Z7592 u19 19) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2479 112),Z3879⟩,⟨⟨(R u50 Z901 50),Z6452,(R u50 Z901 50),(R u50 Z901 50)⟩,Z1912,(R (R Z2996 u114 114) u121 121),Z5128⟩,⟨⟨(R (R Z1200 u83 83) u119 119),(R (R (R Z7069 u7 7) u19 19) u83 83),(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,Z2113,(R u112 (R u96 Z3310 96) 112),Z5401⟩⟩,⟨⟨⟨Z340,Z5751,Z340,Z340⟩,⟨Z1484,(R (R Z7422 u19 19) u83 83),Z1484,Z1484⟩,Z2345,Z3704⟩,⟨⟨Z650,(R (R Z6156 u7 7) u119 119),Z650,Z650⟩,⟨(R u96 Z1644 96),(R (R (R Z7623 u19 19) u83 83) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 (R u115 Z2662 115) 116),Z4761⟩,⟨⟨Z1029,Z6688,Z1029,Z1029⟩,Z1957,(R Z3101 u123 123),Z5179⟩,⟨⟨(R u96 Z1241 96),(R (R (R (R Z7105 u7 7) u19 19) u83 83) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2167,Z3394,Z5463⟩⟩⟩,⟨⟨⟨⟨Z184,Z5560,Z184,Z184⟩,⟨Z1335,(R (R (R Z7226 u19 19) u74 74) u83 83),Z1335,Z1335⟩,(R u48 Z2247 48),Z3464⟩,⟨⟨(R u65 Z447 65),Z5834,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,(R Z7542 u119 119),Z1514,Z1514⟩,(R u48 Z2407 48),Z3826⟩,⟨⟨(R Z718 u74 74),Z6332,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1749,(R (R Z2782 u114 114) u117 117),Z4917⟩,⟨⟨Z1121,(R (R (R Z6813 u4 4) u19 19) u83 83),Z1121,Z1121⟩,(R (R Z2024 u99 99) u119 119),Z3182,Z5291⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5671,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R (R (R Z7322 u11 11) u19 19) u83 83),Z1389,Z1389⟩,(R u112 Z2286 112),Z3559⟩,⟨⟨Z545,(R (R (R Z5978 u4 4) u19 19) u83 83),Z545,Z545⟩,⟨(R u96 Z1560 96),(R (R (R Z7576 u19 19) u83 83) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2460 48),Z3866⟩,⟨⟨Z773,(R (R Z6412 u19 19) u83 83),Z773,Z773⟩,Z1859,(R Z2890 u119 119),Z5076⟩,⟨⟨Z1143,(R (R Z6966 u19 19) u83 83),Z1143,Z1143⟩,(R u112 Z2065 112),Z3236,Z5374⟩⟩,⟨⟨⟨Z287,Z5723,Z287,Z287⟩,⟨(R u96 Z1445 96),(R Z7407 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2333,Z3656⟩,⟨⟨(R Z612 u74 74),Z6092,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1604 96),(R (R Z7596 u19 19) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2484 112),Z3883⟩,⟨⟨Z923,Z6484,Z923,Z923⟩,(R (R Z1922 u97 97) u117 117),Z3009,Z5137⟩,⟨⟨(R u32 Z1209 32),(R (R Z7091 u7 7) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2133 u97 97) u121 121),Z3333,Z5407⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5784,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1498,(R (R Z7491 u19 19) u83 83),Z1498,Z1498⟩,(R u48 Z2362 48),Z3710⟩,⟨⟨Z654,(R (R Z6172 u11 11) u74 74),Z654,Z654⟩,⟨(R u96 Z1648 96),(R (R (R Z7627 u19 19) u83 83) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 Z2674 116),Z4767⟩,⟨⟨Z1042,(R (R (R Z6718 u4 4) u19 19) u83 83),Z1042,Z1042⟩,Z1963,Z3115,Z5192⟩,⟨⟨Z1254,(R (R (R (R Z7175 u11 11) u19 19) u74 74) u83 83),Z1254,Z1254⟩,Z2179,Z3412,Z5488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22641 ok22641)
