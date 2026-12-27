import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s40955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1098993768940060710) (lf 57349)) (node (lf 50031738707979) (lf 7526974227183351070744) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 9372081006510169096264) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 1098960781577469960) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 110510650499207) (lf 3227955) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981128999046) (lf 8043618171436002656284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 696393) (lf 747686058225090572) (lf 696393) (lf 696393)) (node (lf 1827025) (lf 7748380185467472363532) (lf 1827025) (lf 1827025))) (node (node (lf 43433863553039) (lf 3375473) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226767) (lf 9150512888952648220702) (lf 12819226767) (lf 12819226767)) (node (lf 61028331806791) (lf 141299189956634) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788341966) (lf 9224480000436622770190) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954848893111255172) (lf 7822104113566684741648) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 31339772796951) (lf 9150512897748741242926) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929206034056095482002) (lf 1157562555134066738) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 1126008766681628698) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597587) (lf 3211529) (lf 8781596032871411892274) (lf 1597587)) (node (lf 990895282853224588) (lf 7527091320773662916632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 9372062995410194464846) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 1125990075923906568) (lf 8389369947) (lf 8389369947))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653541) (lf 9150566931048665137180) (lf 11879653541) (lf 11879653541)) (node (lf 113812943986823) (lf 88520215707662) (lf 113812943986823) (lf 113812943986823)) (node (lf 16242229442) (lf 1108019658147938316) (lf 16242229442) (lf 16242229442))) (node (node (lf 7600842271574581174406) (lf 3449251) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91882494582086001678942224) (lf 7895990182247599030312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439694991) (lf 141298385584166) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 1107975678353915926) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 6715326490739862650896) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 7527109351664846848054) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 141303620386890) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229371) (lf 134151560003622) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 9224480031222948347974) (lf 4764803079)) (node (lf 999903581619609742) (lf 6420178592157042720796) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9224281838754483224584) (lf 14832738461) (lf 14832738461))) (node (node (lf 1663115) (lf 3342667) (lf 1663115) (lf 1663115)) (node (lf 1351112876781576204) (lf 8043555122140730982430) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027399367) (lf 134151224279054) (lf 14027399367) (lf 14027399367)) (node (lf 15503794345) (lf 909817294212382734) (lf 15503794345) (lf 15503794345))) (node (node (lf 114908697043081) (lf 3506557) (lf 114908697043081) (lf 114908697043081)) (node (lf 1378133375302656018) (lf 7896134297435675148328) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436448841) (lf 141303754293366) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 9076707893861119770646) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 7600842263873569800208) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 9371900852629469298742) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 1126030759531855982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711438235534327868) (lf 945866983428735050) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 94569275629700) (lf 9297915703657241051164) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548473) (lf 945844441561317384) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 90169348931596) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 7527109338470707314718) (lf 11611185293) (lf 11611185293)) (node (lf 8043708269824413548682) (lf 1157536164975558678) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16107798700) (lf 7748434229762512535566) (lf 16107798700) (lf 16107798700))) (node (node (lf 14161207443) (lf 981891931754414110) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 8043708252224643252268) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1157560355305472038) (lf 1728595) (lf 1728595)) (node (lf 140204310323383) (lf 891803990382395418) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101715094462601) (lf 9298059812248247402512) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1098955284019249160) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 7453286337776762372134) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1108019659892768806) (lf 155655)) (node (lf 85232590957988797898440714) (lf 6715326495137909162008) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107757) (lf 8855392031758801862734) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 747672307484540936) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 84122371432581) (lf 3375413) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 9371783744745506291740) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5704884229) (lf 909815644810723340) (lf 5704884229) (lf 5704884229)) (node (lf 1810641) (lf 7305712370893166362636) (lf 1810641) (lf 1810641))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 9371909846634584522782) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 141300800765978) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712428351662) (lf 909809593067192342) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954862087519273092) (lf 6715317483540607893520) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 65424633258007) (lf 9150548926545760272430) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 1157540566243360838) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 1107996566926999578) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 73733) (lf 3244303) (lf 1108019660698075186) (lf 73733)) (node (lf 52228882915351) (lf 8043618169236979400728) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 9372081013107238862932) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 8781397851398063046664) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 11879653513) (lf 9372026939125384740892) (lf 11879653513) (lf 11879653513)) (node (lf 118211393151111) (lf 747686058359308302) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892519) (lf 6567716508253387145230) (lf 1892519) (lf 1892519))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686383) (lf 7822239234749645635624) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 141300533067846) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 7453232285785140805654) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517438318590189256710) (lf 7600770206279531741200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 9297996782744185028662) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 1157562556744679498) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578660539) (lf 909824992270172210) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 2617434119) (lf 3522841) (lf 1108019662308687946) (lf 2617434119)) (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 516145) (lf 16375881857) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 639588114645499916) (lf 8523604059) (lf 8523604059))) (node (node (lf 42333143932939) (lf 3227987) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450157) (lf 8855220868584682405918) (lf 1450157) (lf 1450157)) (node (lf 13490512009) (lf 1125988427059118094) (lf 13490512009) (lf 13490512009)) (node (lf 16711753897) (lf 1107975677817045006) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213615283) (lf 7896161319033439420456) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436416017) (lf 1157522971909570598) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 1108019658819026966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 9150368766067990708240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639529) (lf 9298122883533751631926) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 137455329353850) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 1126010968523882570) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133315338245) (lf 3309863) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 141303619846152) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 134149814042636) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 9150422816960100646942) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 134150485188630) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 9224173755661961019406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441555) (lf 981896882039767116) (lf 14295441555) (lf 14295441555)) (node (lf 134702322573477) (lf 7600878309163263246382) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157712302098) (lf 1157533967831318578) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 9372063017957968232630) (lf 134151558971418) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7969822190145161576584) (lf 8043708236831480463376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751533025091610) (lf 8043744288718243676218) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 6124958618387998687240) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 9076599816266155704358) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7748524321546269409330) (lf 1138821)) (node (lf 51129237069837) (lf 7895918115857467949080) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 9298122896727891165262) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 747687707224096776) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 110511187370117) (lf 3506485) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 8043699236229295472668) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1157555955514064908) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 9076599801972504543244) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431687) (lf 3228023) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 9371927861033094037534) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 141303216979994) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974511) (lf 1125982378402201622) (lf 1974511) (lf 1974511))) (node (node (lf 47830433718291) (lf 7822122127965194256400) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 9298239972726016966702) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716114) (lf 1107994370789785670) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727731871803) (lf 134156391399450) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 8781560015069509140550) (lf 11074084997)) (node (lf 86441664369572614550798350) (lf 9371846792941266337816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9372026971011221946454) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 7453286321284087955464) (lf 14832853205) (lf 14832853205))) (node (node (lf 1812062219) (lf 3293511) (lf 1812062219) (lf 1812062219)) (node (lf 11745468555) (lf 7600815249972386922526) (lf 11745468555) (lf 11745468555)) (node (lf 7896134315035445444742) (lf 891801246435426318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 747675606019424270) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907356971112272592904) (lf 3277179) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 115459727441953) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028021) (lf 9076545764274534137878) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 9150296708473952649232) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1108000967859552338) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663316666) (lf 1107983375874834482) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 1108019662845558866) (lf 10134560903)) (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 401441) (lf 1157503178686709768) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 7453124193896525578252) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 6862999530218191224862) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360290627659) (lf 90170759233558) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136354878521512) (lf 7453232281387094294542) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 5570224147) (lf 981891930814890000) (lf 5570224147) (lf 5570224147)) (node (lf 1089971177462849682) (lf 8855401018067335692328) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16174948559) (lf 1157536166049300518) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 108862657576986) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7896026205551489900678) (lf 9371765723749927010320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 9298239977124063477814) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 5239505895649074839560) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 1126015366570393682) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324087980348203014) (lf 8043591149838238384156) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 2105521) (lf 1157562552315494408) (lf 2105521) (lf 2105521)) (node (lf 778273) (lf 909817294078165004) (lf 778273) (lf 778273))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 7896107270340352737310) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 1157560354231730198) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253582) (lf 7748542316153569624078) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 12147990681) (lf 981902379597906006) (lf 12147990681) (lf 12147990681)) (node (lf 16443187381) (lf 7600959373956556062766) (lf 16443187381) (lf 16443187381)) (node (lf 120410819158163) (lf 1157540564901183538) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 909824986230177818) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 8855391997673941401616) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325107) (lf 9150566947541339553850) (lf 12819325107) (lf 12819325107)) (node (lf 51133398212635) (lf 1098956383530893320) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056889) (lf 1098987171870195750) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8781560004074392862770) (lf 1204359)) (node (lf 10478164998020239958028) (lf 9297915701458217795608) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 945846090828759048) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 110512261177481) (lf 3408193) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 9371873816738053865500) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468216364308684806) (lf 1157560353560641548) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 9445732885817342951584) (lf 1098989369148653580) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 6420178585566483398790) (lf 3342711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 6715398561528040243240) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 141303753916442) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 909817294749253654) (lf 16846332147) (lf 16846332147))) (node (node (lf 30238247673863) (lf 6198817656675055681552) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802102669479) (lf 9371765743541136310324) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 945866983227408458) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702428837122097210) (lf 891803996690890790) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1105927) (lf 3277079) (lf 9224317901636362715206) (lf 1105927)) (node (lf 122608365592719) (lf 9372026936926361485336) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9372063002007264231514) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9076689871766028861448) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155211) (lf 3195211) (lf 1155211) (lf 1155211)) (node (lf 11678351498) (lf 8855193846986918133790) (lf 11678351498) (lf 11678351498)) (node (lf 1646665) (lf 945844441963970574) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 134149948260366) (lf 16175128777) (lf 16175128777))) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284424723) (lf 8855337967672552390696) (lf 32439284424723) (lf 32439284424723)) (node (lf 1712209) (lf 141303217422446) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863540) (lf 9224173760060007530518) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118208171548823) (lf 7600815242275805528080) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 9150512902146787754038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 134156391817326) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711438235534573660) (lf 1071965573972082758) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 6862945485923151052828) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564857) (lf 747686057956655112) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 738672811656265740) (lf 14967070935) (lf 14967070935))) (node (node (lf 95117487743115) (lf 3490133) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686309) (lf 7527091324072197799966) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290619402) (lf 801729254424723478) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16174915757) (lf 9076545759876487626766) (lf 16174915757) (lf 16174915757))) (node (node (lf 1237139) (lf 981891931620196380) (lf 1237139) (lf 1237139)) (node (lf 1387141674337476658) (lf 9372026945722454507560) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14027432081) (lf 1157555957258895398) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 16375906330) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 7822320286348798918672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 9372080996614564446262) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 6567671468958578475016) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 135256306122870) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 9297978754052024352796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1157507577001721868) (lf 1663171) (lf 1663171)) (node (lf 663585) (lf 1107975677682827276) (lf 663585) (lf 663585))) (node (node (lf 7527046286980976582788) (lf 3260783) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403519221927) (lf 8043699237328807100446) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432077) (lf 17248321562) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452495) (lf 9224317870850037137422) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670937) (lf 1144052856904466556) (lf 14295670937) (lf 14295670937)) (node (lf 16443154597) (lf 8043699246124900122670) (lf 16443154597) (lf 16443154597)) (node (lf 133605361344659) (lf 141303620190258) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756377656) (lf 909835981346619418) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 32437673615379) (lf 9372080975723843518480) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004373065261234) (lf 9298086864632337252424) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 6124994647185017716744) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 1098989370893484070) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 9076743931454231822374) (lf 90117)) (node (lf 85231410240267290920763402) (lf 7895909108658213191704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 8043708269816829296716) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 9076473698983914684424) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 92919001325703) (lf 3277107) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5704851461) (lf 1157516373094875148) (lf 5704851461) (lf 5704851461)) (node (lf 2105567) (lf 8781397853597086302220) (lf 2105567) (lf 2105567))) (node (node (lf 43433863667727) (lf 3408241) (lf 43433863667727) (lf 43433863667727)) (node (lf 16040583343) (lf 9371873817837565493278) (lf 16040583343) (lf 16040583343)) (node (lf 44535523106831) (lf 108862456250394) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 90170020020246) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954862087519273106) (lf 7895891089861657165840) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 34638307680279) (lf 9298086850338686091310) (lf 34638307680279) (lf 34638307680279)) (node (lf 1744981) (lf 909835987185123398) (lf 1744981) (lf 1744981)) (node (lf 16712114393) (lf 945866977925742618) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 873778601320824964) (lf 3178765) (lf 1098993769745367090) (lf 873778601320824964)) (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9372081009808703979598) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 6567788562548890320904) (lf 6241869853) (lf 6241869853))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 141296773840910) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958119) (lf 1126034056657453068) (lf 1958119) (lf 1958119))) (node (node (lf 7600842271574514024582) (lf 3473785) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 97867542044722) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1125990076863430678) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327047) (lf 6862900443329807499280) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 7896044233139708969014) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 1107996569813041226) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067032763) (lf 1107976778805067814) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 9224317903835385970762) (lf 1543626759)) (node (lf 8191210140627843072142) (lf 6862900449926877265948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 111061479989322) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1099009160089813000) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 164930771066892) (lf 7379481342685233922078) (lf 164930771066892) (lf 164930771066892)) (node (lf 114912455614601) (lf 141303619895310) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081609) (lf 945846091231412238) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1378133375436873746) (lf 8855364989270316662824) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965261) (lf 137449960644730) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 9224281846451064619030) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145171) (lf 7895990169053459496976) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 8043744286519220420662) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1157562559160598638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980599029) (lf 1071967772995338314) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 98967322140804) (lf 9371702679952213475356) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548465) (lf 1071945231127920648) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 747674506507796492) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787525) (lf 3391835) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684992653) (lf 7600896314765679738910) (lf 12684992653) (lf 12684992653)) (node (lf 927853687049044106) (lf 945844442500841494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16913105068) (lf 8781451897892126474254) (lf 16913105068) (lf 16913105068))) (node (node (lf 14161436819) (lf 963877534855512118) (lf 14161436819) (lf 14161436819)) (node (lf 12685058227) (lf 9372026947921477763116) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 1125991177113255974) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 909818389160312858) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280507017) (lf 9371846788543219826704) (lf 119307280507017) (lf 119307280507017)) (node (lf 33539064487963) (lf 9298086856935755857978) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368585) (lf 9076428662987640897544) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 7748434242956652068902) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 1126034058402283558) (lf 155659)) (node (lf 85232590957989897410068490) (lf 6862900447727854010392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8389107741) (lf 8043744299713359953998) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 909801896485797896) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 92918464454789) (lf 3391797) (lf 92918464454789) (lf 92918464454789)) (node (lf 1333096279248805896) (lf 7527172387765978988572) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 630789) (lf 945844441829752844) (lf 630789) (lf 630789)) (node (lf 2105565) (lf 7453286323483111211020) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044522893318) (lf 3506545) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 8855419026968287068190) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 115459526115354) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 945838390623027222) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 6862891436130552741904) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368595) (lf 1157555959406379078) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 1071972167417741338) (lf 2056315) (lf 2056315)))) (node (node (node (lf 106501) (lf 3293455) (lf 1126034059207589938) (lf 106501)) (node (lf 52231030431771) (lf 7822320290746845429784) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1098969577670623240) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 12416524425) (lf 9372080982320913285148) (lf 12416524425) (lf 12416524425)) (node (lf 127007486173319) (lf 1157516373229092878) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577847527) (lf 7453160223793056235534) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3195259) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686313) (lf 7896026211044618059816) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 111061680865313) (lf 131406606491791) (lf 131406606491791)) (node (lf 9224480056519836713138) (lf 7748380190965030502422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 7895918111459421437968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 9371783759039157452854) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 1157555960211685458) (lf 122609976631495) (lf 122609976631495)) (node (lf 138005018534075) (lf 945853789289201714) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 4764917767) (lf 3195163) (lf 1126034060818202698) (lf 4764917767)) (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 516129) (lf 725156514947497992) (lf 516129) (lf 516129)) (node (lf 6376087583) (lf 738668413609689100) (lf 6376087583) (lf 6376087583))) (node (node (lf 15944059559941) (lf 3277139) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684992677) (lf 9150368773764572102686) (lf 12684992677) (lf 12684992677)) (node (lf 14564270217) (lf 1157562552718147598) (lf 14564270217) (lf 14564270217)) (node (lf 136355549855944) (lf 1125990076326559758) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 8855392010868080934952) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965201) (lf 891803996489564198) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923154006) (lf 1126034057328541718) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7895918115861830975622) (lf 9371729694952907980816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9371909859828724056118) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 141304023384186) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 1071972171041849426) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666164741) (lf 3326247) (lf 22541666164741) (lf 22541666164741)) (node (lf 10846928735012546469894) (lf 7600842270470639566876) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1515681) (lf 1107974028146950152) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 747687707492532236) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 34637770711055) (lf 9297996769550045495326) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996941) (lf 134151224344598) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574767) (lf 1098987170259582990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147990675) (lf 981897981551394894) (lf 12147990675) (lf 12147990675)) (node (lf 16443154611) (lf 7896026214343152943150) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157846519826) (lf 909824992068845618) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9150697582724241866934) (lf 1107976775717404698) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 17044376608787) (lf 9150512881256066826256) (lf 17044376608787) (lf 17044376608787)) (node (lf 12685107379) (lf 9298122885732774887482) (lf 12685107379) (lf 12685107379)) (node (lf 16711884953) (lf 6567680476157833232392) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 9224173768856100552742) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8781541989675883348018) (lf 1204357)) (node (lf 10478164982626875817996) (lf 8043492068447412797464) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 9371909873022863589454) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051474) (lf 801730902752641032) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 110512261111941) (lf 3522871) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766245) (lf 7822347314543632957468) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 134151224262668) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 7453376395475658784780) (lf 1777825) (lf 1777825))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719401) (lf 9298239963929923944478) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 16375881754) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974481) (lf 747687708163620886) (lf 1974481) (lf 1974481))) (node (node (lf 17044108140551) (lf 8043483056850111528976) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957911) (lf 9372026949020989390894) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1157560357452955718) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 135256305745946) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1155205) (lf 3490065) (lf 1098989373040967750) (lf 1155205)) (node (lf 86441664369572614550765582) (lf 8043699234030272217112) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7748434226463977652232) (lf 14832853197) (lf 14832853197))) (node (node (lf 5033287691) (lf 3342663) (lf 5033287691) (lf 5033287691)) (node (lf 12550774923) (lf 7822176178857304195102) (lf 12550774923) (lf 12550774923)) (node (lf 8486430125394151096454) (lf 1157533965415399438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 801718802353176590) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 115459728089170) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 8781451902290172985366) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 9297870661063897497616) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 7896134305132256542774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1157560358258262098) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135045111048782010) (lf 1125997774384349234) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 1126034061355073618) (lf 11208302727)) (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 1056817) (lf 725162012505718792) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 7748272099076415275020) (lf 8523604047) (lf 8523604047))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548461) (lf 8043591150937750011934) (lf 1548461) (lf 1548461)) (node (lf 12175256455500821782538) (lf 141298251251734) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136355549610152) (lf 7748380186566983991310) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 3422773267) (lf 878288799225069596) (lf 3422773267) (lf 3422773267)) (node (lf 1089973376486105234) (lf 9298122875837170237480) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448465) (lf 945847192018108454) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672243) (lf 111061680865306) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7896026205551422750854) (lf 8043618164838932889616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 5534653800828964536328) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 134156391841902) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 725157614727577612) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 945846091097194508) (lf 761945) (lf 761945))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702671) (lf 8855337962174994251806) (lf 11879702671) (lf 11879702671)) (node (lf 14832738507) (lf 1125988427595989014) (lf 14832738507) (lf 14832738507)) (node (lf 1648379043718479918) (lf 1098989369282871310) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14295474329) (lf 1080983770423492698) (lf 14295474329) (lf 14295474329)) (node (lf 12685058213) (lf 8855337970971087274030) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 1071954578654478386) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623416) (lf 1071954575231434778) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 32437539397651) (lf 9298113855443775946768) (lf 32437539397651) (lf 32437539397651)) (node (lf 138001528610995) (lf 9298140900131284402234) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 9076437670186895654920) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056881) (lf 9076689888258703278118) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1098989371698790450) (lf 1597575)) (node (lf 12684861581) (lf 7527046284777389129752) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1071946880395362312) (lf 1810525) (lf 1810525))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524455) (lf 8043735265026314502172) (lf 12416524455) (lf 12416524455)) (node (lf 1468220762355195910) (lf 1125988426924900364) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990887) (lf 9076707888363561631756) (lf 1990887) (lf 1990887))) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 7379481348182792060968) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 137449758998554) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 945846091768283158) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830433718279) (lf 6346391609265000529936) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802102669463) (lf 8043618184630142189620) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1157540566511796298) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702429936633724986) (lf 909818395200405542) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 1006706695) (lf 3293463) (lf 1099009164250562630) (lf 1006706695)) (node (lf 855771900802154638) (lf 9372080980121890029592) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292335) (lf 9372081016405773746266) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9224263824355973709832) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3244363) (lf 13624254603) (lf 13624254603)) (node (lf 12483657866) (lf 9297915704756752678942) (lf 12483657866) (lf 12483657866)) (node (lf 5973286983) (lf 1157540562485264398) (lf 5973286983) (lf 5973286983)) (node (lf 16175128745) (lf 747687707626749966) (lf 16175128745) (lf 16175128745))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289668611578937106450) (lf 9298059825442386935848) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436465225) (lf 16375906465) (lf 5436465225) (lf 5436465225)) (node (lf 1117027414004367540) (lf 9076689879462610255894) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615582834823) (lf 8855193839290336739344) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 9298086854736732602422) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 141303620681838) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438235534573628) (lf 134153707487302) (lf 1711438235534573628) (lf 1711438235534573628)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 7600815248872875294748) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 801729253485199368) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 6124994649384040972300) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049483) (lf 3539285) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686285) (lf 7600878300367170224158) (lf 11879686285) (lf 11879686285)) (node (lf 120410416455883) (lf 1157522970835828758) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980222125) (lf 9224119712466432475150) (lf 16980222125) (lf 16980222125))) (node (node (lf 1466515) (lf 878304192522305566) (lf 1466515) (lf 1466515)) (node (lf 169328817668149) (lf 9372080988917983051816) (lf 169328817668149) (lf 169328817668149)) (node (lf 16174948553) (lf 134151559979046) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421719) (lf 135250937036826) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774792) (lf 7896107262643771342864) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 7453115184498247565320) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824383) (lf 137455329378426) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 9371765730346996776988) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1728707) (lf 88520081489932) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 1125990076192342028) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 12819226791) (lf 7896134291938117009438) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 91270269943834) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 1099009160492466190) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670941) (lf 5829855753602429288464) (lf 14295670941) (lf 14295670941)) (node (lf 9002857885867424759972) (lf 7896134300734210031662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 1107983375673507890) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130805) (lf 945864778902454298) (lf 16712130805) (lf 16712130805))) (node (node (lf 32437673615371) (lf 5829873772398985314328) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 9298113886230101524552) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 6567716504954852261896) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 9076707902657212792870) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 9224317884044176670758) (lf 155653)) (node (lf 85232590831888008332066826) (lf 8043483061248158040088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8389107765) (lf 9371927886321861476428) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 9224047651573859532808) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 110511187370119) (lf 3309875) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 598021) (lf 801729253753634828) (lf 598021) (lf 598021)) (node (lf 1826977) (lf 1098969577939058700) (lf 1826977) (lf 1826977))) (node (node (lf 81604190059559036492267526) (lf 3441009) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16040452239) (lf 8855392005370522796062) (lf 16040452239) (lf 16040452239)) (node (lf 61028197556295) (lf 141300532297754) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317645164718) (lf 747680004065935382) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 954862087250788484) (lf 8043465042451602014224) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 30239992635415) (lf 9371873826633658515502) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385299) (lf 1157536168196784198) (lf 5973385299) (lf 5973385299)) (node (lf 16712114361) (lf 1071967769371164698) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1099009162908385330) (lf 1089541)) (node (lf 17044242358287) (lf 8043600154838469885976) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 7305658325498614562824) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524453) (lf 9371927859933582409756) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497927) (lf 90170759168014) (lf 118210990497927) (lf 118210990497927)) (node (lf 2023655) (lf 738672811790483470) (lf 2023655) (lf 2023655))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702697) (lf 9371729708147047514152) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 141299190890546) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846315731) (lf 6567788570245471715350) (lf 16846315731) (lf 16846315731))) (node (node (lf 47830836371463) (lf 7379409277394614468624) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 8043618185729653817398) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 1157560357721391178) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578857179) (lf 1125991177314582566) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 1099009164518998090) (lf 2617368583)) (node (lf 1318945) (lf 7526983236581629083676) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 141303216980001) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1108019657879502856) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559947) (lf 3359055) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686309) (lf 7600842271570151194654) (lf 11879686309) (lf 11879686309)) (node (lf 14564270279) (lf 1107974028549603342) (lf 14564270279) (lf 14564270279)) (node (lf 16712081577) (lf 1071946880798015502) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816619602099) (lf 9298086847040151207976) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 141304022728826) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 1098993767866318870) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782210711) (lf 8043564121643404345360) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 8855401025763917086774) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 135256306098294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 134153975922762) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 98967590576260) (lf 6862963500321660567580) (lf 98967590576260) (lf 98967590576260)) (node (lf 1548449) (lf 1157555955245629448) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 801717702841548812) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 981896882577490058) (lf 1157540563022135318) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554572898476) (lf 1098976175143141390) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10537345171) (lf 1144021519950659638) (lf 10537345171) (lf 10537345171)) (node (lf 134702859460787) (lf 9372080991117006307372) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470404365078758055954) (lf 1157562554328760358) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372063017957968363734) (lf 945847186716147738) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416393353) (lf 7600977371862391160848) (lf 12416393353) (lf 12416393353)) (node (lf 67624059232283) (lf 9371873833230728282170) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 5534662808028219293704) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 8781451911086266007590) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1161938600137375748) (lf 3318163) (lf 9224480013630762303526) (lf 1161938600137375748)) (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 8855401038958056620110) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 945830694041632776) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 110510650499205) (lf 3424565) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824421) (lf 8855337961075482624028) (lf 97318121824421) (lf 97318121824421)) (node (lf 696325) (lf 1157540562351046668) (lf 696325) (lf 696325)) (node (lf 1810593) (lf 7748434228663000907788) (lf 1810593) (lf 1810593))) (node (node (lf 113809185431691) (lf 3539313) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458745999) (lf 9150566932148176764958) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 141301337702426) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 134150485131286) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 17044108140563) (lf 7379400270195359711248) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 8855419035764380090414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804051) (lf 134153707462726) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 134154512121882) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 9224480020227832070194) (lf 9463472261)) (node (lf 34636696838159) (lf 7896107267041817853976) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 9371927891819419615318) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 9076545756577952743432) (lf 6241755165) (lf 6241755165))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 6789194545579406164104) (lf 6420223629252828135454) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 801729253887852558) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1098960781980123150) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 8855256902879259574312) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 111061681578058) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 134706483601589) (lf 8781397859094644441110) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84023517546408279781031942) (lf 8043492064049366286352) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 134154512769106) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663513306) (lf 1071954578855804978) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 4765048839) (lf 3244315) (lf 9224480033421971603530) (lf 4765048839)) (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 466993) (lf 1157502079175065608) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 6124958620587021942796) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 9297942726354516951070) (lf 11611185293) (lf 11611185293)) (node (lf 972891882211819656) (lf 88520752578582) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355549855912) (lf 6567788565847425204238) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 133603213631667) (lf 9298113868637915480104) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448525) (lf 1157533967026012198) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 91270471270426) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7896026205551489900690) (lf 7379517363785671557136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 9298140897932261146678) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1126035157578367094) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 134154512793682) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40133852209157) (lf 3375401) (lf 40133852209157) (lf 40133852209157)) (node (lf 1324083581899038726) (lf 7822203199355556839452) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 2105529) (lf 1157560353292206088) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 801730903021076492) (lf 778333) (lf 778333))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 9371783745845017919518) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458444) (lf 141303619960854) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 9076689875064563744782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295474323) (lf 1135020368882270286) (lf 14295474323) (lf 14295474323)) (node (lf 12416622757) (lf 9150404811357684154414) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 1157536166854606898) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957162926262) (lf 1125991174495322138) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17044376608779) (lf 9298086833846011674640) (lf 17044376608779) (lf 17044376608779)) (node (lf 138001394393267) (lf 9371909862027747311674) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150562459341049888920) (lf 7305550239107557474312) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056895) (lf 7453376409769309945894) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1098987172675502130) (lf 1597573)) (node (lf 10478164998020239958042) (lf 7895963151853741735960) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 8855419053356566134862) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051466) (lf 891802895300214792) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 92919001391241) (lf 3506491) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 8043708243428550230044) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834057990151) (lf 141303619878924) (lf 47834057990151) (lf 47834057990151)) (node (lf 2105553) (lf 1098987170125365260) (lf 2105553) (lf 2105553))) (node (node (lf 113811198697607) (lf 3277175) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719377) (lf 9372026940224896368670) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 17248976922) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974449) (lf 801730903692165142) (lf 1974449) (lf 1974449))) (node (node (lf 30238650343447) (lf 8855139796094808195088) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 9372062977818008420398) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 1126008769299300422) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936701104218) (lf 137455329034266) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 9076707920249398837318) (lf 11074117765)) (node (lf 105014031999119) (lf 9371909843336049639448) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 9298239996915272777818) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1098976174740488200) (lf 16980353243) (lf 16980353243))) (node (node (lf 5033385995) (lf 3490121) (lf 5033385995) (lf 5033385995)) (node (lf 12550791307) (lf 7895963155152276619294) (lf 12550791307) (lf 12550791307)) (node (lf 8486466154191170060422) (lf 909815644944941070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 909805195020681230) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072136) (lf 3342715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 7600959370658021179432) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 141301338374226) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 1098976175680012310) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301511) (lf 9371657637358869921808) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 8043708257722201391158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1126015366369067090) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052310303523002) (lf 909835987386449990) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 13355786375) (lf 13355786375)) (node (lf 1319057) (lf 9371657643955939688476) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 88519813054472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1098956383799328780) (lf 6375989279) (lf 6375989279))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417357) (lf 6863008537417445982238) (lf 1417357) (lf 1417357)) (node (lf 1486230763086635018) (lf 747686058896179222) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16980517069) (lf 8781397854696597929998) (lf 16980517069) (lf 16980517069))) (node (node (lf 5570256915) (lf 878304192388087836) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322962) (lf 9371909852132142661672) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027432137) (lf 1157540564095877158) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672231) (lf 115459727441946) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1253401) (lf 7527172381168909221904) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9298276005921082507318) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 738667313829609480) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 1108016361223667822) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196615) (lf 7896026204447548293148) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 1157503178955145228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1071946880663797772) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582794) (lf 3211631) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9298059819944828796958) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 1157562553255018518) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740299874350) (lf 9076707889463073259534) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12147957893) (lf 1144034165206794330) (lf 12147957893) (lf 12147957893)) (node (lf 134702859460773) (lf 9298059828740921819182) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953375891) (lf 1157555958064201778) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 134152364376090) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 32437539397643) (lf 9298239956233342550032) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845889723) (lf 9371927876426256826426) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 9224011622776840503304) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 9224263840848648126502) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 9076707909254282559538) (lf 1204363)) (node (lf 14832345229) (lf 7600842268271616311320) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 9298239990318203011150) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 134151425556488) (lf 6241869909) (lf 6241869909))) (node (node (lf 6198790635083801870468) (lf 3473729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 8855392004271011168284) (lf 11342766217) (lf 11342766217)) (node (lf 1468220762757849094) (lf 1157562552583929868) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1892547) (lf 9224281840953506480140) (lf 1892547) (lf 1892547))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 7600842277067709333544) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 141304022384666) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1071946881334886422) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 6420178585559972954128) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 9372026952319524274228) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1157555959674814538) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204713140467) (lf 945847192219435046) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 1108019662040252486) (lf 1543577607)) (node (lf 999887088878010510) (lf 6198817663272125448220) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292319) (lf 9372063014101892137072) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8781559980984648679432) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171595) (lf 3260747) (lf 1171595) (lf 1171595)) (node (lf 12483674250) (lf 6862963501421172195358) (lf 12483674250) (lf 12483674250)) (node (lf 4899528713) (lf 1071945231530573838) (lf 4899528713) (lf 4899528713)) (node (lf 16711999689) (lf 801730903155294222) (lf 16711999689) (lf 16711999689))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 1378133375436881971) (lf 9371846801737359360040) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 17248977060) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513849524) (lf 8781559988681230073878) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118207768879239) (lf 7379481334988652527632) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 8855392018564662329398) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1108016361022341230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 1107994370991112262) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 11208417415) (lf 11208417415)) (node (lf 810742502202318980) (lf 7822176177757792567324) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564833) (lf 891801246032773128) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 6567716507153875517452) (lf 17114587355) (lf 17114587355))) (node (node (lf 112710479093899) (lf 3359063) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460010125) (lf 7896026205547059920926) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455051) (lf 891801246972297238) (lf 113813212455051) (lf 113813212455051)) (node (lf 16913400012) (lf 7305712371992677990414) (lf 16913400012) (lf 16913400012))) (node (node (lf 1728659) (lf 927848736225869854) (lf 1728659) (lf 1728659)) (node (lf 101716973740197) (lf 9371765739143089799212) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 141303620091942) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 137449960325146) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10268893321) (lf 8043681215233716191248) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 8043699252721969889338) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 7748263089678137262088) (lf 14564384969) (lf 14564384969)) (node (lf 140204578693311) (lf 1126035157779693686) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 7527109337371195686940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 630857) (lf 90170759151628) (lf 630857) (lf 630857)) (node (lf 1827037) (lf 7305658327697637818380) (lf 1827037) (lf 1827037))) (node (node (lf 25840603766799) (lf 3309935) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 8043708244528061857822) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769868) (lf 141298384551962) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407143362735) (lf 1108019658282156046) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14295670917) (lf 6715299469142098378768) (lf 14295670917) (lf 14295670917)) (node (lf 1499191) (lf 8043708253324154880046) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1157560356110778418) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 134153706717210) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50029859659787) (lf 6715317487938654404632) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 9298239987019668127816) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 7305586267904576503816) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 9224281855247157641254) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 1099009162103078950) (lf 90119)) (node (lf 85232590957989897477251090) (lf 8855139800492854706200) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 4094009373) (lf 9372081008709192351820) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 90169080496136) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 110512261111943) (lf 3326259) (lf 110512261111943) (lf 110512261111943)) (node (lf 1333096278779019272) (lf 9297996768450533867548) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 696397) (lf 891801246301208588) (lf 696397) (lf 696397)) (node (lf 1810649) (lf 9076545758776975998988) (lf 1810649) (lf 1810649))) (node (node (lf 81605370651179753903570950) (lf 3457393) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 8043744273325080887326) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 111061479538714) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788145326) (lf 801723200399687702) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 954862087519223940) (lf 5829873768000938803216) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 65424633258023) (lf 9298113871936450363438) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531274456747122770) (lf 945864784204152902) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 136905641107641) (lf 134153975185434) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 872488965) (lf 3211535) (lf 9224443991430813040690) (lf 872488965)) (node (lf 34636696870935) (lf 9371765728147973521432) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 9372026969911710318676) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 7748380183268449107976) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 9298239962830412316700) (lf 11342749833) (lf 11342749833)) (node (lf 127008023109831) (lf 141298251186190) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892551) (lf 6124994650483552600078) (lf 1892551) (lf 1892551))) (node (node (lf 26939175854093) (lf 3539321) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 7379517376979811090472) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 108862658322502) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315699) (lf 7305658333195195957270) (lf 16846315699) (lf 16846315699))) (node (node (lf 47832447049751) (lf 7526983229984559317008) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 9150422830154240180278) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1126010968322555978) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578857147) (lf 891810593760657458) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 9224444004624952574026) (lf 4764852231)) (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 516153) (lf 17248976929) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 1126034056389017608) (lf 6376087639) (lf 6376087639))) (node (node (lf 42332338626571) (lf 3195219) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686285) (lf 8043564129339985739806) (lf 11879686285) (lf 11879686285)) (node (lf 119310502125705) (lf 1157560353694859278) (lf 119310502125705) (lf 119310502125705)) (node (lf 16174882985) (lf 134151425605646) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945179827) (lf 9371873823335123632168) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965257) (lf 801732003941990438) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 1099009161029337110) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145159) (lf 8855220860888101011472) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825541145) (lf 9150548930943806783542) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 141303754948726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549821) (lf 1107996570014367818) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 22541129293829) (lf 3260711) (lf 22541129293829) (lf 22541129293829)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 134151224229896) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 945832893064888332) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189316623) (lf 8855274911780210950174) (lf 26941189316623) (lf 26941189316623)) (node (lf 981897982089117834) (lf 1157555956185153558) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 9076599803072016171022) (lf 1957999) (lf 1957999))) (node (node (lf 12147957907) (lf 981891933633462330) (lf 12147957907) (lf 12147957907)) (node (lf 12148170917) (lf 7379517380278345973806) (lf 12148170917) (lf 12148170917)) (node (lf 1522263958689046546) (lf 891810593559330866) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9372063017957968363702) (lf 1071947978161569818) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14563877001) (lf 7896134284241535614992) (lf 14563877001) (lf 14563877001)) (node (lf 67623924949019) (lf 8043735281518988918842) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 738668413341253640) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 1098976176753754150) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 7453376416366379712562) (lf 1106053)) (node (lf 33537051025421) (lf 7526983234382605828120) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 9150548944137946316878) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 134149545607176) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 92919001325701) (lf 3473717) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 9298059818845317169180) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463857270788) (lf 1071945231396356108) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1777873) (lf 1098976175008923660) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387271) (lf 3211639) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 9298140884738121613342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 130852689133594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200477232) (lf 1107967979624284182) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 30238247673875) (lf 7600761199080276983824) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730989123407757334) (lf 9371927869829187059758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 141303620354118) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979451) (lf 1108000964973576218) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1122437) (lf 3440913) (lf 7748542346939895201862) (lf 1122437)) (node (lf 86441664369572614550798358) (lf 9298059816646293913624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9150666042126304673878) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 9224119709167897591816) (lf 8389369885) (lf 8389369885))) (node (node (lf 5033271307) (lf 3260743) (lf 5033271307) (lf 5033271307)) (node (lf 12550791341) (lf 7379454321087469649950) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489772093634) (lf 1157522970298957838) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 90169483149326) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 3244411) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 9297978760649094119464) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 111061681315914) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 1098969578610147350) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421443301523) (lf 8855148803294062952464) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 141303620452434) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513274) (lf 134152365310002) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9224444009022999085138) (lf 9597689991)) (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 1056825) (lf 725157614459142152) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 7305550241306580729868) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3342675) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417381) (lf 9371729702649489375262) (lf 1417381) (lf 1417381)) (node (lf 1663051) (lf 141297310711830) (lf 1663051) (lf 1663051)) (node (lf 131956832010408) (lf 7305658328797149446158) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (node (lf 837769598330101906) (lf 9371900844932887904296) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448521) (lf 909818394999078950) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 97867541135386) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7896026202252887867526) (lf 7896026197850478526480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 9150666024534118629430) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1157562559697469558) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 1108000968060878930) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 22541666230281) (lf 3408169) (lf 22541666230281) (lf 22541666230281)) (node (lf 1324087979945549830) (lf 9297942725255005323292) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1450145) (lf 1125988426656464904) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 891802895568650252) (lf 778329) (lf 778329))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112670088899641358) (lf 7600959365160463040542) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432139) (lf 1107974029086474262) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 9224263827654508593166) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295670931) (lf 1144027568137027662) (lf 14295670931) (lf 14295670931)) (node (lf 134702591025317) (lf 9371765740242601426990) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605092925651) (lf 945853789087875122) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372058511608756486326) (lf 891810587452260378) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437673631771) (lf 9371873810140984098832) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 7748272096877392019464) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 7748524314949199642662) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9076689894855773044786) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 8855193843688383250456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 9150566958536455831630) (lf 12685058205) (lf 12685058205)) (node (lf 1126020867820241098) (lf 909817293809729544) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653543) (lf 8855364982673246896156) (lf 11879653543) (lf 11879653543)) (node (lf 12027664488512367419398) (lf 1107974028415385612) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1712289) (lf 9076689873965052117004) (lf 1712289) (lf 1712289))) (node (node (lf 113811198828687) (lf 3309943) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703087) (lf 9372080983420424912926) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 135250735710234) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 891802896239738902) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 9297861653864642740240) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 9372080992216517935150) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1157562556476244038) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306041455445753914) (lf 801732004143317030) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 1351813) (lf 3211543) (lf 9224281872839343685702) (lf 1351813)) (node (lf 122606218043535) (lf 9298239960631389061144) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 9372026973210245202010) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1098987169856929800) (lf 14832853149) (lf 14832853149))) (node (node (lf 9597722763) (lf 3162443) (lf 9597722763) (lf 9597722763)) (node (lf 12483674284) (lf 8043537107742221467678) (lf 12483674284) (lf 12483674284)) (node (lf 8486466157489704943750) (lf 1157536164438687758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 945833992576516110) (lf 16712081639) (lf 16712081639))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 7896107275837910876200) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 130852890878062) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863572) (lf 9076599807470062682134) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 100615985504407) (lf 7379454313390888255504) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 8855364996966898057270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1157562557281550418) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 945864784405479494) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 6715371533333206204444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 90170759118856) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9076437672385918910476) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 7379517371482252951582) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360156401674) (lf 1157516373765963798) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16980517037) (lf 1098969578073276430) (lf 16980517037) (lf 16980517037))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 5570453523) (lf 5570453523)) (node (lf 1482805) (lf 9298239969427482083368) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1071947981584711718) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 130852890460186) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774806) (lf 7600959357463881646096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9372062982216054931510) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 6124949611188743929864) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889967) (lf 1126030759733182574) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 79790579942186610048679940) (lf 3522857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 8855256896282189807644) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 725162012774154252) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 134151425589260) (lf 729169) (lf 729169))) (node (node (lf 7527046286980775231620) (lf 3244399) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7600977379558972555294) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980237) (lf 11007172634) (lf 13758980237) (lf 13758980237)) (node (lf 132507191861423) (lf 1098993767329447950) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295441541) (lf 1144046259834699888) (lf 14295441541) (lf 14295441541)) (node (lf 16443220149) (lf 7600977388355065577518) (lf 16443220149) (lf 16443220149)) (node (lf 133605092909203) (lf 134152365285426) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259286072) (lf 1125997771565187098) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 9372026932528314974224) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856947) (lf 9372026955618059157562) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694859) (lf 738672811387830280) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 7748542329347709157414) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 9224281861844227407922) (lf 1597579)) (node (lf 14832607389) (lf 7379517368183718068248) (lf 14832607389) (lf 14832607389)) (node (lf 16980091037) (lf 9372026966613175435342) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 1107975677414391816) (lf 6241869901) (lf 6241869901))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 8855419025868775440412) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 1157507577135939598) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 1099009160358248460) (lf 1990851) (lf 1990851))) (node (node (lf 7600842271574581174410) (lf 3424633) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703057) (lf 7822203205952626606120) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 91270472278054) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846348531) (lf 134151425671190) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650327059) (lf 6641539514444890226704) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642841239) (lf 9372080995515052818484) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 134153975898186) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067229403) (lf 1071947981786038310) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 1126034060549767238) (lf 2617319431)) (node (lf 999903581619609750) (lf 6346391615862070296604) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 9372081028500401651824) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1098989368880218120) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3293515) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 1157555955648282638) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999657) (lf 891802895702867982) (lf 16711999657) (lf 16711999657))) (node (node (lf 97316510998665) (lf 3473789) (lf 97316510998665) (lf 97316510998665)) (node (lf 1378131176279400466) (lf 7822347321140702724136) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436465169) (lf 135250937389174) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 1098989369819742230) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782161559) (lf 7527055287578597376016) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639543) (lf 9298113876334496874550) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 1157560360137310318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227422780) (lf 1126008769500627014) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 13355901063) (lf 13355901063)) (node (lf 98967590600869) (lf 8043537106642709839900) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 909815644542287880) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1098960781845905420) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992677) (lf 9371765731446508404766) (lf 12684992677) (lf 12684992677)) (node (lf 120410282221707) (lf 1157533965952270358) (lf 120410282221707) (lf 120410282221707)) (node (lf 16913399980) (lf 7453286324582622838798) (lf 16913399980) (lf 16913399980))) (node (node (lf 12013723795) (lf 963877533244899358) (lf 12013723795) (lf 12013723795)) (node (lf 12416622771) (lf 8043618180232095678508) (lf 12416622771) (lf 12416622771)) (node (lf 16174948497) (lf 1107976778603741222) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 801731996492808218) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14563877015) (lf 8855337954478412857360) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 9298077849736501100602) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 8781280757807751200776) (lf 16711885015) (lf 16711885015)) (node (lf 140204310388959) (lf 7305712385186817523750) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 92918464454791) (lf 3195187) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035923583082487942) (lf 7600896313666168111132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167980549) (lf 141298251169804) (lf 5167980549) (lf 5167980549)) (node (lf 1827033) (lf 7453232280287582666764) (lf 1827033) (lf 1827033))) (node (node (lf 43432789811215) (lf 3342703) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040452263) (lf 8855364983772758523934) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 97867339808794) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 1126034056791670798) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 810733705035399300) (lf 7526956208386795044880) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 31339772796967) (lf 8855364992568851546158) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206032956583854226) (lf 1125997774183022642) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130777) (lf 1107994367903711258) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 7748308125674411048968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 8781596026274342125606) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p40955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc5614aef95de03f45b8513b8ed244ec3b3869f0e42008c25285be847b093c11e476d88ee128401147698ed21a6c3b65181876e45fe3918352a2fb1c7c3b2517b903623ca85ac273075d20de85a8836a2f3205448f51778cf6215c49d88e896332cc42178b188c83094432080ed0441234e49d88d291df2064477867aa2eb3ef42cb8fcea2e719fc2974945928e25128b8c84b22df24b441b516d9fa217e47e4516b9276222a8b4c56922cf082c4649165922621328b1c20d02fd45861f9839d0e4e0d5263fcc7f18fa11d26a2cd431a8a11d28afc253227e1a4423a488d924222328aec71f0d41456e12b9159882a0dea8abc6b50d41455620a832b08e908ee127823aa2a7197c30851518fb61c0a8a7c6a90d4145361b6828f04c5452e16a80eea2930f8488a51478bca44fa8a2c36702fd450e35786a0a283094c2f481e8a27f094c0f4513d849e10dc11d4827904e24b445c513b8d3a1acc358806300452046408826ca1b7436c4315139a162232289bc8e5126544d60859129115944ce83088b8a26343742b5512f8d5a1a8288dc40b223544b6085912b90ca44a64898828a24f0b9488f512588f2139a891c6ab0d41448645588011172135288fc3f70579447635187d70edd2016414880510ca09b2257c477095d1f563f687d4a2371fbc31784550432226449d8856a2331fcc386911788aa241c484889ca22b0014001820b109e202445e84d8a2272324497c913125d444605c82cd01dd443e39186a0a21b056c01148c59202251c462483991f620e2885c5fb21c1442634a847308e203a40a24d258fee1fd469291078e4e44161fb87aea207433424c510191ca22c2408c86b0ad6204446750ff809e046a87ec00d101b203440550fba0f6126286fc81110d542ce435849d20c720444594d259a4a099c3fd87f90fee1fd4345868320c61c7c35587ad0f5e42cc38087030eca1d9c2f783e10c2213fc2c9837d060a146c86f9059068642ec43f8cbb1b12200402288ab0939437e6808caf1ae235a402290dea1ef0534112820b0216212c87ac92d104d42be8578270a19316c402f81d2a0c734943fd87f521ca34943fd87f70fea418c86450f3809a1fec3fc86cb0d9a12e4142849904da433645888e510d1418e27f90cd1a4a1fec3fc85ef21e61834291851b20b243d402690631b6643dc40088ab093212e487cc6a30d9543de3fc87f7118e15a42c18dc70e321cda831c04d0ff61fe43fb87f5070e43dc400887f06860f843d7869b0e060b941388869101a22c48318498a1ef01343fd87f910c622ac1378499050a12e436950f5a0b234943fd87f91b2632cc1c3804521ea415443f88010d461b34431828504dd43d63fb87f507c21ebc38c8d8ea1e73494345868321ce1842878c037004543be455880111721362876c22303a543ae2b590e9a1ba1272866cd25219a35c4873c47b0e4a438e35186a0a19b35f469290e7219a1584680868b0d0617bc8718610a1cf1fec3fa90e58d461c02871c4ff0a46146c6578d69008a43862ca90df893a416c86ec8ab21b724b446350cd9a4a1fec3fb87f521931ec43d6869b21a21c0a858c913117534963fb87f51a4a43243d65055870e0d0a692cd2520aa1a2c34190b10c2211e435087190e4e35e2865c7270d4134963fb87f50d361ebc1fb90551a4a35e285fc7fb0fee4332692c7f70d3641543fc873906f2349282ad0b10bde1fdc3fa9059217e1a6c3d783e121b623346d79055070e1a946d950558d361fdc3fc873906ae1cdc19a905510fe200443188ab0d4a432a5dbc6ef0dd62eda865c26708da117c1d890ca919b1a6c3fc87f7119a15ac2b485830e6e1a946e385950d4e363a466c69b0ff21fdc466880d110a0d0c1a0838706ae1ce43528dc6a1b71fe43fb8dab1b761cdc39c858306ae435286cc3870b2a42ea86bc051004543561a090b90ad1434e47288cca1a30abc36f50cf91f6232a866c2cf0dbd432e3fd87f90fea1a9c6c4804d04de09c414286d30972126437686ef17a542fe85f90c98e324312863c4db0db92f3e3fd87f90fea2f5c5e786e9177143163fd87f70dbe0b3c69e50c3809a09ba860c159004542fe858868b0d06184485ec4790d4141660ab9058a17715ac1a190b9919a239444250b7808a0bb413850b5925a21fa859c7f90fea11b422f87650ece16cc1d750b18c1a4272857c863100221fc1a150ad806e061a855c87f125a0124431826ea1531fec3fc86950d221a9c853c4cd0da5429601182b304c9428e022804d196542861c28cf0a13b1fec3fb909d0db9427e1ab8340a13b1fec3fb86950d164272411c9291045427636f909b85aa13f284cc7f90fee163c39b509791f6220a84ac4d72127003445d90919226200a847c081028d423609c804f016e0472845c6a51b7d2e563a48b9498431d1c6105089816e420a843c8e5117d421605a84d8a107016c01150818a0a41fe26c907d893a41ee83788b8971f05dc0114b8d8ff61fd45c68b8f0dd2136283cc15f20ef015c011507586d61ce2839c0b7009e008a838c0b7004541be49688aaa0db34446ce85f91b5541ae60d86eb182941a63b283a50b7d419e2d88580a0cb126c831c4b90d9541864968862a0bf141424e505d8ff61fd417f8702a0b705542b5505982a6343282ad0550675415e0268270a0ab055c0a9858f1a19) (ReplayFast.packedGroup 6 0x37406d86e4842f09240f8864b22ee085a26fc7fb0fea1a54345847308e2119c27e84df017e137461b81450442464460f89f715522c5407f81f11945483e3f589390f8148361e5877503b62494905c8f1108d482618b870ea3971fec3fc86950d22133436991fb059e472a903c0bf24054816317867aa40701640115201881608628ffc15d0af947066bc8d5d08da117c8e08ceca3fb3574676846d08be0edc6e3838b021d47061d791c0a3f71fec3fb86de91cf216c47351f9908624844754831816e464240bc817106147de0278242a3eb02148fa41b58d0611cc22f81b5047d47d604186d2a3e7240442dc94710b547c6348868302ba05642df51ef8d461c0a8f6c1db178208628f5c75123d321fc487c92d121d479e0ab87f90fee1fd438b87650ece1ce42c9837d06ae159c85c833ea3cb1fe43fa846d08be0ebc1d887170d6216ec3b251e390ce425c19f51e183ba05640e751df854e098a8eec0d90045467e3488695099a1fec3fc87f70da61b2c8e5869b233d41d63fc87f720e905ce3fc87f702e605c439f51db8d2a1a4426689d0a3b31d1c61851d78ff21fdc3fa8c410e8e30ca8eac7f90fee1ce40bd8736a3a719ec3bc917911d5474600c800f06f205fc0418262a39f11c4236846708be014c02e915ea14f472c3fd87f90d221a5485350a19afa42846b051cd8ff61fe436951bf8ff21fdc0b6816b0e7d27463fd87f90fee2744365817b237d472e3fd87f90d2a1a44238846d055a133435486caa3930fe415e51c7880a0d643bc888b127624728e2c7fb0ff21aa48e1c29d0d9941d638e9074a3830e14087408d811602343694835903620d28dfc69b0e7146f622a889b102a247c3bc51b98fd624743bc51b786f200dc13251af8d2a11cc2388099029146ae3fd87f90d520a4c3664bd7866a11b422f86a90d4a35746e383b117a70e1c0874bc190ae24ec4204b99902e241a598c07f004529ee40d8876944f057c01149d18ff61fe43fb87370d361b2a4b2c5d10ef119ce2cd8bca821f1fd43fc8bd70ff62f4c3fb8bd90fd61a4434586830dbe1b7408789650ce619dc2e685d10bb22f2c5e08a270b2205cc0bc8a7b0e72102c38b87c10b8224e40ee881311a6240c4e8831f0e1d2b7e2fe8d9a92cb1fd43fc8bd70ff62f4c3fb8bd90fd61a54239847112ca29ec124862f081615bc3e0844d07920f2c49c89411662289c40988191206216438782190a8e152c0618baf13a2026c0a449658ff61fdc36e86df0fea1fe45eb8bd30fd625943bc891d123e24944098815103224e4482884715be289c12581db00ca234c4e88b6f863e152c3874adf8fee1fd45ec87eb02e605c45e08b990c4e10143e0496587960f145138171173115be205862f0ef21f0448e84a3927624e2087c7f5021e2cc4251856f12c9234e34a847308e2234a4b2c7fb0ff242a4366456f8fea1fec5e9831d0ff22f5c1e487eb00ca0a2c4388873102a205c48288450e1e19e42a3854b03b62ebc4e88097144d128e3f587f70fea2f643fc8bd70ac2043c59883c9114a2f043fd8bd3063a259434a86910cee17342ea870f17962ebc482856f102a1a8443884a30516019426648d381d20522452c5d10c4e1de42c388d31239043e08788018e364262174c8e51149043e3fa91ab0ff60a143fb86df12ca11b40878b9922b61ca40b186a106aa0f8435486a50d4e35746e38d8f1a4a01346e5826f10c6219c4008809125624543cd87510bde164c2c0410f8fea1fe45eb8baf0baa1fec5e985470fee1b7436f8bd90fd611c422f8405078a1de436586a90d46247448f8d5d1b76204c40a8939120a1f04387862f05d20c7c53d8b6f13a203b4187810f15bd46ae3fa896523561fec3fb86df08e211b485f82d515be325404391af00b20ab28d5c71b1b5f1b04350484990362122049c09300452d7618e870e95bf46dc6d78d8f0fea259434a869108e62b7c8c880bd004600bc63484cd097a2eba56fcd15192a1fd4345846708e6088453d91ab236e36bc34a847115be07240f781dd175605248d789d1017a033408c82af16b946ae68a91b71b5e1fd44b2868308e6117c676823f15be089466180bd2356008a6d7c15d02b236ba8dbc7f50d1611cc23391b72372088453d51b98fea1a0c239845f23722eac68a81ef15be46ee0ac823ea3731fd4341847308be34540ad8159235a33b411f8d5d15be1ad4112828305fa330a8dbcc950fea259434a868b08e611c42338d15044229ec8d58023017a330c8c8814515be27440f780cd01fa2eac5ae82af16dd46d6317840b236708548d8c859103225043e04daf99da36bc3fa86910d06363c2df8597179546be66187f50d2a11cc2388c69028e04944e851ad88ce117c69283f8a35700dc69e51a9816613528d3cd970a0a370a85dc1572175418e2b588cb801a232c47d880692531ab48cb481f9252207a435c86b20c6126a8d2c5b1232d468e02f9196a34317dc2b4519f86f21ce28cec7fb0fee1b728cdc7f50cce1a628ccc637044129a621b824084af0cac12b82ac94cb299420083fd14d129965328409150d465e23b84b6a32b15542665193a2ee08628c8c45f0d0609028c7c251082210cc23a5181887609cc8c090b4a31b1c6435051858a9e46128c5c8ab09354626341868508e9461e31c84fca30b1db4266518391321152577caef0202)) (q (ReplayFast.packedGroup 6 0x115411980fb028a27dc093812a82e703743fd87f512ee11c4236846708be457c0bb919d010a137c01141278ff61fd4348846d08920c6c0938b590466026c58a81b9227d04ae3fa87fb0ff230f40b685d517fe1734618866f1082059451c83c5113221743fb8c3f0816092406e87eb18f206e40df8b15021e10a422a8233063604ac5ac809b189905b63fa87fb0ff230f41e291b882cb0f1412485d903ad03763fb87f50ff630fc3fc8c3d0186059451c824b0bb20f2c06e889b01ba1fd43fd803302e625dc8bb802302b246fc67640dd8fee1fd43fd8c3f0ff230f44188b1502ca28e41e585d901861fac236845f03160654087821707661d043ba891d1026215c0b680dd155105b6125862f240103763fa87f90ff630f40b28a39079617643f587f7187e03745ce818b10622c540ca810f08da117c10b83b30e821dd448e88131272222c202803302e625dc233835922ee008c8df816d1a2a309c31387bd0f160f9c40c42178ff61fd40b28a3910622c540cb8c3103161fdc06e8033095205cc4bb86910d06085c2e081630046458c90842178ff21fd435983a30e461d9a06ec033095205cc3fa87f90ff630f40b28a39079625dc8d580dd105e008c05d88a5042e309a452c7f70fea1fec61f87f9187a1fac3458683114a34546d085610bf2184461b42178ff21fec25486a90d9647145e087f50d2a11c4239803302e625dc8d580dd105e008c05b814713ee27444188b15187a059451c83cb0bb2092c06187f7187e1fac348868b02f61644554840b2402215c409884103ae065c618849f0ada307c61b853f042d2f063fa87fb0d2a11c4239803302e625dc25491ab01ba20bc01180b7028e27dc05d8831162a1a0c2978c1f01fe330a06ec36b01b921ce484887296c7092c8f649d18fee1fd43fd8c3f0c5e189c554817b184d037623680dd0952119c8d5837a81bb1fd43fd8831162a1fe461e816514720f2c2ec87f7187e1fac236845f06f203746698195021e0ecc3a087170eea247440991d513a103768ce803302e61fd43fc87fb187a059451c83cb0bb2092c3fb8c3f12ee062c0ac81d70046210406e881313a32aa4317840b241d23663fa87f90ff630f4348868319e217048ec48719242210a418c83102e61fd43fd8977006621c4011489b955218bc9008bc103ad20c6239883090e31a0c239845f237520661fc8bf689531fd43fd84a9103205cc4bb80b9218112a640c81730fea1fec0b28a3912ee12a405c80230ff61fd4341847308da117c0ad823f075e2c540ca810e905f11b4233815b06f520663fd87f90d2a1a44238846d006a00b415691cd099a1db635386cc895342fc6694081908e2064492877880ff1fe43fd869508e611c40a3808100fe1b4a252c7fb0ff243e2204c7fb0fea11c422f82750e020c3a1c7c31b00de1fd43fc87fb187a0f2c2ec824b0fd6210c438891f03b2062c1c782890eee099c3a081b2871f006400b800f0ff61fd4341847308be1db402d8c1f18a2090c07f8b14845b1a8c36641b18e821dda0b9c7f50ff61fdc61f846702e6102c2048aa916c619048ce41738fea1fe43fd8c3d02ca28e41e585d901861fdc61f87eb08e605cc33a862f1552467407680e716c627dc18c81b123222c541168778862b210c490882e845b092c48f8925102a2064417889b108e04cc22a822d03ad06c63fa87fb14721a4402d804f232a2ffc4e8807118d105ce3fa87f90ff630f40b28a39079617643f581730362016c02c87790fea1fe43fd8c3d02ca28e41e585d90496030c3fb8c3f0fd61a44341847308da117c48e89251026206442b88472402075c554823f162a065c0ca8c31021e16fc1d78561066a22948e38c2702f62e720d9c7fb0fea1a44341846d08be17141db8c31033a043a0d8c1730fea1fec0b28a390d221a0c239845f04862c540d98315032e30c40d885c50e821fd43fc87fb187a059451c85d904961fac8e5806524190c563fa87f90ff630f40b28a390796176412587f7187e1fac345868319c2075c420881312721ef43c58615199e17f461b41bd903223620d9c4f7233906c63fd87f50d2a11cc23884a900aa129460f814717fe27dc03880ff18a105ce3fa87f90ff630f40b28a390796176412587eb0d2a1a44341847308e2062c028805700be075c0a3884313ee205444d88eb23222c540b9867b0caa194460f8c310a6a071c087842908aa133418a8b930dfa1b2a0b9c7f50ff61a542388473028e27dc3488549099a2ffa0b2c0c30fee1fd43fd8c3f0ff230f43f5869508e611c46238165036a01440dd81bd00ae05cc58a810f0ed230c40a38aa9048e0efc21485cd0ca21d1c4fb862f0816446c8c9812f18d905960618c4702ca00cc3fd87f50fee30fc4bb87eb004645dc55481af849218bc20591b1240105960c587fb0fea1fe461e87eb035e05940d981b102be2c545548c31021e1da42e68747077e10a468c81ef17ee1dd48d68927071e206c449417382e647d2623c47108da119c22f8c4722bd47d63fa87f90ff630f40dd81bd021e1da461887471b8d45de3fb87fb22ed311e01680c30ff61fd44bb87f90172311c8fa8022988f11cc3fb87f50ff630fc3fc87eb0d161a0c22f815d02d2059c0b2823f184e2e7439f8aa9162a189c2028c472402345442c81f1103230dc4a086130f161ef2908caa922ef) (q (ReplayFast.packedGroup 6 0x4b606f90750fee1fd43fc89790b1e1cb439c86a102f228ec25688190ff21fdc3fa86910d0616fc0968bd90ed214ea256c7f70fea018402f86b123ca12b440dc53b17b11cb62c780df20ea1fdc3fa84730d06117c38b872d0f7b017c02d881504862c5a396c72d0e2e163c06f90750fee1fd43de8b17102a2066028919e8f7b006400784730d06117c0da817f23b601448fb40df81be41d48ce87f70fea25e43fc84730d2a1a44345868308be12a4416858f09fa03043de87170b7a206458b881d0fee1fe43fa897901be467483a86950d1620b427e80c10f7a12a40bb881a90331fdc3fa8979102a20640ac8b8e905b037c3fc87f70fea11cc34a868b0d0611c4233845f0e6e1c6c41680c1017a0acc158861104420514120816d172e27e458b80fd194520b606f84a90ff21fdc39b873f20ea1fd44bc81751037206c51d417582ce05d4011481b8d061a4438d87170b7a1fdc3fa897908e6117c0ea8819162e206c40ed1bb0045206e017919e9033088c40a81590395037e8ce84f701bd1ef639c816f0e6d084e38b80ed8d4a1a8206fc7f50fee467407489f901da2aac06f803301861fdc3fa8819187625e4239868308be1ef40118213162e090402b823e90331a2c34186150c221c6484c421381ba152c18f824d0fee1fd43f586950d06188c0f882131a12216442b88f11276242c416870d02661b9c28480fb0a66308a3ded0750fee1fd43fc84730d161a0c22f815d02b2184411f8c3b162e07c440a8d0d1a021c5c35287bc902b1fdc3fa87f918821a44341846d08be17041d98c33021e1d1c0d38cf090270bf40914809849246d2400c5b1039514ee3fb87f523ae14ec61947bda3ce160c39b408184960f2c2ec808103ad1dd647888588edb1c5c35044b788ee1a9c25b45cd8ff61fe43b6453fa3ae30cc51d853b833a33c2254c47708ce117c25484df07f21c741df44df88ee05f638c83be82df05bc0be802289531a2c2338473044205a43fa84df09520aec8ce853b02da0b3c67c416d82da2a9454481ff14a914ee34a868b08e6464419d84fc82db05b457681f117e9137e3fb87f50e321eba254c68b0d06184c224c71b088f11dc1dfc6a70d410e3e35a830e867711dc28e84e6842f11dc0b0871b20cd06ee40d8860836f0f240d9d1170e1d05a6060816882db07dc0f78b10824f17f460d40dd8fea1fec23980dd0d16119c09382211551049e09380dd02d31a54345816589fa4672097c93d102a04ba096c46d08be0ebc35983b2824f133c3fd87f5025a30dc3fa87fb08be1a0c093818b08e608fc58a864b03e21fdc61f840b0c5e092423382151a2a215440e88e10bfe1e2c3c88bf720ea0fe2096c7f70fea1fec61f840b0c5e09243f5812d236504be46a8586825b1fd43fd897702ca0304097812d004505963fa87fb08be1a0c093818b08e608fc58a81ef17ee08a43fb8c3f081618bc3fc8c3d0fd61a44233815b07f21e2c3068165184e05bc0b48b9d14720f142ec81970f7a30c449c85c110261d0448e877482cb1fdc3fa87fb187e102c317824901ba1fe461e87eb0d2a11cc23885d10f7a24e4409884111d219ec8ce84db183e14fc29d89f717fe05248d7809700ca2d6451c83c903b504be3fa87fb08be1a0c093818b08e608fc58a8229044e05b461387f50ff21fec61e85d1024e062c3fb8c3f081618bc12480dd0fd61a54239847108da119c22f802f0292457c0b289f71472204c1e58841113223a40ed8455025e19ea0b6c7f50ff6117c341818b08e608fc58a87f90fee1a44345817702fa28e40cb8c310ada184c2e085910e3e1ce2096c7f50ff6117c3418127031611cc11f8b15025a049c112818b041a1a44236816d036644fc8e88cc2836700e43fd87f5024e05340f6869508e211cc06e814513ee089463a80cb001a201c40488830032003c0f7820d147205fc0ca835706ce0cec657416d83161fec3fa897708e211b4233845f009e016c02c915f1472065c0ca81b31862043c352875f0d4104b63fa87fb08be1a0c093818b08e608fc58a822501ba1a54238846d08ce04b449e8815194e013c02c814922be0ab44fb8a3916b20e3c8e6412d8fee1fd43fd812c8257013c0b641278ff61fd43fb8c3f0816049c4098939025505ce060802282db02f401141658fea1fec49c87f7025b30fc205812b8c5e1fac3e04129881618bc1248218824f1fd43fd82490ff230f44208127147217641e581d6824f1fd43fd8127173a24743fc8c3d0fee11b422f812902f233b4613836b0ba204ac1df810f07661c5c39b412b88da33b422f87f50ff21fec61e87eb0eea1d041d9810f10022362094c0dd0fea1fe43fd869508e611c409489f70292025404b86d282531fd43fc87fb187a04ac61885cd11d221743fb8c3f0c5e092406e87eb02ca111c1df810f036e077458a86510cf608cc09681291899059648e87f50ff6049c5ce87f9187a04ac61885cd02ca22643fb8c3f081609244bb87eb08aa059c0ba87750e8e043c0db81bb162a008c216842317260ad45fb4165889a1fd43fc87fb187a1fac3bc412b8fea1fec0938b9d123a1fe461e87eb037e043c1df817912ca309a093c89910ba21043fb87f50ff630fc205824901ba1fe461e87eb0d2a11cc23883c502ca28e40b6866f0b9a17442ea8c31184e2ffc0b48173037206fc58a810f0852) (ReplayFast.packedGroup 6 0x1a542388099029227e412681650316039c51d83cb0bb204b4490884303ad039e34a807f02ca015c3fa87f708e211cc04c814913f202f43fc8c4112f203743f5817502b22e7c01183c502ee30a42e88779123e248407341658fea1fdc34a847108e602640a489f9049a1fe4620869108da07a451d83cb0bb204b4490884302ca300403881da82cb1a4434a87f90ff6133435386cd0fea1fdc34a8473013211b434881e91476133403f805b0ff231043f585d9079604b4490891f0eee1d0405e89790d06117c0b291ab006e0edc0118bd90a7605742e0416580b61a542388473029202f4345846d055a0bf408e851d02c904b63fa87f70d2a11c42398099029227e406e87eb01cf24145b7409980fe02f43fb87f50ff231044bc87eb08e61a54348868308da117c01980e70046056c0ac815d03d208fc04c8a3b162e092c1e585d9102a1d040968c01099a1ddc49288f1108e075c0ca819717b230cc1d7849f102504b63fb87f50ff231042ec83cb049601fc07d80dd0fd611b422f80750eee2d6c48d8925128e23c443d884703ae06545ec90b5075e2e5c1338317085a0bba073c03300fe1fdc3fa87fb0ff211cc34a86910d0611c4236805b00b2015c26681e914761b4c15682cd0d96099435283670b8a06d2043c7f90ff61b32042c86b04dd020e17e82bc80ff021c65384730d06117c120808701060214264846d08e201fc09640d98066025e05c802280ff1fdc3fa8b17010a020c34a847108e613240a389f901fe308c24f846d0d22025c0f4815900fe074c07e8b9704e6173204bc7f50fee28ec23980df0ff231043f5868308be02040c58243162e089468a408781be330c03f87f70fea25e401b808702b2008c06c869508e211cc04b814713f2049405c80df1929021e06c87f50fee1a542388473012e051c4fc824d006e020c248807f12f21a44341846d08be07a41218a3b162e01c40378c0116b6039c24f8c23010e03fc64f819517b242d40ad836700460ad48c040e78fee1fd43fc8c410bb20f2c236845f1866065c32881d7107e251c46e859f0e82475c5ec91ab076d036604b809981be31a204bc0830992021604187fb0ff21a9c36540838fea1fdc34a847108e6020c0a389f90ff61fe434884cd214e46ac06c40838fee1fd43fc8c41010612b4041827501ce1fd43fb809713f20934032809911e208b448688a310ee211c3fc8c41010a2d6c04d8a3b0bb2076a116c0dd0fd61c3a042c2850ff61fe41448267045a021204cc7f50fee025c4fc808301ce09d403287f9188203743f5887512161c34373808504ce0a745ad83c90511025e041827500ca1fdc3fa87f91882026404b8b5b14760f2412585d903b6211c47888750515039e03287f70fea1fe462080dd08e61a5423886770cea152c2a189f9180e051404c809701d2039c0618b5b14762d9455583c9080e2d8a13ac0dd0fee1fd418e831f16b602644fc40838fea1fdc0418a3b0ff21fec369829d012a27e406cd0f9010b1a54341847108be1292041c0830fee1fd403f897903aa00bc04f80d92181020e3fa87f7010a01fc4bc87fb0ff21b4c14e8083005e027c06c802281071fdc3fa868308be11cc1218083162d036634a847108e6051406c91fa810b1fdc3fa868308be11cc1218b17048e0374600854700ca01fc4bc87fb0ff21fac01786d3053a02544fc831f0106008c0428135106623c44858b6e810b1fdc3fa86950d0603fc61180c10a5d020e3fc87f508da117c0ae815b23e20ebc3b4881480ff1fdc3fa868308be11cc13a805104862c5c123805300aa019406e87f9010a30042a387fb0fd61a54238807f0da627e4041831f147609e438686e7094b14d4187808684f31fdc3fa87f918820f2c2ea80dd0a8e1fac3488683120e242c48488f11246211445a877703b212fc3a0859b0e5909d63fb87f5010a300423986950d221a0c238846d08be051c4fc827500c2017c0f4824314762c5c0388c5101fa12941878b9684eb1fd43fb869508e211cc0a389f9010a1fec3fc868308be1b4c2528535010e09d418740878fee1fd461180dd172e1bb4416408584f21284204827910361b9c25080dd0fea1fdc29f89f90a960c7c12687f918821fac23986910d06117c0328051010e02141218b5b14762c5c1e485d90e1a241c4848923108a1ddc0ec87410f79102634a8691099909e63fa87f70a7e27e43fd847108be308c13c840900ba20b4872830e905b1fdc3fa8c230ff62e5c3838101197d10263fb87f5184620b413c853f13f21fec23986910d0611b422f81e9048628ec58b80ff18a232fc037870716b61b04204482d84f2037429e87f50fee14fc4fc831f049a1fac239868308be01940288243162e03fc38681351216207647888328a7f11cc34a8471211d09e600c800f002e1fdc3fa80dd0ff21a44341847108be1b9c3768b97061e473c13c805d00a6018451d8bd9227614fa40dc6950d06128429a4133863e152c099481988e61a542388149009e05123dec1970e5b171461941b58fee1fd4236845f036914fe2e2853a895b0f241e58b5b013628ea0dac3b31035037e06f91fa825b0ab42e640df8ff21fdc3fa84730d06117c83a80df025a1cfc39b869b0e361c5c3de87f70fea1a44341846d08be16f4256881507662c5c5ec81b50a7d12b63fd87f908da014402e82570d99)))) (q (q (ReplayFast.packedGroup 6 0x2d043168ce690ef05a434e87fb0ff211cc34a8471004628e443b811c938b1fec3fa8dbf1b4a36cc28285f71389234e341868b0c2605a434d87f90fee35946e78db71a3a01342ca8155011a449427f849d115624b446385670b061cdc6e5408d811a469c6d44883a12613620b7ccd71aaa220c67e408d9aca373c6db8d1d1b5201342fc90e08117023404582af23f5022e34e869b02c6022c2be816908da117c1aa8353076e015c0b7408d8d3a1a6c0b1808b0b02234c0b4869d004602348ce48d38d36058c0b482b908da117c02b804f076e0d4412b90a884b71f343cd408b811642fc694408b8d061a442e286a30b2627e4045825b217e348212dc16300ae28e43fd87f721a2013434e816302d2008c34d87fb0fee1a5434586dd217e02342bf84fd224a13fc24e88af11f6245469c869d02c605a434d8d410f9a1d441be89e4811b1a2c341861509b60232045c16300ae1a740b480230b261a6c3fd87f705760af41aa835305ca0df40e2825b0dba34840b487fb0ff20134138886911ca22c424e849b09fe12e408d86d30116234a51cc69d02d2008c238846d005a00d4513c2ad215127e6238846d08ce117c4fbd0bf1a8927960b78350811b05a415c81690d3a1fec3fc84e3023a023446949d7816a27462fe84d8938b41ac5be482d8fee1fd44168be8927342fc65341278d4a049a42ec03308e61a54238885c901b09c4217c00d101a21a2093c9390d46049c217482f809a20ba431c45f08da0ec43fb8dc31ab236fc6ba8dab070e16540878bc90f1e1e3485d442f8d221a0c2de81f502d21fd4345846708be0fe430982bd05ca25942178863138a0e1c6b289bf9aaa26fc67e49c58d061a2c30987f51b0234046b889bf8f9a16542fd8c2c90c7373c6b08d7d1b66346482c85fb07ce2332217c16908ce117c1fc82bd05ca11b41d8886311cd049e21782e503ea117c23683b102d21a7434d8965024e27144df88638d361fe43fb810f0f9a35946c08d1d009a09c40a98863125a21fc19f83570e72372a4e2c45f08da0ec40b4869d0d36239c4dfc85700ae05840e7802302ee15f20fac45f08da0ec46c58d971b26353444c8d68824f1a7434186910b8a05840b480570046164c233845f07f20aec21782e50fea11cc34a868b12ca03ac0fa812709fe14b408b8033044226fc6b28cfd0f9a05b426d919c937f01341c3849d1b0225e645689778f9a211e48988f70de9049e233845f07f205a434d87f90fee1fd40938d651a9233f43e683e717ca14146a891250ada1cdc5eb412782d21a743fa83871b0234043e6884709ce35b42828126908f1a6c3fc87f70ada1cdc6bc41f58d3a05840b48057004600942c9846708be0fe46e78d611afa3464026815307ce07d427f8875015a00cc64c41f59b9e05a434e81f509ce1ef42828da483eb1a6c3fc87f70ada1cdc6e340eb804a117c23683b10ff6043c47387cd1aca360468e804d04e2054c423886911ca22c4405849d001a1ba405681f5193a03ac53b48e79b9e35846be8d19009a239a4b2cdc31ab236fc6ba8d11009a251e1c388e782a60f9c857442f88be05a423391c8836f043c3fd87f90fee1fac5e48bb316d62f1c5e28add14ea2cac29e842f062e091c20581b691c322d44738d92916b238445a49398d4a24e241fc7fb0fea20fc5bd493999961a8c44d491f85ca42ba48dcbb3120b1d1460748f58ff61fe461787451789239e6c4859919bd23862ca859b19c923761d081d291b3165c025887490af215c66b90a10712352245acdb30b2e33c2452c79b222615aa44dc45f08da0ec465f8cab198e32bc44cc7cd17a5222e6e78d970ff61a4434185c519ea166c1c48bc49107012c885487b829a012c2cd887490ef02340a44875893a218600688ab125a1ffa42ec08902912166496918a90af42841c3838b19b5211e68e8dcf1b02054c422c387215d210e2cd8bb290831f3437a44458ff21fd4222483f98261bac6064445888a20fc3a2874316d520fe3fa87f9088a043c3a38b8a906724b447a483189fe1362417d0b304e120b6615878f1859206e2c9849c902b1fdc0878ba50f1a2ea203fc7930f2201fa409c7bd18361e3c60c47bd8fee1fd45f08be50f1a2f8a3bbc4fd0db91cb637489c701fe2b2233bc37d04e119d63c6879317bd18b637786ed01b9173668885fd1b85167e4df89e50206269a2a1c543135a040c4e2454381fe0404563453f8ff61fd45818aff0dd62b120b4c0b902d114ee57789d6897f05341128043014f042c006909110510296053800f014912b63f98b5c894b19743f4449f8cc616f2222cb6d172a2e22177c55f0666051a15ac5550c661a6213cc7f30e1909d639a863b0f9109ce20587be845b19ac22287e90fce03b638f80ec83130624009818284331ad4356830e83d3015c08c41b58cf6239c11941b1806e098a0bac24d019e18b410c41658492101c0668218825b09243f7920481cf1c6c23d815d0b1e15fa06fc3cb0bb2026633d91f903ad02560288a2680ff1fd43fb80e7147601fc04c804f017a037c4bc84730d06117c01781dd004605740ad823f162e470440a86b305fa09fc04a811881cf01fc04c804f00ca02f43fb87f50ff231044bc87eb08e61a0c22f824b079617640ed884711e22494017802302b205740ad823f162e06c440a40998fee1fd43fc8c4108e6) (q (ReplayFast.packedGroup 6 0x3ec3fd87f90fea1fac23986950d060cd48c886a30a6a1a94369853f1b26346425c850d170a2e0458e8ac511ee10ac1e48225071a224c45189270ee5173622285cd11631a946b045cd888a022c176853f8d46422a222c6a70a7e1d0404580fb0fea1a54341846d08be111435185351ab22c545c28b690f9a0ec45528d64888b05a415e91ad1136349404580450a7e1d040b482bd01f61a7434d87fb0ff21fdc23986950d161a0c236845f02c6464435186d30a6a12e4222837d076e0d14138873910d22b1c47286151162138c2e68593217e126c69445cd913605a434e869b0d2215f48ca805116b911163418695011603ec29a889b02d21a7434d87f90fee11142e68b6910ba1434273856d0e6e363a5b4cb8916d1173622285930d061a5404580fb0a6a226c692804502d21a7434d87f90fee362c24d88ab125a22e42e684e715ff15b457f4b898ff21fd45b6cb850e8a2e0229fc169057a022c3fd87f90d461a9c36984b90a7e46b46a68b15008e1264455892d11722d8e045869b0fee1fd4233845f07f233f43d68b63016217bc26c8d5096231d0c5dc453f8d4e1a0c34a808b01f61a8c29a816905721a743fa847308e22a948c88b6d1ab22c546b28cfd0a7e1f3407e822513de335c0a38b1101292db604586a305da2daa2e6cd11016221746ce85cd09b12dae85f8d3896cb05840e94b6391361a6c3fb87f50c1a1eb248ac8fb122924c647d893096bb008c0bb81ca962311cc34a847101c2051244dc6a711352c1e3fc87f5170a1d0c5c04afb926a1e6a56fc5fb160d226e354889a93cf2bec07e89e69237246c60948bb917636fa466c6830d16184c34885bd0ff61fe43fa82e5119a289c4268c17182a306c3a186eb1b7d233641f8b111b85226e352808b01f6117c23886a3061e1a0c34a8535113611b41d886910b7a05a43fb87f5057a0f8456f81f5162e218c5768a270a1a0bb42228b85170635f46d9878d02ae233256fc169011603ec22f84710d460c3c15e889b15be2cae8d68b14962f03ec22f8471061e1a0c34a85350d2216f40fa88630a1a20fa513cd97144e373a576caed1ac12b7e44d808b0d361fdc3fa87ad0bde46b46a68adf1ac1226e352889a962b35342868d58958f1a0c34a808b01f614d40b4869d0fee1fd4273885d170a2e0c5be878d1b952176563885d1b15226e44d8d93011603ec0b486950d161a0c238845f154a373c3518535061e184c89289c496231a2c341861312f12bfe39b8dba95db35342ca8d5495bf355467e804721c1226e85f889a958f14242868d84954b1a6c3fb87f522092a261c58ce52216333a52acd4d0716337a51dc9cf01fa2b7244dc08b01f611c422f889b14731a8c1874a278b2a36da45acd65071633d244dc6910d0616f404580fb02d21a743fd87f908e61a54345847108da117c15e911f0c26464444d837d076e0d2c1a286a30a6a449446988b509721b4c156893980a2025404781ca91a71a0c34a80fb0a6a370c6c58d9d1176141c4bc48b58d361fdc3fc87391b1e1a0c34586130d2216f4045850d11a622d417688f69177362c2ca8daa91371a0c3458169223e184c34885bd0116111444d86e705da353445a8d6491371a0c3458169223e184c04580fb0d2a1a8c29a8dc31ab2362c8928045103221762838d9c81171aa4353808a909b213456f8d0c909b17ec2fb8d0881cb36ac6df8d590d221a0c236845f076e17040728ce69087226c6654815902a01fc3fb810f102a1e3c5e6412788ce370c6ac8dbf1aea0e1c1fc8d1107ce205206ec7fb0fee037461a878f17dd022e0458d2519561a943fa869b0fee1ebc1fb8d251a9233f40a98d4d0f5a17bc1f086910d0611b422f83b11ac2049c35188430c1a16f46aa85950ad642ec46488571226015c0e9884d1472088c64180ad0415210e6ac8d4908be11b41d881531a9a05a434e86950d0614b46a88505016a136445d88bd122623ec440884f0686082c42b822300ae072408d885d0045049e3fa869b0fee1ebc1fb8d251a9235846a687ad0bde0f8435181270c1a35542ca90bb02b2215a093cd591ac2117c23683b11a9a1a5434586830c2214b46a881610aea141442b884319ad022e09389390d4a022a4fcc49d0de61d1c45649e58dd61ba441749bf9ab236ac688906d1b3a01340aa905b016a232a4bcc7f70fea3044609878d181523de026910320ad20b63fb87f5105a01fc5f6878d17d521de4bc849c8eef211c4564747922623da0dbc5f91815022e0ad808a81cb0e2c2cc8bc28117039418286910d06022c2de81690d3a1fd4345847108da184c0db8d8b1b2e364c6c48d050f9a17ec616859919be015c0118037005e289a0dbc6830d16022c30980e5060a1a442de88d3036e03943fd87f721a21a6c3fd87f70d2a1a2c236845f06aa0edc02b8a390eed03963488683011616f40b4869b0ff21fdc3fa868b057a184c35180e51b16365c6c98d891a0a1f342fd8c2d18721d1c08783450e72363a072c08b02d21a8c341868b0c260ae434885bd11a603940dbc1b7116a05a4341868b0c26449427f90bf10ed22d63fa89bf1ab121de0268cf9221634d240ccdab221634420dbd0bf1a81039634886830b7a05a434d84730d2a11b422f852d138a21dc02b804f076e08fc45a8351088a047c12b881901ca06dc4f28d590c5a20fa4f2c2690716) (ReplayFast.packedGroup 6 0x35646e18dbf009a20620dbc16f01021a54341846708be14b40db8927010627241fc884d88e61a0c22f89ca836f1a2c341860f0d2a05bc29686910b7a11b422f81b710c60ec442683c99aca36046e783870791213622f846d0762251c42685051b4a22646b6484da35a01fa0dbc16f01f603940db87bd8d061a540b7852d0d2216f44a3884d117614143de48bb9b4a16546cd47bd8d2a05bc341852d0102233487940e58d161a0c30786910b7a05bc6e18dab117636742fb897101ca057c3de49e79b2e36243fa868b0d063614307885d0bee306a4e5c3a1047d272605e82fd00b2048a041c0bd0105270e06e89bf81820af2173c0810ff21fd4348868305cd26d617e89b3857a119c22f83f8836f1a54341852d1b52469c341868b0c221a442de8da91b6e289c0db8d1c83071a540b786830a5a0204348846d08be35646b08d511aca14140c183b10b9a16f44d8c47b12371c9435045cd8b9a1fe43fa891a935f11ec04085790d41267e23d80810c59237602e88dc933b011c83f48bf8f3644dc45f497985aa0aea4b7c85d0a0a32da4b6c5730d41251e34586830f16183c34885bd15da35442828978900f201c006493980ba074a493c2fd00b20a0a426c68b0d061e2c30787f512f214146d2884d0f9a30b2445c2fd00b21a841a682829027043c6e78cf51116166c4f243c9821e370c3fd87f90d2a1a0c2968da9176e469c1e4408d84ce349404647bd82de22ec65f89bf017a015c012802281bb1a2c341878b0c1e1a540b7852d00fe14146b6868b0d061e2c30787f5109a342406e83e70dd22fd203fc7bd00fe204a482c7f70fea25ac4b6878d12dd204e3fb87f5102522c66ba83871b7d226e05e81228dd7043c3758bc490570494084409380a2024a414c2131b1d202e837887e8e1b0a14136416f8d2a1fd404087fb0e021a0c38183050a5e11e417284ff20ba05bc1098d5d1b1e102604090f282df05bc04087f50ff61c0c18286950e021a0c29780c108f20b9427f905d0ff21c346558d4d1a9233f4023815301621b2c25c8499115622b449689130ffe20a4006810b004a089466b90c100a21022386c16f01021fd43fd8703060a0b9438084ff214643cc692870c900717ec2b447eb8bf615aa3b9c37d0b2620ba3a2c4790e5b0204350470d9b26365c6b489471a09022e22f846d0762215c08791ad1a4a1fe43fb88e701161d0c2cd8bd50f1e33d20b7c6950fea02043fd87010d061c0c182852f08f205bc316c7290d4114fe8968270871b239441542eb8b3612720b7c0810ff21fd4348868302de0b9e39190690ecd05be34a87f501021fec38086830e060c1429780c108f2060c239919105ca13fc82e87f90d2216f4173816f010e0bac26686ca85d7057c49c40878102021a0b7c6910d0616f4345861311c205bc6d98dcf19e234641128ade85cf32cc6558ca31976332c663804d2215060e3fb87f5220d05be470846d08be0edc34886830b7e060c023816902de35920c1cd0519be29541128adc82d320bc54488b4825b17ec82d40818d4e1aa4040408b88be11b41d887f90d221a0c42b85c5021e2e8c3a18ba68103020404580fb02d211c422f86a3061e0af4595845f010211b435283b102d2022c07d84710d460c3c15e86830d2a14d48d68d4d1ac2011c5b185cd20f9020635486a70d461a0c34a808b01f614d422f8471061e05a434e847308ce0ae48c881830102217427191090c8204b4352853f0a1a364a096c7f9011603ec22f8471061e0b9c1c6869d0d061a5429a816910ba139c44d869b0ff61fdc3fa86c1025a03fc4e5872d0e862bfc4e1412d8ff20b9c3fd87f70fea1fac4ce8acf15922b345618a410a960c7c329872d0baa04b43868b9911d90b9e56580ff139102060c18473011603ec0b486a308be11c4187919105722a9434186950a6a0e34142869d0d16119c56280810d4a1b043b98d611a322dc430a804504da02c427188690c822394535880b03d6121400640818306022c07d86a308be11c41878080830711cc04580fb02d21a8c22f8471061e0af48c882b90d061a5429a869d0ff61fe43fb87f508ce060c42e8b150202040c31684e305d60b9c6228d8b2212190428189b3130e26bc4da89b1081614fc3a289a1068a44641e2899e8307022c35181830d4a095e6b082ed1b7d060e239808b01f605a4351845f08e20c3c15e919105722a9434186950a6a226c0b1869d0ff21fd4345846d08ce1d043b9861509c644243208257076e0d1440188930e86279c2b681bf0305224e58180fd13dd200e58080fd13d5095e0b4808b01f61a8c22f8471061e0ae434e86830d2a14d4552868b0e821dcc30a84e3221211cc8c8889b02c60e3434d869108da0d4412b88030b8a014404a808f0391200e2e687f90fea28ec4828c128ee71a8c0b4808b01f6117c238830f0572226c0b1838d0d3a1a6c348868308da16042bf85c50ee6071c0118259005e0ab23b9c473011603ec0b486a308be11c418791910572226c0b1838d0d3a1a6c236835104ae014404a8177039117363fc87f50b9a308408745cd8e861d245dc40818d061a5404580fb0a6a1fe45c087eb08da117c3a08b69160e0edc5bd818b037e020450e438d8d520e32222c80300190e3604580fb08e2117c51c838c87932c44417438d8d4e11144588169057a46b404585cd088a))) (q (ReplayFast.packedGroup 6 0x76612581d88f831fbc3e047b98fde1ee23dfc7ef0f7d215e478885e8ff3225c3fc4853912e221a428c89710a520f644b883c909f2394428483b91ca20ea426c90910f1210e49088de907f248446a48299276238a412c93b1185208647d884e9033244c4124321925a0c8240ac92d104119ee479867a902723b433d480f91d619ea3ffc8e90cf5115644f84548ffb227422a432190fa0c82006c7fd00191fe6407800c8fd31ffc006422f848e08ba118c247046104d612681348467091c11945478a8e12b2252c7f5094909d63fb82748267093409947e78fe62dba3f2c05f23491f8e23d91fe8f93178c8ca47bd84a246623c4c24f14d11d0e2aa91868d2300d4888464187aa456a307c0372299052612a8148828709540a1414784aa051a0a2c25502890886128822089c711e42714243849e090a11fc24f047d15f623d857c8af711ec2bd44b588ee12d2258c477096112ce23b84b28aff11ec2bf458188f61602270c47909c1139623c84e48b9b1fd43f445378ff21e22120c24f048114c63fa87e689cf1fd43f244bf8fea1f8a239c7f70f91102605c897885df095417742e78836190212cc0c12249095e02891e083eb115433d917b114106de22a88a31141060e356852902df016c8cb416982720462075c5950bee03ac0038009022b1364087d1390ad503ae2ca85f701d6002c87540eb8b2a17dc83f40dd82ae4362049c5370d0214c2046c0b1097d01fe046807f0102022e390808788f61a8203fc08d08f6020448d8169011a11ec0b7808100fe18b40fa407f82de11c4233845f00fe030406e8087061e4722043c07f0182023423d80810116139c4b6808d00fe030406e8183011611ec233845f07f20aec15e82e502ba11b41d884710126215c02b8087039e008c04782590559024e22f846d0762043c5e788e70e86173437488f48117060c22f846d01ba0ec403f80c1011a11ec040846701260fe415e82bb05ca045408b89af0046022c4b681d28117215c07588e70b36022c66b409380fe0304046847b01021fec3fc86910d0606dc2e28161012506de06e846708be0fe40c1845f08da03741d8807f0182023415e8115022e2d9422f846d0762215c40a8d81102635920c1c0dd00fe03040b7846708be0fe44b2812785ca0af203fc69502de1a0c296808d08f60204238845f00fe0c3c06e884310ba049c0c1896d02de1a54341852d08be11b403f80dd0762210c42e82e68307011c22f846d07621fdc3fa8183036e0b9c2c9849d115624b445c84091b4a095c0598b85171a1e345c1440988f602045b482ed1aba0f2638d86a085cf02042e68d6104ae43ca0dbc8b11ab1060e3fb810f17761e345da412788be11b41d883c880ff1a0c34586150d2a05bc341852d017a0374093818308be11b41d8808d08f61a4423383f9057a0aec17282e7036e164c2e2816100ae008c07583871aca01fc6a842e79b9e369403fc50500fd06de2e685051b5235441c388148307117c2338d811ada1414239412788be11b41d8816f024d03764cf808d8fee1fd4345868301ba023438f87ad0e8a1842046c169011903960ac81d2811b03740468d251a990236046847901ba020469286a10e323572046c0dd0f1605bc046818281bb037407281b708f220a20dbc0e501ba365c6c4816f0d2a1a2c341852d1b0a183c2fb816f1b16365c41487fb0fea24144ba86e912e503960b4816f01ba07d46cb8d8b1b261f340db815f01ca030423c80810ff61fe404941b79b2611b422f83b714aa043a072c0dd02de07d46cb8d8b1b261f3434886830b7a362404087fb0ff21fd434a868b0a5a361430789e70bee30b4659897511c202f445d4085809a021206ec1690812359407282e701ba1bac40c81b688131ef407282e701ba1bac27f84790426119c22f83f913860b942048d5c8f7b039417380dd0dd613fc0b78d5908120b940db46eb818211e434586830dd506de06089b281bb05bc3de80dd1b863594665896f036d20b60ab85668f7b05bc07282e708ce117c05e80dd1aca36a48d3840905ca472206ec0e505ce05bc233845f0f7a0fe406e47bd81021fec3fc8d591aea36ac6ce804d02ae17dc3de85930ad6231c49688ab20c91ef604087f90fea1d9438b8dba88e70fe403f434b8a9619ec4768909120e2dba072c0e502d302043fd87f90d2a1a4436591c509990396341816f02d21a442de80e510c6210c58b850d15da06de176840881cb05a40b786830d2a14d434580e508f2030437540e582d205bc22f8471061e1a0c34a85350d2216f40728dc3144e25bc41f40e58d161a0c307816902de117c238830f0d2a14d434885bd0f7a271446980e482d30204239869508e202f40db847902d20bf402c8927010626d415c827f0696213414e8023023203840a441698d221a0c2de816f0ff611b422f816910c60ec44168d651b02373c5138387021e27945e2482d88be05a40b786910d0616f443181b7017a1a2c233861307f2270c4168aed224a2066172808109fe43ca0b4c1b708f202f4341868b02d21bae30984e682d306dc23c80bd0d221a0c2de80810ff61fe427f88191132289c45d8d65009a373c3fd846d08be0edc45a86eb02d1226640c81b708f202f404087fb0ff2226445dc15f0127021c36586950d22024c266489988f20204350871d23fa1f346e3481982de) (q (ReplayFast.packedGroup 6 0x197c11f4c75870a053c217826e980f05240a18327180d31c6351918c98db05842d987210af91d8e331876298d319940e2843d047d1d8e21f876309cd319619981488d731ae435041d180be16ec8cb41cd839a00640e84c518d3a1b32626c71f2245311e17f8b6a988b02e415c843505751c1635187110e09310631986390afd30f607b80f1065a051a61dc18703020f5c89f4c3989f630de38886e0986b010c87a916f021623340d64b8b85360e64140407f80fe2e2a304c07f0c110ad603f82b490bb01fc42e4c3380fe463a34cc07f0d3111d603f8474985f00b402b81e3183d30b616482b8985701fc15c827f05060b241e784749853011c24c4c278bde13fc8924c23a1a615a2608cc11161d2a1e0f88a869297252c13c4a4b850a098a501ca4b032a280a560ca9115f207bc5ee4abd947e2b040fb8abc984315b43084c1f8272027a418c831232d305e2fe90ee96ef14245bb4c158b760ec2608cbf303de2a8a607c5b10b0130361d081c8981702e40794c07817a0ae2600c06105012ffe837849897ef00cc8864bf580ba09fa5f6c225008602c4105917103592d963e688a4871b0e3408548c380a6008a40cc0b1008643da3fdc0c105751fde283804721f646a23a5c06109691d1605a88c28e5b0b3401a82608dd71c7c2e044dd80621372341c7cd0e951376148826080ff01fc84e44a98b260df4238c4ff105d119e0ab90d488bf0a145b24081844a042a03fc683218a01fc3c587450e361baa03fc7f70ff61b7427b84e90e8a1c5c38d871d23f60afc3c5847901020b94238845f09fe137403f851b0a3a0c3c03084a90e5a2fb43e684671afa331c0ab802b01562064636802f0046056468c808d19e12fb66d58d75197e00ac0ab80ab10323194017802302b234440468ce68e5b32443e68c988d07431423c91fb0fee1fec36e84f70e5a1d1438e8d810e3636dc0ab8c9d005613a415f80810d0601fc0608bed10f209625f6c47905ca11c422f84ff0a3a146c1878ccb00c202ac40c8c71005e008c0ac8d1d011a33d2396c7190e592fae442834297d30bb4022826c97cb01545f1c02f00450206040807f08ee1cb25b5c2d501720ae24fbc1630b011a5625187fe8d17056c1a94081a17e020469e40d581560352236c0ab1031119e6d987cd1b6d02063fd87f70dbe1b7434a868b21361fdc3fd86dd09ee1c5c38c808100fe11c4236846708be27dc85f8d410f9a12a2040c08116d52f7e27f84d097af0a9c266494b9732252a5eac2910fe92f4e05d84f709c51fd6029827e810302043fd87f50e05204e37f85cc889b0934409880f102e21c409a844d03b52f3e31e8bcd882208825e4c6310c292f1e05f8022978b1c9c0ad836706a52f0e0308282978311041204bb982c215f25dbc86109312ed625c86ce97670c9c0a44ba9807e01246fe48d585ca23525d3c50509a92e8e7ef83691fe12e7e1498b150502098c1e6843b07652d8e0248b62973b199c2964b6982ae2da24f3c37d13cd2e5e0808134972b0e245c9c14f06852e3e11f8122971b0de41314b8b882a0c8c23a4b89806e09825c0c6ad09652dee6468c8b08e92dc66868d0b08e92dbe184915096d30e1c19f4b6586ae098a5b1c2630e760a143b8826f0e9e2d7648a8866962b1aa458a4b2ba2f21de258ec04904dd25d60a88599071625d258bc595128d241601a82a70992241258ac29304fd2c462c18568960f0da41a84b03854a0dbe1b78262960300d48384aff854e13243674aed8762072256fc16306a92b3e0148e10959b1a9c2594acb8a0a0baa304c5b10fca12d42a78608959300a401e844493cb01044f24609896a289c262860881f3425c40340f581f2004407a4ac7829a1fe2562c7b30f5e10fc2524ac387a614da552c515098212ca1dcc16306a50ed61dc845907692a26172827094d312f470c4a5582ba16342bf4a418bde164c5134a3b855614da304c6030c121a62513c7250b01287614d827e93d71aa414d83970501279e1ab833e93cb00ec75f49cb8a0a448482f49c589b2270e89c8568936b425c1a149b38f961d424d7c0410935267e35482f9052e09fa369c5370da522ee2fc88ba92f3232c2b34975809206b24b9c38b009209c24b8c1e90aa614b24b7c0411bf125b61c5827092cb45bc0d6489590ae22524a3c04d093524ee36786cb07ba177c29b492d8946240a490c1dd122700bc05149098e4e241e23b912e920b04e405048fb808e141c83e84d491eb43f4442833e91e71fe4478c8c109a923b61e783b291d717ac0c2437386e60992474c35704c9239e35790ca81ab049406a48e58096126a471c0291bed23862ca85991e2d237e3e5870891ab0df414148d389b223362c984ff232d230e2fc84b3096a13fc2c988bb89b244e444b48b5807a43f2458c30b04fd206601d8125004e111440c80d491571c9c0af83a106a9228e1f0887c9143202c24d485990b21fa2443c047110d227e1a18853118122763e5874a91331c9c0af8354912f17e482d48878a0e127243ec7510ad61f2c2f787b490f318cc309486382b22d7206fc24b01bd15be3f7856e85d7012c175422d8fea08b2139c7ef04e5217e3f9920890bb0f548aa47798fe21de210ac24904291f463f687d08fa71fb43e94131849a04c23ddc7ef0f7504de12681368e1f1fcc38741db8496076a0ebc24b03ad) (ReplayFast.packedGroup 6 0xe1485d4a8b89720a1436849d5940603144d544d184aa093c87f44a989521a942688479045e36b425484d10ce711e410940c784aa094406389d5018a2a2a254d10509a21a142358255049e1194237845d015212a405880ad18e62dec8888cc30c1a326c2738673191e0c14291811e8ce732046438c970d261a14235845d0f9a443402b8c77076e17141c58672a21b095412782530152046408d82e509fe210447e88ff2202437c175905718ee0df40b081c8895344142688255049e094c0548c7b015632848888cc31a16340c67d910d00ae07a40b081c902360b9425481caa21b33ec6818d170d261a14235825504a211741db85c5199a0e2c886511184aa093c02d851d023544362cd9109939e031453a5105a1aa1342881cd0321f312f462a44d189a2095412890f9196a02ac64486911a5943e626880af016631cc12a82510d223292877c03301e1134612a824f04a202a426890f9060a046400780f1221a02a412a824f0232003c87750f989a21a1412a824f04a21a5c05490f90a5a046c00780f1221a442287cc255049e02a402d811921f24412879c25504a243ca268c2550152093c881811b02321a1434b83050a5a441405a910d1a16200412a82510d2202a41278ccb023613fc27485ef09a222e48308d1f04aa02a4127811905ca001c138825504a21a44342868d081233441c28d2307ee1852886c0b5015e31ea882d10522133224883c0ad1a0d2006127825302c22002882c25504a202a420482af006603ba881c00f220543e612a825121f1440e12a825121de43e605780b521ef31ec879c69119ed43be12a82510152341c056914b191143963bd8738a1b3006c42ac6ab045f1c843504215842a08bc42d8854a14300cc85050d584aa13dc68250c58d261a1435986b50b8942fe3bd86d0a16b1c741a850a981f20d0a853c4ff0235428e235846508de117463f50a188d61194237845d006e31fa064c25504a62c9c50f806f1399031e12a8251018e03244c6509d87a20a026dbc5531b6d42661ea83cd0501424601a82e104c930861b381b0824318c432c8c20823f047c00b8120a11f132402a84b2935726ac0ca89828b8f011c28388748abb028c04e85dd0aba1a6220cc69f0e6e1cec20c83d508e90c5618a81348b87171c33f85c2a11711ec23b85dd0b7941fe07e842d0465257623b84790a9e14ba312c5450c4a203a4abc95d12d607c44ab507d80a2074a121c1630e52090c1aa85ada27a10dc12085ad20f9090e3948163087a090c120907d8cbe1602401c155100541d6141828106a20d5421a832507aa0d9423a50718bc6176c25a4c3d8d6a018430b86150cb616ac8cb42df8cfa1a2429942dd89ca144428c8c3d0c6e184a16cc2df05b211d216bc2d705ba11d213ac41904e92f0e35a8061016e0c1c08c843d178541b605f851d09c522c602c86af116141ae35486cea0d31acc8ae50678a46138a832c05d074e0a0a82ec5970acd41662a9865b0a69404e35482809fbf00d427b82e101e53b8e148803100a61aa458a826309ba3b76140843b079a01fa6e7cdcf1dba1424286900e9dbb406428390129b1f0ae4008826085630ac417882af1b1d37f617d84749b9f3b8c76e85051dbd0ac61498011002e09841588b149b1f0a4c15c82bb1aba097c17d83cd1b1d35e61668d789b970b3c3704dc78062370e1538dbf859e09826ddc3d308e935e615c82bb188a35e26dbc327022605126d9c65d0f52139a6d5c443087226fa6d4c43b086626fa6d2c6671b4310fc2734d9d8cce10e42734d9b9aaa09646cbc4b3232e345632c8d149b2705648784d818cca2f026bcc035059a1cb46bc8d8104c9363e2068474938b17dc4e24d8b802e003c6c2c2bb057209841328d7d081a36126c0c40d1b0136263fd82b91b0b10d46c0c32508e935f613283d504c135e616680350e5a0f541324d758032015c513857f0bb617126b8c6650481329e0308ca69acb00c41488d649adb0164357830b050535a610d80f69acb098420a82629ac316ec0e74d5d85261aa4130800f0501356603091969aab03042714d518bee15aa6a6c6670a61204e33388129a930f6c0e44d4180a60a6413d4d3d8d6a2f0a69cc5f7022933f605e82fd00b21abc67e80829a6b165445d4d298d524632692c60d144d348615e840f0571347614e87f49a331abc3844d158bba0ad2688c50909b133e635a806119f134361698d0987de0aea67cc27f19f20af2682c2d50066302a680c0c10d6a01844df8cfd84fe33e615c843319eb0f3c6734cf1857a339c15c4243887a0714332824299db024c030843d0cd2024c29982430d6a153c0e284b4904f14243c4c4d9104e042a335c2ff0d5e19ac3c482ff0d5e19ac651843d048119ae334866b0e11339e195840f08e933962fe879a99c30a4c66fc6a90da1336e13d8cd788660af2669c2c50571330e02c8cc2999f095412980530062333a606c24f04a63032667c2910139332e12a824f1985331e01b825104a6056c8a24cc385fa04620e8c6b103a132fe12a82511a461a4464280ad19fd32ee2cb90ea996f0944129815b030132ce394857c995f1b7c3708419195718fc2394ca78d6a12ca651c2ff0d5e0af400b8282993f199411e4c9d835a127441e88b29933176c64ac6610d31324635587d70ec9323630684e499071c9c1a94c79886e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c17289bf161a343c29987cd0f22224a3c7c0830d0a117419c84e70f1e0bfc586478f84a23284342845d0672139c68b840918f6346c12a86971a1e1f343c8884111fa421c3c78d070a6646a44f780cf15311e4627f850904b2341a10ad18b04ce1a1422e833909ce346c3c782150f221a6c17688fba1c6343a3c8c69b1a2e438c68380fb0d0a1a5c237845d1a1e0c3c29987cd0a122e1210acd1b0f1e341c02283390d0a1174273846b08ca11bc47d85f716e22a543508d1704ce346c342845d09ce11ac232868d0e361ca42398cff07620e1c1388867212e08543c9879117b123ee19c868508ba139c47d8a9585ca0bb45868d0e91f71e3c6838045081231ec0558cf7059e0aec0088261050a09b4434908707d313ac26b43399a360fa419c88fb0f1e341a47dc6ab044e11ac232846f08ba17dc350872116e10ce61f486ab067211dc5d2433984a20fa43c78d0711f60bfc67d830519420114204898305ca31ec34282550d2e340c297850712d627a45f08a9509b2032c53988b9118233fc83087f90672415a3c7cbab0ff50fa6687868508ba14c45be83e9230e458a1f4c24f081231ec68d825504b2341c3c785090a0a328468180bd07d11e3e12a825113d2306c5f08a950f1e03340678c1916c21b6c6014b7d96fa462e65080bd22c70aec5d5c2cf19ed2df668d822708ba23ec23780fb061e1acc5d248fb881231ec68d846b08ca11bc22e89bf057a341c00e80a9017a32845d58d0f230e142457e85f716e21c842c085930b5e340c27588fa95fb09541278afd13d203f45be4bab857a007c3558ba58eda344a587c4e7161b1c448f74ae98d561db256ac7210b5e1602543c523224929ce39190e29297056c1aa422788d61194237845d08f211ec113433d8f9a1d4210acd17172a0cd4235824f04a2117467d83b1070e2b545d5833d14e6192c21884030c460852424c0bb09ee1392345c71d06d61a2a421c2a70139203e153826088ab1dec365422b8ef61b32087c10f09ad089e5b885f71a0d07d642481da83af252c3e94133844e152c18f81f508aa084440e920b026608940eb4227863e089a06fc31f0bb20f2c20580df044f08ac11484552416075a06fc40b0c5e152c18f85d9079607d411380de8eaf259c1278ae504a210c4214816d174a1a4c342845d0eae458c561472f8e621cbc0c4459d901e210c2ce4a85849e094457481f11509282e1278251150d27fe127825104a627fc0f88a0a95432a840f78b0c95d707bc3178b0e9427093c1288253142607bc5024ac1849e09443c9878f18211e3612782510f1a2a1e5438aea8ceb093c12886751581461e3428697017a03042995181879a0eda409c7250c1a096440987b493a302d41f385fd13a222fe3e688bea2f7451402688b3093145e68388698a2ef092c12385970351459e17e827ea2c7139c63885cca2bf199411f515b865a05228aac0b102a61fe28a8c305057945360ab9062a29724a468a8b80a28b01343fc48bb816a22ea3c4c50905da1e2289ec4b50a9e465a89dc71f0f691fae3f585fb22cd44de272854d2249444e38c87c30f6543e623d83c8a1af00ec2848882a0e7230426c4cf5806204aa65dc30105e611d264cc353079a0d5263bc43304ca33d41314c17816a141460b905e988315343928c410e4a289c64c857e982b00bc86b4895805a41ca408c56922261e62254c1e501390fa602d811a8463108c1f488950461031e3468685095215843088c151022136c25485ef21f2031c63b8cbb0bde12a44088c1521f213fc009800f049e094c005800721d6164c2cb81cb19a1031e87c8c150922204426d869304aa094434b80a9130603c401684cd018e448e25e8c5698ef13fc235825504a21194237845d0152448c2c9859718ee03c463f4c7789221a4c127869704a6003c00981cb18ee00b42668c53097a031a891c00b000e43aa87ccc151022136c27f84790952002c00380a90bde448c4c190f9197643ac2b086850d1a165464b80ed0c2532ee23c80a91976430602b90c09977305440880ad09fe12a400580070bde32ec66650f98152448c24886930d2e00c426680c7226e02b487c5137897a312a891c25504a200d40785121801e060288dc293050144361728840982b305440884db20da260c12a8251015243ba60ac81109b602a460a825504a243ba60acc87015a340a5e5c46b049e1174129805f039230540e54b0987c20d02063c0c7214120468868bd3102128d6127825317962c240ca8a34a233166485d51098b26072a4eac1c9039a017c2de48118952095412780a90bde260c88884d1023e046c17280591021260e4c180ab016231ea422c00b000e21124c1cc73015a32824b6c0570235204602b9109222e117423583b70ac21a4c34285bd0016001c408856b118e41bc830896d1abe325c67789d504e125b612a8253000e126c4b68c5300e601d44c1496d84aa001c4b68c8118b2275403989cea213117423583b70ac21a4c34285bd04aa09446438d9119ba352c2cc838b221120462b086930d0a16f400580072232364466e8d4b0b32204288cc45d08d60edc12a800b000e445c2b588c720de45bc830826d1902335462c89d50936273c03881aaa22f16542cb8ceea21b11e435286a109521a3434285610e3e184a882c37b0311275612a824f04a2094c4ea50ff8b2e) (q (ReplayFast.packedGroup 6 0x151434a41b386b204dc0fb8175042a284c2ec83cb036615bc0b241b3842a07dc122813702ea0d641ff8a130796095412781ef135a094406f911312c2083c0b68425036608443f886d50dae2be455e80cf06321ff442682c083671fc418f854b03650d6609b81f702ea1fc406f9113042a0954127824504a2094c4ac8a811326281452685d90796083c0b6865706b20ff420083fb14ce2a8c53886db0e6a2a4454d8b2b0c490d661e1824f04a207dc526821501be444c4ac820f02da195c5408423026e05d41298a050796176412a89930fe209141e38319063e0d64533821102ca1b643dd8a910946151431587fe878f1fc412291bc8787093c128821501be444c0fb8959041e05b45408a4d084604dc0ba8253140a0f2c2ec87f1048a0f9456091bd06b3094412a89931502085418c831f14ce1b5c108420f8d0a11741e141f781be444c10a8685049e094422e820f03ee07fc4a983590f2605b41e1c53115d2139a1acc215041e07dc127825304a207fc4fd813714a20f2c2ec87f104aa261c06f91130d0a091422e8359148a151430f8779124624945cc88ef0fce1924527816d0e2214c21acc24f04a609444fd8a51079617643bc825104aa093c4c3891d1246128c5cc83c714a61b543f38a4e841f04dc10a825504a227fc54285d90796083c4c58359078629f43bc891d1246128c5cc87e715061b5450583c78c421ee21e1c24f04a2290c3258255131627fc1e585d90fe209142a2861f23a50d661278251041e290c3258255131608544ff8137150a0f2c2ec87f1048a17cc1ac8a7d0a8a474a1acc2150be6093c128820f1486192c12a898b13fe04dc54285d90fe209141ac891d124a128c477854b15061b5436c8a0b14ca1f021acc21513fe04dc54283cb0bb21de2107c21513fe04dc54283cb0bb21fc412a824f048a07c431189a3041e282c1ac85fd0bea0f0c57086d506962b9a1e1c545019e1ffc41284ec86b3093c12a89a301be444c10a82510ef2248c5cc87e715ce1b5436b80f515c22af40688c9a841f08544ff8137150a0f2c2ec856e826f037c889821508d6093c128846508de1174129813706b227fc1e381f10c46256c3aa816d041e282c3c6840b0f7224f444683c303120de46a243c3849e1ccc56883c306b50f1e10a83592226093c128825312aa1d540b6872f049e094452184310c9609544c589ff04a6282c3c686210f7224dc49f894517321f443e987410dce1f9c54186c50d86224c52c4359a226085412a824f04a2094c0fb81ff130e254c4fd875502da1e4c3248425041e294c20087bb126e24fc4a28b990fa21f4c3a086e70fce293c36286c3112628f2107c25304a21cba09bc0df222608543428255049e094422e81371426083c10887f30f22139c0b684250e62264c18f87e706b2243448184a30eae10041fd83c715451cc63f9821514260954127824503de0ffc4d6831f0fce243448181b709460f0c569873102ca2bac3e04757848a09443dd81b715460f0c1e3c73114e10d661278251042a444c4ac875502da29342118a13048a0f9456083e70e6229c41e1918322d60d62107c13701be444c3bd820e8423093c1288a9f03de2c2a107c24f04a20854342845d09ce05b4509825504a61c4436286c3014a083c3d8806f00ea2772107c24f04a2297c0f78ab6826f037c8898215049e09444b3875502da04dc5f7877b125904de1278ae504a2085406f911312ce1d540b686570fda1d5c12a89d304a628a45408245063e152c3f3890b121a20741078b330d922f6c03885d7026e0844477420f80de0f1c09b820f036d24b612a89d304a628a438886c50d862ccc449c0a500de1ec66378c6b0f9a318a3aac68508ba139c3aa876c8f231dec06f4175842a224c5f84165842a093c1288c1081bf1e446e484650d1a11cc10a8685049e094422e80df1aee0f9c0b286e70d461c440ba85fd0bf61e346cf8dad02da139c33ac479045d05d612a82511502274c5f98bef081618bc3e0831f0a9624b413c41659b92085406f8d7707ce119434684730d0a0954127825108ba14c40b6878d1502274c5f9840b0c5e1f0449f894117321dd43f38bef02ca05d45af86d90ce9037e6e484650d1a11cc10a8685049e094422e80df0a6236e40b68ac10f9a1e346e289670d4a443a06fcdc9189211943468473042a1a4c342846b04aa093c122825108ba094c38887b10e461ca427385371b5a05b42fd8ac117de2fc45728a811452274c06f8bf28f631a4c34690e3002a11ec2c88cb68f231a4c23587910a6e1ec439389511a751ec63d88d3a91d302d42fc914c8f6308546bb81530f22371423586930a6e254434d87b10e221b3414282a70526319c6ad803f070e09bc4339097059e0aec19f801111d11ec623586930a6e254434d868508ba17343d8896905261b3436b8b8892d30b3c4b449518d0a11744a8496988de117415d82b7017a0c3a4abc2cf056d25463da85cd0d261a5c87186a30e2211dc3668bd70d95224e127825115411e4689d87d70e3e085412782510d2e36e435286a108f211dc5ce8d9f1b1a14144ab478f849e094c007801303950ce605d84e4844f1acc3504215842a444c689421584a2095434b868d1a36102463d833919f6085423c822712b2254427e80cf12d10ce61278d1b0672345c342845d09ce095434b80831942) (ReplayFast.packedGroup 6 0x3c52839c0b50a0e34d48394f0782b23c1a4cec5071339467e7aa81611e0546761fa82bca33305640ae8f2aa32b0564782519392ca0d0a8c8c597112d22c614e88b09e7f056479f4495892a225a8c7c15d02b23c6a8c5c1591e314626025886111c943ee87d84d4a30f011c8aa91778a0e23048d4516791822e9a8b1c02b1ce1455e0ae8fc0a2a3052c1c2890d2222233c41d90fd20b607f40d6490da1be214c486514b9f56057c78d4d89844a3622733c0b11ccd451e334823ea28313fc40d513b8fae1ed289ac0ab1d5d44c605687f8a23b239486e8a9a87fb0cc41fe511190d222144864a7b81561fe2486c14b003a274a144c28914f62432874c0ad21f942e605590fca11f0bfc108505da3c609ba083d0f5020d3f7e105884f11093b8e0239135093137f62cd83891125371617284ff011936ee1f0820a9b7314346d9c2ed0119362e0258f129b13166c0d64d758b22062227ac2e511ed0ce6093834281ef004c00e84f5067218dc07b4d6d808e02c487e4d5982b63c5253ec38514f925964b2887e9a9330540d6810320ad29f60d6883922de22bc4638a7c9a6b011c67e4d19827203ba12ec2a306da0972684d0e90acd34060ac8f1499fb02c43fc4cf982b23c0a66dc3990505334e45988cf14f919262d486489997165c89888e4998705647a34cb38b2a126a64ec2fd0421325617e8b6a9923056478e4c8d808212f424c4c7582b23802632c1591e3d312646390bb22de07ec0d64c41871247aa613c8531269307e1fb82ba983717e405a892298330e8c4934c158b2e012c24e4441888208fa472c59711c9304617f8282981f165424e4c0d88ea462434985be980f196c5e44bf38b2615ba5f8c4b90b2615225f7c5b1096921e689284e30cb221e25f6c019002613240514ab789ee2adc5e94be787ae178489f4be184a209540774bdd841a08225b0c40d0845105e20b841516c2118c20b8415028e03ba5edc15117b3165c02590ea97af0a5c23a4bab874609f25d2c415081a1fea5ced0b90acd2e6e21d807e82d705ac07b40f389f2050407944fb806613ec10ec21d01ed2e2e2da853296fb00cc10d82d101dd2dbe17d828296c303dc2ac80ee96bf10cc23a495b89e2256a599c5190b5612da4d7c4bd135d2cae261809e96171e8c209847295ff449489b8c94872f01741cb8d4905012b9623a839915c92bae3eb87ac95cf014c1404ae585320a02570c65f04792b7e28289d095a7094c128817e95a30c9c0a34ac78b4213142a449938172264a560c4430a612af617f8d2085c714bc32d86610ea90b6e17182db08e92ade32d8c471a0a154c29a4aa58f961d9a54ac16315292a8e1f08408954317e426b4a9f85fe09fa54dc15120b92a660ad8a9587460d42548c51b224a452c2714a8587420c62541c04914bd2a06843908494fb416c613849c94e3058c1a84a6780be13142d384b494cb18c431c84e494bf02d45634a598066061203ec18503aa01f22d1c5a30af9294e24e8a51984e15aa526c3f70771290e0168094947b13fc2a54a298c1a32346209124942702e432589931b761922505c055099212d2502c5f9016a42524ffc5bb13ef017c25a49ef80aa27ae0ae80d893a7274c1a149dd850a18924e9d057024f0f8409349ad86861e6c1be87cb0edd268e37f876e93270b44684498b85ca1c224b4c3e70bf642ea4adc4f50d31256630980de92ab0564752495387ce17ec2334951a27e45042f084ae928305fc8a38186925b233c4014925858e0bd415c4923919615a21a5c7f30695171e05985c6920b016c6ba48ef809231d2449c04b1939182635386089027204c4df488d816a34d23f5c1550fd520960608d88901333e469e43c7829a2fb218bc6a3078d05d618b81749003012c8bb47fd82b2305206ac02701a91fc617d8cda8f83456c60347bb9a0234f23d8c2f119a51e4e0168c1e8f230154482478d8fde202222ac6a508a908ae352822a8eaf01648b347558e5227da3a5c2cf1b151cd60b08c0e8e6702ec7ef473199fa35b2397c6a517151b1605e8cca8d87057c606467b817a330a325c71f2239192638f8c908c570bfc68c4625809a09b2311c6af16dd18863538afe8c3f1ab455242738c5e09ca108c05d0421083e0af820e82db10e40b64619817a454230bc05f1001176605f91108adf1ad46ac454b8d4e423a2a4c6b50e9515166678ee289db157c632443182c632ca212c4391b65108e3948ade880f01744f543b98e520ee2201c5ef0b261602200c28105060a3c1468dfc87ff098400882ba87fb154c0a243e5818213921e5c47722ad0f1e38886cc87871434176882e86b30fac65d431982be0d42160c6190cfa185a13cc6af00ba0be414142458b36126a10ac74710c9084635983ad0505083e39183a506a107de38e873a83eb18d423941b388261e8423941758dda09e20b6c7a90cba14c20b2c68508ba1a9435185cc826f01c42a481f50cf504ce31787c081bf037c0fb8359036604cc203840308162d7c5cd8bf30e6a1b6c5f3848717b904ce0fb824f03662b94128821501be444c4b3820f02da10c409b817504a628a41e585d904aa274c3f8824502662d7c18c91bc826707dc0d98245042a093c572825513a60d641298a29026e05d43f883cb04a2037c8898967041e05b421885d902662fbc32b86d70db205945ee862f0f82))) (q (ReplayFast.packedGroup 6 0x270c550461b8b0a3614358874100421a8438f87170c3647fc27f8f448c371ac40108585066a1a8438b871f0582186c41890a91f89186e35880210d421c5c30d40f79a7639dc07b8698a1af1eec86b846115c93d166cb80210d42006479f80b100860894046921d243e0b941be82831e8942a65f6845d00262fb416592289e7f3b1c6608bec90631ac405a88310092010c35880210d421c5c3a08f3f22be3d169128d5b17d93cfe00c80131d8e0a4476b461b9e7e186c6cf8bed1f893cfe70e8c6717d90b7616e8de09cbf434c4014e05807a391a564c049070a42a2307c03d1592201c8a69165212e472a200c4010c1e495230dc5f9016a186a700c3430346082a418c5f9106137fe35891d89b0b1ac401086a10e2e3d646898bec81ef0b5407b42dd8026007427b82dc906300640a587f9229a2304469461b807a00640a5914d1592164c85888308b0b16146c2918f0052056430d4d8582b248ac2c286b100421a8438f80290056000c0a5848d1b0a0f9c2fd8803102223243f781af22ca08226c2d21102ce38123afc75f141516160ac858499d336b45f68fcc8b0b1ac401085850eda3d125f6c013003a0b3c6c2461b82ce37fa2c2cbed0d62008400c801d24be48ac35087171c02365c92b91ff09fe144428c8e5f0bf61ac400c814b19d633a47568f47234a02c45e1804505da1a6446788ff088a453430d85690dea1bcc894864f0b0a0d2c0844e5f8d62008435087171e9538060a5801d1e7e3c7c67581671c0200fc50284eb1af2397a915c6b100421a8438b925097db05645f686b11e5e33ce010876c97db497c358815924c633cc5f68f1a99e71ac419a8019003a33cc8ff85110a32469439790d712b31174346846507f2256286bc699101213cc17882fb07ca11d431a82d30dc533ce358815919e617ec19a82c122be48ac00c80130296007476e922323163a9464880b521ae1d142648df6a4d30b3c13252678bee499605990d699e733cc93252638d62333493152658032004c76e8f22a4c700640098edd19f149862fc8ffca4bf1ac492ec02122b9496e434826ea4b3198c29851ed871247b292bc6ad0dd547867748d7f23c202320d2c1a5041549561d48474a46b02c40218225246a201a929c1591d59483e0ac8f2ea3ff006400e920ea21b006400e922323fe304268acd15101213fc886525182b23c32927c37d0399493626287830d95492e3db8798a49317ec1f392478162010c8e4c2252392201a8d5d1ab0ec949160a58045016243f48d8524382b23c4a920cd5f1af23a1a91fc8c7119e41844298b1d08be2da2874c02b21d12d8e34d837916c548f61108188a47705647965239a1a646c291bc15b1f6148d641c81aca4670564790523187ce2062917c9150679087e5d2821f14ca06221b9cca91af23932165c2cb06e5398e0578e62a45b16645ce8b94a4571174232922987f2037a148cccf0521489e05980af1c9948967d187171f41488e17f8808929f1c5c91041bb8faa08cc0dd894ea4431dec39d46eb8a362a448cb86a110f21a1434986eaa43f01241c2921d8032052c87e87e9110a30d490dc34324330b941f089bea42f0e2c85b426b850a0b941355215859a46da7bbc15b1eed292e1ab8a4b04d5484e00c801d192205646688a90a4230564791520f90f2465a5efc01902960d0c85d88850b26421c5ef9196a41b1a84905c7191fb148263bd8764a40b056c7a7520182b63ea25f6c01900262fb28cccd3323761eec6cd8dc51d852fb68cc8edd17ab056467144dd8bfa135a0b3c2a70362059c5f641c383860a02191c0b123763b0a148cd6517aa0a4426e828104c60c8c21d909908e947fe22e846b076547f6294854a9dbb2c5414982631dba09828fdc38b04dd47e63d691f7887217328facd79059a2f828f8c37504c9457e00c801d0d8a0bf440441c18382457a80ec03b22a93fa678d80431d852a0e80e8a831fd147be7d48f151e9e2a0c7cb51ed9e1e0e147b551eb8f6e0d5c39e470d8e1a0982406c049070a2032783c15b1e0d35666ac815f1a01479e7a7815f1e051bfe22186ff1a99479600c801d19ee3d4c5488f56838300640e0510584a61a34232825108d61a4c2c89104a3830f841a1489b82b23ca20e0c529060a060c0e0889a978701148aa44a9870a23d217bcb6b2382102211fc02b1ce503be009801d02722f0c254823f05b60bdc077821b08e908fe09c8019003a423408c8527047d478e2178be8a3c30b9440445b58b6a149c8cb4fdf9fbe0d0a8edc5f9119e230444b8593232e13fc84251d98b6a14948cb51d78a1202328dac04923692b961788ae489530064009829909514756129846504a211ac8824e51815a3942572c2fb15c9474e01e8de69b2f006400e8d96a3a3056c7d34f6f82b63dba8e7c13901e133f60218cfca39b056c80a51cb8416069c1a151c99042082a8e3c4c90e89471615c91c187c2247a8dfd0d3122d16962d284c7096946f611291689b2f41b428e85d91b2d46ee28e85d91b3546e66cd8dc50f7546d61c291b0a3670e1485b4d15a24a345427151b18296007419cc869110a0ce4138515f80320074294861903060c14091843722bd46be0938270a35b31e444d51ab8ed610fc6a64d1589b6329c68a856ea34f0e2419e51a5898a169425a4d979b2e4492550c0b51541452e8a5816102c6) (q (ReplayFast.packedGroup 6 0x12fa5dac71d0d412ebe0ac8cd894f7471415d4a3d984e1e6a1c6c0f920a90c8e1428bb4838313dc37140f785aa102442484f70f461b8a077c6a714f6062c19a838d01de311c6118d9704ce0ed41c2802101ee07040158029090a33a48c683231c3239cc7e58fd10a96132416a8c450f9a35345d74323a3ae410a0e0c38d188e308c53d804904ce0cd400c814b236a43f405a81c123ae0c8a0e0d04322ad03de0c58335071a01240108019029600740e086eb236a03dc843840121fa122c8218ec31f82386451e91a898470e346118d5317da3e72611ca7b031603bc1c68c231de2365c1c48019029600748af91d91fd23b0c69980b1044a20241728c3510fe1fa45ca802b07c210247394ef1871a03bc19a80210032007488686eb20863e726cbcfcf1b622fb2611c38d188d2f56848872d06ae0a14855833e94f70e348c7838d17aa2fb24aacecb231a3b1a3d5c5990f5524d61e783b08f5720ec869897503fa15aa244c3e715910e3635389350f5603bc0a5895500920e141c68599091225a48d8883b21a625d444b856b044a07f42f7923f245600ac6cb83e509ee392a244c599070a0124010814b2362434c2b58f59231a3d742fb8f5323ca365c19e8eaf14f624621c6c93501de1eac4aa83850092062c0108019003a3d6c69f84891f8e495c6cb8d9b1faa3b2427f80b105da08941c691b0891300640a580b50bf246c484390d321fa225c2b485930912465c27f84d297bf00a470f4955829633e4919838717be462c9098d9712aa01141769245215e00ac1f0840902b239625efc38719f200840a585f918ca463490883e720aa2f7c4428487184524d63538ef1126a1eac077925ea4c725a491a8edaa4bf00847a68fa3071216644b486a11f4a1c647d04ef1926a1eac92149359de224d292ec0ad247f16641c48807229a20e484b81ad03fe2e5279fc2d509ee1b82778c7ab01de3bc479f83e7247e49561c4859912d148fe2fd86b50032007469f915f10123b2417280b1044a206446687ea9e7f03bc3d58ef10d6a00640a5801d1e7e3f746a183890b32457c4048ecb05ca02c41129235186a00ac43f8e7b15462e5279fc33501de1eac77886b5004200640a5801d0d421c64882880905ca48fc1c485991e7e02c41129235186a00ac43f8b9507c2102473b4f3f80421ad4350871922be3cfa91fc0210d6a4832778c3350d6a062c8868f571eb60e242cc915f1d5e29ec48c833d1eb2488c7ae4a7b8086052c4298b9507c21024730802b14f524d607787ab19f21ad419a814b003a48cc91f8c9124aa48441f385fb1de21f345b2879b2316164c49589351066214c68a834304a6093c9278cd0a4ab1eac35a922318c948fe35a8159221948ae7e492231f8948a638586f2a44700848c64f1182b23c423d5c6a70f55475e5f685d923ad487e02280b1243b10bc85b51f98f8647e4889504fa0c242da263c4c709612e7e3e1873c8f57413c00c91bb066a42f43d58b9f031647660778335116a475a5cfc335209e42f43d58b9f003246ec13391d7803a2fb4167845d08de472e18782b8973f05645cf8cd517d92e7e0778b9ea39333bc5f647ab80320074548851b08ba119489282cf0ff61eac1fc51bf870e42da8ccc2251869413e353904ea1af16644168385247d42a62fb833d237e15aa827c33520870084009801d17da0b3c350868d0d2e1a145f082bb09fa37fc3d086e28dcb1b1c3724f45a41e3be616791b69de317e400c814b19e727444668b649873004c1498dbe973f0cd445ac01900262e7a2d2c61101bd16161498260878f117423283f905750b7616a8c3881ef02d40588ef081df03dc2c286b1066a008400c801d01de45743b68d9705ba47fc2888519116a3d146798e190b4a42a434c84f309ca17bc50585931fa23b0c7ce83e7070a0f1a679c58500421ac48ae801923fe146445a8f451df20c8c0148cf2916b0cd435880210eda457400c9043209e38642d288b521531a342c891d4a09f1ac4010915d2086161401486b100324662821d1ff0a323d1619a8dff97da42a46c2c68d0c25311e6858bed1ea922d600c86b10b4a366c28c8511003a435a2dac6350db9100601488b481df03dc2c286b1066a0064009801d05ba1004015802924ba03bc6238e731a66386416a840916d6169462284fb01e60fe434c84630b6a37fc1874c4785820cd485440ef8582062c19a90a91ce6455c7e88d331c32311c1f385fd16d603bc7e582e51d86142440c47b1844a082a200c2dd01ee1ac492e84010f623be46c280b51f813be61f38fd09b0b1614679c14b15923e723d8c6b124ba0b7407b858519e61ec405a80b122be3bc2679c2c1003a0f841f380df2086488c15e904f22be0b948eb8ef88f6303dc16e84011f82457c358925d01ee16140a5818b1fa23fa476185fd23911006358925d058216140a584010f6233cc56480b51b322fb2679c3e101be2fb23d8cd5317d91006358925d0582161400c8013052233cc6c287b1016a36642004d8587c2037c2004cf3808600f48af8dee8f63004c0a590fd110a0d0430dc35724d1100600c8013003a1ec4165840085bb03dc7c686b119e503de35880210032186c01580291b0a45743b68d9723fe0b7428885190b4a059c07b4d858296361430d848d091620c419a86b10042497416090a913871db47e248318bf2) (ReplayFast.packedGroup 6 0x21a444289d2916b0f8415e42298dd604a41148f6e866f3fcc7f88599071248b438c87c30ace0f8446387af121e26ca114c3350252062c06e86eb0026052c6248f7f0b320e247a88f7d0f861c6445a8e7d1ec2160c86b412982b6052c19b8405015a03742418c4904520e04025859702522942202c4830096165c2028978825303740108013003a04a438c918d06f2098c35f8b638f861ce2528d20114a203dc0568e6c8453062c19a814b12ca2d8c1148bd896c700845b14c499e2203725d1c22505da3b8a5b1c6a9116a48320ffc83903fe06b21c0c04b070129460a5801d0ff221d44678a5092cb012c2cb8389247e224410081fd12ca2e52448c04b0b2e312482d43c789fe324219bc0dd0dd6008400c80131e222e8c2c1848d112200841e38337239a16648c691d100263ba41c58b62878f052c77483c71b2d2e8e37580dd0042006400988910dd603747888f450026052c7b585990ace233c5d1913123a247340ad92151d112e8e024803d1f322e8c8ef8e249ed71bac06e8f11066d3d16010801900263d14448c2670d5246344484f458296365c2cc856721a646d47744f11804203b273ec73d0e6e0d5c3b8833f23d21d3a6c6cf991a9635e473e4d4d9a9a38da3eacfbb1b1a35e474a43c78f5646d219bc15b202d03761e3833701ba3c4219bc3c701ba3ddc1e380dd1eba1f540c5815b0042004c0a5884d1f2a21a44428213066e22d47b64337870a0cfc19b83429dbb0a4c809433786ae0cdc1318dff850a430a5cec595173a41526b4cf1719ba2fb2183c3a9060e0a0a648ce6d17a63ea25eccfa31abe2fb254dc6a511233fc47dd8d8d1db9223e0ac88b4911300841098f68902f22247b543c78faa03740ad83c7102d20062fb850517b10f1e0ad80dd078e165c4268800878f0f1c902487385ca2c32400c917236a21cc4008feb031622248d388b51ead222645a8f5a90e700844008227078e3d62426d10121a623942408a9a902f0f1c67c4801878e3d323eac0dd02b61bac1e38f508eeb17bc4244483891a121488e440589024622098c37923be38ea06ec13101ba056c202848d090a4474241440581ba056c20284828a0301342ca8387247220b2241c3c7242110160ad80dd0eea04c41148501080a02d405683c709063f223bac3c71f6514061e38fa4890735a473d44058096165c06e8021029621d491f914d09fe17bc2fc82592096089c8264383a202434c472848315350e0605a88cb232108a6025859722a104c606e815b0dd60f1c7df40dd81ba056c09883c71ab104c606e90c70bf6056c0a585970096332c096847d0902233c4189131078e39b46b48fa882533a3c7d78d771af10376098812901ba431c0ad83e70bf6052c7f58c9104520c862ca8b6482633bc4094c0dd04ce431c0a583e70bf6165c82d88cf10a60d04463916f1002012c89888c9125e45944b483830702410c09440dd81ba431c09882c39e8a490a143c71721c9037686385fb07ce03740ad8dff026208a60108213078e48ca098c3e70bf6052c8218597009643fc82d8969118e23244678381070645944978853226204c41a04207a4823e8a098c14b22de20042cb85fb025322943cc87ed080a0d6c444888f112245ac4a2881710e621343ba91830252082410380b104521f545ec8ccb0586140437786e9097a04c41438320a3631c5c85e5131805644c20e0c1c10812212431a81b299230f1c6484dff9bfe3bc60ac8ef09bff15840ad90c707ce17ec87f8dff1f41070616a81c086170c2c382515f8d523b7288cc5831e75443638b877b0e6d3fae00c801d157a0bfc35782bd1fd60a0a79dd09712623cec1a048b58d5222d279dd1eb0f313bb679d92471dd9089e38b8226a04f0bf469090269ad313dc6b44ab7956e2122863c15b078e431a6b4c013003a10245b582d5086a35a41fc50c78dd600847d38fbb02b2084c78b90ab9f7a23841c48968a0870e2488c50278106249c7f5c43307f13fa61c4859924693f860158e6e878f00745f682cf078d3bc66758bed1e3d3ba66a58bed1f313b9e39186a52179365e6c88d969b770a9c3964db38bf617e481b4d9797da3ef26a6c29d0ead34562fd90369a033dfc60d90348dd7158435386ea96fb47e43e190c695071f0c36e47ab80921eac87e47958f9a1e52375c15b1dd203bc00e86eb000600ac0148ef11cda48dc70992051a020b542048c450b320f847f48fb307f21fac5be822502723af2375cee901de008400c814b003a3f845418ee70316365c6ff9201237647fc37584ff1a2a35346d985fb1d7a0894058808d100e0b944108dbb057934560a5801d23c23af467e88ff246e348c68a8fac9b2f3b9c0c580ef0042006400e918d1b2e1bac7f591d71f5d3fae010918d1dce062c77480ef116a3eba6cbc0ef1b2d3b9e0778baf17da3402541cfe11dd203bc00c84cf208634040c58ee722be2a0c2cc889723de233a773c14b1dce166444b88cf19fa3af2773c01902963b9c67e91da9507133c54191da9fd300848c68fae9fc300843508ee901de3f843958ef924093f86010918d1ee93bc65f6904321aa3212774c0210d421c8c3b6915d01de37fc7d74db39fd6409c6d98ee89bff2fb43428dfe9b2f410c7d74d4d8092010c7f091bb1d9933a62fc9084988f08943f54c3596ba0cf20b5c4f705c205ac8484c238cc6)))) (q (q (ReplayFast.packedGroup 6 0x4012802b091a25d478880f71cdd1b563af87d50e7e1a9c36a473f9f323ddc7de46d588f2062c2b0918d1e22152c50584c900aa14642e086870d2649343c190710c261b441f282ab0daa1b6439f8ba510491f567ec81fb1f411d7e352847901ba03048ae90bd04261f54437854515ce1d7c7dd47d5804a00ac01180550fa921be06081570912282c2c9886e89133dac244486f973e43921f1cc671bc235e470e43078d521d5c02c86c5060e0a6c5eb43c18d520a4c3ab8d9f1de6292c6f9906920950d6e0fe802902ae0e141c18869110a415c8618343067e0c4c1f183c1051621bc8b5835a8ab7427c91041ff8ab6177426641fd8096165c0ab838503fe224410081fd232507fe1c2804b0b2e055c403914d03fe2b22872c15721ca37cc91a83852015439676b8eff070a25a286ecdd51896457a86bcfbd0a8a38e272bca5f23b53736354854b1416132414e86610da2177c2e0460f80c211dc06e80c10046183c6f98dcd237137ce0ab92488c1f055c7808df30bf60f9c30780ad0066395a404c06105fa1b1405e88089a5311e46944ae78d520a74573504180b21bae35486ea9a9b16641c48157246a41046a6803d11d240ca820c1570b320e2491a8479208248fc05680dd1dd63a5402c80d8a08300f46a6c6a91a9a3baa777ca511ddd3bb60ab833508f246348208a510bf60f9c77650c7817235e20fdc59902ae01243d5923f110a2e540fd820122de231c82d50ab824e2e5277ac4771592330c05480b501623a6c7e38ef5006a420a813c4ff0e09405e5648cc30162404e6628ec91af2395a7f5c5831cf93dde1c4815700921eac43488851eee09c2680cff302ae340481a8583016a12a4564835707ce08a482049758d4e11dc0ab80c1173e008c02a89750b320e24916882d07c2231c4df916f20c20b940d6822512e637a24bace1f23ea378a0fdc157009225d40fd923e9a03055c7f980491a013dfe0ab900920923f6405a84a906ae00dc9344e018d4e01247008ff89eef48645ca4f6f9fe201240ab923f01523dae05687d49d0f015406c479182ae17ec1f38c951006410c467885306860e1476c8fa31d0e1e447164f4582ae3f1c7a28fc897cb11dc5f24f4587ce48b2788c18b21563efa4f3c77b016a1a940ab803d080223a460d88850b26160c3b589e724413c1e62e915f1c292a6e133871f0d4a1a8400a801b15353ba63bd871f0d4a055c19a88e91836164c2c1917d0ed648843ec83cd075d380601c8049007a471c715426b9fe23eec8ae8049070a2b24254801f002a43f41f08357057a21a413582629beb00f47108df505261d5a3ccc5f9016a055c1f391db10a2214c7008a5e8f2f02d40c5815701ba1e5c3cc858320163f6c02484a9006e23a41ab82cb030a061c2c9826304ca0f6c50582cd17b344fc343822093a700bc09547998bf202d40ab83e71592183c71584c900aa1d123cbc5f9016a055c2b48c1b1192233c024916510a6274c80541a59dd217e405a86a502ae069438b87970b0648843cc83791f7d1e5e0ab8797183600f45ec4ee98bf2055c572802500523ba40988ef18f2e160c3cc413182623efa774c02900563eec74a8dbb1c6d2b9605a81571d2e1222427c6a5008600f46588ded15ca34720d2c157207e0f9c3078e37053a014c140837d12d20d0c442884f034a43f274bc7170bf202d40ab8e970b0648841ab84a91fea1e661f38798895301242544e9782ae1e5c60d80491fe9122681f84891fe13a2623b80ec9b2f02f415d4a4b802a006c8af48b18d4a0e14024915d003e00544588cc321d20f844348885057a0cfc1728a4a9ad31d5c17e830719e135660148fc91c822a961bc8953854e06c23cbc77b0e2e0f9c2fd86a502ae200c4a988c9119e0d5c4978853050e0d0c3db837d154a1e5a661c02b015a2b2265fc0291c4132561f385fb02ae02c48de4c75865208aa613c06108f242f40608b9f0e2e008c77f8dc9004a46e23ccc717244244341ab87b70682309c3cc4c6588f2481a624c60f015a39520b7c51d02dd2f667df85451c752e7e02d91ba94a302f481349d387ce380248ed229064504a63e186e281bb0374094891d1e0d140638886ca81bb037448e8129004214048ca86a9231a49424d9c29d0d9d05ae009801d02d524760ad891d02520b0c5d78bec923b0b0c0948d58916347d4749488f8f861b7a444cd791d2d205e3528fc68ef33b1464a8e74878b07540e642c38a020f143bc85950586205c4478897118e41bc4d788871112226e282888c911304a406e88b11111223e3a083350252223c44d48178a02205a486c6a9244522c6010918d18e21aa491d4889a41e330c63a88b124a514063bc8387078a140448688b309022c5a40bc12901ba00849218d2918c91e96026856721ba126a191c04d20de418424c83230c49175689287a50e010b0e1e287790baa04a406e80211de234a416147798252037401080ed246605648e446eb8d8a0bf4041875705720fd414d8ce68bab165400e804d070e243466943c58dd604a41e245d182b23c5a1e2c1591ad108a638c8b9e82530f14114812902961014902815b197e2fb21e2c14b0452165c44483350252062c4d9884d102e221448b8389172a1d3c19f83c507f60d6c8b5891d0ef217542e8911c911304a406e89b3004241a444449b38452052c00e8385109a) (q (ReplayFast.packedGroup 6 0xe140a880490f320e0c5334799909e009406e8173005200ac1c2815100922b9402a879895cb0bdc6ea4a9582a21012427c84f03f70e140a88049059e07ea533c869110a299a427ca950262213c7a84a9b8d4e2e7a427c1310d4e2e7c757838502620544024884f11212a562cb838502a201240608a5121be214c533d21b04e1294645988cf14a5282e0aa916890630554418499d816626721a5c24d06951e260598788920b1c94482460980be1822375c0bd0dd5246e23c891a8523014c14849ff80aa2caa079c02d01e506be3f781ae840f02f410349e78d663062165c037059525d63578c1092cb1a9c8d2425d806e09724aac721152905d629e8174924b02e44924793809e1e4a476c6a714cd22c63538a0a91131ac44ff47318e621b1602c86c48d8701743614137849a04da437c2f71ce9213e055884d85ee39823f8c5230fab0c1438242b5898a0ad23ccc2f71cdd1e5e2c1818482e711e40b9479188ee42223abc2e512ad1cfe1c282f68ab70bfc357827e8913249c3ab8083040e10cc47643c188f245721adc2f508e90cde38c83ca860f007c35042b18f861eb2135c0371a75081e359805905fa1b1466d8d6883f703048e287fa834b146c494413182ae04c40d2859700960d6c4268405090623a444280a9015a25940fd82071f8e222474d4207815a02c4054804b0b2e23a40ab82070e2e1dec158826b060e338425c911d1996160c100855a860f3b04686830684d73a744448fc8840f0f047e241fb9cfe3e6c01a91f4834b04c40d2802b0052055c246848b106207ec23b826b0d4e46341038131034a00ac0148157091a122c418826b004a07ec7a28d590bf60f9c3c8904300c2368c8af420782620694015802902ae1234245883104d607ec744820684d73a647e2872d054e38fa103c2b11ab107ee8198e93242a3ed20d2c20703f61aa40d2826b08ee46340c585611b9a018435483370daa1e640218df4866f04c403086a903160cd440484891f9237cc760426b834a07ec35482070262062c2b085c3066e1c6413585f90daa00f486b87c30d4216641c49043003e258c1f08ac505fe0af219bc1a503f604c46d98f110a8a1cfc36a803d1c720cdc71d473f9b6640d481b833787ce410a0d2c20707c60692135c6a904d646320d2c1a5040e1c5c0fd813120d2007c00a801b208209ac36a89e70086213c7838d651d7d09ae7da8d831495069610382b10262069481b41fb840e09ac19b84770d4e46340fd86a70daa00e4024803d0e8a1e642648e2e8dab055c60d8487140907ee09881fb1ff649547fe41fb8262055c06e81fb1dea0f9c826433784d6081c09881571a0216641c481fb12d23fd43e187191fd60cda135c20707c609aa307c4c90da10f8e23b82128563055c5d2426b840e1c5c35281310316055c13582b107c63ba44f380491c4a0a9c8ae80151b7d0f8e4588fec8563062c7cc8fb500923ba2135c1571d2e36cc7789036840f081c13582b100c211dc354818b066a20241f1878b12ea12261498b15050210ec5eb43e388ee0cd42b0872b0d410ac61358489040d09ae103813104d6018423b86a920d20ac42a283c11cae1e6470242b19fb61e647e2426b840e04c48198a9b0349081e09882070faa38047bf859903f623a47fc42078d4a081c23b915d0262055c3cb8fc51ff2412c5ea83e719863a62103c6a50262055c81980b504d62b92098c157066a0f8c10386a9026212442028483015202c40568965056234a4528901285631aa477e904110dd04c6103847901ba1b541588025005600a42468c650c1e34a40988061004602ec86e4131826232546f6460f9c6e3874633806122bd0ac6103873f1a521b5435483e308f2055c19a8a510fe201843078599071248d44b4895519922c5415882cf0ff51fc60c58157066a3bb42cc8389246a25a4777473f840e1aa41f1847903160cd42b080c1217a1cac3c590410e7e01844ba829305021fc45ebc3b3213206c24bac15712aa3fa47ec473f840e0f8c244cd4d2079081e1f1815709120d6c2028483015202b44b2820687c711e40ab86a50e7e45741f18491080a02c4056822710df0cd4437488985261cb2437ca51156e39521f1c6d508f21a9439f915d0182084c43782930e5a2224015802907c5222619a847922ba29440ab80dd1112309c2fd83e71be631246f84889a07e37cc775473f82ae12241ad8405015a1a9423c90bd0426070474244898daa0374244873f000200940158029091a11e406089750046385462e874a8e7f122436a847902ae1cfc5eb88890d4e2e7c8c68d791b1a16641c492629b1b40346f98ed89af303040ab8f771122405c05883e71e0122260608157111238946c68ff3007a4972444c0c102ae3ddc4488d91015a22225ebc1570faa1a9c5cf8bd720123fa476b4bd782ae3ddc44880b11df91f567b7903c8e7f122423c87d50e7e1a9c5cf918d17ae3aec6f98fa497af03040ab8f77202e0f9c7ee4bd5870a2f525d2c5fb1de1122635286d508f203048ae821310de1224012802b005247d46f044898182055c2448b9f174a01241c28891016202b417b8e54912301242178890974b402c6f98ed691230e14564921904e121be70e8fbb1fb600a45cf8df31d8d1d7e6948fba8dab1d7c0c585611b8e1b543548dcd217a3c4438c8fba8dab1d7c03280dd0daa) (ReplayFast.packedGroup 6 0x11e4212869308d61a5c237845d09760ab436d83af18ae3344691846d1a3e0e142ec84cd1a4e12f406446db81ba058c69944bb84aa093c33d846d82960afc62b8ca508da0b5463e442581ba0064009825504a6027c04e8d3302c605846918cd1053a0a1425c8d1f099236bc1c28d2709760212159c5cd018211e416782b3084a037c12c802f0d0a1a5c011812b00aa14d42508d3a8d8328c467b442585661734212802f02e510961678b3d1a3e173426d82b3084a031c060847908d61194237845d00a2334467b814d09ee1b6c63f86fb0056224469144bb8b36165c69f87211a6510962e684790d421a941678d3f0566173406084db09a22cf423c825508de117412986db0db212ec0528a391a7e347c06084d1194a26fc21287071a6e0bb425c86a70d7a349c2868b6d11ed12ee6528d1f04aa0944237845d0d82438c0b286a71a6e0c3c69382ed0a7614345c28b8316fe270453584bb0f9e18bc1a54b3d8566173423c89e381823c023b0c255049e19ec34286970d420f2c35785348567173416782bf09d2095412782b3018e136c57786db19ee1d8461089e30cf62cf237dc6850df61ca466d4b3d88d61194237845d18fe348c65286c308da28c60a68cd093c7119423780c108f21a14235845d055a348c37d8cdb1a8a1ca4350869304aa1a5c12990e30d4a05943538d371a7e133469387cd097a2cf44f1806f146125b612a824f12d930861678c568ec3315c0a984e9005203042358255049e1194237845d18fe11b4652867b0236015c08f8d1f19a20b9440646fb8d0a11741fb911f21961c9c3d783550df61d825bec14d248d2bae0a6815302aa33642118ce295cb11e4232845d137e30843d4842514e60fe22e6c6970d1a426a255c71f15d51286351846508ba31c45da83f886930fdc63742b384b2093c06f82b3055e0b3c12a86db0db20d2401c84a10bb219ec02b852308de11ac15686970d26133427f86850d9e1b4c115869b16fa17142c0846b08ca11bc22e8d2719ee34fc6a2910b1a6512861a4825915ca037c12c84ab08f21a4c342846b0d2e11bc35085cd231a1e9c25045cd8d261a1423584650d2e11bc22e83f909ce1c74250c7030a6e14d403084a1055a1b42255c47908ca117425583c1221e0fe2255c6850d2e12ac35585348693096412780df04aa119422e81190b9a0fe41a490bd15cb1a1434b86a70d4614d237cc15115c90d2634982510d1a094c38e83490e5235d22e6c0df07ee173438c87252209173612c86850d2e117485e87ad0df2173435885348ec31d842e64b7b997211b45bd4d61806e0de456946d38d2611ac34b86d2930301d44c04c838076011462c453b84aa093c29d46d38d4e1a9426686d2960f11e45834aef85c2320a254c14f095126f634982510d1a094c569818106f2164229dcaef0a7626f408189a48a770954127853a9907320c27b8d2c99071a5c34684cf2135234e469856a978f017c6b04b07809e2f1a1aec71d160d0a3e147835d1906098a6dbc6610b8109de34d827706a12d866db80a492ab0e8c5b089549eef19743aa4bab8d662eaa7b7c0bf0245345614083250505244649789108bcb17842f2857c9907003c00982810d360d4254cc723153120a614981b08c77176c31d8698847b10f40e7823c8cf301440e446718a9a18fe27e863f0dbd17fe1f68c8288a311447bc8d15205d114622890390bfa3dea228c5f90bee3e02225c7ff105217fa0ebc67908a2112c33886e903ad3db638886a30d9d3dae05d80229e8b0c9404e4f11805e18f2783c02f01393c0601788c29deb00c41304cd78e361cf22afc43b19ad0cce2af83329de30114777925a98331c741b48c18926b10f449a4eef808a42e2776c6b5052108168b88204843b02ec5f0869912b608725afc3cd16bd3ba60aa90fc983f1c7434e8021003641d2386c039001e1c325cdc3cd183e2e6c88f4e9b8f86444c3d7865d0c62184274bc84111f31f3447c4e93872a0d7c1a8430986124192608c3ad00ba0a02475c58f18221c6c2be894f0cb223ac2e24e7f84ca09841ab828520b918f60bf81850c7a088272bc71d06a53956318865d0d311ec6058814d0f610d6e181835a99db33b47ae8f550bee3d4a676d16d0bfa17ec7e04bc1812633b43348bc11a7938ee7eb8f570bfa3f0a6a0c3911a81222e23c888b010538e68bc85349c0b03041f882fb0579380670090051eca17f47fb4e019c0217ec2fb8f629c0349847b64df58e52058c2bf4aff94ca2bfa6c7c0c1057136361b4825e9af331b42d983a5041e05e40e648f98f3624c447c4cdb99b60b026b4c02d11850c661c8815f00ba0e5c68083189acb1c8c1d186b30edd23760af88dc9523017c5484d59884646041dc4d4d917220cc4204d0187260f5c0e44cdb8c2618cc6aa4c218d461c22146c28d1841330e08c9147023929c63948a70992b1c8c1aa46438c86088218cc69b0631319e3218b6b0441312602e83a104f50cce1998144984f0fc41fb84e698430b141788d8e983331dc1a94c118e3615fa5ebc33f10fe41bc1224ba58e222e7e37086dd083a18ec2394b2b8d3613942bf85810c722bfe2ed8afe91d723ac39d43e9815e0fa258ac3cd07a61ce2550c89722722a82572c5fb248d213e055921c905744a44154467854e30821c1c35708cd07ee0fd83828f33088c0854383909e))) (q (ReplayFast.packedGroup 6 0x9c46af46db84a6093c0b2815f0d26124434281f10ac216f40e58051002e27541be86c318b231ac2ca8b17115e22cc86790df025a415c8938c6e83e305940af824f04a61d041d28723039a19e41aa859307ee07c445790cf0db6315450f812d18dd1b6e12781651af2083c36d836b1b591b6e127816504a60e940e6859302be1c8c1aa83f703e222bc86788b3141a015c2128fec8da70954128802721ed109612a825102aa04b46648d35004e326c3488d4283e31a143468165049e35e40af83a50e460d541fb861304a607342c98a0d00ae00e43618497128e13fc12c86d282cb05940ac898f02b226a40b286db18b610946b3804103e203043428255049e119434b845d00522eb4063860d13d21fa41fc837d20c20af415d82e50566415c53584e2975b05945d649a982ca26a467f81551ade2eb60738d769353052c0b284251ace1b6c62d81f101821a1412a824f08ca1a5c22e89a91ade18341fc82bd057612f417282b309c613fc4f4837d11ee29ae6a3867b05fe14d24f4c24f04a2094c0e681c90ada44824d4c14b0ac205944c7cd371ac2348a212c1650c2e35bc4c789e902ca094c127805f084a072c2dd8d7b03e226a428d81c906fa129c2c980c108f2008c0128d730db6316c2ec8cad00761fa4487833d1afe46346bb49e982ca07c42ec8cad016233fa4d4c1650c2e35bc0f880c1224a031c2f786db18b61764656803b00be093c1298029084a072c2c99063131f055467f486ba0ae0134435442f809a10bc312498b81ba35ba0f8c16503e2321405c90a115d910960b2818b175d07c60b2818b175e059412a824f03e232b433d8bcb205d07c607d81f10bde05946b580af0d0a093c34b868d04a6184430a86171ace14bc283898b1ae6109426c81cd039622e41be805d20c242dc6a3498b82ca185c6b385ef08d6093c22e8253084a07340e5805d1a8e0ec453587d70d56262a0f8c1651ad60954127825319fe263c6a3805d0cf6072c656859303e2185c6b785f9112e232485884bb1ae60bfc2a184ff19d112ee2848ce883e3093c0b2898f1a8e017412a867b195a33fc6b586850d2e359c297850703e2049462d802f097617324c7c16519fe35ac342824f0d2e094c1338bcb1ace40bc656852f0a0e07c40928c5b00a219e40e5837d0b262eb20f8c255049e09444c789a903e227a2817c68504aa093c34b80bd12da07a480bc3050a59404e0229062a00b1a8c8654ffb96462d140818aba9fef00c468f4cc5998a16546584ff5868a2b4a7f6ccc719ed3fae6638d1e9eff095412789cd16ce03f456b4f07a1b6416a6d7c0fd02022bda5f0ccc71a651b5e12a82530dad11c602b8255049e07a4238811a94d7031c2f7850709b229ac45c4b6d998e3292212c59302ca185c2124aef80662bb612a825117c2270657780f08db705944868d228daf02746d785cc8da72db46a745cd84aa094c4e041658dae05942e68f7f0f1e15cc7c045cd82ca1b5c0b0824f04a2094c36d81650dae0584127825104a6173402e86d7066a11ac22e83b10c831a9404545cd8b9a07320b2c6d702c211ec19a846b049e1194237845d04a6037c1fc8725144e16cc5768f071fd63dfc1d881c9002e1a840b286a30f5a0c3c15c80e715a619043694feb8dae3fa63928f8188f6453a783c6d702c20cd42358255049e117412980510cf20ec414e8f0695db1b5c0b0833508d60954127845d04a6015c33d8aec89771a4c12a869704a612ec2664a3988de11743508a390579134e283888720f6134a7bfc6d702c20cd4235824f08ba094c007878f039216cc1d84805900a0422486c25504a6014401888428daf243419a86d700421a946bad15d12b11b5e36b83351a6d35660ab914d21fa17bc44291c101bd31fe28290fa921b356424883350d261a1412782530b7a07340ac8d748daf0cd44ac8d5909221a4c342824f04a6243436b8d7513a91b5e19a8959121a093c1298f7f03920eb419a8959121a3dfc3bd86a50e323564248869308d61a5c23790bd231a005436b84cd0da2358415646d78d0a1a3430880df07c2094c12781cb0b2607241be8d5918fe2cf436b90ba9eff1a944ac801b231924366ac8491066a24347bf86a524453dfe349868508d6093c22e82530b7a0ec40e64d758d261a14235824f08ba094c2de83b100ba072a6accd59066a05646ba8bcb0d6a11dc19a918d12b135d60ac8d591ac2349a6acc33502b234da07cc0f9068134de349868d0b2209441298181006e44124acc68512b131fe028824f04a619e40e5837d075a164c2dd8d531b0e2eb60178b3d84aa094c04e809f050a12e40424a2d80a2072a50fcc6b0b6631822d2c6850d1a1692506c24f04a62cf20cec24f04a6067450f8a0d034e28b20cec19d175a065c56b419d833a06545784c218b2e166c6d84b7f80c22dfa5c2c2930d5209f25bfc6b522352dee40a87e880d70e141c58d7a80cf0954129806b00ce25f25b6c50719512cf61d281c894631a14346845d1462037a57ec3851af511c6172847094d70134127825320de418424e90570b26493a518cd590c212706028809e8daf353c6a985f919f5150e12a824f0a862bf2369c7c30dae1b4a37dc09f1b5e027236dc1cb0b9b15b40c044bb853a0272236c46b08ca11bc22e8b7a884b26746b342b389d20b3c2e682b301ba10940b08d32884b) (q (ReplayFast.packedGroup 6 0x32c06f83e107ee0ebc62d8c55070a0d0c429816518be176462e859714a105960a88343110a434c05a85f9112e3f7c0cb8a24819717bc6308255049e19ec62c80c918a61a1423584650d1a11bc22e8c550c22176462e8c0d01960f841fb90ff18b5032e0648c530bb231742cb8255049e19ec62c80c70bde054402482bd05760b9406584ff0236006407e8f0704e103f60648c5306fa0e2c1c28c6b192a316a065c0c918a6012412a824f04a2094c41788751356280c01280cb0da6312a064c16505d2109402280fd019212e400880bd0b9a313a0b2c0c909720d24129824f02ca057c21280390396164c174804d008a03f462a8c4f18ba25b428e861709fe317c45d8c60884b03f40b2815f0d0a093c3468253084a0e946bc8a0d0e462f1c0e6867906aa318400b805718ba164c62a83f702aa313c3098c6f0bf643ac27f850708e110960b2842507ee037c25385a50dae1b0c06385ef01fa05940af8685049e1a341298017018202e405e81cb18be18446258c4f0b26185c62e84eb09a51b5e342868d08f211ec30846c382ca1b0c0af911f08de11740118057061e40140b245a585d203f421284a702ca31541fb889906fa037c06387270d8611740128011002a447c172827110d23ba46308617102640bc51c4425819212e4212878f0b9a1692369c25504a22702212c42500a216960b280fd0db511c68928c5e884b164c07e80c9097210941a48c6a884b093c129816502be0724238842506fa1a1422e84e705d2169443982708b4b03f40b2886921a6129c62a8c6f025a318429dc47b0e52438a253c0c909720d22238c24f04a605940af81c906fa03f406484b908e2219c48a833d069231ba238c24f04a605940af81c906fa0ba407e80c90972095413790b704e20a1417280a5189e02f408c442581fa032425c8c63069300bc2e642e982ca1b0c07e8c59019212e47fb85cc81fb03f4127825302ca057c02f81c90c2e11dc342868d0d4e432c309847101bd0b8e6638d2681fb032407e84bd1a4d032606481c781722bba064c165198e03246938165198e071c63e41f196f601ea0e3c1c703e2009c0b282e301f6260c01d8cc704a6093c0b2815f00be072c2c986171a66055483185ef0bf6037c1fb8d4285c73fb40b241c782ca331c06481c71a4e017c23b816502be02f4253802283e3095412881f10d220b8c0168c5683e303240f88c5d02ca1a4c342815f00a22834129824f039616f4394847b0dad07c606482e902ca057c12782530c2e017c0e5859303e200442538983084a2f940b286c318aa3184641815520c617bc2fd834901bd129e008824f04a605940af805f0392072c30b847712da129c2ec85a508e30d343504425989e00c465241f183e205940af805f08ee008c05e80a902e6094c12781cb0b26185c3618c5518c2316462f8c4f02aa17e480942e9804a03f469381f118ad0b8e05c8aec83e313242e640fd998e0592064c25303e21a4c342824f02ca057c064837d13aa29c4663836b1a7503260b286c31fd605940af824f04a603242c981cb00ae071c369804102ca1094064859301fa22cc24c850704a6093c0af81cb002e07343c784ff02ca057c6638ad3068a0aec69682b309c503f6129824f02ca057c0e58017039a1e3c342868d21be415c172911f17c21d5430a8ff5137d0326369806509221a4c34b89471166437c82b80c905c6133412a824f13b603f457842e388e2071e5b68164819311c40b28b6d0d26124434281f10b7a251c45990df20ae0b94369808508e2010403282e902ca057c12a824f04a21a5c05880c9038e133429d82e302e6009485087f9024a26340f589a481930a14369806509221a4c34b84cd01911b4e21281f1092205940af86c30d26093c34b82530e1a11ec39488fb0da6073433c859318b2251c45990df20ae0b942668f7e91f712440f884250e1a05940af86c3049e094c47d8c4f18b2015c884847091f711ec0178253049e05940af80510396164c361812b167a32a2386c16502be1a4c342824f04a616f45168c608da705940af824f04a61b4c2c981cb00a21b6e6638c568da7011c0b286c302be126c45990df0da6005c007805118b2415c1728ff505791b4e36986d7805e1b5a369c1650d8631641e190e318c50ba61748c55121a33da174c165084a342c394847b0d8633ec026815f049e094c36986db0b2607340e5843106fa015c2c18ca10e1a21a488082e9093213fc2838d071aaa13a4247470d82ca1b0c67d90b711f51b6e36d81650d8633ec2388ca1084a342c394847b078623ea36dc1650d8633ec2388ca1009a126c36d88b321be22b489488a9103e1b4c2128d0b02be093c129837d0392108c8798c7b024a01ec1348cf7021213fc283850d0e1a341c68782af135111c60b2815f049e094c02b80bd08e11b6e0b286c319f6057c127825301521b6c650805708e311c41be81c88db703ec059898321aa341a212c1651fda094c127816502be1a4c248868503e215842de81cb00ae00e44ea837d0d86055436d84250b2a33146af80b1131e1fa48bd906109fe141c28690571b4636f417289a995ca09624c7c25504a2009c64b86911a7d109636d815504a6093c0b2815f0d26124434281f10ac216f40e580570072005c4ea837d0d86126c45788b3219e245486f84250e4e0fdc88f887d05ca) (ReplayFast.packedGroup 6 0xe3a0c8c47104aa093c12882530342064450786fb92f6033c4fd46db8bde2df2369c4710056032c1c783e50bde2df45b646178b32418a2e6c255049e094455f8a3f019e266a2d2ccc718f914b62388255049e094c4d3818d12fd032e1f0838f198e1a1434680df0b9a1854296842306fa031c6aa89bf05ca185c065847119ee05342d286c321fa21a468f90571a4d1b0e23880490096352a30bc5cd0e5211ec3b040cb88de11742ec80ca8b9b037c3428d848b4b00ac63e442f84aa094407ac2d501e90666238824f04a606621e5c471049e094c0d18ad9031a28820d1c471049e094c0cf818f141d06660cc81a3141d0ebe4158444871f117423283f90d0a1a3406f8615137e0b946aa84ff018e11c412a824f04a60e3c67f814d075e00ac0468cad0cf617646a38d6722f610bc25c84bd050a029462d43af8a5a32121c7c45d08ca0fe4342868d01be18544df82e50ff6355427f80c70bde256423880c908d6173438d85a5071e0f2c1d790d518f61b0c64083e70c2e0e142458ba087971c6c3428255049e1a5c33d82ff079614d21c7c2e50d0a1a5c237845d0056185c85e86fd071e14d230bc471029e0954127867b101a0b3c68f45a588e2053c6aa84ff04aa093c68d90d5193600ac04685a48b9b117423283f90d0a1a3406f86151aaa173430b46c388e231ec9188c728c2f435464945cd88e2053c22e846507f21a1434680df0c2a26fc17284ff018e0954127802b1a26372404683e719822b2433d8d5a8b4b332433d880d1ac514b612a82510a590ab61568cf68a5b02ec877447188e203240ae80dd19c5134e17f82b8894f011c87e4471819233ac6b08cd080d302f423b806886930dac39e42198d260944346825304320622156c03515d9019e05e8066843316440ae8ad283df1c7c3b541ed80ce11bc22e911f0432059623b90ca8197146c187406d82a20534685406780da01a4033918d02ca032c35087271aed019e033804f00da01a40f6416580ce013c036834900d2032434986850e4a26c40b286a50026171469240cb80ce013c0368069019607b634d802f02cb095412986fa819701b4034918d066a019c027869304aa1a341298591005e210c8ea406d84a6019c12a804f099200bc04f406784aa093c33d80c90196019c23b805b0bb2046417286a7231a33ac0368165070a053c01f90af04e20f8443480df018e10020b2c4770d4e463406480ed1aee0fdc518406d8d4e11dc064806d1a8e0fdc8878a3080db353c0648cd5007a11dc353825504a2347c34880ed1902357c4d880af0712354c2cc80271ab101ae358876c80cf01a4076806680d311e400d834880cf032c033804104aa093c33d80c90d261a142e2806910d2221448b806d02ca07b40358d470712357a0f6c255049e19ec235845d01920edc0f64165808201b412a824f0cf611ac22e80c9076e1e2c0b281ed8e4e0fdc4a5416584aa093c33d846b08ba03241db804101f609440b283e1057a186417282711a8e357c6ab814f0b361d4419f8add14ea1f3c1fd81ef04610596235845d01920edc0b28b931af50596020825504a6166c5ca89cf1446351c037826e80db0954127867b019233bc66a806d20ae0b9488f82bd19b20f84666815320a901b60648255049e19ec235845d076e0594238872707ee109466680df06aa2bac67185ef0032429c875406984aa093c33d846b08ba03241db80cb008244040368165093a126c27f811b003201a423880c58e4e0fdc1aa4069808211ac12a824f04a211bc12989ab140601a40388073142228540cf82ad21fa1a4406281ed18f50596235845d01920edc0b2842508e2166c57e8d5e88e303246778cd5070e3362212c3f7084501b68808255049e19ec235845d01920edc212806d01fa0534575815307ee3362212c04104aa094c4e78a2300e2126a036d10104aa093c33d846b08ba03241db80410d0a059407e806d093213fc08d8905018e00a487e41658192445c6108ce281fb0324666859b1a2d01b60208255049e0944129806d12fa27f4504806903da43f2036c04104aa093c128806d00e243f44c481ed1341019e0658255049e19ec064868508d611746a58cdd00920b8c1d78d67029e0e1407e80df07c2340c0b28d91172a42bc43f888505ca418408c826f120a019c3d58d8682cb032466e8d4b070a053c212816517d5109605a8d8305d311e407641658192100466e40fd8192337406582e31ace053c06380fd080221a207ec6d7018e032466e8255049e19ec6a582e31ace0e140a7846b08ba0ebc02480ed1b2203f4137888500ce43f207ed0ab12e5032e12a824f0cf631640658c5502ca0fdc88f816301be03f42f7860d18be0ba42128c5c82cb0324629824f0196315412a867b18b20124342846b0d2e11741d78c5b070a05942f7860d18be0ba462e8425023e13fc2968471093a22b4858908488e3032462985930b36192c635442584aa093c33d8c5905ca0c1482b8c6310d2141454043498d0a095412786970236405c08c42e98192314c0248255049e016c08d811909fe0b941389133210905960648c5304aa093c33d8c5918b60e140658c55029a012406f83e1068621fc837906102ca317402d891f0231059612a824f20ae0b9408c811f003213fc40d8a26819703246298255049e19ec62c804908d611741298c6102a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29414288ef19fe1ca487191ca81eb033c23c84710b2e03f468586a5045d03c663d802b1a06033c238910301a6165c07e8d0b0d4a19d2069c4710096031c42c814f1fda33fa033c069019e136c06f868504aa093c34b80d30a6a19ec03340d380d2033c26d80df08f20acc34690e30e221284068c1b30dbd019e681847101921a4c342846b08ca1174291806701e1031e067847101921a4c342846b04aa093c232845d0152031c06f80d101a6260c2ec91251a06148c033867b01e3343c1fc8d1b0a623b9c2e28d17076e03f43e68a3481a7034405482ac81a302b406380df019e01a415986930d0a119434b845d01a2260c03385a507f10346019821c819f01a43468697038e13f2065c0cb08e10336394858f069101a60348025005600a40668c7d1b86312a066c25504a202e4078406d88e201b43fc88cf08ba1194235846f16e20944129914d0aca33fc2c18d1306d60622034c069019a11c4342869707ca03046aa80670bde031c30684ff019e32e4650813101ba32b439383f703da447c1aa853519620b9417f837d0b2e20bc65440cf88e201b4060846b08ca11bc22e8043019e1fe45b888b301a2305468140d188ba1194235846f16e20374060847103da33fc0fd8cfb1a5234da067cb7d024e0232066c25504a2033c06680f518f503360678471019203340a786c119fd0336067806900ce341c275818d0186033415f80d3032633da066c47100d2019c650804309d60344066819519ee331c01b91b719fe08641ab88f4831b02bc68340d181a21732066c25104a6280412a8253143603344bf40cf80d206340cc8d3b08e20534067818d00d2066406990e9110a00dc0d1818f1379068e01b821906ae331c00e815d05762c244c540d3859e34ea068c255049e09440688a45019a269a068c255049e094406980d1130d06660cc8129059e34b20ccc71900ce030c238814d09d604a415f81930f861b740cc858f1362066e35b87368333019c23886850d1a184406f83e107ee34cc09885f916fa32b20c9cd61154a057406e846d18c1063e23d87251a7609ac350819304c106360c780cf08e20534034825504a2019c0c68691191231cc4c18b7d21fa17bc2fc888501be322c1fb847b190a2e540cc418f819e01a41f0818f04aa094407a90a308e2053406f80c70fd2418436b825504a21a44640895705ca25cc0ccc0ed192d063e0338471029a0f8406f86850d1a184439286d70bde0954128818d0d22333c6448c73189649948a18c8e831b095412880f52145033e0348067019d04de018880e819f11c4021803d009232a46278ccf1949032e01e8043189d01a6034838f085e1692034c18f00d202bc88340698d0a1a340c786150056032c1c7847104aa093c09b80690cf6033c6838d1b19f613ac024818d0bee342c3948cf71a260b3c6c686a103271aec37040cf831e0e3c065813704aa093c33d86850d1a18540158471029a033c0c981990336068c5028db4834717f40c6419b8d0a1a3430a847104a601246a98e011542066c519419984aa093c33d8471019211ac22e81630e5216040d180490d8606646b185af0bfa0edc5d841a388e202f412a824f005611ac232846f08ba297c460818d09aa17f427f8d451b92046c0cbc2cf06d2003c1324193871e032c0c786850d1a185409b8255049e19ec06784710056369c6a78049032e064c6cc419788e2053412782530bf6418c57c81971465033e238814d0056095412984eb1b4e353c024844522ca064c6cc85fb20c6082410580cf032e261209bc6850d1a1854015813709d6341c65a81a30327039c6cf41378d0a1a3430a802b08e211ac232846f08ba04dc03681931a0e346c6508b710bee010c0c6419384a6068c65a8cc9032617f451941a388e2068c6cc85431b69068e2388b7d0df217e46d3419388e232d465c8aa10336281209bc6850d1a1854015847104aa093c12981630e5216046fa85930b06064c6218da71a0e32d40a6822516fa33f491a8a0f134e17d42f988a7077a123c2eb813683271a14346861502c61ca42c0859308f6037c0158471049e094c0d182e3079632842fe8af91466064c0c643cb8056030c238846504a6150c2cf83cb0a5a0d14092863d005e31522cfc5c7225e340a0c6c471049e094c26b8af9146623040c687f88a8717f45be42e3805611c46648d1b029a171c8978d9483471a14346861508e2093c34b845d0a6214cc0d18cc91b82346c284822515ed068e064846f08ba068c18790c50d41068e0d18ca1197a17f46028c030dde2de20d1c255049e150c2cf85fd1b5e2ddc68741a18b2e418a0c7c38f034206440d186c50e52063a0d1c6850d1a184c1f24191817e419a0c7c1a11aaa13fc1c7845d0d0a14c40c785d90d8611c40a68163226222cc0c88d4b093212f462c802f160d06466aa84ff08e205348748869226222cc0d0838f03222a2405f8255049e046402784710bb20b8c1758499097a3b9c6354191805602b4238814d088a45941c781a10bb2032c1f285ef0416069c43a82e2831f1764361802b08e2340c67d83e51aaa031c27f819110d21b4c1be838b1a2e063c43a8593033f1a943b7418f88e20954127825104a6067c0c786fb03451b4e2ec8d03017e032412a824f04e20b9408c804f220645ec360ccc70d81064688090fd032212720d0c6d31fda) (q (ReplayFast.packedGroup 6 0x45ca4c1c0b31a21041e055803b024a041c3f448fb8e4e23ea4bfc22312fb164c0e9433b817e0cea4bdc013001e25b635885af12b716043dfc57d232e44f432d863120e2068a097c12f0f7d11b6206846c92b3196c2a681a292970c94234845b04a5248e0a887e888bb11748a7492181760e3a48fc6a52411243624290fa84971aac12549058a0e30a247dc3f7068f0d4c1a3835490170bac4058b9491b3162c2d147eb816208942cb87ea8227044c56848c58a1213ac8d44347879a26fc3fd8da900fd0d161a28347158922660af839f07e20d3a195c0370596098c132832b033921ce35a8c0090c300dc5c6485d859e36fc421c2bb057209946be83250e9520be1be8dfe90570144490482581820e3a40dc2f10339204e5f38180901f465c89e81c6900b296491e47bb82aa02b401388068ec31c6c2c7857c8d331d5424b8df48caf0bac2cd88af122a469a2ebc15111b1151e1a781b30575143e1d08d3c8853193c3b0424b8fae1c0a04cc24b0c520262144c54700e60a220ddc65702061bbc0dd417582ea040c2168698846714f43768175118a143a0ecc4290caa08ca038c071077a175c0ec47ab8cb614ca3cfc3f9086a0ae23cbc44309cd1a4e3e2869288a711dc350444f8866093a226c41303390c5600d80210cd219840e5406780ce0d720edc44d089e114c18a81da8f1f00ac05789228edf1a7436786cb064a0f740ce469587f210d45b545278e36163c3f14133881604ca266c2490c5e1a5413944b7899a149c25b41b58caa06d22f5c3df0bd644fa2aac6390aaa068a3b4c55903251d863a487d083eb1a843cf81f48e97103421a819c89a31aa41d0871d09a21a8239ec15702aa3dc2386c2ff057a1abc4ba843304111bfe38887008dfb0d5c3cb46fb8716166c0d546e582aa418a36bc0ad22691b4e014802b1ba9045e05e8235022e0af469083f888d711d489b85b100be11ac28e85190af6299423246c598822e52361c50d05da2012161ce131c320b0c703454f8bce153c0d146c1870e3c5234cd1f304651a5e2b6873c8ccb19942de45159e4e3cc42ca8f2a848314540d1423d847a0902349c7110db91a4626488888683055c1a0468d804e3bba342c14d19f918ee32d84b68c1b1ad42b7913d0cb6068a06dc01d002207740bf80db08363c42304c04512e6089489645f580be2fba0f6c6a70fca16c40f6859e83df0eb42dd81ee8be714044ae870483df1ac42b7854900c20a0c60086c903de1bfc3b445d98a12353426c45cd883205ca2e0c15903ba072a14cc295053206722d2c71f2275167e2be8c070b0115ce02a8477005a04dc153816723ba159626480550141157623083d50c7914d625e911c8a63055c05985071a7114b62f7857a89eb42cc31244db802a1a8226ac40d0339019e0338c1889a3019c60f435b80ce0d6a250c0670c75125e0338afe88eb019c595447180ce2e6a237c0671ca911b60338b5e88d7019c548446580ce38e215ac067056911760338a4a885f019c8af441980ce2fb21e5c067218d0e3e0338a2886b3019c4ad434980ce284a16dc06705b50b8e033835885af019c16b42d980ce1062159c06705b10ab6033874a84eb019c2ae426b80ce32ea12ac06718ed094e0338cf084a3019c412424f80ce339a10ec0671b35086603387ba8413019c615407f80ce01fa0f6c0670c11071e033919a8367019c42e41a380ce1a620cec06708e9043e2fb810e83330e9464a4195817e2a1a0c9c0e922b5063e848872d05c209d4372418d8166141c07ec04710c230a207ac6b3221d037e3fc88c10a0e1362069c7f91166125a067d0fd110a2e52065c5072351032600b809e818f14144eb406d8bee135a034c4ff09e9019e067847900d2119422e80670d4e01b435080c70e4a1ca41fc80df09b615cc25740c780da019c35380cf0bb201a415980c90d261a14235846f08ba031c06580f50a6e17046708501096a0c3c00b82b8819734ec063c0670d4e033c23c918d176a2562036c4b9019e01a427b806d09d211c407e814d018e019c2ec84c901961fe4453848f0b061a9c23c825104a606240c6826b0d4246341b580d2831b09441298cb703020574077898a81fb344c03482b3236e33da069c71b12b1019e03482b3031a2e240c680cf00d213dc0698c8700ce0a1407a829301fa36420c6c0d31a4d03f6238814d0d86352c874838b24b5034e067806909ee11c4033814d018e0acc12a8253009601b43fc87e91166418406980f5026e03f425c80a5050a0a7469f8d1f0716430a07ec4710096091469f40f18b262162069c0cf00d213dc063806700da11e407880fd04261a5c34984cd08e2053406486850b8a448c06940fd81e234ea07ac0cf08f203f2078c0c700ce033c03484f700da11e407880f501fb1a94350910f0e4235d207ac6970d261334238804b029a1fa483087f911660324342846b04aa093c2e2853701a6338425e8c5918d625cc1c5859b05d60b9491a84ff023e313a078c069056646da069c47100961fe445388b300d213a4064846b08ba0914247819d080a160c1d984311b6101b603482b3004a00ac0148c7d101e312a033c0cf0182033c03484f718f600ac03384711a06012c06391250bde03c426880f500da034c6678cf681a7033c03484f718f600ac0638479056611c412a846f08ba094c67d80d30972) (ReplayFast.packedGroup 6 0x68c322865d0f5e0b9c18f8427034e13f406182db01d20fcc08f81af16822ad45908b511b9e0a240ba41af8fa206bc531874914ad1f465ad8749165d1ade7b687c30dba44342e4871904521cdc1ec81290562444c8fc84390d021ada2e4c7191441155e3e186dd14461c6411687af0562155c5dc8c78868b0d14562843307610c7e21a807e85130e240a78e7c83770c7c14441a78b922d245948ab3034e06ea2e4c4cd0fa225244a684a310ae28945a98b2f15763fec5a281a703b113365aa8b5b168e2d6453185c90fde14f426641bb969e2acc58f81bb167d28ae2e487fe9453173c2664a258c4e1ee23ffc7ef0c4e1ffa511c7190f8608a439b83d90252007c51147ff8ffe128c3dc4a23882a0b240ce83f50f5e110c15e4a218cfa18cc8fc47dd834e05d2221c44300fd1ade16d84fc85130eec13482888aaf0ac43199152833718cc32c81a2825304a43e186df0aae1c6439b819b221a1c443c191f90c66068a0cdc19b003e1f0c36f87190e6e08a41ec871509aa19743d7874b0571135615891130fba13520cdc7190d421f0c36f87190335196e35b86a08c0b196c3028511034512be35885af095d287e0b183a5033216cc0b6819f8e52067a50dc42508e2293250ac4770e461ac43504a1380be44f2508c4bd128d0ea60aa85f924c90e661d483990339283e1b08365033906261b58e570b1e039c0c48a590c6e2f32304c2ed0c11283651e8b948c2f054430b4a098162466233ac6b10ce9280e3908580940302ec01a872d02d62cc439949fd808212f42828bb693f7160c85649e993f611ec79584771e4e11e4794869f002a27a4792815713aa3cbc789909104ca254c5818e5b056637e405784eb008212f442c8c7f0b26145479687e1123d27ee4fd8f2e93ab00a40158df913aa396a4fdc3791e2527a679780150042019c78949db87ea06724ecc379215927566dd8f12823b0c1405e82b90ed204724e7c05b1701270602780b70272330a4dec47700c203bc01149ab8e4e0fdc88f801d06a526a61c3826e934b166c1c583c2934314345f482ed10ca1d1c379499b83ba0322220c11b0882047242ac47b10a926062ca90ea8193004406441bb885a06ea037c31300de2e5a327c64d0c9e2d1a213cb190856109c5924921924226044ec492180e601bc51548b582c2017439483a1116a0d4232fc00f0022196c32f812285631c6415844658b761ac4390846518d920060a88800916b1e8c21146ff8d461bfa122c04b0489212e3b58767087249623d1cd15050642643a545ff86c617fa34bc71b0f461a5a409c69b0e7516a62d485b903451d8628984e28cf312d46db84b288cb017c89e87e502c207b439a81a502de2ccc30084648a93077433c42418a4a09020e1c05f0d6a070c2a4456780be43c2089c5530225105e1b5820e880b16542b3437b8b2622c2170c36b2169081639182e106ce45fa085c10b002e0094217820485c309541a842c386d62a62102c10b040702e4369410b85c200a41618025080a11ec01180591bce01746fb82051c0e042c0bd899b1c2a080c70989a11c3e1c843f185930d66204a102c02505c21b4c08580290586101423d802300b2105c02e8df70406384c1ab899b1c2a0014000876106f60f641ea82051c3e0e245eb84b919bd081601482e10586009408586d3080a11ec0118059082e080c02e876106f60f647098de71bee08144cd8e150d661c843b585931c0e204e014884b136238823b0c58f10261d82202c2e1005200944cd8e15000a000c70c88b5080a37da45ac2e100520b0c012805d004611e445a8e16840b0b8401482c3004a081402e802308f211ec70b8e19116b06a4703420582160f341be82e10052080c70982c3004a1b4c6fb88b51c3211ec0118059040a105c1bd420585c200a416180250216080c7098df7116a386423d802300b2379c00280030002163c3b080e70b262f9c2f78e07030208941068205035922d601481311c0d080e085802905c20dac70e410b80520b8416180251336385400280030406385c23c802300ba37dc08584051c31042e1708029004a266c70a810b1532387c16182031c2e11e4011805d1bee166c6328de714e20df470382251349080e17080291c0e0b840148025133638540858a991c3e0b0c00281a91c3211ec3948a7100462a141be80591bee379c2cd82250a0e224a085c02905c20b0c0128e070216008c23c847b1c2e38640d4c48b091a20c2085c2e10052381c70982c300ba37dc0988e190216164c3b08e1c82170b840148e131c0e01746fb81311c3201646f3822505860094369899b1c2a00140018001109638844908e170a0e221c45688af2252459441c810b03520b940ea817f041a22d4101484b805204c470c89a11c3e1c8411282c3000a000c1f3884b041617bc2fe85810afe125c70b484b8002212c4d3d06f090a126a4d2c005000200a46fb81ad107222bc70a86d31126221c27f8bd31c2d268601481311c32089416180050002166c1c48d89112645bc283887f1c2e2e541c783e71c41266e23b806100460b0e0ad815d0585263e32c8614931b056c033482986f220a24c5c3790b1e1c6c39d85eb03090b86014802b05c23be46f045858a1a195a170c2e1004a16124c4c16300cd0bbe5e984f705c21ccc29182ef0dc1261e23d90e2851f0e4414749858d1e))) (q (ReplayFast.packedGroup 6 0x4e44e085f3886e04622edc259139231e404145d98c02068a2eac6b100c2174e54c83a30b9b1e8c1aa45c983760a94150819c88df178c23745c5816e0af44c9826a896f09343e4805b096d17061d68938888718c48388442896f1a0425b45878d3a17ca235c16108d5155e74d806e8aab012c6c4454d82ba23aa29ec14f10191356022884e825f1354097453981621822083c027020d145e05988268a2b013436145018166176227ac0490df5137634d85d4891302f424444d5831647b2269c14d246913360a88cca895b055450244a582aa306a1a4c9250691128e05a84dc893f007c421444f957a1c320f6c16103d9110e030860c885b11e4574442b82be3402214c0450f11109e0ab833e884311e45004415809247ea0c4c15d0311102e38b891e87e7057446c43bd80623bb21ddc42b08510d2e01086a0864f0ab42e6431d80a21702189c15b1d250c46351850086130164375429180620a420dac6af03690b9e1e7844e851314a44e7427582b617fa139c72112f509362f18554849318d4585419982be066211cc6a91a3908ce3578308845b1cc4335422982a63f7a0ecc14f17a9075e0ab8b9c838f053c56441bd8ed6198c3b341bb86ea1f1c14341b985e230b20dbc2ad0832008a03ad06f008201d44a341b5803200744ba82ff09a609fc50e844f057901d6830916f035601d458e41a7864e311418741438286027a0cdc6610cc61c020bac5e102e9064e7dd8fa1028b013427a4071823614ac0384143834617840a28143066209d20bac5db030104d628a81351fe6165c80141358b32166c7f741339e6a0e1c7a4412f9e0a0e1c78741298b0601ba07fc5ef210103a60a981571f1d02660158e7880e3145c0d1406f80de1c643e187371446196a037ca23045204a420a87190f861cdc1ec878b0dba44343c181330132069c03886a1088e438c35486bd068a01bc3d987af03ae08b422184a5034603a421085390326127c2e2856103160b9c09a819b0c5204bc11981750b0e234446b885b173212b45898bd103b203fc4fa41758cde173c57a8bfd02ea2dd2097c629049206d42058273077604bc49b866f0b9e216c4e68ad720fe2d9a0dac7ef081609cc49f8943173206dc25683130636271a0cdc1b504e624dc49f885b173212b411c4135849a0a245478997154e29bc0dd8a788203198c8fb406f94461c6487187c3221a064c03782b10cc647e2037c1930e321f0c39b822907b204a420a86dd0f06288c886813301320c7c07486a10d52438c1a286bd088e069c038878b033619643d482e70a7216f42e285610aea062c09a8311046606d43148101037206f42c388db11ae20d45cc84ad13ea2e440378a36837b174c2e78a2e8203047c08041b597f630945df89f303762e1a080c2490c5206d418e81c7121606f42c385cf16ea04044f041b596262ff44fa8b91187e10b407f85cf0fda06d2188c18b0c5e09cc49b893d127e216c41f8b99062212b411c85870cde173c4ef8b7320fe2bca11ccc09160a2ef411c89f0862310dc0edc2c9033904d60c5834b037210dc2d6819d01f60c4409a8a97154e2aa45468995153a281c32985cf00e6189c0ed41358e1e24044858903128a20742518135144a0ef411941359322248409a43bd955629e421586530dd21f4a1a5c11f049a0a241198997154e040453742898f7228943368a9d152629b40ba8a48849b24dc49f885b173212b454b8a77149e265411cc0ff03b1064e3e186dd0e32288c886813321c6064c277868123f21f8c30841938e321f0c39b81290dba1e0c511910d0266068c0c9860b2135064e3e186dd0e321cdc3c18a23221a04cc11483d90252068c16484d481d31564196819301d205140d1819d09fa08e4123c04f1edd0406376810106f23b12119cbf917762e0c4f681bb1839075e3d9865d0f5d071e29e870e834f1afc8c641338e32438c2e440998a9a25640e382b080e31c643e187370f06443436e8a23045204a420a83d90f16069c350844721c61aa435e83450b9208cc3d782b1063e0b9c0cd86590a7215642e2818b03ae06e421b819d062201c40998b4d16b62cec5978a6114321fb42e783bd168a194c04c4133944a04cc52e4071927a24fc4388b990e1e2ce450b89bb00e22cb2119c78b045a110c33181a30b8a14e42ac818b05ce075e0eb866d0466240c25187b9168a195455d4233846619544dc87e7168508ce55c885f1559075e0eb8a5b166a26e45a18b3f168a18bc2e7834a83af08cc0eb8b57164605d455d423395662c7c0ba8b4a83af075c51287ff126e173c42d8aaf163641fc4db41a794461c643e18737034e1af435041a78e321f0c39b8783221a1b747b685c9034e13bc0d181af8c1609620d3c7190f8608a439b83d9221a41ac7b683450dba04a43c58557035e14e42ac81a70886075c1198b41156a2cdc5a48b530caa0a22119c2330c9a19445584233848e28ac5a28b5716762c8c7fd84930465091e5948ab3163e2cfc3ee8b4a83af091c1268998834f06bc29c8f6d0aae1c643e182290e6e0f64886906b068a1b74094878b0f5e0c7c173842703ae193c0d387d10fde0fcc3a48a57164e28a459443f3899a2d3a0ebcb4116aa2cdc5a48b5316a2075c32982898b9e1ffa0d7cf6d0d9e155c35b87c30dba44342e4871904521cdc1ec906b068a1a9c3c181290f16) (q (ReplayFast.packedGroup 6 0xf840eb46539eb20374170462193623d522a2c5451eb1174e1428f6c8ae71c442b945c9808a1c022b9c7a70f424344586454588ee46320c2c2ff02ff2c343ae870481b7004405c81dd01b605fc0c28bcf056d14d60e48d81039d02167c3808510523d4a22ec6b3182208441078199052e194a21fd22f115d0da639185d286bb0a742648f6c865713fc5f9431f8b2a26ba147ca0f1cad09be1b38899065508ae17982bc83770b8c1f8870e828b14341768144810b02147a9895306f23e1a086c031054e152c2b986210aca043419940859f0e3d4c137828f1c163d8c38b808502ae1a943bd831f07c63de425e85350f4a3c242c9840b0ed610fc1cd81bb0b92067438a822a863f160c427426f9f0e09bc7b8428f810a3e241478f710e7a3d8c7058f53070e00fc41f428f9f0e09be7a9808501ba095601b8066810b02147c3419f806e0d9c12a416d8eaa10c4211819f0cba05b43eb8bc883ff0e8c3988422810b02142938f82810b3e0c0ff80850e4211747a941ff9ea602142a28f53106e3de47c4826f010a164c70589af115e24543a787710d520a4c36681ff19c109be7c38f53010a3e0c23d871b04de1acc149877b0da21ae4115426f9ea60df41378f71010a3e241c48f0900ba3b72137c0851f0629c42118f53051e2e1418f8d5c810b3d8c0428f86832f01348379061128e2a2c13740858fce1a947c488371ef2164c7a981971ee20e1c42184bd010a0a1443041978fce1a8c7a98f850b2620dc7bc8f8302c6065c1b4898906ba254c008803506fa31a470583c3097a3ad4042886b050a0b946c681190246154c8ad484f86f2253a421caa51c151f9e87c8f828a9b1f9c1b5802f0a991efe022921c842f1c6c0b0805f0f7e085a41bc8371f0520fe1678a7b002239fa41bc6a721f23e1a12aca7104aa0ee241aca71077210cc1db83cf07a2244a413c7210fb91dde82f85050eed1f661d68ae687831a944d883c10e3e1f0c3bd84550aae0a1c368871508da10341ea87670fb2067240ec3110dfe1dc444e47a3817a3aba3bfc7a306a11b2e46690628af716c40b0857a89971dfc26586ca8aff0e1c1c28f40847b08f40e544978e4215fc24b8a028ebb199c3ae47b38d5e0f22069c0b30a0e034a3b2c047181d18c6090863122a6074a237c6b10e421d9423787b28c87107c32145bb8b76074a407c463061d028e28980a288871ca40b18442901b058486447b38d621c8450187650032203a31cc6330c7215ea3d6c72902c60d1a270c7cd14190d6626080bf0bb213841ac844084a31ca412845ed806a15c2128c3470bda0fac1f8824f04a104063d981010f5918165ee8186888311040a48bb308b62e3a1f2cd550c0a0f923ffc6a713611d8635387131275187605f87608897187422547ef90a62e523f3c1dd03111f7e39a85b10d36468a08ac1570229110e35a857d0886160215ac6a7227a0ad425a47dd8d662b542d784430af91f4e2cb899c8fa300ac0148dd28ebb1d746d041a5830e06940c047c9805600a46e8479d8cba1bfa3adc355081a0d422ecc6070bb113ce27984ef03451bee1c5897316ba1d4228dc6fb1cd513760148e18834b0f5c4a8419b8a361a9c38286ff0e22066c0d28797120e1e7426e86dd002e13bc2798acd056b13140d141a58a361bfc23c82b5034a1d6c89742b58d4e146c37f8711033611e400b912509c644bc15a87530621066e28d819b0cba069400b91248b0f161c1ad878105560c5a2c3cb0d0fbe1f844ae8587033a0f747b6437586ea067228ac0ab024a145232ac36b1cad184e05f8191032a148c3198655046e184a3e3c38714cd1ee669a8cd28f13165444343019f523d4c7e081311e310bce179830100fe1d2c6cb4783816a02cc724413b833a09ac02780bd0276330a3b4c2f107d60672221c06108851d2602187008e6315b46b286eb02d91c3e1f580bd0e1b30b40ce469981821a62380c0b321f91bee0228e4a8dd70e8c539801b12e91ba63b18da5232d1b0e28380ea8d7b055c35bc59514a119be17691b322560202336c2250b2e06b2335c2230a91198e1be90ec8cb700b42b845cd8b9a0d42226c4350899195602b81228ca70f543a5465187ae01fa2f6c3cf07aa29c22bbc5dd0b7d0cc622d8330823f03040ca81910a4618641828c7905721da408f457585321fd22b8c4791ed515be1f883130339148678d8f5516fa3b0a27acd3d0d62268c2b744e5a26e1944272412f8082013470840a38a42068a04fc57701ba194c7aa80dd0d4a1aa48cf818b02c63d447a78f4d025e444406e919f0d463d5c3528f5b0d523d344d28eaf0b360064009814b003a440441d82eb048a26bc27a84ff0972381c0ea91250146027c2ba85710c02181c35f813d0bda068a329c0dd0aee1a94354865302ba3f3a329c0dd029605747db8f9d009a194c1c38a6721d20bdc739465381ba056c7d5464f83aa1e4a2bcc5db010613fc1f0880a8aef0374353864f003a006401086a10af215dc892913709ca12d428c84c50ca313cc0d1464f8d4e00840778fab0c9b2ed47e64645870a0e247d143318662330a040c0b100860202308ceb1016a3b42306c61100921832308c6111d4e00fc6f24611808a010c308462f8092011475546298bc21e4a313c3db2139184601d8df88c1b010c01e8de88c1720dc5ca4609a0c2248a2ffc019003a) (ReplayFast.packedGroup 6 0x3f4084807306360a2c436894507761bd20d7c0f70186037409881af004a1b4c0f18172929f066c02f8f1c92933afc0cd8ec48a3739bc0cd8e7487cb02b40588e4a83c701540288f16835f099c0d78e4b0a3602c44a441af818604c406e86d7129200fc0228ebf1d4a379c0d781e307c92526061815311b625244a6c71f2415252623c8903888e240a49ed0d322021654529490381da3ef2061c93d009a240c06184cf08f225247d58c91109213fc07685ef21c23ec24a4c727013e23ea4a3c0ed1e4124fe0768fd4927b24fc7d38479127924fe3938927088e3eda493c0dd11f5240e49f804d0182240c7d58e6d02aa11e4898892712873ec41098fae813f027c1a5493f88f2240c7d3893d82fa3eba49dc0451bcd181639383be8ac705542c185630c0908060aa804d11b6055402689270b2a0e1c3e388530686434c100856a922712e448941cd8446073249cc15b11d524de0268597044a29f2312c6ab0c49249e2ca8cd29247165437243e589e60f922d3c0b123c5078e02a85a703c608f2490c0ad11b5247e01f8dec923b00cc2b8490b807e236a481c15b11f52406058804511b504ee09d826b233906be28c81ae91d7013c5f148dba1fa1f1a46cc15d1049235e02a865a91a303045f248cd80a2196a451c0bd060a0ae244ec2ed0a011f1605c8d688f4700cc86042e780d61a6c04286a90d4a1a8c35387c505cd01fe03f82bc878716541e142e79e9a3d6c7aa8f511eae22742ca804d20be22bc4599097219e245486f82e71e9e0e1c0ab88a320a90b9e19a83f705ce052c8f3838b10f90b9e062837d05ce42dc3d1484d85da2102115c0bd037608ac1dc47c580d61a9c7a880850d463d5c3548f4d0d4a3d6c3e28f4f070e01347ac80ff001602bc42647c5919a3d64066c0cd01ce149c3e2898e81ff039c07f8526919b21ac7ac489d9eba3d6c7aa8f510e623d5a44cc8b320bd10c621880ff1be9221e38986dc90e301340208e0890d7163c03740df8166037a3d0c0b30a120c2a0bfc2ff02fe1c145868d9d19451ae60ab814f1e15188e0ac80d881ff164c07f455f8b3235421ccc03d0c2d0c2e2fb8882830b13fc315406b80d61ae40c285610e9e02141858f5d19da03741048eaf0166141c02380f51e9e055c29888830b2e042c1cc8f0281eb0da400d80f486171d3c0dc818480d706147a8847700d63d62104c05905fa02f44938d210abe0822183c44f0c460c1a0c2c1850d721d3c0428f5b0f423d74361873101d63abc7ab84ff0615217e1f785748f4303743d0885f07da3d3a42fc595105a231c184906f0f123aba42dc03b01660cae441832b20c51b461958d50869f018420383a10a1e345417d8769033a0d8c1a745458086185a0c2c6b91ea21b447a781570e9e018423b8f5b0ac2021440486a11d5e02cc2a28f5d19da06147ab85090a022714172848d047249947034399853a30420dcc71f0d42007c00d8d0d03721cbc0ce839916dd0a5e0b183a312aa1bac211836507e21e040ce8769052e2eaa42bc8751482220a427c3a301891dfe0af872700ba0e843bf88aa891320dc24448438dd21c0a41bc05d05fa02f48328d210411207605c802d0045180e3018a548fcf06cc15b47d589fe12e440e460f853a183a3b7c72706960fb2311c711133e0bfc2b98623143a0adc169819c830b06144ba41a1809606823a7c08b1e99192e17380c48c4b418483787d7009a430c312837d05ca192c8a087088c4302f486043658e46212c1aa41158b261dba045c08b0c4204542b082c1010a3d7467687d51ea201347ac877b0e2e0d947a781570eda007c3a7831109721f9c75780b30a0e2714414c48d03191f9e30c83051a422c343f083f88e9f3d5c28290eb12d6164c8d543658faa3d447ac87230d42007c3bd874f06220c5c25c84cd1e06083c0cc836506c20fc41ad82528e9f1c8c7ae8f570e9e200478147d588a61c5c7ac47a796223cea3c8d14522cd022e08a808b1ea91d3e0cc83a51095188608a874f0c411dde01987908edf0e943b54587803e343438f84470fae1c4437f8b0d060a0c0c17a89850ede161c8c2475d855602723a7c74f1ea21d747a78157009a1c7c350801f0eee00a40158e071cc20b5417b84fb01e60df41c28f030b5316a412b47a18b0601bc7ac4777810a1d3c7a8875d1e9e055c38f86a1003e343402687a1016602bc7578e6116d60bdc172830504d60df47ab87810ed61d9c2c987cb0eed1e860ab85610e3e43f44428f590f86155c14383e106ae0d023aec0dd07d91d3e38f845287db0fb4062419786fa065a3a6c8331239034e02380d28e63141407545d39eda28ec18845298ba626a208ac1151eb50a263828da51619075e29487d4822b075c35c8561010a3d347ae8ced022a3d4407586c30a0a3abc7ab84ff0fa904567ae86d11e9e055c1c387311c0e22c4264854b0b2613fc85481151eae02cc1444731805200fc17b8e61015e1c3e84983e88da33d6423b8bb485130a2475746cf8172290a366c50719191ae67aa847b07923d62329c2e5050a2c3418b87cb0ee21d32238c5b1042d0b6e4bb886483af075c16d8f5887db1c9c350834b003e0b9e1fb847106a50b6e4d8871900de1f0c2ab8433162a0ec41f6819d0e2a223c36e82e705b61d0c36741d79eb615147a686211ea2194c7a78f590ac21c6403785570b06)))) (q (q (ReplayFast.packedGroup 6 0xdcc16781370c1a190440390970ff223043f482170d4e0f2c87c8f690fbe3b6c726882989d6128a3efc7df134640323efc2ad07122e544e5875787c21d5a1b9c0a9015e02cc1b9410d88ee0154018810d0045085e3ff82168ed3054c480453f808a14fa1fec15907f918260248608860f1aa418345a7890220a22b7c0450b4d0a5e35482968abb0fac2b74331864a0cc20d0c15103410f6e1ed855c88d711ac3ef4555829a15522b8c0bd0ae103d635980f483731aa40dc44cb8d4a132a2ddc05f0b75178e17d8768896f178c25b45d582b6175231dc6590c75107e20f8c668f671c844b6465582c6195235cc1530d710da635983688f0711ec3d9425182c609422a4c0af0f05127e0ac85488843005424f42ef88420bba170c15b05c127363598c1086271c8c1894345879a0d124e5c14d141122460a7889092b700a44fe44e189c23e92374c15d17c91386353821700b6133c17381d709c216bc390815d12b513861f385fd1e263e7c2708fa28c57018435689750dd218aa44fc3e7113e275a3eec5fd1105085e04382171f2e252c3ee8eba9297133c421c15305cd1f763ee85b10d4e468c27f88b1010e085c26782e71f4a02cc2fe8883007638423eec087042e133c1738ebb1f4a3e5c1f3894a842f1a9c26782e70fba16c44fb81ef042e1fb603086a705fe2a7c4ba86c71085085e2d891a309fe085c0b084cf178243241be8fdb13ae22f484b8faf07ce054c1a147dd938e1f743f68ebd1d4a3b2c7648ec507ce17f427047dd8e421f723f6c9c7158e11ec1df871b0fda183c7ed85fd1f5e0f9c0a985431e3a49946fb49c780c21a9c0da82ff12ea209c3748b0c8c1f1a9c30747dd82ba1f724d1c3e70a85021e39486a7010d252e2a18f128fe7010c8e947ed8a6e2b0c14d88728ec313043b0479180de3f4a323c0b502aa268a318c477047e3a1c26e45f19ce60b945b545cb8a0a26022cec0bd0579155e2c98526870305441c041018e3202f403787c30aae0fd42b881e1162a073c31881008a8302d48a288ff11660134282879120be220c5db85410c8e17c42e5859d0fe61fb4378464f8972193a3d1c47721051d762f782b08b9f01345d38c7f139622e425c859320c220ba2e2c0b70f4504ee02785c502750e0e38c856100de155c2e7858307c20e0a39cc02d0b89173e38c80bd0f86155c39c83f50f0a15c209dc993006602f409c813b03ca1d722e2c0bd00ae077409c809d12960aac285c99313b61712281c0bd1079112e281850b0b9e112a4ddc03f1bdd266e25c818c87fb2f942a584c913360ff4415482f905620bc12b49b9897207e2304c60912e526de03787c30e861b723b9c6a50ee526be2828ce893471fe44608ce8933f164c45d49998a1246a24cbc50510ad1a5e0a9814d1d51195607385270caa0dac34b417b82f607ca4cac64303e5264681881ed1e7905165f4814510d2164c84385810bde260a4c7d0df10a621b24bbc15312ed2626284866e83e707ac52381f315c526162f791488db70f8436d40f1897203c24bdc5b1063914e628485388c071c943014977844a37f23b9c77b08161dcc3b3495d86b646740ce4959870e0bda4aac4771899254602a84c90d4e1d122c3c6a50e3e438c26d858683f3438c7b68311003e252c1ee8d0d033a0d6c3ed8b0c83d707e40f58a7e926f1a9485f4927809a0df41cd83ab14f6246e163819c8e9b05542fc90728acb1434176874c828300b42a588b10aca19840a08532921711dc0168055004521b61c391af20a920f6393864a8cd71c642ab4605918a44cc5f442f588ee1812164c3f705920bd415b42e9816a02c472842018e4a027a039c07301871c9404f882480e703dc039823f00e60ba47618a9b1f6e01347aa80c302a639cc056847911b6080218dc7fd1c310ba60398f550186054c739847900562404100c0ed1f9d07f6353891a83bf084c7ac41af8b2a1e9208fc15702a23c52039c073023e249c7a7815710da0ba47ad417d8b2e0e145288a67107a437c8808d48823f01cc23c8f5102fa3d62084c11f00ae042208ec38509a901ce07b80728213148c08e819080e70424012856100e602fc0618479218200ac0988e588213158406181af03fa01cc05f8201063604240d7856100e602fc061820102aa0ba40ef45719a1a06741358c2c83bf056402b804d017e387c73c84bd015a43a442c917b14ce164c27f837d03a6073c271823703be13ca084c1af0ac201cc05f80c3040207f4084831b85d23c82084c561021106be2b08073035e0c6c01280bf08f243020d7c1af00e60c6e0618a9b051704c478b41af80e6030c23c8109035e2a6c0a98e6f1f7a3854056890a835f1d0438f8902821301cc05f84790ff902ee28682ed11ee3b8c1be866a80e706bc061828b00e60c6c08480ba8637009406e8131005215c475280511bcd02ee05d8153126e0ba418d437f9e3a233470d431b9e42037401488cd1c3d04260a9886c80e702ec1008479021202ec100804d0f162f0c669831b02a602c42538869243e0dfc03949458056392a145c0c3051607ec01280dd0da600ac0b980511cb121b6060804d077724f43e3428b87ca06bc02680c302a645147748869018208045338cd306fe0a2c18dc47901da11e47ea8c711fb10a2e3c5847900e604260768ec880e701342229129228a23fc5f4850d05da) (q (ReplayFast.packedGroup 6 0x183402f853915aa17bc17388e30d02167a29cc08b02ce1a140ec862d0c1a017c267853905cd183656781630e52133c3d982e70a721cd42f7860d0b3d14e656788e30b3e14e45ef40cd8caa03320ecc1d90d0b059c02a816308ee2072340c2250851167e0148e1a895f05743d9446f993e2b8451341678ffe059a101c6d3000a0004014810b1c22256470f416782ce16bc4588203099e059c39085af02ba1f8c56a858d0b16167c5e484af0d0211bc364872d02ce022c2d786848407022c0b385af0052149c70e41678406043423b808b004a059c02f8161004616c405c86858a4e00a40158de08407080c0b3867f8b6222c2101c477011600940b3805f02c2080c01146398052384a0ecc10b0115059e31c810d02ce076404580291bc918e60b38ea503b318e4086863902ce022c1b9867f03b200a46f541d983b21f2233fc0291bd118e60b3808b000a133c17386391d763af47658ec907ce41542458885210e128a31cc4cf0c72059c1738ebd1d963b241f385fd141a1f341ae8ec48c73059c045862d8052379a16fcde7004e392a0b3c08b02ce0b7c316810d005237ea316c167021a0b7c0b3808b0c5a18e433f80291c0519fe0028001070e0b3231cc2df02ce022c1b989d48c5b0b7c3e8808a85bf059c08681670c7218b40ae82df1c6919c6014802b1bb118e631c81670ce2022a33bc0290056378a338c385004a001400082cf1cfd18e60b38639021a022c014810b1c5d18d601486348c73059c086808b0c7218b40858e2c8c73022c001838908a618b4045810b1c1118d6015810b1bad18b6014808a82cf022c0b3856108ee238c0158055231e207472c42db93a20b9a0b3c08b02ce18d43168fad1f663ec428482ed05b625ca316c4cf0c5a3f5c4c482e68c6b022c31a84770c2200ac4f58e6c8c6b059c04584770c2218b47d2810b005639ec0ae881c8c5b000c26782e7044a0f9c2fe8453222a0e242848fd48c23018402a8ace8bd30574011416782ce022c23b8029005617a470989ef1cd917a61c2800500020bdc0158003099e39ec296c2e708a70894114c3e70451059e0b3808a882b0d7408542298bfa08a20b3c9c7005600a423b8e1113de39aa099c3871cfd022e22984150ffe1124099808b1d5a04cc0b386a71dca3bfc77e8efb1d7207d63f284ff13a1059e099808b0d5a26c4483871b03ea3ab2045c08b033e062c0998167029e1a5c759416782ce04cc045852d08ee3b9435383c8859b00d41668e7e8a5b012429641338ffe04cc20ac19f0115063e166863c8267114c26784150bd2059c099818f082a40ac812860d0bfa3dd2306c2ed008a260c21488b90446418433b880c831f105426785e90d4e059c099860d02a6063c45c8f911f2641848df460d82ce02cc02287f911821a9c0c7c4150b6204cc04584cf142617d43f284ff0f5646a42bd84e909d6063c7518e9f1cd2274475045e98e3607b220ac133082a059c04585e91e6e3ce4799850905da210447e88ff210e437c5f482850e5a231472e45e9826610540b384491e8e3d2c20e8f48826711dc356822f0d5a11dc1e481330d5a10540fa8f3482671ab423b83c90266054c356841503ea3c32254c2cf079619c46e5413382ce022c20a86ad03ea0114099883e882b114c0458ef902ce105425485e9029a3dd22f4c0450e0221a48149217204914b61c2883e882b11dc20a8721225d105604584a902ce01141e5852d0d0a05344608701082a40b44148e908a5b12a435690f91ee906c61b681b08953059c04580b309520d5c2968537802249a220ac91710d21052296c0b308c9149689990b681171ffc04544c59f6213147ea408b810e022a229c6b108a513f60578e4a81171a9c04544c585da14f2045c47707921a9c045441d8a120bb416d91be81171904267808b03ea0b9c7d781670fca133c2d88a130a6619a4406837d09fe3b1c0a980b5008a1efc8aa88c10483275c7eb41f58fca23b40b085b108ee1c441208639186e2e9436e841d03ea15ea045cf1f1f5e13140b38ec7070a053c26780b30f7e071c1338fd707ce022a262cf1f098a3eba20ac38b12e6194c20a44c59d8e053c0b380b30e9221a41c2804911de09c414282e51eda0c5c5868705098a14dc292845909cd114e390845288cb071c093853c856b1a1c33f85a105690ee61f583b885f3067417c8574879b17a411e43b38bfa275c1f388bd212e24c44d642178b0614b20b3c217033e1ffc0b342df806e262a0b3c4cf042e0dcc0b3814b0d4e0ecc1e684650b62284c2fa805f0fca11c429982df0f5619a42bd81cb006e05e413186c7212213f45cf44659e4a054c78243cd842e0dcc0b3814b0d4e0f342d887e511da11c412086390e222e9436e86350af50f3610b837302ce0ecc2248f2e87670dcc0a7814d1ebd059e0b386a708ee18b487c8fe682cf085c0b3837380c200dc217427f80c22dfc353829304fe10ec1d983cd0361059e3ff821702ce043430884650c1a0dca308c6a7042e04340b383730c1a1f9423888ed02c216c4308803b1dad184627f810d1c5a38bc70489d1059e18447144167899e059a1b9c7f911820dcc10b83cb0fbe393476d88291d611f7e3fc88c10d4e11dc35082cf0e363da480586a713ae128c27f850909d21f9461b8f2c8c2330dc31c824082cf02cc308410d82ce04321b9c18b042e) (ReplayFast.packedGroup 6 0x1324476847703b231c42e941d98a661a9c23b918d0ec1060e00888b10a96015435384c90cf21a3c33085330bbe0c420b7c02b01b239b2008c1d902c216c4008805b077e060c28e816f20da12c434d84b70af9060e1c784491f8a076426781ed089207d47ba81f50ffe00440ec85b10306016c0b087b3099e112423b8faf205640a48128b010bfa1f343538e8f07d21f9445c84ff095220cc15a41f58022016c267847703ea0d8c17341f5871e11243ff801100b607640b087b30b62060c7e98fd91fb61a9c0fa4229816a08a20f6c72903d90efe33f81d8877300ac73541d98022016c257847703b21ca41df437386c20d4215ac70b0de1076600881d908ee0dca0ecc1d9056a0e3e23b801106e7016c1b1c0bd06c50ad62248f1f056a004405e83731f8e11dc1dc8449002202f402d8049070a053c17b838f08ca02bc73b43cd870a012453d42b5802202f402d847706c61954008805b017a11dc1dc836300920e240a782b50d4e004405e805b08ee0f2417b838f08ca39dc0578fc48773004402d80bd08ee0d8c15a80110d4e02f44d888090dd22b3c2708f9a871f00942f4438d815e11921b9c01100b614741b943598e0a1e5c37f42b58022016c15a86a70a3a05bc566854b0b560d621b9c4e306762f4c27786070bb211042d084c686c70574878429f8f9a3392139c29f1de9022e65586de802300440cf808a83fb1f34362408b8116004423b80c106e6022c0fe819b002209cc1b1437382c2159a1b1c2cf04ff03046c787fb086a203c3cf4273802209fc139801100c210ba166c627227d07f60fe808a823b0fdc5e2408b8116047423b86a707923bca08ec11d059a004211ec15307ce08f2166c3cb03831c4415682cf1b96187c31f411d8022067c08e808b092207044c8871b2089070608e81c10c821a9c0458f4108e241220e0c36305da07043538011011611dc1668387237e21944338747122a210419e84ff0b260ab48cb41c1823a1ffc353808b03810476008819f0d4e022c23b811d059b0f2480d411d823a022c008810d06c61a9c23b82cd1c7a00a41dc8084859b0e140a7804523660b3443482991dde0f2474c411d8116004408683730ffe0d8c0228e41203e00a40a78385059a04721b1c08b00220dcc2248ff8853300a40158dda810f251446b862c8023021c008424d805639ea0c0c5110982329a0bbcc231eee12fa067d163005202e40bb4011811600440cd8fa90022066c0458ec10022066c356808b019e060211ec045071907067a184712095033e008819b0116158417380cf1f361ffc7e483b922c600a405c915702ef242c70b40cf833602c4021814f0ffe3f241f3841521fa033c4428fc7068616bc390837d09e9004600881d882cf1ad4007802505320872008c01103823b12008c1c102ce09cc0098011004a022c7e18fd5047a3c741e6869b02ee11d211ec08b1f860e3c2c68fd682ef181c009800f0b6208f40bb857c83830d8c0b38273002600440e08401071e11ac2fa824d09863c82126c2ed0026003c0088387237e21944338747122a210419e84ff0b2612c48cb869b08ea138c2be8607049911ae23584c31e2510060e0800f0022022c78c86a70801070600980110af60e3c0e086110be907062bd827308ee07047d186b50d421c6c7ec41c1804a053c021801300220e3c2fa80cf1e9a004c008838f0bea1f34012800f0d6a086410e90bd05ca13fc38d86f5038223f487e80ab1ced17d62248fda8af7022c2248fc489871a9c1e644018b6211dc50987e50a661eac200446b8d6a19541e6c013001e00442d88a130bea1f9428c846b079a1762200c57b0cd2218a0b3c16703b311247d7416783b2059c3ff84011fae183478e894f098518360ae8491129205cc33a80551faa167c2c6c0cf1ead10062008362898705840b9440188021634261814b02c2183432ac4491e3d183617680450c19130e17686110caa130c7814655808a054c1f390af070e130c33a8f208c230bb4022814f0c1b0e1485783e708923d622c6c15d0a7216342618f128b1b19d47d18f4d019f053c05883e7019d14e60158acf0c22196c73544019f4a05742008f230987017c0b944019eba46cc434814f008a02c487484011cf6235c710444390a60d0a1dcc0b1073b0f9c0e3436388923b1a0ecc16702ba076214ccdc504310766030817282cf05740b3808b03b2458c7e18fa91ce23b047cd80ab05da14f478c805f0f663f1c1c3884309a904760a78ffd208e047474e41d982ce022c23b8fa91d823e6c0c38f19012f017c04b4187808a053c39f41678ffe022c2b0816722c63ea47388ec11f9202ac8ab808b1d821ad44138fc705ce054c1f380cf03033c642388fc4819f010c067416782ba018423b80968193134c46a808c814300a470b408b8a72059c39489070116076436988b103b2022c26781670da61ffc121897b014200942d580c90a66152a064c16300aa1ecc34484c30c2a20d46fa817913fe154c2a540a182ce058c26780550e52022c01286b5088617342d085ab073a0e4405085330346329c52a858d0c6e06040c3809b06c6206c3fa40a180aa1ca435a81630b9a0e745f28689098630f46538df50aa60324050817907720a62214c2250bfa10a20ecc16703b21ca448341d983b214e60cf816683b30764342816702c6022c267862d159e))) (q (ReplayFast.packedGroup 6 0x26ba1e1c98b078622344d78fa30a4a3b221e1cec11f360f0c7e3494d91f60b9c1fb884f1156253241bc88d05cd10fe2cd838b087e0baa400cfb310023ea22e0c2e719da02b437245179f663c547d48c9d042217dc75e82e5008e267428b85930446170213bc08305fa20dc0dd8c4907aa09da4d4cfb31f621cc47d449a39f663e5c1c585e4933f1c741a345c99f2e172475e496d8b2e012c4b642b5880e1aa415a49919e463e9464e8eca86bb14141ae47a7a28a201c46787a691af3f1c46b8fc88b973f742e58fc890170e242aa45858b0a3b0a3e7c0271ce1198e88a866306851e6687a879920f91ed605585650fd1115e060845708c60c3c69043fb81560eba19fc2131d8d08c63c5814f1f9e3f041c4859b0a0a2b2c449880b115a22bc1f090b1212e245419f875107f61f2c3e78fcd0e321ed42f79085130608c24c5c5050a1a3b024bfcfd11f9e3f04282865692f73f744008fc692f3062c7e78f9d1eaa15e4761850d12ed25b68d3893d122d25462cd833d129f263c48c49018d52122244dc9010b2a1cf444d8ec0929b3c8444d8f1892971cf443a85051d81242e02683ba92073f447e78adf1f81195632a8ec892033b243a68fc691df02b4738486d9e3616bc43648ed8bf6235e1f3832091ab3c6c7908f230e623c6232ac6551d810eee0ab80c10775232e75d80ab1cd521b60ab80c11e420eec789486584020b9a431c0dd231d217e2fc908090a70b9425e82391c3121362cd81fc8ee722cc64645a385c2149c0df8188842b46fc10a85b08b1316242d1456da1ea11fc3b941778862124426780930a0a05dc2908ec90b36304c2b680e71d8d211e7528ecb1d7a195c764483581fe3b1a413c0ff1ced206e17387e502a63c52407c14d05cd2036840859b1e3d20267098041100b03fc7d747ff9c42010425e8c7f09d61fd62e28e7a8fcb05340a78f4e8fc702fc83b47df819a3f123e8c7ab1eb11ece23d8faf0f571aa41e447a58aae3eba3cfc1a91ead1e5e0aa8f568f23160c3c84365829a3d520cbc19706c91e1e6948fd88ee722e45d3476d8352191a3b0c5cf08fe02ea3acc5050b2a1cc476580470b4e34223a4ca0f21691cf6023850d10e91cd62c987a48e4319cc7d7470d9a523b1a380c48517fd1bd63fc88b30b2a32cc2408978871f0e3c25246f19dce3f52374c68512b6386454a8df68dc73c0c7a781fb1e991b560aa81571e9d1b2e3398fa08d8b3b9c7e746979cf639e473b869185c21a1e1be85e48d0b047c7d5814f1e351a062ca85c88cff0f8434546759f5e19cc7d842418ff2230442b82408cd317e43e9465b8d5222d232ac7311d95194e023804b1d4918fe023804d1d7518ce02380411bcd18461be897e875f009c1d7460f8bf20b9a306ce710e6239e22fac8cb100517a628680ab0bad17962ca833c8bc31c5c28682ed18521dcc45687cb108d174e88c88028b93013428682ed10ed16de020804b1bed16c6286884c8b5f01346c545ab8e5216241b087870e7516062c084088afb02b42be458b8e52058c2f2858b06be20122d0c35b0e19163673788951c29160627b884905aa0924371457d8bf6248a1cac57b1c3d0dce1ca83728af71ff479045678a1a02c45db454b8bf62f6a271c37d05c1028e05f80a309e6138a299c50d1745148676587cd1d9113d6171819d058e363a270c1630e5216cc50f8580898f02d417344c382ae0f9c67944c1816600ec25fc6cb110512be35884ae860f252c3538307095f004423b876d1f990c1e1838011095e3b0c05e84cf066a060c70c84dd007e3f3c1c382f7088202bc73944af8022133c19a818309ba0c1c23b85c910d2245c25784b784263f32257c011099e0cd40c18e19007e3f3c1c391bf135209c43298fca860f0044077830689471c4431f8c36860f133c19a8011060e01847ce430780220b9c25b8f9d0022060c26e86b51c3239cc25784eb0022407446088c509463f2c1838fd0896f11dc06c44af89123b0a0a0c37b028112a68df9133133111c6015870e88d717dc1f4445f88823f3a229c477092225344814441a1fa21a4442886c828700bc02a8011116213242a583fd0cc219e434781428307060c08682e6865717dc195437b91622b9c3ac860e8287178434381428307060c1bd810d1f510dee254837a877b0114778845f11e90dee1bd818308820ef4458810d08e2164c7e4838712d10ef60c1810d09be3f121bdc441030604c425786910306110439e846b002211dc35a83bd1f8e3f148c68ced1f920f9c1bd845301f60502258c02f0ac50dee1bd8b64895f3ca41de8f18895304340c180110d220c02238c10d1f8d11ae0868f9a88a73f0c0eb8ec08893274c7604441830600440868fc0856b067417d9064830704344a881830569105605b86330c6e473a0c1c951021a060a200c41919e9060e0c191fd002211dc353854b09fe3f347e5918d07c63f444e88fce877f01140d486d4871f121c2564363870e20fa1aec99f0765060e086818312a20ad60088faa8307060c15a8951016a00447ce8ec31fa207d478d835d0d223f3a1aec01101de18c411e42b58306254400880ef19da3f441f3814103de18c42904141802222c4264854b06ba3734573829d047206fc0a08b6083eb02d41c2845283db14244e841d987ea07620c1ce890305076617f885e8307152c0c188b10b6e) (q (ReplayFast.packedGroup 6 0x119407e873d0bae12f42ca8f151c261f647d84465804a230c31c40f78daa03dc039847920d21b2a07bc0f700e6030423c83e508ca011c28b80250da6230c1dc451780e61bd43c38fa288cb1c34232413b820204ec75e8fb30bd23ea44d488010bee145c35289831f2e159445c45e99d7a14342f48e6d0cc63c543ba8bda8bd33af401585e91e2a198e33a8ebd0a1a011c2ca85c9089b21dc1aec2e5039504ee080813b0706262c248809302ae1134331835d0de61a0c023848509161fdc3984683890a122c3fb86828de7055c39080470de61cc67e28f9b0e2e1dec35282f708120df4425472182ae011c37986838d663c647e283ad0e2e1dec425840886bb3b047658ec705aa2dac622835d061e0c9463a435d8e2e055c359835d05cd198e4c581570cc6000c8b1824d044e2512331c44d1316055c331863f0d061b5e36b86f381661ba60c687f908fa23c236bce711f361a943da46839d823b2c72585f7015e220a331c98b089a055c2d380470d660b9c1608ced0c8e25ac4e145a79d823a9472580af12b61f646f3444d931619540ab844d0af3011c242848b091a1fdc2bc8d08889b011c22645798b2a3f1a226c15705ce33b432388d687773f243ac8fdc844f169c4e2413b82020eec0fd8479092204ec4d68483156e07ec23c89ad044e3b1c2f48e76827707ec060815702763e8c4b68fa482770304248813b156e113209dc18b005617a409d8846889b055c73c896d1cf50eee08083bb089a11e437780c108f215e40128029004601441098e1c8af315e423c82130b0115e631f847902ae084c76386a51cee1ed4365444d8776040423c86ef08f2055c02e8211139a0eb40b98535004a023c2268579042617c406c83e48be32edc25e8e1c87cb0f9436b8e608af31f64319444d88f2143419f43bb820215e4226827f05aa0eea2bccf231e4223b4781444d8af21434023805d02e6009420381cb05e2113415a45799d963abc4768ec8889b0b940ab82d30ff6113436f870b13f21bcc2ca88fd1d9235b47ad455985aa13dc5b581a71a090eee31f855907720eec04c455988ca143431f80c102ae15647d18e7905da02ac26a83af11161fa41be8e1f0b261e622acc63f02ae242c46586f488cb18fc75d83bb1d91072e20386a9018241941298bf48277055c27f850d1aaa09647658ec90bde16542b58321118e0f84354906f121e1fec18f86830db2379c3b891c2820304040e585590af23f047d58231040e3e740c580bd05ce02d423286e9004a04ec11f457982023eac0e585591f8234c478d85790e8232747ce82e702a6150411f873909b915e67d585591f8202f47e783091f3a01341c382e702a602d422082f7047d156603983091f39072e0808fab017a072c7e085590096053c4bf86a509123e741c282f7047e0e3473945598202072c7e085051fa23eac6988f1b00ae15643a08c9d1f3a01341738ced02a60f9c0638c170a8222f42c990970cc5156608081cb1f56126648182e683973f447d5847903961a1407183c79e36012c05e859b0af2469c4a78f9c839711e47e88fab12021f8c7ce8025009a3d541f383c701c712dc7e7408988f21f8c02b80bd1aaa21e408d85590396038c04487c0878f054c1c388db215e02b42f84101878e040424c82071f2e01343908fa889333ea428288371f6104061e38101070704c41734101878e040424c8207070616bc3908f188707081c3988721009a3e8430783828e63081c7cd80bd0781179616382b88783013438f81571f8a1dec0378d0d07821a942c181db09721cd43b5449982021d040ab83c701f6081c24c8007009a3e6c4c885051a72164c91286a507660b9a24cc101040e0f1c390849883b70df41cd83ab03b629ea24cc3c702ae3e6c7e480bd1f8a1c5c3bd86a504260b9c1608ced07ce259c425843306fa0fe41698a7a82030f1c24c83090bca00e4026812f0b5e04047d045e5817a1c840ab8fc71f36263c45988cf162e12042024499878e240424c804d1f363e8c3988fa4893302f424c85e51f8e1c8628286e38eda0b9a2f2c1570e623e6c1c3898f1232179224cc1571f923e947ee8595131e22621e3c479078e12644a18151009602f449e86e300e60c247cb46e3922e24044d14499878e11e40fd8499040e26b224cc3c70262062c37185791eb50f1e24c8f150e421b547d889011f2e01cc7d9804d08f21f8c01284cf0dea3d3c88580ad078d126623c8901093221b4377c2131e3d126605e849900e63d3437780730d951bbe03984791f461bbc3fa88eb025d1fd60ab91310d791bbe2e28e6a8933253424c804d0d9512664a6805702ae02f44d789c70fea17ec1f389270b26074c1be834310fe221444086cb20de434c49790af10061e6c24086ef0931249e2fd815712d243ac1be84ff10f2074a3fac05702ae02f407d89910fea25f41be8a6714f643a473d82d1124d1fd60ab8479017a294489887f4935f253423c81de935b084c7d0494d929a015c0ab8fa3009a3d6c4d68593135e0df40e989c7846e045c66d8258935f299c87482f71cf126b67ad804d08f21f8c0128157017a222c05685c51cf125364858fa51e9a23b60ab88ec91174514528452582a2012c1c5893d122e17920d9ce0511160bf41d0869b1b1e31240d98350878723ec17380c506fa140c4a683c3074a3c647528f130a4a) (ReplayFast.packedGroup 6 0x2c044c0dd004212da005c0dd1f56052c7e7800b1fa2022478d83c70b09022606e818b231d002e06e8fab00e605644bc8f1a8013025404480091e36203c04680950112002478d800b1f9e012c7e08505018a3f441738ced016a031c441870111710316281883d018a213c080400b80963f042cd800b1fa2305c173400b9f82141417588af1072140c0628ec306fa15541734009812a02247e08505011a04ec004800b074a03147e882e7182e275c2c988b904ae41bc6468e188017023404a80891f8214147e782e700163f444eb88bd12623f3433f829e8017022404680951f820b9c09d800b0a0a12443938503107a03141fb88ab01263b0c05c837d158a3e74176853f0c8607aa09dc18b1f8234c409d8fd102923f3c22e83a51f3a01341738c170a82164c12b84dc82933f447e0850505ce02d44eb88b9118220cc7e6884109a20b947ce8b6b047e451209dc503107a03141fb88ab02033b0c05c837d1f3a08fc26a8e7281130254080808906ca3c6a044c095011a23ec7e880890d8a030423c87fd1c323234456874710820b947e689bf1a420b8461683f107260672080c08d1dce025409d8f1b0096023447d8fd1018211e42488fcf0b86166c7aa8149087e04041c18f9c8293023404a88fb1fa2166c3e684ff0a1a355412c8ec319b603dc32e8f9d0df60b943768d8f0db230c209dc095011a1b140448f5511f63f44060847902763b0c02380b102923e741c183a109a22b9c2f841498b6223f48808d6d090a30a209dcfcd0e3a0d1c1f881bb024711a41c98748820321dc43a82e5015a363c07ac2d51ce5022627f850d01123b0a04ac09501ea03ee0aa82e681eb025404680fb01ea140c41e83c31316194c05480b905ce165c2eb885f22c503d607d8095011a04041738ced02462f6c78c876d01ea16ba091c50513163c647e289e70b2e3e6c2b586a50ef6065c463410191aa012c2cb897b090633b42e085cb06422a8c30640fb812a0234248818b078603ec22e819907c20b9c67681010a0a33a405a88bd1042082c11181230c7e1db2091c199041e0e9405e80570856074c17185b912e2048a080c3a505c23f1207dc18b078603ec32a898b0776011c09d82e681f7062c1e180fb05ce33b413b8101027601347cd888d1f4504ee885876d1f8d04062e5804d1f4903ee0c583c30a0a3f247e385951f8a1c741738ced025a2d9446383e1121e1a1c1aa4095811a0524773809502aa0544781808d02923b9c04a81550a1a011c07d808d02923b9c04a815511f60cb207dc8fb1eb63d742ca844c812b0254286813b01f6040209dcf5b1e4202c454a40fb8a1a011c07d84910b2a3424246813b0de902560c5850d008e23ec060847903960cb405881b3004a00a404a8395159e1a04710432d9eba3d343408f5a8397143402380fb092201740b98025027606ca0a4c08d0292072c0aa8eae839711e40e5833f1d91072e47d8ecb1d8e1c741a383e11d5e17ec1904149811a05247738155001223ec0e584ff1eba3d6c2ca849d115e3d6448a8690839705440aa80891e0505260468ee7011a03dc0a484ff039613fc47d81011fba3c842a58f5a820316bc47d80c108f21654684858302021c745da834707e20c6e1b582e110260f4c1db41cb80ae11e4060907901ee23ec0e5804d1f4a3e8c7a687cd0b2a17ec45283e1133e3e820e5c02508f206cc0e58f5b015a2fdc73c41cb8b2a24f45288917039611e45fb41cb8d2e44c47ae86911eb106ce37a87f9176e12047ee892d1eb5052604680f711f6030412c85ef0112052438e8100829323ec0608479068e0f840a484cd097a24e471083211c3d052679183211e41040678f8fd91fb614947d0408984b223ec044823719b503de0608e050366016463282fd0bb6363c6908cc30a260cb407081491a820672046c10101ee3eac761808d0636210c7e08ec306ba3e741d38fcf0d4a072a1d3c2ed016614341c384a90f7e11fc47b435d9d863f04059895b1c3206e47e08ec304623c6c2038ae704720e9c178819d132608fc73982e709d6461a18dcfab10863f0405984990d4a3f444ad8e1903963e7457387d906fa14b478d41cb8166011c2b288b90fd2122c4cc408d9d8614340238fab08f203040e580731f3a3d540a9831b06ba3c6c1c1856710a602321c1c025118613721aecf551d86011c02e8211139a0eb40b98535004a023c534856686373d540a980731f3a030423c804712f23c6c02e8173004a159c25e831a8397030423c8ec30a1a3eac7e881cb0d0a1ff470c8c8d115a1d1c7e682131f9e0854420835d1f39072e23c80e31d8614347e88491042a195c7ce8f1b00ba072c0b982e5004a210447e84a702772adc1f240f7820204ec07b898b07063af47d480470dc50e0e1c1898b08ca011c28b815707820ebc37180bb8052000c78c8e171f36121405d45a78056000c1dc91630da61d8472c43af808e1b8c1d743c19316011c0ab85a71e320ebc7cd85e901720f022f4c04702ae1b5a1d7cf190422101c17282fb05e206744c983ae8b4f011c0ab80b3031a15e63fc847d22cd0ebe78c8e710fb202ac1d78e168a2f11940ab898b0af2055c17380b1113511961c184651d82055c4c585170c7e1b8a28bcea504220bc42d3899305691196760898b106e3b2207bc479018201cc36a80f71d7a3e5c7a7850d0162))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8c3378f5c83d700940858053103a074e0b99162833300240ae80bd010600940028001001211ec0bac0230256015c02c88e30c721b4c39f8ace810700240ae808282771bbc790408991de0b9a041c0090106022409d8ebd008e02cc402413b8112020c004813b16d60b542048c4502ea0c3c231869482eb04ec282847b0f8a048c0598633099e074a09dc505099e037c09d81750c7e06640e9c8430dd1066631f80df106905d6267812305ce054c2fe907282773b2c73d84eb230e3d72044c08301123ecc004813b0c823ec43d285c8827702243d980088113020c004808916d6102421a813b061e0ca479f81eb1f9104ee004847b09222adc0ba40898106002409d8199011207ac041863f04120f94060800908f6074c1e484750bde083c320800908f63e8c262857a841f1f3410a8f4d07ce455457d42098182020c004847b041213fc32087fd108d082675d80c100ca18fc004847b1aaa096427783e51d5e09fc2ec889102a61b6422084cb072902260cc808903d73b047cd8215040d022604481eb041e0f9410481d2841f384410a86411c3d082625e8c8d01fa22b40a987471e9a16c42f08f5a83d73aec6f38c8d0c8222bc7648521122a0e1c76385570ea1066623d8fc91d9639ec7d280c101560bb429e8f230ffa3b2c2868e210c82323486681988277020c004847b027605d635483c91f8904ee004813b08f6278a09dc0890c6611ec1f2813b02a61eac2f8413b88f61f42091c47b0d520f2476340898c6614346f38eaf07ca12f40a988590b26149c7634083801211ec041850501123ecc0e581231cda22545b58e1305ca323445687470c8221047d841239f2e013428280bd08f613ac05790fb097a23ac70940898106141426780bd0012072c044812302ea206c09d86411cf23c841c68fa282eb02f4421840907c22dac17282d502ea190479083cd1f4505d62d786571e262114220413b8b5e141432b8f131cb202bc22041238246002423d89d2824702f4004847b00ae008c04181cb011200cc0048641025e048c70f8e79097a13ac0578c7e8247141426782da8113141405e847b1f4a01344758e210112323479188b3029e263c11a408988f61ffc057813b1cf5020e00480831f523ebc0448174810702f4004847b11d6048c2db81eb1f923c640a78083041e3e6a041c08304121acc1f0884d1f8d07ae23d80bd11d616dc13b81751e3e3f6c7d08641029e07ac7ec417588f602f4475871b01ce0f24293858f0c02181c051868f0bbe204c39b837105e6107c4df8b6b057205d463c915b001e046213bc47b017a23ac02c82fd010608242ed89eb057211d42898c7922b619ea091c00908f602f447585c502463f2470b81cb1f3609dc2938fc484ef164c2d98a111f8e22bc1c3922e82470024044812303a508d63208fdc83a73d64320815303a5048e05e82fd0106048c690823507f108c60a990e8841f07ac103c6411f8d07ae1c2895083a73f647d0800b009a236a0e5c6a9041106ce278861c83333f748df8fa4832f11ec0b087e282931904004413b88f61712091c9c90cf6154c3e040f78a0a133c07b894a8203171c07bc4031105037e05984fc818b3e941c28f2281130584060847b0e360f2423a86010c0e1624051400b9cee02b47ac400980123f2c0058fc30f3e0224004800b1f863f2c06e80c50a063b143a68f56818b0224004800b1f863f2c06e8fd70bee03147ea8f5702aa0e048398f1d1d8a06641f881bb02463f4a062c0091f96002c7e18fd70bee02242ca8fd31eae0e0405a86e51e3a01342688f9e811300240058fc31f963eb40ab80c51f3e013404480df0006167c0158e7501721e4416a840905ee0f341f0837d1eae3c7424f85f90446282a06fc089001203147cf804d1f96002c7e18791094a3d5a044c0091f96002c7e1879f001202247ea8fcb1f5a002c7e18fd7018a3e7c7e987171eae17dc026815707ce02d43d340c5801202247ea81b9001202247ea8fcb1f5a002c7e18fd7018a167c1038ec50a62165c3ec8f1c818b00247e5800b1f863f5c2fb80891faa3eb40ab82071d8a011c06f408980123f2c7d6815701123e7c0268387018a00ac43740c5809a00247e5859500163f0c4748f56811300247d6800b1f863f2c06e80c50b3e00ac0298e7501122074283869d09123b12044c001011200247e5859502ae1e4468440c5811200247e5859502ae002c7e185c706123b12044c0091f9616540ab800b1f863f5c36185f71aa23b1446488cf017a42c41f487791f3e01344c7400b8012002c04486f0812b2df478e408980123f2c3cb80091f960374044802b005239d4241837e811300240448f9f009a3f2c06080dd001620f47eb859514a211e48a28f57025a02c489888c71d8a39d48378895063e386a044c0c108f200247e580dd011a1e5c044408d804a230c2cf4089818200247e580dd001603dc76280470b2a294424887f901562adc73a400b80123f4c004800b0ce63f52005c0091f963eb40ab80c101ba242c7cf8f5702623c7402e8173004a002c76280471a6a1af2005c0091f5a3f2c005890b06123e7a005c0091f5a3f2c4858f9f0b2a055c06e8fd71eae04c40968f1d119e017448081731d8a009469a40098012056c00480890016002406e8fab011a25fc4818cf8811b002406e8fab001608c48c7400b8012) (q (ReplayFast.packedGroup 6 0x1eb430083f107d61b4c0d985d90b1613d2005c0090106058c248800b0a0620f41fb88fb149a090c17380930152262c0708653017623ec2818ec101123e6c6dc8f1881c3002404181630016140c47d898b107a02e40548491012610941be82e7048629341fb872909c20e841a2863f0c8607cc07b87e91d82413c7cd400b8012020c0b187290016133c07081270ca60b9c05a80f7029a03fc78f41278016133c07085050012020c270824305ce052406388b920de20cc64680fd0c7e305c2c9831d1bce38442d88e1e81fb058c39483a106322374211875b0b260fc4062819d182e0a5431940e18016141426780090106058c23d80bd01fa038417380c7117223048378127191a23ac6fb41278096297a070c505099e058c791804b05ce02d452f80e081fb02f40058505099e020c004847b0316138483c865b02920b9c05a80c7117241bc4198c8d01fa013460b84310b260e543aa884117920b9432f40fd818e22f449888b9106614147d1829f024e2102070c47b0ee623c471084eb112a39ea005c00901061f7c0418ee70016002404186990bde1eb41f0814b01c20fc4097863f0e5205bc07e825b126642f42ac83e502e903860708f5c82970024041800b025e13840a580758d3217bc3d683e10b463b1c7ec8fa111f216c2005c08300121f7c0418ee70012020c097807502c2160400541618d32181c30080a30b5608aa03ac00901061eb41f086990bde02f423d816102de01d47908fa3029a451445989391c3e28442c985271fb101d634c85ef0f5a0f840b78c790b5e0fc4394807504b624cc85e8175a1fa053478f858f063501d62d78f231f4a166c1c5814d10ea1fa427f906100ea25cc71082e5048d05be7818f5b1e9a3d742cd838b04b6244419e41618012020c34c86070c021ca41f980a28297020c00481498b463f6a097c00901061ca47c040fd9d922df479040e19d962df479140c598920c642f140bb932e05ec21840898a0623ec4c5883d01520fdc42788ab1f8e21ec78c4083801205740418fad0012027c7ab815301123f0c05a847b017600942cf802b025639d476280b90f8a141c3fe8f9f1e3a0e14112853f11260b942c982bd130a289a061c0bd240502ee04180bb1d8a011c0048f571f5a02247e1850702a602d412040bb81063eb4004809f1eae054c0448fc3016a11ec05e80bb1f3e0134220893e817700247f4809f8012057405d800501063eb47eb80891f863d5c71d83e7013e3b1428389d7222a22f41118225212e3c741a1837d093e167a04fc0831f5a02ec01280050002002423d80bd0256008c70d805900ae009c04f40bb81063eb40448fc31eae38ec05a815320e63b1405e80bb03963e7a05dc0831f5a0134004864108823f52044c009018603040418fad001211ec0448001000a00942cf802b02ba230c3fe809f9cea3e7c39f8f1c811300240ae80831f5a00240448f9f013e3b147ab87690c823f5204fc08301123e7c0268fad1eae054c04f8f1d11220e14056886e813f020c0448f9f009a00240cb8057013e05247ea409f9f5a3d5c0a98fd707ce03041c38441108a29ec05682e51cea26fc69080e10be60fe2044c0831f5a3f5c060800912023b147ab83e702a635b4442834306fa022478e838916fa3f542f7849681133b140238f5701621fa440a849100ba05cc55b8e750d520a04141853503aa023c70d84bd024a01e2041c00902ba00240418089013e133c17380b50a0a11ec7f480bb02de18e47cb804f00a23af478a808185da14cc2b680808177002404180891fd2027c26784910176024c26782e7013e3fa405d80c5031611bc07e85050c82062c0028001076a191456d822505ee3aea07ec94513120ee2062c4cf017603f4012800508f6031405c802300a23a944ea83a7128d03f63208202818b169c4a240bb804a0014000847b017a04ac0c38022813f133c17380b50a0a1c9404f814b02c20d2c35485af0af22eda04fc4cf05ce02d423d809f10123fa47cb804d132e1f9478a80510b9e20742758e6c813f133c17380b50a0a11ec0a98857008e01347f48ebb13a604ba044c00901061c942b080890176027c8ab40bb8052009423d882503d6458c7d482e71f36385c05c812b08921ff44c5866f1e3102260418009017602241008fa881131c941a58161018a16bc10088651e323e6c6dc8ec1102e0e140a5801d0882263c2cd91b5011222cc41d8a11093606ac3278e16818b1c94354834a8177002404188251f520b9c0a98fe91f3602ec760898b016203f4337856f097212f478c82851056385a05dc009104a3fa47cd80bd01760b9c0a9804d0c820bdc1c38fc68177013417381530112110410340838012057405d8083000600040048805001211ec04180bb02ea14140128003000203140cc820905aa2dac0d38c0b09d22432104c02b000600044134199805611ec08587c50c8239844e88098818b00a4002800108f6093471080b91e021ff47d280c505ed05d60128005000202f40ba41878da62b3c02b873f11c502ee004815d0332020c015800908f607ac05d8f971f663ea431c8ebd1cda23342868f15087e19d205dc00908f6020c0f581990412458c7cd8ec1030e02ea104c009010600a40cc847b03d6082410782d504fd083e0418009128a0ee410a8641013108261268fc91d963e9471088cd0a1a) (ReplayFast.packedGroup 6 0x3d441f3815301de014c75f80fd1f6a150c78b85d103ba08447de81ed013e25d4116837d063a227c3b1818481fb00bc0298479018205cc11a85d11be63eda077c07501de3edc0f98fba81df01d47d380db1ea203bc02e828a81df3afc05881571c2a27947df828b0216037480e8ee9048d02ee30f84a280eb004405d8fab0daa004405d8fab01b63ecc03a8fa90bee3af40c18e1300c21ad431c84c080eb029405d8ebd1c2601840778e6d00223eac36a807481df00447d580dd123902ee00880bb00c211dc07780d88177092c00881c30176066c04a81570336018435a8975030e0df40358ec11ce2385c1f3803b136a1eea05dc0110176030e0a981571ea902ee0e180db03020c1c06f8249126622142fb84cf00c21ad417383e723b61e6c1a1837d1a7a0b9405d80c31d8a0b7c290832b03de03f2061c851099e0b9c1f383070bee018435a901d0f62009c06184c31ce902ee6f38e1b0a1202ea0c0c1c3002201841f28181012a3b0470b820705ce00ec6f9901d21fa201c78c918b0429060603086b50022086410e82e509fe02ec1288ec312923abc2fd83e71d2e060476442518d6a018410e84ff04320b9400880751cea39cc73085fb07ce206474b80c28177004470c8de71c36381c2fd83e710323a5c05d41c38022036c7658fd11cf638841288fd703363f240cd803b004e055c030855b050a0b9c0e18bf111d109460088fd102ae02ac013803b0ff2230403a88c51f91092e0528182849317dc84390d30da213620c3c307099e018435a897506fa061c173421184220eb429a421f9042425c10f422b816211148b285fb0456158c8314247888a233c44291650415090627f8080846b0574780422b816217d203ac03b00c21ad403a421fa19e082a10ac8cf110a2084105c15707ce17ec096820b068507c62cc91a6838700ec0f840a580220dec458829d15ce13246e681c3037e029483588cd0665082e308820a841f0fe420441818d6a018410e851904320bc417d80c1030207bc4b2872f059a068c10f819c8413056448e41f1815607c203ac21900ea08720f8c12503e1049e00880ee81fb1fcc75240f78022025206dc0db1f4e03f406dc0db01ee05740ac8f5105163eda07bc013003a00444de40db824e036c7f48fb681b7049c3af80f704121abc7a880db0515082675f875f01ee014c7da8fb905ce0806284802f02ae0a2c2fc84bb1176077445e8593039e425c867837d0ad21bf421340f79f6a385408589e51ea203dc2524127824e00441008095030611dc030820101b21b4c03086b505ce082480e91db0d6a11dc8c68fc48413137c70e420180220804104806102e600cc35a821d09fe086417280811a5239da104c0c117ca34a470e42078f9e385a101c0ab1ccd080610c80c105e21ae468682b483b323440c140db85fe2fd411683970466094c0ec857501b60adc1bb915883ff2154000409f813e3ee20f9c47b0f55020e0418fb483a71abc4d841b386e22d8a0d5c02111cd069e388824a8333165443e419781de3eaa0c3d1db07ce110a087c4eb015e043a04ac0951f5505ee0048fb682f302d484390d31dd212544eb409d827200b404e4177986a09c20baca151f9d05be0a48fcc82db1424022864682cf2e2c25941618752387a0a5c16702e5052638e8446825f028c49d4127866e3b1a07ec4df1f5d012601f80491bed03de0948fba81c325647de40c5895e3f3a061ce5903de39e205dce1f03de37da051c03b007e3aea04ac3071f81023602d851d067618ec66d40898d6246c2040c03b07f501d617284ff07f5002e1098fbc800700fc01e8f128003000400184cf0106002c00440038002000c76280090106058c3948fc301821a6412887ad0bde0f842d68f5700ea020478e8b7d0056156473a408180023f0c00480830f5a1a64394860707e6168c2ec824909e6221a03ac3e100020024041816308f6023406280948007000400480830006002e0668fd28007002404186990f5a180430383eb0146162c11540018012020c0b1872900160004001808900ea14142188081084a20f4526837d002e02e4369894502f23fa41dc814505da0a1448988f6810301d426780890016000c0008009010602ec06182e70102031c60b88b90b26418407f80e102da0df47d090b71d8d0386004800b000601d40008089010602ec06184cf05ce020407f8c1701c23c7c214817681c33c4c2cd8fa2810314140018ecb1f4a020479140c38012020c005808900ea02ec267800108f61384061824305ce17f460b8593063a18b4567889d17bd02ee00180010862133c0b1847b0176038417385fd182e164c3aa81ff01fe03dc3e2880d013103de471859b17bd038612687c5197d02ee26781630e5211ec1d080c3084616b407e82e680eb002c004808302c601d441e88fb0172458a03ac089001600240418163092202ec03a80e101ee3f244c58f9b1e3210fc10340f781063b9c00480830112002c248854d1f423c7c07b8559013103de4d28ec681c300940318173014101d600580250012020c0b1847b00ea1b3c02881d280eb002423d80830016030c2708089017601d405040c3849a1b3c65f40bb82c611ec0f5408980160094004808302c611ec28180bd20f204ac06180890a0a238c5678cbf087e2f7c189822a8113002423d808302c6009409580a10d32))) (q (ReplayFast.packedGroup 6 0x3d5423c84cf016207ac0a6804710b2134c25e837d15ce386202ecf1b00223c5a021c04300ea0e8c004805d084a0a5a02ec7230baa3eda021c0750dd60002004c075008601742b0800901ba0da403082c31f75017639180dd02fd010e2b0807500a6005c0218ec90ac2014c757805d1d4a166476585fb025a231c837890f014a012c87087d504890296021856100a601747528ec90dce3afc4a480611d8206044a281ee80bb0374357807500ba0e842e6871d1d8d010e2b080530d5e01d402180dd019212447ad80a51e42170c8ba822501b2458411d895f219503660588fdd0fd617ec1f081a101320bfc05c82bc814b0374357805d014903263578fbd08ee01840cd8fc701923c84865806108ee03747ee80e301b20262064c0dd0d5e029611983a11a2a1d247ec40438ac2052c02980750086029400b86af00d602c42b08ced09060682052c6af00d61654052877f01fa3c62052c6af00d602c402384910ac233b4052892307422b9c08540438ac203240a580530d5e01d403580430d5e04ec0528f1900c21fb43a2404382960b9c0aa80c919da014c0218599044a416c46388c922de45940d687b106fa0f8465140c980ea014c0d586af0296050417381550d5e1dfc0648f191e2e37dc47185f910b5032617386af02ca1664064414b80a61abc03a82ff030a38144df8d8f04fa0a6c12740c98216134c2718fba81873f0409d8f1b19da166c4ce40a59e2e3c8c3618f1880a700040298ebf0d6a11dc03a8bb51d8d014e00080c3014a3edc7de8fb91ea201d40298fb50a1222ec7dd84d111c1014e017807502b6014c0b940a5814a030e00080c31f6e3ef47dc8e1502163d4403a815b07523ed403a88fb0372032478b40c38d6a01d40a582e701863f2c7e78e191f82056c085803b02c23c6c287877f05ca33b42808fd082c3142405881f303be3f42061c6b500ea030c0af834e8187052c17380b100ea030c70d8f1d1faa3f0c2cf85f90731030e06e82e700c21ad40b080c306fa17343938ced021602c42a281ec82c33f1c5ef81608187042c06181ed9e320ea46fb414b80ea052c0af81ec829701d40ad82110e3a3c7c0a58f5884231ad485e42098f063c7a103c4730cfa1a24297835883e705343ee41ef8b320b9c05a85f911762a8430b84ff09d600e431581811c9d077e35a83ec830b0bfc4df834d030906e60af805d0742077c34d8347150a06e40f783d504f507be1d0805d018238140dc825304f5077e1d0805d0506077c14041ed874221cc28780610d6a077e0608e050a8e14d431385e2829701840a540c98b32010c05884d30dca0df42fd80c905c240fa064c6b500c2032427f821c8283014c0a041b9874201740af85e307ae14d20c3c599188d0506393916104ea17341c882f8814b02940a0415182a2157a0bfc3690036438a0a7c0b10bf61b9209dc05d074225d2071c0b30086054419540d3912e0b9a00bc1ab0e4e192c00b81ab22c20bfc1fb855b0fce26aa061c59909a501d606180d300ea00043c18fae81a7030c7d58ebd00ea0004071801b00ba014c78a86851c26165c31c84bd01a63ebc7d4813b042605fc0c2413b80021abc8c640e380ea030c75e8047000207bc7d482e70daa141c2fc89811f62423c3348f148187030c071807503e60002071c0c31d86030c09d805d00a63a9408580e2827701d400082ff018606044a2813b047218ca071c0e301863b0403a838105cd04ee06180e31d8201d4000818107ca0b9c1c085f91d4a248c8478ec881c701d406180e300a6379c25e805d1d4a00e400082ff137e0f840c38ec902764364761413b8186038c02e8ea5029e00e40ef807481c701d40f780008187038c03a8001018611ec357822f03da01d400082ff0372011c17391551182082400b82bd07c20174103850701de04ea104c07500020bfc0dc828912e907b603a800105fe06e406089bf157a0fe46d58b0c82773c8c7ae89771fb9030e06180e38216014c00281b900ea00040f7897503020df41739163049a141c44f40c38186210c03a80c30372011c0718fc10166141c676888281c701d400080e3211e030c0dc807505ce0c0409881d31e45038e06181b900ea011c1738ced0162455449188c11f8e03bc7ee40c3818601d40008479008e07bc17f805d00a626fc1f0813b1e36386425e80e3030f166c4508b94827700040f7805d08f2011c0ef813b030e3c0a0efc00105fe26fc1f080c108f204c40f681df1eb507b63f786b683a7011c0f641b980ea00040e98075000206e4104810b047e014c0c04209837201d41048fc1008e0004173815322aa22cc388850700021abc0c68c8d097226cc70c41b98372042c03a8215000106e603a820905ce01d40dc800104220856029829d0ab50846000821118e2007c00d844e841308246948fcc841334a41044211808e45547ec88b3063e3872104c00103de01747ac81311e3d081e7e38f190c16202a100c06f0b0634220f9c7831d8d07be060844e8203141c0598047020107b605985070615070e28685072089061e060804702aa16543dc418588f2450a07ec507117503be28389d681b73adc0568e52813f011c336407580ea3d4407780531d7e3e9c06d80fd0172113c04f81851f6e0a2c0ac820904023ed20c2c47b046903f603a8fe101f9060605c844e81fb01d47d380db1f7e) (q (ReplayFast.packedGroup 6 0x360688009001a023c0488f9701c63e8c2ca899d0bf23d32071c4cf05c20e9417386691e250246047850701c6003406880470012055c0488fa30b2a0802048c0d101c6023c00087d702ae141c023806f0b06024468440e3801a03440048fa5011e141c05986c30bee3e8c26c88bd1262038c7cb868b06d60f84925828681c7023c2838001001200343618fa30d5648940ab85310b260ecc7a6408f801a034400080091f3611e40478f97013f1a8c5da408f80120034068808f1f463e6c023815701821af404c80770001026600483b911961fe2047c001085a3e6a006c0d1008600340478099013e038c7d880f187ee1a2a071c507099e20da04fc1570166141c023809f1106122c24287f6813f133c307409980860344006808f000203443eb875d0fae2674048c5930815023e04784cf01f6141c26780470122027a047c08f099e03ec00086ab0e2e141c26780470ef601ec7d98ced0fa643ac08a8f22811f055c0478099013f01ec7ee409982ae141c2678047012333b44c0408f80021aac38b8157008e084c3bd801f01220c44047899a8123055c0598507008e14c42fb859309b21dac8438104811f093465f82f705aa0df41c280f31e4501ee0598507044d0036068800d00e6000403d8fa90d461dba03dc0730e320004023815700f63f1c2ca83870d4631c400f8339131e29ec88090d312321d940cc875109fe0abc46f407b82ae01cc6958d2f0002011c3eb807b1ce2458c05587e90c4a0a1449b80f1081501ee3eb86ab00e61c643c589250172264c04f895d1e321df41cd8766801b03440048103008e000400686a300f63f247e385950e9e04b40a789a7118d01ee00086a308f22ed403d80771cd901ee7d880c108f2011c00080ab00561bd408f87fd1c2612f4092831f1152207c03d828501c60362006c00d1f923f1c2ca838712d20b9a006c001001a01de3888f3e801b242c06e800100ee3c840608157008e026473c80ab1dde1fe45338a5106fa00342c98e1f00a205cc0e7808f01223db2081c0010d56034438b804700860024081877b085a3ea43a78ced016205540839163124a1574345410780021aac0d09063022a3c62081c0010d56034438b804702ae040c08389250ef6084c38882f705aa0c5c37086df06fa311416c84f90ed606f425040f389f603cc2d4410782ae00043558717008e39c48b180ab1dde1fe445988cf0ef6084c00f833906fa1dac3b385930fc221644168a110972160c70b893705520b62082c37d0671040e000842d01a3010c7e680d101fb00247d040d39e9a04c478940d181a2034c08140d181a201cc082810701ba3ec4393864b003e03f2083c0010e3e1aac1a58586820b040c0688073077e0b9a081c0d100e63f12069c0d100e616543c488af219e034a07ec0d1000240147d8409f82ae011c1c283390b2e055c880883b21a63054472809f105a112c2b540d180863f34000812300123e8406881570206030423c800100ee03f48718e770156042c03cc6d300561ff472c407782ae0304023817c801b164c1be8047001a207c2229129024a01dc249807b00f209a40ea81cd020901de1be80ab004e003440f81250102041c1348223078a01da091c71108120b5461b86df082632aa07ac4e909d603d461b410b808e129c434810b09fe1bfc382875305ca277418b410b8fd21c443558bb709720c8c18882e50ea62c32068c0d102063b9c7d741038012010c0688fcd00021aac023874f1f8a141c3b640d181a203f6060800100c20b9406c84ff01c60a147ec8491008600247e685950325038e28f8711062e3db42f3854f09e616d427240d984b21e741ac40d19fb2010c7e28fcd0d863f6a049c04507ce227c1148103215d010e00880430126002406886411f7903460088f9900e63efc02280d1070e03647dc82ed02ee164c2938fba81b31b9c1c38011008a3d440a9876905ee00ac28d40d180223e640398fbf1f4e1ca434c87ad0bde0f844c38fb904b624ac8308fbb09c642da049c6410022010c0688f5100123e640228fbd01263e9c1c3815305ee439c7378fb900561352049c011008603447a887251f6a00247cc842507ee286c526824306fa02e4737802b01b23ee404983450a12265490f40d980220fdc0b18725059201d47dd40d18c82010c0088fb51f7e00247cc8fbd01a23e9c20e8fb900221a8c87c8fba81a31ca4008800900863e647df8fb508f63d442fe889d21c63ee2021c043018711ec392805280eb1f0c3d787db051d010e0ff804280c31c14586851f1b56139a021c0750e36010c03080d11fb21c6c00080c31f5e3f1473b802b0ed23d62068c0750e363f6403080750e36010c00080111f5e133c38880cb09d230dc36e82d3040d032e02380cb0fee22e425c90610a51030e388840905aa0b740684075930e0002029d0e30001010e004800108f63e8400bc71b21c5002600b800902463b0a00bc043001201d400b80c31f6e036402940c380ea002400b80c30cb60172061c0750012030c0218053002e3edc06cc47701931ab432640c3802e01d40088f510186058c008847b1f6a07ac34c86db0f59030e26780a5819a3eea00bc001001201d419a80172296029478d8233074209e43a48fcc814b000435788b50411005e03a801700c314ec00040178002010c00480751f9e166c0da80170186) (ReplayFast.packedGroup 6 0x19e203cc7230ab901de027809c80eb1c5c1b94061805a1052029c0011f71010e0048f9c8033133c0c1400b854a06c2004c1cb00110016005800500323b0c23d871b0022014c75f4019800a0064005871900863afc00080dd00c23af416483f700e90186002800b003201bc2c180431d7e000438c80091d76055c0308ec9137206ba030c0050016006403785830f8600240218ebf0c7e000438c8ebb00e63b0430787d709561e3c3d78e4b07ea04841a440438016137c00cc00500123aec00580190002010c7608479085a027c764890b1d79010e00c8005001218fc0068eae8033002c00280091d763afc06e80191d8203040438be5025e111c38b871d1d923af41c3815708820bdc1f24019801611dc0028ecb00123aec26785f70d4e0f8c5da8ec91d7a060c1c38157025e0bdc72580df01a100360d4838e80173b1c002c043001a00147db80091f3a002c03982f50129002e0048043000a3e74022800d1f6e002c7e080c11eaa02c40b78fab032e054c31884410189002e0028043001a3edc23b80091f3a133c04a800b01923f2a005cfb7099e02547e88ced113a05d2002c0050012002c00c800d09be3e62005c00d001200147cc8fa50032002c0308f9b0182066c7cf80dd0a722f94708803b02923e5c03b88cb013243f440388cf12322214410844700f248940f88f1280f3017c1058f4c80ef002406c80d280c30024002800b1f4a00347cc84cf016617dc06e807700c2060c708803b24ce1fe4831830b1f3e233c460859309fe1ab48d083e91252468c2c18e6b001e069410d8695081101de23b8acf1d0e0ee2030c00d099e001400c868b05ce0f841b580091f4a002c2fb80dd01663e6437c8f1301b239ac275810f07d212b441888bd014620842588e108033001407e400b82aa3d32002c00500f2003400580731f6a03c47d383bf1ea1002e7df80191f7201847d3800b004a01dc0448fb480ef3efc040800b80c23e9c0ab80450f423ed423c800b1cde084c070406185c20df47a890b70162055443487bf091a397a00ccfbf00323e9c0308fb500ee0094044c0dd005207ec0b981e31c2901de0308fb502ae01dc737800b88f2011405588db00150186030808183523d42030c5f70166055c02280a080333efc022871d02b61a2c170836b07c23d440aa8019124a39bc015822b002a027a00cc0b107d610cc1f0819d0aba0e4c7de81871e2d001600284df00f1001603c8149000a006404580610c721b4c06c81fb11c5006603c81490032018606e81d8803301e400680190292001405d80cf0daa0bb402280d5011203bc35380c1008a024404084ff043a017c0fd80610f8e3c82040c2ed008a02044c788ff1081020670f80811cf1024617680451c26038c736805f012103be06c80ee8113003403c80190292001405d8089019d03be07181fb12b23c82071cf151f6216641c5817681ab01147d98e2103f63c8c06c8e7b0156020446d84ff03a23f72067cfa902ae033c73884d5070e0f8c7e340cf808a036439f8f18817701147e18fad02ae07ec78e80d90a3602ac46d83e31fa9001603c80190292133c0598183017600142cf8cbf0a1212344e240bb8166011405d82ed0a12033c2fb830b0a02055c1f18fb0819f133c0c180b31f6638840ab853d01023c8c06c8e7a817702cc0228fd71f5a17dc0ab80a1888a1fe485888cf09ae121c8d0408b8306028200cc079003211dc6384019833601e400c80dd019e066c23b809f1f52055c04582131f8d022e7e48045070e0bdc73880ab047a0b9a00cc19b08ee01e402280e3030600640028639197e1b4c05c80d911c6022c5748bde8117263c46781508033022c05980450ff2038c0cd81830d5a1c4417384ad0c8e12948ed84e909fe160c007801900be1b8434981a505aa0b4c110408b8336038c0c18157023e384c02f80d91cda022c27588b71046035415f80ba81c71c74483408b9f6611ac7364079801a3eec03c807301163f1206cc47700be188a045c07900e6022c077818305ce038c06c40ef85ea01e206cc16d1fa5022e03c807301b2060c35680b3008a022c17386d50bf2038c25f906300be3c7c2cc8fd881c70efc31c40d9921201e2053c15b1079022e4aa8079801a3eec03c8fdb0bee02cc267804508ee1a9c07d808b1cee029c78f80d1221e3ebc0fa82e681a31a9c0a186d30e1d022e0048b6b08120b540918435061e118c38a808b0dc1029e353805f07fa1b4c25f40799f8a160403c800d1f76066c0608fd31cee3ebc17680ab005603745f28e1d0d4e3b9c7ec86091e3e017c10e84ff010205547ac40918482087203ccfc5001200347dd819b08ae030423c8157066a010c2c08fd305da39dc22380ab0e5601e40fd8f1e80f301140c581db02b207442dd807909fe088c05340619cb21a346fb400d80860024068800d1f3a0184039871900021f0c38886df05aa26dc0fc40619f3a0004030809101b23f4428384cf1eaa33b4077814d133a22e478d859320de41844828c8d097220bc70c40d99fa2133c7aa8ced01de41cc45c906f090a2412048cfab1f82023e23c809e80c300040308fc1011e03d43fb408f80021c4425c84551f9e11f406540698fee122c0c64061866a011c0008479085a3f3c1c380c1011e1a143fe8e19097a000406c806900c1023e0608a6714f60b54739823f1ddd)))) (q (q (ReplayFast.packedGroup 6 0x3b600580ed011221ac7dd408981da002c7dd84cf0cd6002c00283f50ae21e1404440ed824e002c0028777060e133c19a818301da00fc6ea84eb05ce20c40948e1c81db002c0028095004a0c1c0ab84cf098e002c00280bd0882114a048c091161d03a6005800481cf00ec76740e181721ff418286190bfe23aa027c3050c3203840848523032a184c02791ac81c306442918195060a228c3d486d90e0d037e06f815302ae3d9206fcf5f02aa3f8a06dcf13059e46dc79740d98a0a12f402090fa81ab21c47b040d196d613dc5e98d050ab204e4089407980f21a2a065c00b01f502a60548fba81930014014802b0b1902ee00682e6816f002c17340b188220262055c30d086e07a2054c47b0b1e0dac0c485a3127217ac0fb4071809e068c09e8070813b0ac421c9112810f00c404e808681270f9c2fd8157219e174a01ac03516060b5c049826505420dd2043c2b323e2021a04ec2a306dd026e018885c813302dc68c4093806a0342046c04d1751021e0ce82b304e5021627583e9042e123a011c4eb0ff2229c247400b8046067c00540458152011490a86428017371c00540458b1e0de466b400b806e034c0058023008a021477280e3010a002c01180450796004401b82cf1b7e09941428caf0e161c4406d809d13424092042c0850016008c0228011011a00dc32080d8810b002c0118045002202640428f7d207e38dc043903c810b002c01180450022023401b832701360f2c06a80851c7e39147078e47070e054c0494085879600a425e80b1070e02140a980aa810b021473484eb019502c68248f9302a6063204dc1c30136054c05880a31c8638fc722841d1c8d028e01484bd22f5026e0428f931f2210747ca40998c82008a022d1b701ce149c054841b0cb21ef431b80450c29021e01480868047008c23380230103056c03440238796371c01b80d30046002c01b82cf055a0c9c77c8dbf04ca0a141ab8caf01d21c2c34d872b0e261b1c38880ef0132037c064809b010240447198e8d1dc21454810408181020f9c829409b9d6e3dec4d08f8a8103054c07c402381ba02ec011806900ab01541b380e1006e424423b82050596098c13790a50c7a0d4c0f3809b0d360202034c03706ce424416580ed04de01a2011c3cb01ba02ec0ec8037012a002c16580ed01c6008c034837901460b3c1568dbf195e03a434d872b0e221b1c077c1670969008e06e80bb006e11dc005805f00460b3c77c8dbf0a6e32bc074872b0d8e222205dc0bb06ce424401b80dd01760d9c16580ed04de254c034c0690c79028e344868f0442028a076c03706da0f6c13140e986f200dc1678dbf195e108435d86a081c300dc23081e5031e097206ac2e90a92021205dcdc7006e034c01b926906f2038c0058037017640547758f7d077e40ca05dc08d059e36fc1e58caf050a1c2c38880bb1d72003477940bb934203540e18f910c8e4112022c0bb0089033e81390fa801b013400640a38b2230ea04bc4eb015e17dc015909480d32f644a04045819e05ac2f68bd302221cca005c00b11b2002c0cf800b0c0600441e582cb044202a4034901500d2002c30183cb05960884054801101463bac00590e700d2180c1e582cb044202a40088037008a025c04ecdbf20763a54142860480d3002c03480e10c060f2c165822101521c940ae803721ce028c772809d2049038630183cb05960884054901a80d30384026800b0c060f2c165822101521c940ae847b006e439c05180ed00d2036675c8efd059e0362034c06902a63e447c98e6909d612a2034c069020103860268096815305742c789d8812f002c042847b01da025c0a98363209102766df82850289025e392847b0b1e21841bc873b0d7e1a82005c11d0016025c77c90228017047407180e1012e060c1e58671059600dc00584df014602740ce83f51b7e21744ab828501520b941818ee5008a09b443490871dd2021473288c51ee5038e01b832681c3038401b80d281c3037404b803707960b2c77c8dbf10ba0f6c054828507960274153819d011a19c41fa895705ca09b44348ee91ee9036e8078edf1d1638c428a901881a702f442e40bb821a1cb45e98733054214440a3409781a6025c05d8037024e025477c82cf01b5037e02289ba81b73bdc8288f8d008a03660a98132819300ac0148ddc812f0f2c05d80971d1200dc0938095066a006477c85490192011401f8df081930b3c13283571b7e0a140ab8133019221a4442826d0eae0d0206ac02b0052377a069ce890175025e05d8097079600dc193810d02ae11dc01b80ed0afe028c3178299015602a40db40ab806e186c47a4097817602ac0ac803708ee025a068c2d704c102ae05d847702b200dc02f80230152055c353862102e603b48c68e99209202ac77940cf85de033a055c3870155033e5e9873320b2212205dc03700160f2c1658327059e36fc051809d04ca04dc2108285011a06741ab80ed036e0fd4054895705ca09b44348867212e03241c38b69107e054c0428eb71ef6440436680ba819319dc07490fc818b055c2b440bb9c1a08c46ee40ab80560ef2034c48500d1028e165800b013a09ac0ce83f50b39027e1ad8708813b0b141508b888133080c06d4095817a1e8a048c7050cce2c32046c045009a247a045c0110119022638c81b2810f02c411e40818022) (q (ReplayFast.packedGroup 6 0x1de027800480e330e4004406f817a029a034c04300223e62033c49100c100667d48e1300323e9a031c08d009625ba02fc03509d60f2c74040519a6a45da01ed08721a6234a016c0b51cc5009e028803500be00f47f880191c5600a4016803d1fe200448008051006a009c01190070a12019a01ec02d200e009c0118051006a02cc01e895b1c56371c7d0403d80be00f47f3402d80be3f9c016803d82a63da2016cfa1007a40040088ff1005a014401a802700460f2c7428507016600ac27588f2807b00b40288035004e008c059805f1fce055c3518fa1007a1fe40318ff11ed2014401a82ad23b5019e0168051006a191c7b4406380a200d40138023007a1d347b4403d9f4200ac01e402d804e008c02f8051006a011c01d8ff1003238aa013c02711460b3c7d04027a00e009c7f8802d1d0a014401a84eb015e036471580bd01363e82016c3cb1f41009e02d8fa1005a3cbc013803d87963a12013c051006a017c00c8e2b007a004480080af004e018c80483990bf23da2031c051006a02bc02f8fe7002240040ab80191c56009c35884bf0bee3a24805402d80b611dc0168fa080bf3e840ad846700d101460718fa0806b3e6c77c8ff8805b02f46c9401f912a006e6dd802d0036118422c8051041d006e02f803508ee0184492847708f600d402f8061005a11e470082c10d3a01ac00d80830009006e0ce801b003e1a741ad82bd00fe021c21c8961013e1c0c2a88169006a008423b8479004614bc112866120fa27a2016c005005a07941558076805b007c01685e50a1501860008f9880bf014423b8063000a01840338fa70002186449280f500de078403e805e80cf0274182802d0132078402f4061800a018c028806700c201c404cc1390d3e1a7404e802d073607843c0809915821d9a04ec139003e423408b81e88107007c230802d1a4101c603080050272018c028801f1146186416880aa80c3014423b84790106019c002806300c230bc2f3864880c3018c033809d0756001400f8349027216e40df81c500ee07a4038832500c201bc2d2409d88f2019c002806300a211dc04181dd00fb01dc03e879281070004076808280fb1a7c34e87d70d921d9a033c00500c60144033405f827200d400d802100ee1e4c04c908b039e01f402f83b08133006c00f82370131019e09c847b006a006c23b801f03ba01dc3c980670bba19942de8099862a046a043c01f1a420af421b819c80fb006c01081e1079e073a033c257126a0c72031c06300ce001423d869f08ee1a74043807d0ed606f42df85770c51021e1ee83df00ed019e028847b006a11dc2e183b50132019c04c847b006a01441da8f1b08f611dc2e1808681333c8423d803500a20ed423b85c3013a02647de409d88f63f3a04cc59712c60e147d840879e2e1654360896280cf11ec23b838b12c6166c2cc8fb680c7001400d801f027200b408c89c1086e0af2016c01f005a09ac16880b10575014600d801f00a2018c03380050272017c66180210d3e0bcc171835280ff007c15e8d21057210cc48d406780a2001434f802106aa0d4400d801f00ce0cc422d807713821944043406386be11a4010869f06a20d4c037800480a3008434f807f00a20e4c031835080ff008434f801f01320d541a9839f00fe0aea04cc01b003e00b41f883eb033a04fc16382b903ba3d12043c02d02e20262033c0210d3e019c1a8806f80de01f61e883cf00ed01be219802d18660674207809880cf04e400d801f081a018c3a585f30339018e1eb83d500ed017e00d801f087610f408c40358d3a03c2011c10500ce3b6c037858302023b4c0318ecd00be3b4475d8023013a17bc06288c921620fa41e58e4c80473aec03e8ecf00ce3b6c037858302023b4c0318ecd02ae017c7688087006a37a472692270f9212f4073802280fb019c26f8eda80cf017c76880670009018e031810480bf041402f80631d99017e19a80c100bd019e08281011da603742fb807d1c9a489c01584eb07d222dc45e8823219e0de48db8037057e019c06b8ecd041a27ec062407da42a0412031c1011da6037412a800480bf041423c82131db2017c085810480bf3b346f4807d00be036c031810480fb00a40808ed302ae037476780e7063e12f445488af000a207c8678105006e21841bc8405050a160c03e405f82023b4c06e847900be0432031c1011da6037423c818b0b32018c767819b09be3b5476d81fd07c21fec167800480c71244031810da1e20012085caa5000904260ce8b150e91041e0578470820b3b1c0058ed702070a4c14682cf07fe3574236825e82033b5c0228004815702ac1fc40e78082039a028c45900a2057c1c981e1039e35c40e440fd961a10e42d082ab01f9024621c809081fb0c5c3c0809081f7054c49040f9817a06ec15e82f306a501ce005807281eb0fbc4ed40f38e221c640378a83111e07e416a874281e30a4400440ef81da030e0058001000a0c140d3800b0002030c35184cf05ce013407780f102a602d40058005017a11047ec40f180160004002861907ea15c445182d5060a02f469080250da6079438885730d420aac628834b07b218f2077c6a30016001430c83f50ae2228c16a84cf060a0b9c05e8d210e3201bc91184db0b0603bc369837103ca18f2077c153016a002c00280bd094a117a061c00b0185) (ReplayFast.packedGroup 6 0x640068003001600147d38f511f6a00840aa8db3020e00fc0034019801a000c0058073000a3e9c7a88fbf02aa17ec0098fba802f003c00ac00304ce020a006c00f0006099c041800f0006002c0068fbf00e201cc7da400d8006002c737800d002a3ed423c82131f750056001800b099e13ac0578fbb00da1c5c45e86a5012601aa006c1570006002c00680ef000a39bc7de8fbf09d6043c05788e100da015c45e80d71ea10036006800300163ed2006c003001611e406080c9000a39bc7de80ab1c2a00fc00a4009801e00240058fab001e002c0bd8619060a1c14586852b184d0026004800b001a007c70b800b1c2a004600580ba801b0024006800b002202ec05e800b002e001e007845100320b9c7df80071f75005e00580a7003100460058fb50092002c0268fa91ce200847e4857d016d00360048011017a02ac0058fbd00163f1c34e800b001a01aa008c00b1c3d00260118017002200240138001011e3e5a008c011006e027c00d8e22802f02fc23c801d002e389200ec09f00620072011c023001611e405f80ab1c29008e007800b009e000200bc0170011008603780e880372634013401780b20232008c0370131003e001800b000a003c00b8000801f006c001800b000a003c267801108f615847d380ef1f7e008406485c505ce017405a839c80430044001800b1cde006c7d3800f01de3efc2678021210e20a417340218022000c005801b1f4e003c0778fbf08f6245c7dd86410e36149c7de90e30b260e1c19e80528037000c005800f099e004429d80010149003e00780030016000400280178c320c14023400f801e000c0058011002e03040548004802f00447da400f8006002c0088fb5001e000c13380d10182002c008847b000a3e9c73780ab0192385401f86411f7a005607d8f50801f000c00587f10009001e0aa80128007001c1568007006e10bc00140078012000e0138ef9010e009c003802100061244079807c800f005400b80df001e009c0018491010e00d43c5801b03a600b401180070072012c05e802500fa1a8c30c83051a420fe42198439086e1c2427f8d390b2603944f48213026900960078015002e037c04380350006006c0e98023017a00b40258039000e1e2c01286a3079618641828d2107f210cc21c84370e121c0c08c84ff09da34e4200859301ca27a2012c01b005a00e4003800f002a005c06f8087006a000c0e98023005e00947048e231c52018c06b88bd018d009605e809a8037021c001800f002a005c06f801b004a034c01a807b004500be0018065008200b45678027242a18d2016c087006a00bc05a802d07960b9a017c00f002a005c06f8087006a17dc0504015804e005401d8003010e0b9c033802f001e000c04380350e9a008c037802102f224cc2fc80270d160f843cd87cb016a0554351830511461c2438184ff065e03ac1858079008238b201dc02f004e003c0018087006a0014037801f05ce008473581550702043c7898595082e3e8a017c027004a263400dcacf0772006c044400f802e3e74013800f002b00dc4c6400f804e005c007805500564854740400f802e000c0438035001e02e405e8e811eca037c01184eb00a1003e007885d00a9003e00a800f002e023402140138e3a036422c846908c200bc1b080c300260f841e987b70e76160c40840038076000c022403b8076015600b80428077011400b808700aa020406f8017010e000c02f8035006e025401180b300aa389c01d8029088a42c44cc8fff0796018202ac0550305018604381c0808b009c77c8f98802f009c00b8561008a01a2023c6a3136219040488b0c802f011c23d8016808f009c0308085019a011c043803501b603fa023c01108f6011c06a84010045036e0438035079600b2066c087006a02d423d80ff0072011c01180bd011902160308f67010a0f2c7414085810e009c0668fe502a600d405a847b09d600ac8c38023080238a402084bd0ff2216446088a70b260212030c01100c102260128acf01120012009c0130211036600980f88193004c06440858026021202ac01300a90256009809481af004c10f40c580260762061c0130e9101d600980748163004c3bb40ab802623aa04fc013160d02760098be48133004c632401f8026007a046c01321e10226009812a810f021c07180430022038c04480050fe20182043c0870113040c004408781c61584002804f0006018203ec00900c101c6061808880c7124403140498016458a01ec00b009100be0098c988043009c77c8fa48007008403e8003004200bc01a8013012a075c0198e6b1b2e0f8405784eb1f3e111c01392250e323e942fb88bf00d900be54d80208007008415f807d00062a6c01a4003802602540eb802f1c2200cc7358f9f004a016c0388f97004e004c0ab80af09d611dc1f18fa30d4e46347d285f700da00f408388b7117a2214499800310462084867879504161e3406b407d802600dc04a407180e2111a010c005059e0082038c71d004d008600291b7004d00760048f98802703740ae8012802f005c01340138026002c046808700e201f40108083000a00047aa80770c323f041f080b5038e1374070823e8027004c00e885d00850236093808780e2056c7f1800b1f55020e7db800b1fdd01de03b817a80ff2dac79f8bd30dee034203ec41910c5))) (q (ReplayFast.packedGroup 4 0xc00580050c32228c2078305017a03f2003c00f0006002c0028fab1c26075c0278007003e3ea40268e6d0056008a009c01d002a0034001800b000a02c4007801b000600fc009815700e2002c0138015001a11dc1098024804f39dc04b8fda804b000c00d81570016001405e84cf005200fc0128e79098e1102012c00f000601c400d81570016001405e8029007e02bc08384410bee3f72009c015001a000c0058005099e004c00d8029007e02c4736802389d612b405b401d802a0034001800b000a2a6c00d80130006002c7d48157002a00340028095006639c47e280bd08ee00a401f8213002f3f1c00b84408027003c00e80030042006c014803f001602dc6768155071e000c005800500423f240098fc4803b000c0108015001a002c04580048037003c00a800d0006002c00d816f01ed006e00a800d0033000c0058a9b0009005600780150006002c0028001060a00645b58e728033003c001800b000a00041828015092201dc7e084bd007e02bc27580ce802b003c001800b000a00040278305002a005c065800b0002409c0514017815a02da00ac00f0006002c0008005060a013c008800300162dac738400d801e0054003c00d000e000c00580051f6a007c70a803f00520e3c173400d800e000c133807e800f000c00580171cde) (q (ReplayFast.packedGroup 3 0x2c002800d002a0002002c0030016001405e809c8013000c0058005066a000c0058e1d0e3a111c06c80750011001e0098007001e000c00580011c260314006400f8026001c001800b000a000405e800d08ee02ac00780030016004c00280070002003404a805b1c32055c0198dd50022006470b8071015e38842fb806d020e22f401e80d7016d0046001800b000a004c27484eb20da385a003c007001e000c0058005017a075c0278305001a01340088fc11c2e055c00f91631ce22c3400a87d7002d00460078003001600144518619081e0c1405e8071002203f470c4011801e000c005800503ae00340278010802b) (ReplayFast.packedGroup 0 0x26001c00480030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40955 : (runProg 6 (evenMask 217) (s40955,get4 s40955 0) p40955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h74 h77 h85 h98 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7615 u58 58),(R u1 Z3 1)⟩,⟨Z638,Z4912,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5788,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R Z6776 u58 58),Z2326,Z2326⟩⟩,⟨⟨Z174,Z3557,Z174,Z174⟩,⟨(R Z986 u81 81),Z5143,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6050,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2474 112),Z6964,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z310,Z3826,Z310,Z310⟩,⟨(R u85 Z1188 85),Z5289,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1983,(R Z6308 u77 77),Z1983,Z1983⟩,⟨(R Z2834 u117 117),Z7172,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R u74 Z507 74),Z4744,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1363,Z5563,Z1363,Z1363⟩,⟨Z2135,Z6532,Z2135,Z2135⟩,⟨(R u116 Z3087 116),(R Z7460 u77 77),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z7714,(R u65 Z32 65)⟩,⟨(R Z721 u77 77),Z4993,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1572,Z5836,Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R Z6805 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z190,Z3619,Z190,Z190⟩,⟨(R u116 Z1028 116),Z5184,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1798,(R Z6110 u77 77),Z1798,Z1798⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z7034 u58 58),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z351,Z3861,Z351,Z351⟩,⟨Z1224,Z5334,Z1224,Z1224⟩,⟨Z2018,(R Z6352 u18 18),Z2018,Z2018⟩,⟨(R u113 Z2933 113),(R Z7318 u18 18),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4772,Z525,Z525⟩,⟨Z1400,Z5654,Z1400,Z1400⟩,⟨Z2217,(R Z6620 u58 58),Z2217,Z2217⟩,⟨Z3138,(R (R Z7498 u18 18) u58 58),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,Z7796,(R u1 Z92 1)⟩,⟨(R Z774 u77 77),Z5059,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5872,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6862,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3670,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5217,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u116 Z1850 116),(R Z6158 u58 58),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2664 116),(R Z7087 u18 18),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z392,Z3878,Z392,Z392⟩,⟨(R (R Z1279 u17 17) u57 57),Z5391,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z6396 u18 18),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,Z7375,Z2999,Z2999⟩⟩,⟨⟨Z551,Z4818,Z551,Z551⟩,⟨(R u32 Z1424 32),Z5692,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2238,Z6698,Z2238,Z2238⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7539 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5086,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z6002,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R Z6932 u18 18) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨(R u118 Z1140 118),Z5259,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1919,Z6264,Z1919,Z1919⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7121,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5483,Z1337,Z1337⟩,⟨Z2083,Z6444,Z2083,Z2083⟩,⟨Z3043,(R Z7414 u77 77),Z3043,Z3043⟩⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z6728 u58 58),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3255,Z7580,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z7630 u58 58),(R u1 Z9 1)⟩,⟨Z643,Z4925,Z643,Z643⟩,⟨(R u32 Z1534 32),Z5819,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R Z6780 u77 77),Z2333,Z2333⟩⟩,⟨⟨Z178,Z3563,Z178,Z178⟩,⟨(R Z1014 u52 52),Z5147,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u34 Z1730 34),Z6070,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2478 112),Z6983,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z323,Z3830,Z323,Z323⟩,⟨Z1192,Z5302,Z1192,Z1192⟩,⟨Z1993,(R Z6320 u77 77),Z1993,Z1993⟩,⟨(R Z2839 u117 117),(R Z7299 u77 77),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R u74 Z511 74),Z4756,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1376,Z5574,Z1376,Z1376⟩,⟨Z2165,Z6576,Z2165,Z2165⟩,⟨Z3101,(R Z7466 u77 77),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3385,(R Z7730 u58 58),(R u34 (R u1 Z39 1) 34)⟩,⟨Z737,Z5007,Z737,Z737⟩,⟨(R u32 Z1578 32),Z5852,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6814,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R u116 Z1034 116),Z5189,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1809,Z6118,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7057,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨(R u96 Z1236 96),Z5356,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,(R Z6368 u18 18),Z2022,Z2022⟩,⟨(R u113 Z2939 113),Z7324,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z534,Z4776,Z534,Z534⟩,⟨Z1404,Z5661,Z1404,Z1404⟩,⟨Z2225,Z6628,Z2225,Z2225⟩,⟨Z3147,(R Z7514 u18 18),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,(R Z7815 u58 58),(R u1 Z102 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),(R Z5943 u58 58),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R Z6886 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z256,Z3701,Z256,Z256⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5231,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u116 Z1854 116),Z6166,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2674 116),(R Z7093 u18 18),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z3882,Z405,Z405⟩,⟨Z1287,Z5397,Z1287,Z1287⟩,⟨(R u48 Z2048 48),Z6408,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R Z7395 u58 58),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4823,Z559,Z559⟩,⟨(R u32 Z1431 32),Z5696,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R Z6706 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,(R Z7545 u18 18),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z154,Z3505,Z154,Z154⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨(R u96 Z1652 96),(R Z6020 u58 58),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R (R Z6943 u58 58) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨Z1155,Z5265,Z1155,Z1155⟩,⟨Z1924,(R Z6281 u58 58),Z1924,Z1924⟩,⟨Z2795,Z7127,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z489 74),Z4604,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1342,Z5524,Z1342,Z1342⟩,⟨(R (R Z2108 u33 33) u57 57),Z6500,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3048,(R (R Z7420 u58 58) u77 77),Z3048,Z3048⟩⟩,⟨⟨Z616,Z4878,Z616,Z616⟩,⟨(R Z1490 u21 21),Z5738,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2286 112),Z6735,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3262,Z7586,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7698,(R u65 Z20 65)⟩,⟨Z680,Z4931,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5826,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u77 77),(R Z6793 u18 18),(R Z2343 u77 77),(R Z2343 u77 77)⟩⟩,⟨⟨Z182,Z3569,Z182,Z182⟩,⟨Z1018,Z5160,Z1018,Z1018⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z6990,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z333,Z3853,Z333,Z333⟩,⟨Z1201,Z5306,Z1201,Z1201⟩,⟨Z2004,(R Z6336 u77 77),Z2004,Z2004⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7306 u77 77),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z516,Z4761,Z516,Z516⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨(R Z2183 u98 98),Z6594,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3115,(R (R Z7483 u58 58) u77 77),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,Z7772,(R u65 Z64 65)⟩,⟨Z748,Z5020,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5859,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6831,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3649,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1071 85),Z5200,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1813,Z6134,Z1813,Z1813⟩,⟨(R u113 Z2615 113),(R Z7069 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z375,Z3870,Z375,Z375⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,(R Z6373 u18 18),Z2026,Z2026⟩,⟨Z2985,Z7330,Z2985,Z2985⟩⟩,⟨⟨Z541,Z4781,Z541,Z541⟩,⟨Z1408,Z5675,Z1408,Z1408⟩,⟨Z2230,Z6646,Z2230,Z2230⟩,⟨(R Z3155 u117 117),(R Z7520 u18 18),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R Z7830 u58 58),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1639 32),Z5960,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),Z6893,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R u85 Z1129 85),Z5236,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6238 u18 18),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7099,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1304 u81 81),Z5404,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2064 112),Z6420,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7402 u18 18) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z563,Z4848,Z563,Z563⟩,⟨(R u96 Z1445 96),Z5703,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6713,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R Z7551 u18 18),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z159,Z3510,Z159,Z159⟩,⟨(R (R Z962 u17 17) u51 51),Z5122,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z6028,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2460 48),(R Z6951 u18 18),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨(R u85 Z1175 85),Z5271,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1954,Z6288,Z1954,Z1954⟩,⟨(R (R Z2808 u51 51) u53 53),Z7145,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z4676,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1349 74),Z5543,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2116,Z6508,Z2116,Z2116⟩,⟨Z3052,(R Z7436 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z622,Z4885,Z622,Z622⟩,⟨(R u85 Z1503 85),Z5744,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2304,(R Z6745 u58 58),Z2304,Z2304⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7602 u58 58),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7708,(R u65 Z25 65)⟩,⟨(R Z697 u10 10),Z4950,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u77 77),(R Z6799 u18 18),(R Z2347 u77 77),(R Z2347 u77 77)⟩⟩,⟨⟨Z186,Z3615,Z186,Z186⟩,⟨Z1023,Z5171,Z1023,Z1023⟩,⟨(R (R Z1788 u33 33) u51 51),Z6096,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7013 u58 58),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z347,Z3857,Z347,Z347⟩,⟨(R u32 Z1215 32),Z5328,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,(R Z6344 u77 77),Z2014,Z2014⟩,⟨(R u113 Z2924 113),(R Z7312 u18 18),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z520,Z4768,Z520,Z520⟩,⟨Z1395,Z5597,Z1395,Z1395⟩,⟨Z2205,Z6602,Z2205,Z2205⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7492 u18 18),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7781,Z88⟩,⟨Z770,Z5053,Z770,Z770⟩,⟨(R u96 Z1602 96),Z5867,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6854,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3663,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5204,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u116 Z2660 116),(R (R Z7079 u58 58) u77 77),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1266,Z5378,Z1266,Z1266⟩,⟨Z2030,(R Z6388 u18 18),Z2030,Z2030⟩,⟨(R Z2994 u114 114),Z7352,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z545,Z4791,Z545,Z545⟩,⟨Z1412,Z5684,Z1412,Z1412⟩,⟨Z2234,(R Z6690 u58 58),Z2234,Z2234⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7535 u18 18),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z5077,Z921,Z921⟩,⟨(R u96 Z1644 96),Z5978,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z6918 u18 18),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z276,Z3713,Z276,Z276⟩,⟨(R u118 Z1134 118),Z5249,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6250,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z7105,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4172,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5414,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u112 Z2071 112),Z6436,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R (R (R Z7408 u18 18) u58 58) u77 77),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4861,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5707,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6720,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R (R Z7564 u18 18) u58 58),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z163,Z3531,Z163,Z163⟩,⟨Z979,Z5136,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2469 48),(R Z6957 u18 18),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z299,Z3822,Z299,Z299⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨(R u118 Z1966 118),(R (R Z6296 u18 18) u77 77),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2830,Z7157,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z501 74),Z4732,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1353 74),Z5554,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2128,(R Z6524 u58 58),Z2128,Z2128⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7453 u77 77),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z630,Z4903,Z630,Z630⟩,⟨(R Z1515 u77 77),Z5766,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2313,Z6766,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7609 u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7616,(R u1 Z4 1)⟩,⟨Z639,Z4915,Z639,Z639⟩,⟨(R u32 Z1531 32),Z5791,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z6777,Z2327,Z2327⟩⟩,⟨⟨Z175,Z3559,Z175,Z175⟩,⟨(R Z988 u81 81),Z5144,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u34 Z1727 34),Z6052,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2475 112),Z6967,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z320,Z3827,Z320,Z320⟩,⟨(R u85 Z1189 85),Z5291,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1984,(R Z6314 u77 77),Z1984,Z1984⟩,⟨(R Z2835 u117 117),(R (R Z7293 u18 18) u77 77),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R u74 Z508 74),Z4745,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨Z2136,Z6570,Z2136,Z2136⟩,⟨(R u116 Z3092 116),(R Z7461 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3372,(R Z7715 u58 58),(R (R u65 Z34 65) u81 81)⟩,⟨Z724,Z4996,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5837,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6807,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z191,Z3620,Z191,Z191⟩,⟨Z1029,Z5185,Z1029,Z1029⟩,⟨Z1799,(R Z6112 u77 77),Z1799,Z1799⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7035 u58 58),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z352,Z3862,Z352,Z352⟩,⟨(R u96 Z1229 96),Z5338,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,(R Z6358 u18 18),Z2019,Z2019⟩,⟨(R u113 Z2934 113),(R Z7319 u18 18),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z529,Z4773,Z529,Z529⟩,⟨Z1401,Z5657,Z1401,Z1401⟩,⟨Z2219,Z6622,Z2219,Z2219⟩,⟨Z3141,(R Z7499 u18 18),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,Z7802,(R u1 Z99 1)⟩,⟨Z775,Z5062,Z775,Z775⟩,⟨(R u96 Z1607 96),Z5923,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z6878 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R (R (R Z1120 u18 18) u21 21) u54 54),Z5225,(R (R (R Z1120 u18 18) u21 21) u54 54),(R (R (R Z1120 u18 18) u21 21) u54 54)⟩,⟨Z1851,(R Z6160 u58 58),Z1851,Z1851⟩,⟨(R u116 Z2671 116),(R Z7088 u18 18),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z401,Z3879,Z401,Z401⟩,⟨(R (R Z1280 u17 17) u57 57),Z5393,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),(R Z6398 u18 18),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,Z7376,Z3005,Z3005⟩⟩,⟨⟨Z554,Z4820,Z554,Z554⟩,⟨(R u32 Z1425 32),Z5693,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,Z6700,Z2239,Z2239⟩,⟨(R u118 Z3189 118),(R Z7542 u18 18),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z139,Z139⟩,⟨(R (R Z933 u81 81) u114 114),Z5087,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z6014,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6933 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z286,Z3735,Z286,Z286⟩,⟨(R u118 Z1141 118),Z5260,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1920 u117 117),Z6266,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7124,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u74 Z1339 74),Z5505,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,Z6446,Z2084,Z2084⟩,⟨Z3044,(R Z7415 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z600,Z4867,Z600,Z600⟩,⟨Z1472,Z5730,Z1472,Z1472⟩,⟨(R u112 Z2279 112),Z6729,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3258,Z7581,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z7631 u58 58),(R u1 Z12 1)⟩,⟨Z644,Z4926,Z644,Z644⟩,⟨(R u32 Z1535 32),Z5823,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,(R Z6785 u77 77),Z2335,Z2335⟩⟩,⟨⟨Z179,Z3564,Z179,Z179⟩,⟨(R (R Z1015 u18 18) u52 52),Z5148,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6074,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2479 112),Z6984,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z326,Z3831,Z326,Z326⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨Z1995,(R Z6322 u77 77),Z1995,Z1995⟩,⟨Z2840,(R Z7300 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z512,Z4757,Z512,Z512⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,⟨(R u74 Z2166 74),Z6588,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3105,(R Z7470 u77 77),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3388,(R Z7731 u58 58),(R u34 (R u1 Z42 1) 34)⟩,⟨Z740,Z5014,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5855,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z6815 u58 58),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u116 Z1035 116),Z5192,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1810,Z6120,Z1810,Z1810⟩,⟨(R u113 Z2612 113),Z7060,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3867,Z359,Z359⟩,⟨(R u96 Z1238 96),Z5357,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,(R Z6369 u18 18),Z2023,Z2023⟩,⟨Z2942,Z7325,Z2942,Z2942⟩⟩,⟨⟨Z536,Z4778,Z536,Z536⟩,⟨Z1405,Z5662,Z1405,Z1405⟩,⟨Z2226,Z6640,Z2226,Z2226⟩,⟨Z3150,(R Z7515 u18 18),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3443,(R Z7816 u58 58),(R u1 Z103 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1630 32),Z5954,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2405 48),(R Z6887 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z258,Z3703,Z258,Z258⟩,⟨(R u85 Z1126 85),Z5232,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1864 116),Z6168,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7094 u18 18),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1292,Z5399,Z1292,Z1292⟩,⟨(R u48 Z2050 48),Z6414,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7396 u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z560,Z4825,Z560,Z560⟩,⟨(R u32 Z1432 32),Z5697,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R Z6708 u58 58),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R Z7548 u18 18),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z155,Z3506,Z155,Z155⟩,⟨(R Z957 u17 17),Z5107,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1653 96),Z6022,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6946 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,⟨Z1165,Z5266,Z1165,Z1165⟩,⟨(R u34 Z1931 34),(R Z6282 u58 58),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2796,(R Z7142 u58 58),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z491 74),Z4632,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1343 74),Z5526,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6502,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3049,(R Z7421 u77 77),Z3049,Z3049⟩⟩,⟨⟨Z619,Z4880,Z619,Z619⟩,⟨(R u85 Z1497 85),Z5741,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2287 112),Z6737,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z7701,(R u65 Z21 65)⟩,⟨(R Z693 u10 10),Z4932,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1549 96),Z5827,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u77 77),(R Z6795 u18 18),(R Z2344 u77 77),(R Z2344 u77 77)⟩⟩,⟨⟨Z183,Z3579,Z183,Z183⟩,⟨(R u116 Z1019 116),Z5165,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1770,(R Z6090 u58 58),Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z7001,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z336,Z3854,Z336,Z336⟩,⟨(R u32 Z1206 32),Z5308,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,(R (R Z6338 u58 58) u77 77),Z2007,Z2007⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7307 u18 18),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z517,Z4763,Z517,Z517⟩,⟨Z1389,Z5583,Z1389,Z1389⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨Z3121,(R (R Z7486 u58 58) u77 77),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3397,(R Z7773 u58 58),(R u74 (R u65 Z66 65) 74)⟩,⟨Z749,Z5024,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6832,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1076 85),Z5201,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨(R u113 Z2616 113),(R Z7071 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z377,Z3871,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,(R Z6374 u18 18),Z2027,Z2027⟩,⟨Z2988,Z7349,Z2988,Z2988⟩⟩,⟨⟨Z542,Z4782,Z542,Z542⟩,⟨Z1409,Z5681,Z1409,Z1409⟩,⟨Z2231,Z6648,Z2231,Z2231⟩,⟨(R Z3156 u117 117),(R Z7521 u18 18),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R Z7831 u58 58),(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),Z5966,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6894,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5242,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z1893 u33 33),(R Z6240 u18 18),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7100,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4124,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1305 u81 81),Z5406,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2065 112),Z6422,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3026,(R (R Z7403 u18 18) u77 77),Z3026,Z3026⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6715,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3235,(R (R Z7561 u18 18) u58 58),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z160,Z3512,Z160,Z160⟩,⟨Z967,Z5127,Z967,Z967⟩,⟨(R u96 Z1657 96),Z6030,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z6952 u18 18),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z296,Z3764,Z296,Z296⟩,⟨(R u85 Z1177 85),Z5273,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1958 118),Z6290,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7149 u58 58),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z4696,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1350 74),Z5547,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2121,Z6518,Z2121,Z2121⟩,⟨(R (R Z3074 u52 52) u58 58),(R Z7440 u77 77),(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z624,Z4887,Z624,Z624⟩,⟨Z1505,Z5745,Z1505,Z1505⟩,⟨Z2305,Z6746,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7603,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R Z7709 u58 58),(R u65 Z27 65)⟩,⟨(R u74 Z714 74),Z4957,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,(R Z6802 u18 18),Z2348,Z2348⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨(R u116 Z1024 116),Z5173,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6098,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z7014,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z348,Z3858,Z348,Z348⟩,⟨(R u32 Z1218 32),Z5330,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,(R Z6346 u77 77),Z2015,Z2015⟩,⟨(R u113 Z2927 113),(R Z7313 u18 18),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z521,Z4769,Z521,Z521⟩,⟨Z1396,Z5603,Z1396,Z1396⟩,⟨Z2209,Z6604,Z2209,Z2209⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7493 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3428,(R Z7791 u58 58),(R u1 Z89 1)⟩,⟨(R Z771 u77 77),Z5056,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1603 96),Z5868,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6855,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5206,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u34 Z1820 34),Z6144,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u116 Z2661 116),(R Z7082 u18 18),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨(R Z1275 u17 17),Z5380,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2035 48),(R (R Z6390 u18 18) u58 58),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2996 u114 114),Z7368,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z546,Z4795,Z546,Z546⟩,⟨(R u32 Z1418 32),Z5685,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,(R Z6692 u58 58),Z2235,Z2235⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z7536 u18 18) u58 58),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z5080,Z926,Z926⟩,⟨(R u96 Z1645 96),Z5986,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6919,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z281,Z3715,Z281,Z281⟩,⟨(R u118 Z1137 118),Z5250,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1899,Z6252,Z1899,Z1899⟩,⟨(R u118 Z2780 118),Z7106,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4212,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z5417,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨(R u112 Z2073 112),(R Z6438 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3037,(R (R Z7409 u18 18) u77 77),Z3037,Z3037⟩⟩,⟨⟨(R Z591 u10 10),Z4862,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6723,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3252,(R (R Z7565 u18 18) u58 58),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z164,Z3536,Z164,Z164⟩,⟨(R Z983 u81 81),Z5137,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6042 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6958 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨(R u85 Z1185 85),Z5286,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1970 118),(R Z6298 u77 77),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2831,(R Z7167 u58 58),Z2831,Z2831⟩⟩,⟨⟨(R u74 Z504 74),Z4734,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1355,Z5560,Z1355,Z1355⟩,⟨Z2131,Z6526,Z2131,Z2131⟩,⟨(R u116 Z3080 116),(R Z7454 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z632,Z4904,Z632,Z632⟩,⟨(R u32 Z1520 32),Z5772,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6768,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7610,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7617,(R u1 Z5 1)⟩,⟨Z640,Z4916,Z640,Z640⟩,⟨(R u32 Z1532 32),Z5810,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6778,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3560,Z176,Z176⟩,⟨Z989,Z5145,Z989,Z989⟩,⟨(R u50 (R u34 Z1728 34) 50),Z6058,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2476 112),(R Z6968 u58 58),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z321,Z3828,Z321,Z321⟩,⟨(R u85 Z1190 85),Z5294,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1989,(R Z6316 u77 77),Z1989,Z1989⟩,⟨(R Z2836 u117 117),(R Z7294 u77 77),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u74 Z509 74),Z4746,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1374,Z5565,Z1374,Z1374⟩,⟨(R u34 Z2138 34),Z6572,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u116 Z3093 116),(R Z7464 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z7727 u58 58),Z35⟩,⟨Z735,Z4997,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5848,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6809,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨(R u116 Z1030 116),Z5186,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1800,(R Z6114 u18 18),Z1800,Z1800⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7054 u18 18),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨(R u96 Z1232 96),Z5339,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,(R Z6360 u18 18),Z2020,Z2020⟩,⟨(R u113 Z2936 113),Z7321,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z530,Z4774,Z530,Z530⟩,⟨Z1402,Z5658,Z1402,Z1402⟩,⟨Z2223,Z6624,Z2223,Z2223⟩,⟨Z3143,(R Z7500 u18 18),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R Z7812 u58 58),(R u1 Z100 1)⟩,⟨Z777,Z5064,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5938,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6881 u58 58),Z2401,Z2401⟩⟩,⟨⟨Z249,Z3680,Z249,Z249⟩,⟨(R u85 Z1122 85),Z5227,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1852 116),Z6162,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2672 116),(R Z7091 u18 18),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z3880,Z403,Z403⟩,⟨Z1281,Z5395,Z1281,Z1281⟩,⟨(R u48 Z2045 48),(R Z6400 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7380 u58 58),Z3006,Z3006⟩⟩,⟨⟨Z557,Z4821,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5694,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,(R Z6702 u58 58),Z2240,Z2240⟩,⟨(R u118 Z3201 118),(R (R Z7543 u18 18) u58 58),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R (R Z934 u81 81) u114 114),Z5091,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z6016,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6935 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨(R Z1922 u117 117),Z6268,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7125 u58 58),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u74 Z486 74),Z4512,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1340,Z5508,Z1340,Z1340⟩,⟨(R Z2105 u33 33),Z6448,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3046,(R Z7416 u77 77),Z3046,Z3046⟩⟩,⟨⟨(R u74 Z605 74),Z4868,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6732,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,Z7584,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3326,Z7632,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z671,Z4927,Z671,Z671⟩,⟨(R u96 Z1546 96),Z5824,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z6786 u77 77),Z2338,Z2338⟩⟩,⟨⟨Z180,Z3566,Z180,Z180⟩,⟨Z1016,Z5153,Z1016,Z1016⟩,⟨(R u50 (R u34 Z1732 34) 50),Z6076,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2480 112),Z6985,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z330,Z3832,Z330,Z330⟩,⟨Z1194,Z5304,Z1194,Z1194⟩,⟨Z1996,(R Z6324 u77 77),Z1996,Z1996⟩,⟨(R Z2865 u52 52),(R (R Z7304 u58 58) u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z513,Z4758,Z513,Z513⟩,⟨Z1383,Z5577,Z1383,Z1383⟩,⟨(R u74 Z2169 74),(R Z6590 u58 58),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,(R (R Z7471 u58 58) u77 77),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,Z7732,(R u65 Z62 65)⟩,⟨Z741,Z5015,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5856,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6816,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3645,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1036,Z5194,Z1036,Z1036⟩,⟨Z1811,Z6126,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R Z7065 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,⟨(R u96 Z1241 96),Z5359,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,(R Z6370 u18 18),Z2024,Z2024⟩,⟨Z2982,Z7328,Z2982,Z2982⟩⟩,⟨⟨Z538,Z4779,Z538,Z538⟩,⟨Z1406,Z5666,Z1406,Z1406⟩,⟨Z2228,(R Z6642 u58 58),Z2228,Z2228⟩,⟨(R Z3152 u117 117),(R Z7518 u18 18),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3445,Z7817,(R u1 Z104 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5956,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z6888,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z261,Z3704,Z261,Z261⟩,⟨(R u85 Z1127 85),Z5233,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1866 u98 98),(R Z6234 u77 77),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7096,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3885,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1293,Z5401,Z1293,Z1293⟩,⟨(R u112 Z2058 112),Z6416,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7398 u18 18) u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z561,Z4839,Z561,Z561⟩,⟨(R u96 Z1440 96),Z5700,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6710,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,(R (R Z7549 u18 18) u58 58),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z156,Z3508,Z156,Z156⟩,⟨(R (R Z959 u17 17) u51 51),Z5108,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z6024,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z6948 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1167,Z5267,Z1167,Z1167⟩,⟨(R Z1948 u54 54),(R Z6284 u58 58),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2797,Z7143,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z492 74),Z4644,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1347 74),Z5529,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z6504,Z2110,Z2110⟩,⟨Z3050,(R Z7422 u77 77),Z3050,Z3050⟩⟩,⟨⟨Z620,Z4881,Z620,Z620⟩,⟨Z1499,Z5742,Z1499,Z1499⟩,⟨Z2292,Z6739,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7597,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z7702 u58 58),(R u65 Z23 65)⟩,⟨(R Z694 u10 10),Z4946,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5828,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u77 77),(R Z6797 u18 18),(R Z2345 u77 77),(R Z2345 u77 77)⟩⟩,⟨⟨Z184,Z3595,Z184,Z184⟩,⟨Z1021,Z5167,Z1021,Z1021⟩,⟨Z1783,(R Z6092 u58 58),Z1783,Z1783⟩,⟨(R u112 Z2484 112),(R Z7006 u58 58),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z345,Z3855,Z345,Z345⟩,⟨(R u32 Z1209 32),Z5309,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,(R (R Z6340 u58 58) u77 77),Z2009,Z2009⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7309 u18 18),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z518,Z4764,Z518,Z518⟩,⟨Z1390,Z5585,Z1390,Z1390⟩,⟨Z2203,Z6598,Z2203,Z2203⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7487 u58 58) u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,Z7774,(R u65 Z67 65)⟩,⟨Z767,Z5046,Z767,Z767⟩,⟨(R u96 Z1600 96),Z5864,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6836 u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3658,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1082 85),Z5202,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z7074 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z378,Z3872,Z378,Z378⟩,⟨Z1254,Z5374,Z1254,Z1254⟩,⟨Z2028,(R Z6376 u18 18),Z2028,Z2028⟩,⟨Z2991,(R Z7350 u58 58),Z2991,Z2991⟩⟩,⟨⟨Z543,Z4783,Z543,Z543⟩,⟨Z1410,Z5682,Z1410,Z1410⟩,⟨Z2232,Z6650,Z2232,Z2232⟩,⟨(R Z3157 u117 117),(R Z7531 u18 18),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),(R Z5970 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R Z6898 u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z270,Z3710,Z270,Z270⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5247,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6242,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2774 118),Z7103,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1306 u81 81),Z5407,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2067 112),Z6424,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3030,(R (R Z7404 u18 18) u77 77),Z3030,Z3030⟩⟩,⟨⟨Z565,Z4859,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5705,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6717 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,(R Z7562 u18 18),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z161,Z3514,Z161,Z161⟩,⟨Z968,Z5132,Z968,Z968⟩,⟨(R u96 Z1658 96),Z6032,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z6955 u18 18),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z297,Z3820,Z297,Z297⟩,⟨(R u85 Z1178 85),Z5275,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1959,Z6292,Z1959,Z1959⟩,⟨(R (R Z2813 u51 51) u53 53),Z7150,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z499 74),Z4708,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1351,Z5549,Z1351,Z1351⟩,⟨Z2122,Z6520,Z2122,Z2122⟩,⟨(R Z3075 u58 58),(R (R Z7441 u58 58) u77 77),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z626,Z4899,Z626,Z626⟩,⟨(R u85 Z1507 85),Z5746,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,Z6747,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7604,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,Z7710,(R u65 Z28 65)⟩,⟨(R u74 Z715 74),Z4971,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1560 96),Z5833,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R (R Z6803 u18 18) u58 58),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z188,Z3617,Z188,Z188⟩,⟨(R u116 Z1025 116),Z5174,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6100,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7015,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z349,Z3859,Z349,Z349⟩,⟨(R u32 Z1219 32),Z5332,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6348 u77 77),Z2016,Z2016⟩,⟨(R u113 Z2928 113),(R Z7316 u18 18),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4770,Z522,Z522⟩,⟨Z1397,Z5649,Z1397,Z1397⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨Z3132,(R Z7494 u18 18),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,(R Z7794 u58 58),(R u1 Z90 1)⟩,⟨(R Z772 u77 77),Z5057,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1604 96),Z5870,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6859,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3666,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5211,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u34 Z1822 34),Z6154,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2662 116),(R Z7084 u18 18),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R (R Z1276 u17 17) u57 57),Z5381,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R (R Z6392 u18 18) u58 58),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2997 u114 114),Z7373,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z547,Z4816,Z547,Z547⟩,⟨(R u32 Z1419 32),Z5689,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6694,Z2236,Z2236⟩,⟨(R Z3181 u58 58),(R Z7537 u18 18),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z930 u81 81),Z5081,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5994,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6921,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z282,Z3716,Z282,Z282⟩,⟨Z1138,Z5252,Z1138,Z1138⟩,⟨Z1901,Z6258,Z1901,Z1901⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7119,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4224,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1335,Z5453,Z1335,Z1335⟩,⟨(R u112 Z2074 112),(R Z6440 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3038,(R (R Z7410 u18 18) u77 77),Z3038,Z3038⟩⟩,⟨⟨(R u74 Z593 74),Z4863,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1457 96),Z5720,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6724,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3253,(R Z7566 u18 18),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z165,Z3546,Z165,Z165⟩,⟨(R Z984 u81 81),Z5139,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z6046 u18 18),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2472 112),Z6962,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z308,Z3824,Z308,Z308⟩,⟨(R u85 Z1186 85),Z5287,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1972 u98 98),(R Z6300 u77 77),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2832,(R Z7170 u58 58),Z2832,Z2832⟩⟩,⟨⟨(R u74 Z505 74),Z4739,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1360,Z5561,Z1360,Z1360⟩,⟨Z2133,Z6528,Z2133,Z2133⟩,⟨Z3082,(R (R Z7458 u58 58) u77 77),Z3082,Z3082⟩⟩,⟨⟨Z633,Z4909,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5784,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z6770,Z2315,Z2315⟩,⟨Z3317,Z7611,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R Z7627 u58 58),(R u1 Z8 1)⟩,⟨Z641,Z4917,Z641,Z641⟩,⟨(R u32 Z1533 32),Z5816,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z6779 u18 18) u77 77),Z2332,Z2332⟩⟩,⟨⟨Z177,Z3561,Z177,Z177⟩,⟨(R (R Z1013 u18 18) u52 52),Z5146,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6066,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2477 112),Z6969,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z322,Z3829,Z322,Z322⟩,⟨Z1191,Z5298,Z1191,Z1191⟩,⟨Z1990,(R Z6318 u77 77),Z1990,Z1990⟩,⟨(R Z2837 u117 117),(R Z7296 u77 77),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z510 74),Z4751,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,⟨(R (R Z2159 u10 10) u58 58),Z6574,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3094,(R (R Z7465 u58 58) u77 77),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,Z7729,(R u1 Z36 1)⟩,⟨Z736,Z5001,Z736,Z736⟩,⟨(R u32 Z1577 32),Z5849,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6811,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨(R u116 Z1031 116),Z5188,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1808,(R Z6116 u18 18),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7055,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z356,Z3864,Z356,Z356⟩,⟨(R u96 Z1235 96),Z5353,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,(R Z6366 u18 18),Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7323,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z531,Z4775,Z531,Z531⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨Z2224,Z6626,Z2224,Z2224⟩,⟨Z3144,(R Z7513 u18 18),Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,Z7814,(R u1 Z101 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),(R Z5942 u58 58),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),(R Z6882 u58 58),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z251,Z3699,Z251,Z251⟩,⟨(R u85 Z1124 85),Z5230,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1853,Z6164,Z1853,Z1853⟩,⟨(R u116 Z2673 116),(R (R Z7092 u18 18) u58 58),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z3881,Z404,Z404⟩,⟨Z1284,Z5396,Z1284,Z1284⟩,⟨(R u48 Z2047 48),Z6406,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z7392 u58 58),Z3009,Z3009⟩⟩,⟨⟨Z558,Z4822,Z558,Z558⟩,⟨(R u32 Z1430 32),Z5695,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2241,(R Z6704 u58 58),Z2241,Z2241⟩,⟨(R u118 Z3202 118),(R Z7544 u18 18),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z153,Z3503,Z153,Z153⟩,⟨Z936,Z5097,Z936,Z936⟩,⟨(R u96 Z1651 96),(R Z6018 u58 58),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6939 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨Z1154,Z5264,Z1154,Z1154⟩,⟨(R Z1923 u117 117),Z6280,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2787,Z7126,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z488 74),Z4536,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1341 74),Z5522,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6498,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3047,(R Z7419 u77 77),Z3047,Z3047⟩⟩,⟨⟨(R u74 Z606 74),Z4877,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R Z6734 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3261,(R Z7585 u58 58),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,Z7697,(R u65 Z19 65)⟩,⟨Z679,Z4928,Z679,Z679⟩,⟨(R u96 Z1547 96),Z5825,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,(R (R Z6790 u58 58) u77 77),Z2342,Z2342⟩⟩,⟨⟨Z181,Z3568,Z181,Z181⟩,⟨Z1017,Z5155,Z1017,Z1017⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6086,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2481 112),(R Z6989 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z332,Z3852,Z332,Z332⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨Z2002,(R Z6334 u77 77),Z2002,Z2002⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7305 u77 77),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z515,Z4760,Z515,Z515⟩,⟨Z1385,Z5580,Z1385,Z1385⟩,⟨(R u74 Z2172 74),(R Z6592 u58 58),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3109,(R Z7472 u77 77),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3394,Z7769,(R u74 (R u65 Z63 65) 74)⟩,⟨Z747,Z5019,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5857,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6817,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1070 85),Z5198,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1812,Z6128,Z1812,Z1812⟩,⟨(R u113 Z2614 113),(R (R Z7068 u18 18) u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z3869,Z372,Z372⟩,⟨(R u96 Z1242 96),Z5361,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,(R Z6371 u18 18),Z2025,Z2025⟩,⟨Z2984,(R Z7329 u58 58),Z2984,Z2984⟩⟩,⟨⟨Z539,Z4780,Z539,Z539⟩,⟨Z1407,Z5671,Z1407,Z1407⟩,⟨Z2229,(R Z6644 u58 58),Z2229,Z2229⟩,⟨(R Z3153 u117 117),(R (R Z7519 u18 18) u58 58),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,Z7829,(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1638 32),Z5958,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6892,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z262,Z3706,Z262,Z262⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5234,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1871,(R Z6236 u77 77),Z1871,Z1871⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7098,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1301 u81 81),Z5402,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2061 112),Z6418,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7400 u18 18) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z562,Z4843,Z562,Z562⟩,⟨(R u96 Z1444 96),Z5702,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6712,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,(R Z7550 u18 18),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z158,Z3509,Z158,Z158⟩,⟨(R (R Z960 u17 17) u51 51),Z5113,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z6026,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6950 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨(R Z1169 u21 21),Z5269,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u118 Z1953 118),Z6286,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2807,Z7144,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z495 74),Z4648,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1348,Z5531,Z1348,Z1348⟩,⟨Z2112,Z6506,Z2112,Z2112⟩,⟨Z3051,(R Z7435 u77 77),Z3051,Z3051⟩⟩,⟨⟨Z621,Z4882,Z621,Z621⟩,⟨(R u85 Z1501 85),Z5743,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2295,Z6741,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7598,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z7703,(R u65 Z24 65)⟩,⟨Z695,Z4948,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5829,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2346 u77 77),(R Z6798 u18 18),(R Z2346 u77 77),(R Z2346 u77 77)⟩⟩,⟨⟨Z185,Z3613,Z185,Z185⟩,⟨(R u116 Z1022 116),Z5168,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1787 u33 33),Z6094,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2485 112),Z7007,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z346,Z3856,Z346,Z346⟩,⟨(R u32 Z1210 32),Z5312,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2013,(R Z6342 u77 77),Z2013,Z2013⟩,⟨(R u113 Z2921 113),(R Z7311 u18 18),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4766,Z519,Z519⟩,⟨Z1394,Z5586,Z1394,Z1394⟩,⟨Z2204,Z6600,Z2204,Z2204⟩,⟨(R Z3128 u57 57),(R Z7490 u18 18),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3424,Z7775,(R u74 (R u65 Z69 65) 74)⟩,⟨Z768,Z5052,Z768,Z768⟩,⟨(R u96 Z1601 96),Z5865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6853 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5203,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨(R u116 Z2659 116),(R Z7075 u77 77),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z379,Z3873,Z379,Z379⟩,⟨Z1255,Z5376,Z1255,Z1255⟩,⟨Z2029,(R Z6386 u18 18),Z2029,Z2029⟩,⟨(R Z2993 u114 114),Z7351,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z544,Z4789,Z544,Z544⟩,⟨Z1411,Z5683,Z1411,Z1411⟩,⟨Z2233,Z6652,Z2233,Z2233⟩,⟨Z3158,(R Z7532 u18 18),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,Z5076,Z920,Z920⟩,⟨(R u96 Z1643 96),(R Z5974 u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6899,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z272,Z3712,Z272,Z272⟩,⟨Z1133,Z5248,Z1133,Z1133⟩,⟨(R (R Z1896 u33 33) u53 53),Z6244,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2775 118),(R Z7104 u58 58),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,Z5413,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6434,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R (R Z7407 u18 18) u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z588 u10 10),Z4860,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5706,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6718,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3248,(R Z7563 u18 18),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z162,Z3515,Z162,Z162⟩,⟨Z971,Z5134,Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z6956 u18 18) u58 58),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z298,Z3821,Z298,Z298⟩,⟨Z1180,Z5277,Z1180,Z1180⟩,⟨(R u118 Z1960 118),(R (R Z6294 u18 18) u77 77),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2823,(R Z7155 u58 58),Z2823,Z2823⟩⟩,⟨⟨(R u74 Z500 74),Z4720,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1352 74),Z5551,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2125,(R Z6522 u58 58),Z2125,Z2125⟩,⟨(R Z3077 u52 52),(R Z7443 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z628,Z4900,Z628,Z628⟩,⟨(R u85 Z1510 85),Z5749,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2312,(R Z6765 u18 18),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7605,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,Z7711,(R u65 Z30 65)⟩,⟨(R u74 Z716 74),Z4992,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1561 96),Z5834,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6804 u18 18),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z189,Z3618,Z189,Z189⟩,⟨Z1027,Z5183,Z1027,Z1027⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u113 Z2518 113),(R Z7031 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z350,Z3860,Z350,Z350⟩,⟨(R u32 Z1221 32),Z5333,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,(R Z6350 u18 18),Z2017,Z2017⟩,⟨(R u113 Z2930 113),(R (R Z7317 u18 18) u58 58),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z524,Z4771,Z524,Z524⟩,⟨Z1398,Z5652,Z1398,Z1398⟩,⟨Z2214,(R Z6618 u58 58),Z2214,Z2214⟩,⟨Z3137,(R Z7497 u18 18),Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R Z7795 u58 58),(R u1 Z91 1)⟩,⟨(R Z773 u77 77),Z5058,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),Z5871,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R Z6860 u58 58),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨(R Z1843 u52 52),Z6156,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2663 116),(R Z7086 u18 18),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z391,Z3877,Z391,Z391⟩,⟨(R (R Z1278 u17 17) u57 57),Z5390,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6394 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),(R Z7374 u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z548,Z4817,Z548,Z548⟩,⟨(R u32 Z1420 32),Z5691,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z6696,Z2237,Z2237⟩,⟨(R Z3182 u54 54),(R Z7538 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5083,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5998,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z6929 u58 58),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨(R u118 Z1139 118),Z5257,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1906,Z6260,Z1906,Z1906⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7120,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u74 Z1336 74),Z5459,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2076 112),Z6442,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R Z7412 u77 77),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z595 74),Z4864,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1458 96),Z5723,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6727,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3254,Z7579,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z173,Z3555,Z173,Z173⟩,⟨(R Z985 u81 81),Z5140,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1725 34),(R Z6048 u18 18),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2473 112),Z6963,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z309,Z3825,Z309,Z309⟩,⟨(R u85 Z1187 85),Z5288,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1977,(R Z6306 u77 77),Z1977,Z1977⟩,⟨Z2833,(R Z7171 u58 58),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z506 74),Z4742,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1362,Z5562,Z1362,Z1362⟩,⟨Z2134,Z6530,Z2134,Z2134⟩,⟨(R u116 Z3086 116),(R Z7459 u77 77),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z634,Z4910,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z6772,Z2319,Z2319⟩,⟨Z3319,Z7614,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40955 ok40955)
