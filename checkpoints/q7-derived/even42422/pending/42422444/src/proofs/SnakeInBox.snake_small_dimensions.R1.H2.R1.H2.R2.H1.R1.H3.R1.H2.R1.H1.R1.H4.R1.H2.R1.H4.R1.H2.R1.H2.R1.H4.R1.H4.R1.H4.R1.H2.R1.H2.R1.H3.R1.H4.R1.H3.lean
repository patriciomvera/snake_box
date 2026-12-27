import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s36570 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 130855172161606) (lf 1106053)) (node (lf 94569275629700) (lf 8855337970971087274030) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515681) (lf 17248370730) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 765690007481827342) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 9150548940839411433544) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 7305550239107557474312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 7305793443383040573466) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82208726765350394861289480) (lf 9371765728147973521432) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 1157536164036034568) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 8707773004689676255240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 909817292601770020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738740763) (lf 9371927861033094037534) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 1157533966220705818) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 8560172032700990390284) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 909820588720734250) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 130855440597066) (lf 11208302727)) (node (lf 26940786663461) (lf 9372026949020989390894) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924391109) (lf 17248600134) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 909805195557945358) (lf 1827025) (lf 1827025))) (node (node (lf 112709673787525) (lf 7379400270195359711248) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 9372081008709192351820) (lf 130303739125925) (lf 130303739125925)) (node (lf 113263389532298) (lf 8781343808202534502408) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826438094895) (lf 129752707727386) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990681) (lf 7379472334386467536924) (lf 12147990681) (lf 12147990681)) (node (lf 16174686353) (lf 747686058225090572) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 9127755784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127525053) (lf 11006804004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069837) (lf 7527172394363048755240) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 1157532867380150308) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 909804098328018956) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 1044928579958013994) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989886728962057) (lf 3211625) (lf 15570223208) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 7896134305132256542774) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575174) (lf 1157554862176436328) (lf 117661167575174) (lf 117661167575174)) (node (lf 66528037642281) (lf 1062927585304739854) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 7379472327789397770256) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 9372062999808240975958) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7231871349203642138632) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991999184944) (lf 91270471270436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429708441) (lf 9150566931048665137180) (lf 14429708441) (lf 14429708441)) (node (lf 12416622757) (lf 10805673996) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 7231817308207136849932) (lf 14027448521) (lf 14027448521)) (node (lf 2105599) (lf 7453376409769309945894) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 9150548923247225389096) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 1157518573862993958) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1071933685047869452) (lf 8389369947) (lf 8389369947)) (node (lf 3506477) (lf 8560199085085080240196) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379382255801213173892) (lf 3277173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9372062984415078187066) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 5682227753418909384712) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960523) (lf 90170288537626) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955783) (lf 9371846788543219826704) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971431) (lf 1319041) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 7305793433487435923464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528305913909) (lf 8781532974780047196196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774792) (lf 7600896314765679738910) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639543) (lf 78073983287310) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429731908) (lf 738667312621846540) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293449) (lf 7453367404769078444074) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 9150503889449974857772) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 17248337958) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 7305649321597894688782) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 13154304068) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9463472261) (lf 3293515) (lf 1062960569982271562) (lf 9463472261)) (node (lf 1324087980348211239) (lf 7822347324439237607470) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105505) (lf 1157554859760517188) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 765690009897746446) (lf 17114587343) (lf 17114587343))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 9372026963314640552008) (lf 59926403964965) (lf 59926403964965)) (node (lf 58829174317131) (lf 8707502788712033533960) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573168812) (lf 107762474844186) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 79724190736521) (lf 9372026936926361485336) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 1157554855733985288) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967751) (lf 1044909887320637448) (lf 131405666967751) (lf 131405666967751)) (node (lf 140754200363224) (lf 1071946878650302500) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 120407194837147) (lf 7527046293573482151976) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 1157554856941944858) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 107761535320076) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 909820591002435626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 1071984262045827154) (lf 13355835527)) (node (lf 57727112241161) (lf 7527172400960118521908) (lf 57727112241161) (lf 57727112241161)) (node (lf 116561924366468) (lf 1157554860163170378) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810641) (lf 909805197973864462) (lf 1810641) (lf 1810641))) (node (node (lf 112711552835717) (lf 6198817656675055681552) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 9371909873022863589454) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 6125057697579801018376) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735727) (lf 10335715354) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670937) (lf 7895990175650529263644) (lf 14295670937) (lf 14295670937)) (node (lf 1532087) (lf 882794047046451212) (lf 1532087) (lf 1532087)) (node (lf 8781650092566125265038) (lf 6272532573176966791180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826975227999) (lf 7453250308979743342630) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10478164998020239958028) (lf 8855337967672552390696) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 1157536165915082788) (lf 12685107373) (lf 12685107373)) (node (lf 104575551798932480008470554) (lf 1062926485121810444) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3227943) (lf 1062942978467528746) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 15972860014) (lf 92919001325703)) (node (lf 128104447402121) (lf 9371909859828724056118) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 17248878696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098088) (lf 9530408974) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1216014783430770703) (lf 9371720687753653223440) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 61026049810471) (lf 9372063002007264231514) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 8707610875103090622472) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 765702102109732900) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224775) (lf 9372062967922403770396) (lf 12282224775) (lf 12282224775)) (node (lf 1396180759832100919) (lf 738678859104550926) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948557) (lf 8707556834106585333772) (lf 16174948557) (lf 16174948557)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 10671579279) (lf 9372080988917983051816) (lf 10671579279) (lf 10671579279)) (node (lf 4228243487) (lf 1157533967026012198) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 6051225688587089690638) (lf 6241820701) (lf 6241820701)) (node (lf 3473717) (lf 111063828348996) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379454317793767399556) (lf 3277175) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966160048171) (lf 9150503904843137646664) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128107132035271) (lf 7453115184498247565320) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 8560036932408750424090) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600770206283894702214) (lf 7896134284241535614992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 1157509775756574728) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 8707745983091911983112) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 7453376408669798318116) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12416393353) (lf 8043681222930297585694) (lf 12416393353) (lf 12416393353)) (node (lf 12416639157) (lf 1071945231530573838) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 7305658327697637818380) (lf 14832804037) (lf 14832804037)) (node (lf 3293453) (lf 8781532978078582079530) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 9298086849239174463532) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 1157533967294447658) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 8707601871202370748430) (lf 6376087631) (lf 6376087631)) (node (lf 3260741) (lf 8781560015069509140550) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1155205) (lf 3457359) (lf 8781695125257353756746) (lf 1155205)) (node (lf 100617059377319) (lf 9298086850338686091310) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 909835987185123398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 8707745986390446866446) (lf 778333) (lf 778333))) (node (node (lf 1207006484530167821) (lf 3539327) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 59926403915789) (lf 8855365009061525962828) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246157188956235) (lf 78074452492296) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1957999) (lf 108861986488346) (lf 1957999) (lf 1957999))) (node (node (lf 6493974569610265067656) (lf 6862900449926877265948) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879702697) (lf 141296371941384) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 9127477256) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820747) (lf 7600842277067709333544) (lf 120407194820747) (lf 120407194820747)) (node (lf 12550758555) (lf 88521021767706) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 8707754992490189996044) (lf 16711885015) (lf 16711885015)) (node (lf 3473693) (lf 1062942977796227114) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3539297) (lf 15838576722) (lf 1122313)) (node (lf 57728185999397) (lf 9372062981116543303732) (lf 57728185999397) (lf 57728185999397)) (node (lf 179225630408775) (lf 17248632906) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 1071934784022396942) (lf 2105561) (lf 2105561))) (node (node (lf 7527046280383705464964) (lf 7526983229984559317008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 9372062995410194464846) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625469003) (lf 7453223270889304653832) (lf 59929625469003) (lf 59929625469003)) (node (lf 139654084812974) (lf 7305658340891777351716) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 14295670917) (lf 7600896313666168111132) (lf 14295670917) (lf 14295670917)) (node (lf 64325524299813) (lf 88520081948684) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 639588118403596300) (lf 7583965263) (lf 7583965263)) (node (lf 115457138711701987074490430) (lf 765703204037279782) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506572230797) (lf 8855355982071061905448) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 1071946882073083940) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427466) (lf 9395912716) (lf 122060556427466) (lf 122060556427466)) (node (lf 3506473) (lf 130853293113386) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110510650499205) (lf 3375473) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 9372080996614564446262) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 17248911468) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880520) (lf 7231862351899992031258) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 87420906365063) (lf 7600842263873569800208) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 9372081032898448162936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 7453250292487068925960) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 765702104391434276) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100066162573446) (lf 6862963501421172195358) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416639143) (lf 765700456868823054) (lf 12416639143) (lf 12416639143)) (node (lf 16174948497) (lf 6125057699778824273932) (lf 16174948497) (lf 16174948497)) (node (lf 3416479) (lf 111061815083046) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 8855220876281263800364) (lf 12819095695) (lf 12819095695)) (node (lf 12819325103) (lf 141298384912422) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 693632413443768334) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 13154009156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 96218878664843) (lf 9150512912042392404040) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455598217) (lf 8781280757807751200776) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 7305676349792728727578) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842271574514024582) (lf 6198808653873847435288) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715651750) (lf 1157516372826439688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556295) (lf 7453376393276635529224) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826975031351) (lf 8781541981979301953572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612379) (lf 8043708244528061857822) (lf 2080612379) (lf 2080612379)) (node (lf 12416622761) (lf 9529729038) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 7305676342096147333132) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293455) (lf 7453376411968333201450) (lf 3293455) (lf 3293455))) (node (node (lf 160531650773029) (lf 9372080991117006307372) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564849) (lf 1044928582843695146) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 90169483231246) (lf 8523604055) (lf 8523604055)) (node (lf 3211591) (lf 1044943972181098566) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1613957) (lf 3293523) (lf 1062960570519355466) (lf 1613957)) (node (lf 95668787273862) (lf 8855419035764380090414) (lf 95668787273862) (lf 95668787273862)) (node (lf 117111747322053) (lf 1157552660871446598) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 8560181040999756775438) (lf 729169) (lf 729169))) (node (node (lf 95118293049483) (lf 8043465042451602014224) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292621) (lf 9150666036628746534988) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221707) (lf 7231817306008113594376) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826572574799) (lf 8707908122574102265882) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252833928) (lf 7379454319987958022172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1157503178955145228) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 129751499767816) (lf 131406606491847) (lf 131406606491847)) (node (lf 14020102025498824900668) (lf 129753378816036) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 981886983952629915) (lf 8855256902879259574312) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107771) (lf 747687708901818404) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 909804096046317580) (lf 14564368537) (lf 14564368537)) (node (lf 3408159) (lf 11409178666) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 1062977063327989864) (lf 40134926082057)) (node (lf 97318121824421) (lf 8855337975369133785142) (lf 97318121824421) (lf 97318121824421)) (node (lf 113812943986823) (lf 17247944786) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 8707908115977032499214) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171471) (lf 7527028265980833103888) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9150566962934502342742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 8781388844198808289288) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 8707610890496253411364) (lf 1974385) (lf 1974385))) (node (node (lf 116560313385092) (lf 9150485866255372320796) (lf 116560313385092) (lf 116560313385092)) (node (lf 1515701) (lf 1157554856002420748) (lf 1515701) (lf 1515701)) (node (lf 7583965257) (lf 639588120819515404) (lf 7583965257) (lf 7583965257)) (node (lf 1056895) (lf 8560172046994641551398) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615939724) (lf 7896134297435675148328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 11007172644) (lf 16980091037) (lf 16980091037)) (node (lf 120960977551514) (lf 1062926485658894348) (lf 120960977551514) (lf 120960977551514)) (node (lf 3244331) (lf 7453376426261984362564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 9150566947541339553850) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 17247944820) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 8707601877799440515098) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113811198713999) (lf 7896044212248988041232) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 141303082745889) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 8781415865796572561416) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464106941382832) (lf 7453367401470543560740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117659959279750) (lf 7895990176750040891422) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819292327) (lf 891801246435426318) (lf 12819292327) (lf 12819292327)) (node (lf 6107619411) (lf 7453223273088327909388) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 9150485875051465343020) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 1157555957258895398) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 84671925010446) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 129755526299716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 95669055742090) (lf 9150539933640156676168) (lf 95669055742090) (lf 95669055742090)) (node (lf 8560262142083443769540) (lf 5682236760618164142088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788193594314407980) (lf 8781415875692177211418) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 44531361898509) (lf 8043492068447412797464) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 1157532865501102088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330887) (lf 8781541966586139164680) (lf 61029271330887) (lf 61029271330887)) (node (lf 2039929) (lf 8560199067492894195748) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 8043744273325080887326) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 1157516374034399258) (lf 16711622825) (lf 16711622825)) (node (lf 122060287959238) (lf 8707628891700623392780) (lf 122060287959238) (lf 122060287959238)) (node (lf 3457297) (lf 8781541985277836836906) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 8043618181331607306286) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 1071950180607967274) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 91268994875406) (lf 8523603999) (lf 8523603999)) (node (lf 3342663) (lf 8707908146763358076998) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1138821) (lf 3162443) (lf 13288505414) (lf 1138821)) (node (lf 98967322140804) (lf 9150485876150976970798) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 1157533969039278148) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 8560054940210190172174) (lf 14967038159) (lf 14967038159))) (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 9371909869724328706120) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 7453124191697502322696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057627309) (lf 8560172040397571784730) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849072140) (lf 8043618169236979400728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288703017) (lf 88519813513224) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 8781559980984648679432) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445950812216) (lf 111061680865316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 9372026940224896368670) (lf 6107389979) (lf 6107389979)) (node (lf 1414164371881811994) (lf 88521021472794) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901717) (lf 8707745985290935238668) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 8560199070791429079082) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13556940874) (lf 13355786375)) (node (lf 31338833174565) (lf 9372062977818008420398) (lf 31338833174565) (lf 31338833174565)) (node (lf 954875284611965060) (lf 111061479604298) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105567) (lf 8560199055398266290190) (lf 2105567) (lf 2105567))) (node (node (lf 95118293082253) (lf 7600761199080276983824) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 8043744299713359953998) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860459298954) (lf 693629117190586376) (lf 119860459298954) (lf 119860459298954)) (node (lf 13503584177088541573166) (lf 1071941381495046170) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14295474329) (lf 9371720694350722990108) (lf 14295474329) (lf 14295474329)) (node (lf 12550856885) (lf 1157516373094875148) (lf 12550856885) (lf 12550856885)) (node (lf 8191291231262545068174) (lf 9127772168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140754468700348) (lf 11006820388) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10478020867438799962124) (lf 7600959370658021179432) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107757) (lf 891802896977936420) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 909804098462236684) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326245) (lf 127554758180906) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 130857722298476) (lf 84122371432583)) (node (lf 128104984289447) (lf 9150512902146787754038) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661570228358) (lf 1157555961688080488) (lf 117661570228358) (lf 117661570228358)) (node (lf 62129453998121) (lf 129751902421006) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1215997190170869775) (lf 7527046280379342618640) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 26941189316623) (lf 9372081014206750490710) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 7305658325498614562824) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279995991998988336) (lf 7231889378995314442276) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282175623) (lf 9298140883638609985564) (lf 12282175623) (lf 12282175623)) (node (lf 12685058213) (lf 17248124940) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 7305604284502109274124) (lf 16174948559) (lf 16174948559)) (node (lf 2105597) (lf 891803991187963942) (lf 2105597) (lf 2105597))) (node (node (lf 10551960982613844549658) (lf 9298239969427482083368) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309039) (lf 882796797234806822) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 130851279847436) (lf 6241869853) (lf 6241869853)) (node (lf 3457327) (lf 8707773037675025088580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454313395251101828) (lf 3342709) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438747504683) (lf 9372080998813587701818) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125765) (lf 6272523563778688778248) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960491) (lf 6272640667264605274138) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198697607) (lf 7600977371862391160848) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105904783) (lf 1157502079175065608) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 7453367386077380771848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 882795694703280164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253513) (lf 8043618172535514284062) (lf 1253513) (lf 1253513)) (node (lf 8120639541) (lf 141296774299662) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 90169349013516) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3326217) (lf 882798990956462122) (lf 3326217) (lf 3326217))) (node (node (lf 1319071) (lf 9298077842039919706156) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 882798996258062378) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 7453223274187839537166) (lf 16980353181) (lf 16980353181)) (node (lf 3178821) (lf 909835981883523142) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1122437) (lf 3342667) (lf 1071967769371230282) (lf 1122437)) (node (lf 161631296618535) (lf 7896134300734210031662) (lf 161631296618535) (lf 161631296618535)) (node (lf 9445588753034933305504) (lf 1157555959272161348) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 93468018163726) (lf 14966972575) (lf 14966972575))) (node (node (lf 1206988891270283277) (lf 3441023) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 33538124898317) (lf 9298276015816687157320) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829979623499) (lf 8781289765007005958152) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957301805228) (lf 891797394118197274) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 97316511015053) (lf 9372062965723380514840) (lf 97316511015053) (lf 97316511015053)) (node (lf 7583703081) (lf 1071945231127920648) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1062924286098554888) (lf 114912858267791) (lf 114912858267791)) (node (lf 140754200363192) (lf 90167872995364) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 102814874558603) (lf 7600833269868454576168) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325099) (lf 1157555956453589018) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 7453376395475658784780) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 909820591136653354) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3473761) (lf 15570108498) (lf 1368199)) (node (lf 26940786647049) (lf 9371864822732938641460) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1157555959674814538) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 111060204470286) (lf 2105565) (lf 2105565))) (node (node (lf 112711552966797) (lf 6346391609265000529936) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 9150666037728258162766) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688581) (lf 6272631650169745866760) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507191861423) (lf 10335731738) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12147990661) (lf 8855220867485170778140) (lf 12147990661) (lf 12147990661)) (node (lf 12483739828) (lf 1157532865769537548) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092016033906830) (lf 7231763265011608305676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826975227967) (lf 765703201621360678) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10537361549) (lf 9371846801737359360040) (lf 10537361549) (lf 10537361549)) (node (lf 12685107357) (lf 90170758676516) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 1071933684510769164) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309863) (lf 129753781469226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370119) (lf 3211631) (lf 15972876398) (lf 110511187370119)) (node (lf 97318121808009) (lf 9150666024534118629430) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 1157555961956515948) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 9530425358) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 87420906365067) (lf 6862972500923845558288) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770743823) (lf 9372081016405773746266) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 747672312853348360) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107217) (lf 8560054952304818077732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429708423) (lf 9372080982320913285148) (lf 14429708423) (lf 14429708423)) (node (lf 11437512784544570728486) (lf 1157515273717448718) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027432081) (lf 8781343810401557757964) (lf 14027432081) (lf 14027432081)) (node (lf 3219847) (lf 8707773021182350671910) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 7527055302971760164908) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 909818394999078950) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 6272586617472006963214) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 1044942872669470788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3309943) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965354539) (lf 9298077857433082495048) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107668906183) (lf 630578720125583368) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 747682208457998362) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7600842263877932630150) (lf 9372026932528314974224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 747672307484598280) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 8781532959386884407304) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511255) (lf 891802891676336164) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416393353) (lf 7600977379558972555294) (lf 12416393353) (lf 12416393353)) (node (lf 12416639145) (lf 1157555955648282638) (lf 12416639145) (lf 12416639145)) (node (lf 120960776315076) (lf 8560036924712169029644) (lf 120960776315076) (lf 120960776315076)) (node (lf 3326221) (lf 882798993238163498) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 9371873825534146887724) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 909820591874850858) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 8781388847497343172622) (lf 8523604059) (lf 8523604059)) (node (lf 3293509) (lf 909835984165224518) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 11074117765) (lf 3162451) (lf 1044946172144058442) (lf 11074117765)) (node (lf 96218610196615) (lf 9371873826633658515502) (lf 96218610196615) (lf 96218610196615)) (node (lf 178125984563269) (lf 1157536168196784198) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 8781532962685419290638) (lf 778329) (lf 778329))) (node (node (lf 86321394720907) (lf 5756068777307456864272) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 9298086866831360507980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486246157188972619) (lf 6051225685288554807304) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826572574827) (lf 111061009776666) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674566190327676371080) (lf 7600770212876601507868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 10805641224) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491851) (lf 8781695088973470040072) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329366109) (lf 8781713118765142343716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073901723) (lf 8855220874082240544808) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 10335035418) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384921) (lf 8781541968785162420236) (lf 14564384921) (lf 14564384921)) (node (lf 3490077) (lf 1071950177185185834) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 15972810834) (lf 22541666230281)) (node (lf 57727112224777) (lf 9372080995515052818484) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167279687) (lf 141302814277714) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 78073110872078) (lf 1777825) (lf 1777825))) (node (node (lf 7527046286980976582794) (lf 7895918111459421437968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 9372081009808703979598) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 738665111182671880) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957436039342) (lf 7453232293481722200100) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 98966516727940) (lf 7896044218846057807900) (lf 98966516727940) (lf 98966516727940)) (node (lf 1387172460931514421) (lf 76974471659532) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436465169) (lf 8559928838321111941132) (lf 5436465169) (lf 5436465169)) (node (lf 140754602934462) (lf 93469628776486) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12684861581) (lf 9150503887250951602216) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 1157555957124677668) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 8707908114877520871436) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522857) (lf 93466408157226) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 8043699252721969889338) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 141303217029230) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880488) (lf 7305649328194964455450) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 96216999387271) (lf 7895990169053459496976) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510375) (lf 88520082333708) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 765686708946944008) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014928) (lf 765702104525652004) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117658348617862) (lf 8043555122140730982430) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819292327) (lf 1157518572252381198) (lf 12819292327) (lf 12819292327)) (node (lf 50033618231379) (lf 6272631652368769122316) (lf 50033618231379) (lf 50033618231379)) (node (lf 3449251) (lf 11140743206) (lf 3449251) (lf 3449251))) (node (node (lf 14966579343) (lf 9371729710346070769708) (lf 14966579343) (lf 14966579343)) (node (lf 12819325087) (lf 1157552658723962918) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8781343811501069385742) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 8781695121958818873412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 9371873840927309676616) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 630578722407284744) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 765696604551594010) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 8043483061248158040088) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 765700456466169864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 891787498513547272) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537923154006) (lf 891802893958037540) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 8855364983772758523934) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 17248141326) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 7453250294686092181516) (lf 65427317907527) (lf 65427317907527)) (node (lf 3375377) (lf 891806190211219498) (lf 3375377) (lf 3375377))) (node (node (lf 160532187643941) (lf 7822230230848925761582) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 1157552658992398378) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 6272640660667535507470) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 1062958370959016006) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13221798021) (lf 3342675) (lf 1062960570653573194) (lf 13221798021)) (node (lf 100066833784966) (lf 9371927869829187059758) (lf 100066833784966) (lf 100066833784966)) (node (lf 112713432342661) (lf 1157554859894734918) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194915959185433296928) (lf 8707754993589701623822) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479093899) (lf 5829873768000938803216) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577771) (lf 9372026965513663807564) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416439435) (lf 7305604282303086018568) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574767) (lf 8781695098869074690074) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 679963) (lf 7527028272577902870556) (lf 679963) (lf 679963)) (node (lf 16174686381) (lf 725164211797442572) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 1071931485890396168) (lf 122609439662223) (lf 122609439662223)) (node (lf 14020102025498824769596) (lf 1071946879053185060) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 981886983818403978) (lf 9150404808059149271080) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074925) (lf 1157516374705487908) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 8560199054298754662412) (lf 16711885001) (lf 16711885001)) (node (lf 3178789) (lf 8707908131370195288106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972293469110281) (lf 3309923) (lf 129757942218856) (lf 1188972293469110281)) (node (lf 101716168335525) (lf 9150485880549023481910) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 671777) (lf 118210990497927) (lf 118210990497927)) (node (lf 2900074) (lf 8781695092272004923406) (lf 2900074) (lf 2900074))) (node (node (lf 25840603766799) (lf 7600815242275805528080) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 9150666042126304673878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625468941) (lf 738665113598590984) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 8781397866791225835556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313417860) (lf 8043699236229295472668) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058213) (lf 1157555955514064908) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 78074720927756) (lf 5436416017) (lf 5436416017)) (node (lf 1056893) (lf 8707745999584586399782) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 8855364989270316662824) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 11006910500) (lf 4228341815) (lf 4228341815)) (node (lf 122060489179290) (lf 1062926485793112076) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309867) (lf 891820483862380612) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 9298140900131284402234) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 2105460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 8781388854094412939290) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 8043618164838932889616) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 141303216980001) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 765686711228645384) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818463007429755056) (lf 882795692421578788) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 8043564129339985739806) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 1157533965415399438) (lf 3825655861) (lf 3825655861)) (node (lf 1522266157846528083) (lf 738667310205927436) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3383707) (lf 11141021734) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 7600977387255553949740) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 141298385190950) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 6125057700878335901710) (lf 16980353237) (lf 16980353237)) (node (lf 3473729) (lf 1071964471373447236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 102266125508746) (lf 9298113886230101524552) (lf 102266125508746) (lf 102266125508746)) (node (lf 7969930299079227113608) (lf 6051171642093026263048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749316948012) (lf 765696606833295386) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 26939175854089) (lf 7600815246673852039192) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 891801246032773128) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 891787500929466376) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528440393833) (lf 8707773020082839044132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 8855419026968287068190) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 882794047985975322) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 8781415867995595816972) (lf 5973401685) (lf 5973401685)) (node (lf 3490065) (lf 891806192492920874) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 8855274920576303972398) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 1157555957527330858) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 7231889366900686536718) (lf 14967070935) (lf 14967070935)) (node (lf 3424585) (lf 127556637229126) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1138823) (lf 3195211) (lf 13288521798) (lf 1138823)) (node (lf 98967590576260) (lf 9371846805035894243374) (lf 98967590576260) (lf 98967590576260)) (node (lf 1450145) (lf 1157536168062566468) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 8707628892800135020558) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898341) (lf 9150666034429723279432) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 639585919380340744) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 8707745992987516633114) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072136) (lf 9371864807339775852568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 141296371646472) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 909801899438981128) (lf 131405666967755) (lf 131405666967755)) (node (lf 113643749955258445145505848) (lf 1044925280483426340) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421711769739) (lf 9372062969021915398174) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107371) (lf 141297579606042) (lf 12685107371) (lf 12685107371)) (node (lf 5973385241) (lf 8781532961585907662860) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 8707773023381373927466) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171591) (lf 3375457) (lf 13556957258) (lf 1171591)) (node (lf 22542605918217) (lf 9372080992216517935150) (lf 22542605918217) (lf 22542605918217)) (node (lf 112163609419908) (lf 1044946175029739594) (lf 112163609419908) (lf 112163609419908)) (node (lf 1826977) (lf 8707773007988211138574) (lf 1826977) (lf 1826977))) (node (node (lf 112710479126669) (lf 7895909104260166680592) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812884139) (lf 8855401038958056620110) (lf 130304812884139) (lf 130304812884139)) (node (lf 119860593516682) (lf 693629117324804104) (lf 119860593516682) (lf 119860593516682)) (node (lf 13503521126143666798638) (lf 1071941381629263898) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147957893) (lf 7527055294175667142684) (lf 12147957893) (lf 12147957893)) (node (lf 1499317) (lf 765700456734605324) (lf 1499317) (lf 1499317)) (node (lf 8781587041621250719886) (lf 5682236762817187397644) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153060608667254972) (lf 7231889380094826070054) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10478164998020239958042) (lf 7822320299542938452008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 1157533966891794468) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 111060070252556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8781713122063677227050) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 15838642284) (lf 92918464454791)) (node (lf 101716168335497) (lf 9371873831031705026614) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 141302814376040) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1071934784559497230) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014782356914191) (lf 7600833256674315042832) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 34637770743847) (lf 9150666044325327929434) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 747672310437429256) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991730552880) (lf 7305676355290286866468) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429659271) (lf 9371927859933582409756) (lf 14429659271) (lf 14429659271)) (node (lf 1499191) (lf 725164211931660302) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 693631313932140556) (lf 14027448465) (lf 14027448465)) (node (lf 2105593) (lf 8560181054193896308774) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798350) (lf 9372026945722454507560) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 1157532867514368038) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 9396191244) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 8781560013969997512772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7379454317793297612932) (lf 3211639) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 58827026571307) (lf 7600977402648716738632) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595147973) (lf 7231754255613330292744) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 7231871359099246788634) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198828687) (lf 7896125277042280857616) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746027) (lf 725157614459142152) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854107422429315212) (lf 882780299258789896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675407239156768852) (lf 882795694837497892) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1515673) (lf 9371783745845017919518) (lf 1515673) (lf 1515673)) (node (lf 8120639529) (lf 1157552657113350158) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 6272640659568023879692) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3178765) (lf 8560172049193664806954) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 9371864818334892130348) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 1157532867782803498) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 738668409717555214) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 8560199086184591867974) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 11074084997) (lf 3391821) (lf 13556662346) (lf 11074084997)) (node (lf 161631833489447) (lf 8855364992568851546158) (lf 161631833489447) (lf 161631833489447)) (node (lf 1613893) (lf 141300398456900) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 7453367389375915655182) (lf 17114587295) (lf 17114587295))) (node (node (lf 1207006483456327693) (lf 3473791) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 59926403964941) (lf 9372062992111659581512) (lf 59926403964941) (lf 59926403964941)) (node (lf 58829979639883) (lf 639585921662042120) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554371571884) (lf 8707755000186771390490) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 114908697059465) (lf 9372080980121890029592) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 1157555955245629448) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1071931485487513608) (lf 122609439695047) (lf 122609439695047)) (node (lf 140754200232120) (lf 11006525476) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 120409073885339) (lf 7379481348182792060968) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 88521021751322) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 891789697536802828) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 111062083518506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3490145) (lf 129750157590610) (lf 1630343)) (node (lf 57727649128485) (lf 8855364995867386429492) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 141300801110090) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1044913185855520782) (lf 1810593) (lf 1810593))) (node (node (lf 6346382602072256233604) (lf 6420178585559972954128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 9298239990318203011150) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 7231862342004387381256) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773255855) (lf 6272640672762163413028) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295474309) (lf 9371729701549977747484) (lf 14295474309) (lf 14295474309)) (node (lf 1482805) (lf 891801246301208588) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7305550241306580729868) (lf 1712209) (lf 1712209)) (node (lf 14093889002893308969054) (lf 8560054953404329705510) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 12684861595) (lf 7600977385056530694184) (lf 12684861595) (lf 12684861595)) (node (lf 16980091067) (lf 1157552658589745188) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 76973599244300) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 1071950177588068394) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111943) (lf 3244399) (lf 966772) (lf 110512261111943)) (node (lf 101716168319113) (lf 9372026953419035902006) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 141303082811500) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598065704) (lf 6125057707475405668378) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96216999387275) (lf 7379481334988652527632) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810447) (lf 9372063014101892137072) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629963) (lf 91268592222216) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192107185) (lf 8707628904894762926116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429905055) (lf 7379454321087469649950) (lf 14429905055) (lf 14429905055)) (node (lf 12416639143) (lf 747686058359308302) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 693631316348059660) (lf 16174948553) (lf 16174948553)) (node (lf 3318163) (lf 909818391979180070) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 7600842279266732589100) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 1157536166049300518) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7231817309306648477710) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 1062957271447388228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3342711) (lf 10403029131) (lf 10403029131)) (node (lf 1342130966965370923) (lf 9371864833728054919240) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 128106595147913) (lf 8559919828922833928200) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 91269800181786) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7600842271574581174410) (lf 9372062961325334003728) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384938639) (lf 747686057956655112) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806795) (lf 882780301674709000) (lf 61028331806795) (lf 61028331806795)) (node (lf 69827109511223) (lf 8560181053094384680996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14563877001) (lf 8043699237328807100446) (lf 14563877001) (lf 14563877001)) (node (lf 12416639129) (lf 141296774578190) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 882798993372381226) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 9372026947921477763116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 1157536166317735978) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 738668411999256590) (lf 6376087583) (lf 6376087583)) (node (lf 3342661) (lf 909835984299442246) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13221601413) (lf 3195219) (lf 127556905664586) (lf 13221601413)) (node (lf 819750800968704134) (lf 9150539919346505515054) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 178126521434181) (lf 108860308865094) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 107761669537806) (lf 778321) (lf 778321))) (node (node (lf 95117487743115) (lf 5829855753602429288464) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 9371900864724097204300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 6125012661583527231496) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 1062934181703204890) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 17248092168) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 127552476479496) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329366077) (lf 1062939679798427684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 837756402579759242) (lf 9150368779262130241576) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124077) (lf 10805788698) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 891789699818504204) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 93466273660970) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 950354) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 7822320307239519846454) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167328839) (lf 141303082745938) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 78073245089806) (lf 2105553) (lf 2105553))) (node (node (lf 7527046286980775231620) (lf 8043492064049366286352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 9372026969911710318676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 8560027915313891016712) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788145326) (lf 747687703600218148) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 116558702772356) (lf 8043618171436002656284) (lf 116558702772356) (lf 116558702772356)) (node (lf 11363716799950966136868) (lf 141296640081932) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 8707502790911056789516) (lf 7583965261) (lf 7583965261)) (node (lf 1153061708313116862) (lf 7305793449980110340134) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14832345229) (lf 9298077839840896450600) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 141298250973220) (lf 12684992669) (lf 12684992669)) (node (lf 122060556427418) (lf 127552744914956) (lf 122060556427418) (lf 122060556427418)) (node (lf 3162411) (lf 11409457194) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 8043708259921224646714) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 141303217045614) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033337000) (lf 738675006787321882) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 113809185431687) (lf 9371729694952907980816) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318524510351) (lf 141298653020193) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 8560054936911655288840) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464107210014896) (lf 93469494558756) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117659959279768) (lf 7379481342685233922078) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564855) (lf 882794047180668942) (lf 1564855) (lf 1564855)) (node (lf 5839167571) (lf 7231862344203410636812) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 9371765739143089799212) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 1157554857747251238) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 693632415725469710) (lf 16980353243) (lf 16980353243)) (node (lf 3375425) (lf 1044942873609175108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 837765199746654346) (lf 7896161336625625464904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502109321) (lf 630578722541502472) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 8560054946807259938842) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 6198817661073102192664) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 1157518571849728008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534031) (lf 8560181037701221892104) (lf 52232104534031) (lf 52232104534031)) (node (lf 1684415537923153974) (lf 108862657576996) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50029859676187) (lf 9371873817837565493278) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 738678859909857306) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 765688907970199564) (lf 14564384967) (lf 14564384967)) (node (lf 3408145) (lf 8560181056392919564330) (lf 3408145) (lf 3408145))) (node (node (lf 160532187676709) (lf 9371765740242601426990) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 1062942979205726250) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 7231871352502177021966) (lf 8523604047) (lf 8523604047)) (node (lf 3260743) (lf 1071965570347974726) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 9597689991) (lf 3391829) (lf 129755928952906) (lf 9597689991)) (node (lf 100067236438150) (lf 9150666020136072118318) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 1157555959406379078) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 8781541969884674048014) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835723) (lf 6198808649475800924176) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059301) (lf 9298276018015710412876) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593524939) (lf 8559982879317617229832) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856700463) (lf 127553684439066) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 18388500506) (lf 7600815248872875294748) (lf 18388500506) (lf 18388500506)) (node (lf 11879653521) (lf 738678858970333196) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 1071931486024613896) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020102025498287898684) (lf 1071946879187402788) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 981886983952621706) (lf 9371765736944066543656) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094074909) (lf 765702107411333156) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 8707773006888699510796) (lf 14564270233) (lf 14564270233)) (node (lf 3195173) (lf 8781695107665167712298) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885655154697) (lf 3342691) (lf 130857453863016) (lf 1188989885655154697)) (node (lf 92919941079177) (lf 9371846809433940754486) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570236615) (lf 1318994) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 9150341744470226436112) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 9372026971011221946454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 747687705881919524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562887) (lf 9371864809538799108124) (lf 10671562887) (lf 10671562887)) (node (lf 1548469) (lf 141296640360460) (lf 1548469) (lf 1548469)) (node (lf 7583965201) (lf 6051225687487578062860) (lf 7583965201) (lf 7583965201)) (node (lf 1056889) (lf 8781532975879558823974) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 9150512894450206359592) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 17248321572) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 108864805060676) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 9371927876426256826426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 2105462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 738675009069023258) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955787) (lf 7600959357463881646096) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904807) (lf 17247928353) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132676) (lf 765686711362863112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867093) (lf 8560172045895129923620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056277933719577) (lf 8043600158137004769310) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 3825655849) (lf 1157536164438687758) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 8781388846397831544844) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 11141038118) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 7896125292435443646508) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 11141390374) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 6272631653468280750094) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 130855037943876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 102266259726474) (lf 9371900862525073948744) (lf 102266259726474) (lf 102266259726474)) (node (lf 8560226109437932765320) (lf 6272532570977943535624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845393964) (lf 765696606967513114) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 44531361898505) (lf 7895981166252251250712) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719401) (lf 1157533965012746248) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 108860778528776) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440393817) (lf 8781559996377811468324) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3959676955) (lf 9150566932148176764958) (lf 3959676955) (lf 3959676955)) (node (lf 9150418326558640242840) (lf 1157532866709061658) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 765688910251900940) (lf 8120901719) (lf 8120901719)) (node (lf 3522833) (lf 891806192627138602) (lf 3522833) (lf 3522833))) (node (node (lf 99517145063557) (lf 9371783754641110941742) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105533) (lf 11408850977) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 7305676343195658960910) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 8781713137456840015942) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 9262121092) (lf 3244363) (lf 1044946171204354122) (lf 9262121092)) (node (lf 1368103) (lf 9371864819434403758126) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 1157552660737228868) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 8781415869095107444750) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 9298239987019668127816) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 8559928836122088685576) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168844) (lf 8781532969282489057306) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 82209907429036952849055752) (lf 7896134288639582126104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 1157552656710696968) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 111059801817096) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955257345633878072) (lf 1062939679261343780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102815008792731) (lf 9372080983420424912926) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 1157552657918656538) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 882782500697964556) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 8781559999676346351658) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 1062977062656868434) (lf 11208351879)) (node (lf 57727112241189) (lf 9371765743541136310324) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561655931012) (lf 1157552661139882058) (lf 116561655931012) (lf 116561655931012)) (node (lf 1810649) (lf 8781559984283183562766) (lf 1810649) (lf 1810649))) (node (node (lf 112711552868493) (lf 9371648630159615164432) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 9150548944137946316878) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 84671522357256) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 130852219371546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295441541) (lf 7600842270470639566876) (lf 14295441541) (lf 14295441541)) (node (lf 1532085) (lf 1157518572118163468) (lf 1532085) (lf 1532085)) (node (lf 8781650092566125297806) (lf 6051171644292049518604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2089087) (lf 7305676356389798494246) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280076) (lf 7896107275837910876200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 909817295487451172) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 1044912086343893004) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 1062942978333311018) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 15838658668) (lf 110510650499207)) (node (lf 128105521160359) (lf 9371900852629469298742) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 141302814392424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068098120) (lf 130851414065166) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1216014783430656015) (lf 7895981161854204739600) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 25841409253391) (lf 9372026973210245202010) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 8560036922513145774088) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279994892218925104) (lf 7453250307880231714852) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429905049) (lf 9372026939125384740892) (lf 14429905049) (lf 14429905049)) (node (lf 1396149973103861798) (lf 1157509776159227918) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14027432137) (lf 8559982881516640485388) (lf 14027432137) (lf 14027432137)) (node (lf 2105585) (lf 108862791794726) (lf 2105585) (lf 2105585))) (node (node (lf 10551960982613844549646) (lf 9372062974519473537064) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 891803996489564198) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 9396207628) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 909834884787814468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736881380318609451) (lf 8855355999663247949896) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 7305658335394219212826) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 9371864802941729341456) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 725164211529007112) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 8560172030501967134728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675405039931916340) (lf 107763145932836) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1777817) (lf 7600959365160463040542) (lf 1777817) (lf 1777817)) (node (lf 8120639513) (lf 1157554856136638478) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 7231871351402665394188) (lf 14564368581) (lf 14564368581)) (node (lf 3244301) (lf 8707746001783609655338) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 8855364991469339918380) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 891806195512819754) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 8560027918612425900046) (lf 6376087639) (lf 6376087639)) (node (lf 3227973) (lf 8707773038774536716358) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 8707908148962381332554) (lf 13221568645)) (node (lf 161631833538599) (lf 9150512897748741242926) (lf 161631833538599) (lf 161631833538599)) (node (lf 46734412161093) (lf 17248583748) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371950412022486253726) (lf 882783597793673230) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1207006484530069517) (lf 3506559) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 33538124849165) (lf 9372081006510169096264) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486246156383649867) (lf 639585921796259848) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1135039063399170220) (lf 8781541976481743814682) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 114908697043081) (lf 6346391615862070296604) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702701) (lf 141296371925000) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 74774710206472) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153058409375531192) (lf 1044925281423130660) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102815008776331) (lf 7527055300772736909352) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 141297579884570) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 8560181039900245147660) (lf 14564384969) (lf 14564384969)) (node (lf 3440925) (lf 1044928579018309674) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 129750291808338) (lf 13356032135)) (node (lf 31338833158153) (lf 9372026952319524274228) (lf 31338833158153) (lf 31338833158153)) (node (lf 1468220762757857351) (lf 141300801126474) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 1062927584633438222) (lf 1777873) (lf 1777873))) (node (node (lf 7526974222789667537028) (lf 7379409277394614468624) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 9372026966613175435342) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084813006) (lf 7231871364596804927524) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 14295670941) (lf 9371765730346996776988) (lf 14295670941) (lf 14295670941)) (node (lf 64325255864357) (lf 1157533965281181708) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 7453124193896525578252) (lf 5436465225) (lf 5436465225)) (node (lf 14093889002892771967038) (lf 765703203903062054) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 14832345243) (lf 8043699242826365239336) (lf 14832345243) (lf 14832345243)) (node (lf 12685058221) (lf 1157554857613033508) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 76973733462028) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 1071950177722286122) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 9372062982216054931510) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 141303082827884) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789159081) (lf 6272631660065350516762) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431691) (lf 7527055287578597376016) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049777679) (lf 9372081028500401651824) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 7231889363602151653384) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 8781415881189735350308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905031) (lf 8043537107742221467678) (lf 14429905031) (lf 14429905031)) (node (lf 1515703) (lf 1157516373229092878) (lf 1515703) (lf 1515703)) (node (lf 14027399313) (lf 84671790792716) (lf 14027399313) (lf 14027399313)) (node (lf 3350935) (lf 909818392113397798) (lf 3350935) (lf 3350935))) (node (node (lf 122606218076303) (lf 7895990184446622285868) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 91270270304294) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7305604285601620901902) (lf 8389369885) (lf 8389369885)) (node (lf 3359035) (lf 1071964470836346948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 102816082665643) (lf 8855365006862502707272) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 8707493781512778776584) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 7231889373497756303386) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7600842271574581174406) (lf 9372080975723843518480) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7010555477762724118670) (lf 747672313591545864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 107761266884616) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440148023) (lf 8707755005684329529380) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 9371864810638310735902) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 141296774594574) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 7231889365801174908940) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244303) (lf 107763548586026) (lf 3244303) (lf 3244303))) (node (node (lf 1315079681447624741) (lf 9372062976718496792620) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564857) (lf 93467146076202) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 738668412133474318) (lf 6376054863) (lf 6376054863)) (node (lf 3162439) (lf 111063962566726) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1351813) (lf 3277139) (lf 8781713139655863271498) (lf 1351813)) (node (lf 100067236446375) (lf 9298113871936450363438) (lf 100067236446375) (lf 100067236446375)) (node (lf 178126521466949) (lf 141300532396102) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 891790797048430606) (lf 761937) (lf 761937))) (node (node (lf 112709673787531) (lf 7895891089861657165840) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 9150566957436944203852) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455051) (lf 6272586614173472079880) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856929839) (lf 10335436826) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7674638256168252850312) (lf 9371657643955939688476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 725157614727577612) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 1062924286769856520) (lf 131405532717199) (lf 131405532717199)) (node (lf 14020102025498824900700) (lf 1062939679932645412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 981871590655615114) (lf 7379517376979811090472) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094124061) (lf 17248239642) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 108861046964236) (lf 16711885013) (lf 16711885013)) (node (lf 3359007) (lf 93466407878698) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 966738) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 7896107283534492270646) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 141303216980050) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 9530130446) (lf 1712289) (lf 1712289))) (node (node (lf 7527046286980976582788) (lf 6346436645261274316816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488486564) (lf 9372081013107238862932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 8707601867903835865096) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017433774) (lf 8560036937906308562980) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 116560313417880) (lf 9371783744745506291740) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622757) (lf 1157552656979132428) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 8781289767206029213708) (lf 5436448785) (lf 5436448785)) (node (lf 2105473) (lf 7453367402570055188518) (lf 2105473) (lf 2105473))) (node (node (lf 14832607389) (lf 9371864816135868874792) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 11006148641) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253801626) (lf 8781713105571002810380) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 11409473578) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 8855419042361449857082) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166948361) (lf 17248927854) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355079848104) (lf 8560027925209495666714) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 96217938927759) (lf 9371765723749927010320) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221931) (lf 141302814277665) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793800333) (lf 8707628889501600137224) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107209818288) (lf 7305793448880598712356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117659959230598) (lf 7600842271570151194654) (lf 117659959230598) (lf 117659959230598)) (node (lf 1499303) (lf 1157532865903755278) (lf 1499303) (lf 1499303)) (node (lf 6107603027) (lf 7305649320498383061004) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 7527172396562072010796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292335) (lf 1071947981584711718) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 693632415859687438) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 127556503011396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 102266259734699) (lf 8855392028460266979400) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 8707628899397204787226) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854093) (lf 7895918115857467949080) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 882794046778015752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 8707754990291166740488) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684412239320891446) (lf 909817290185850916) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 3959660571) (lf 8043735266125826129950) (lf 3959660571) (lf 3959660571)) (node (lf 12416524441) (lf 747686059164614682) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 8560054939110678544396) (lf 14967038151) (lf 14967038151)) (node (lf 3440913) (lf 8707755008982864412714) (lf 3440913) (lf 3440913))) (node (node (lf 1315079681447624741) (lf 7600896323561772761134) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 1157554858015686698) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 8560036925811680657422) (lf 6375989279) (lf 6375989279)) (node (lf 3293511) (lf 13288226886) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1122439) (lf 3424597) (lf 1071967769908330570) (lf 1122439)) (node (lf 1384489) (lf 9298239972726016966702) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 141300532674630) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 108861181181966) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743109) (lf 6420169578360718196752) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 9372062994310682837068) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982156300426) (lf 8707556831907562078216) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 1062934182374506522) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537345157) (lf 8043537106642709839900) (lf 10537345157) (lf 10537345157)) (node (lf 16174686377) (lf 1157515273583230988) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 130851011411976) (lf 131406606491791) (lf 131406606491791)) (node (lf 114852675792886373586534460) (lf 130852890460196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 1157518573728776228) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 8781559983183671934988) (lf 16711884953) (lf 16711884953)) (node (lf 3227941) (lf 1044928579823796266) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989886728896521) (lf 3178857) (lf 15570206824) (lf 1188989886728896521)) (node (lf 128104447402149) (lf 9371864823832450269238) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263121064070) (lf 2105426) (lf 113263121064070) (lf 113263121064070)) (node (lf 66528037642313) (lf 8781713106670514438158) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 9298276023513268551766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 6272640657369000624136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 747687706016137252) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282224793) (lf 8855419025868775440412) (lf 12282224793) (lf 12282224793)) (node (lf 1482917) (lf 141296640376844) (lf 1482917) (lf 1482917)) (node (lf 14027448525) (lf 6272586616372495335436) (lf 14027448525) (lf 14027448525)) (node (lf 1056881) (lf 107763280150566) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 8855401018067335692328) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 765703206922960934) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 1071933684913651724) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 909834882371895364) (lf 3391789) (lf 3391789)))) (node (node (node (lf 6198790635083801870468) (lf 3178869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 9372026955618059157562) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 5239505895649074839560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 738675009203240986) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198697611) (lf 9150485859658302554128) (lf 113811198697611) (lf 113811198697611)) (node (lf 96218744414351) (lf 2105377) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 93467615510536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867061) (lf 8707745998485074772004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 9371765731446508404766) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655833) (lf 88520216166414) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 738667312487628812) (lf 64327135158341) (lf 64327135158341)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 8855355984270085161004) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 11141128230) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7231862345302922264590) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 13154287684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 8855401035659521736776) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 7231763262812585050120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091597) (lf 93468823470106) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 7600842268271616311320) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719377) (lf 909815644542287880) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330831) (lf 909801897023062024) (lf 61029271330831) (lf 61029271330831)) (node (lf 66528306077785) (lf 909817292467552292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107160603) (lf 9298140884738121613342) (lf 6107160603) (lf 6107160603)) (node (lf 1531963) (lf 891801247240732698) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 93467883945996) (lf 5973401625) (lf 5973401625)) (node (lf 3391763) (lf 108863060230186) (lf 3391763) (lf 3391763))) (node (node (lf 98967590600869) (lf 7600959373956556062766) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 11409825834) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 7453250295785603809294) (lf 17114587355) (lf 17114587355)) (node (lf 3490121) (lf 129755660517446) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p36570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c248cd8c4108da11dc6048c1b088a15748c3857d234310cc8cfc415233b41ec3f7519b86ca0d9c4ce805d1201461e8ba8b09188211b423b87410e8e29348cc86c110aa1d4c438878515b21d14527874314a21cdc38386df144e057c8c346c1a2ea1d043a38a4d0e6e18d431586230d8e1b0429a85310a7a1a4451f8a4511ae139c0848528a3330c2c186899d00b6235a8cbd1750e821d1c526874314a2106451f8671161211dc62051918a7a041a8bac7410e8a293c3a387430c6218ac34391750b06161c5238a3d083215aa8bac7430cce1d043a28a4f14a21cdc8ba86dd0dbe291c5138129025e240449785cf074a46448cac75110fa1c728c8c7410e8a293c1b381df231b1e0c0ae5175a2ea199c3a08745149e1d1c526874314a21cdc31a8409080e463449781dd0b9e0e948c5871f07d20d941b3887d110a267448087510eae214c3c986c7035214e429e8081147a235c02e8118a31b1d1c3a186870d1245d433387410e8a293c5268737231a1c1c437887110ee1d443a9875710fa21543c491911202077c0b08031230a235c8c9c30d0a7a1b1a8c8c7430e82294439b81230242291c51385c7231f0e7c38f518d86ce0d8c4808121144d462e1d285cf0e0e1c7c437918990fe21f282fd05f04d5461e0948900a30b18d42048407014e046240ec6dd0b06171c3838563103a21ba8c0d181082d460e3a4879b03e946063f6917f8f4607d28bed0dd041945ee3d0917990461faa8bbc6c301721a4417a51758e821d1c5268745149e18fc51e87430d0e45c68b89173883245be3a1874114a21d148b78a4ea2e31d043a28a4f0e862944318862b0ad645be523916d8dba316a8b5c04d00aa001a8b4c07320e1459e0bd8b96a2cb29142fb895ea2c7173c0d451618826457e31d87e322bb21e4419515b97ee2ce41438baea2b31d1c3a18688a2af01e40034ac5984213c462b4a978e8e1d1454b867115894556039819ca2a701b400351518c6a18c400a80090905453e226914d8416452e01f87a50ebb21e43ae50cd8f5a43342195149880e0fd4017802905dd451e20383f5005600941775145805a110a8a1c073000d45063a387430d0d44fe1e9818f03ad44f62e185e7222944ee18b81f904a9445e2be873d06c20f0c37783eb0e0a445c3ec51338a8e44ca88ad1150351447e3118741223d359e6b782c71acd44e61fa862303ad062e0c58006a26307942eb9130a26f1f1419a5135861e0aea899c41908f544c62fe863892cf15042fe912b12ce18e424a912f8b2a10a236dc7470a9a1b6a594cb291656102a896c7470db544ae2e885d3085144a624a8522a24f1f5c1f5505d8c76417413451238d761a924b3c541224618e24aac967017e02f44aa496792ce02ec4ff512583f2097a891c4630a45448621c8006a23f1ac4294511d80da02b288dc7591061446639c873d138d445e3a98870a22b186c3c6887f104d154e2df8552a22721fc3df45538bce154a2b0c1e50bc202ac0dc45538af6154c30d8561104e207643f881c905b1d5c416861aa223187c291480f905e203a887cf0d0b4e3c0a886c87f0f89442e12e802f09012c7618b83af03f22c7c58e840aa2130c5c1d781f905692ee65dc8bbd0815441e0d483350f1e21cc3e35105875e0c5c2054bbf977e2f042055103805e001a880c3410476080a87fc33f0265421e247908704d51db63b6887b1009428e31d90a3041543f606490fb8ede1fca87bc3a521ed43e63d4876f90ce1dba3e7c8890f9d1cc639c8730a1ef1cec2e783eb03521f5c87ac87f0f1943ce1f5885710b21f6a878c87f10a510f6232843c908f21e442350ef85920b3c5a950ed8c6a18ac00f8007001e002427350eb880e0ff400d8015057d43a68628430a1cf208c3fb50e5868a0562871c2c704d9438637786450865437e10581f321bb42543d250db82c604d285fc06b21351ef63a38745217d1d3e3a787bca1b31ef4209874f0fd9435e003800d0569435683e8430a1a7083c868c74f0f59433e3d68435219b1d3c3fc50cb90f61db2864c00d0401431e3a387450ca2194c222821f0862082c862c7f710461eaa861c00f000d430600b800694971d1c3a286430c8a292a85fc6430c8a2aea85ec00f20d94226844863a900f219c40350bb8cb618ea3d1c74f0f4542e63a38743214142de00a84cb085142d60fa90b3a12a1ed25c5c11b1715414e3319052a16341ec40950ab8e8e1d0c85550af8262001a856c01f000d20664118818902f213c40b50ab85421a22854c4650ca1429e1648268a14b18ec851c7a710f620d2850c4c90d0d427e11381f2a13b112c218509b802a001a84cc0170275425e00382730409425643c879a8ecb21e43b25085a10a1242849d05b100d42460238116a11f042400e908d80d603aa845c6ef1561422641d88090925421e3dd880990462022842c8090c761d3441d508380d642060148006a0ff10d483ed0631009200e401907b90f21f8a83cc74b0f4e41de1a2820ea0eb0cfc10250738f6e1d2c3d3820aa0e30094003506f80d641b600e8006a0d701ac0035069895a105a833c63b086a419641a906390f61fc2830c63b20ba09b23dcc8670f7120de41b863aa0a7414c82fc63b20bb1ee482dc867106d41663db905790f61e9a82ac7470e820b843585053859209b2828c2c9041d413e5f982c91885) (ReplayFast.packedGroup 6 0x2a540fc81fd13ca1b04097893c8f4f18d4204840700b60462334c7410cd20cfc515474b8e8e1d1411f86528cd345043a28741153e1d0c55086df189a1d043a38a9b0e862a84334863b106a1d2c3f887a710661d243f187450e822a7c3a18aa10dbe2b741cf8c490e8e2a6c31a8409080e194c328821f04a208fc222811917b6239c105820d061a104c88b8c0d0866119460f4a278c76424c24749f5804e001a4eac413133b45ec0f8495f8e8a1d0454f874315421b7c36e8a2b152a04bc094893d120a07742e783a50352162c1b38161125f1e3443f878292031d5442b48d7804e045a406c40707fa0afc03782b68d83067c13f8673010602dc59c46bf95fa2be42258b06897f011400341a7880e100c12b825d001a41b206bc7410e8e293406b8a3d0a721d14527863f0e86294425f89d50ce61cdc18386c710aa1d4c3c281a712020d9c0ef858702b912fe3a081a7120245bc3a38a4d0e8a293c06b8a3d0c7e45d43a18a510c6a1024203840307fa12fc36f8a270d8228fc3388c41101a0adc15f8131025e01bc35f8007015e00c401c8117133a009c89d480d8e8e1d140fc86588d7f45d43a08747149a1d0c528867116121d1452780d7147a18fc62081a712020d9c2c385390e6e101c1fa880d0d8e1afc180830b061a1a444fa899d11ae092408482f6901b077c8d288548d831d043a28a4f034e24041b381df01ae28f42c38747149a1b0440680a711ae0c348d39186901b1b043a08745149e1d0c52884bf0dbe289c0d3890106ce1d1c52680d7147a18fc2c3853922ea18d4315840707fa139c15f840d03d607e422f899d10020c2c11b87590f6512fe3a08745149e069c48083670e8e293406b8a3d0c7e161c29c91750e86294439b86350c563134383867110ea28fc3aa87fd0d82117c25f840d09cd1b063a081a71202035c51e8031006a461446b41a7a2de1d043a38a4d0e8a293c06b8a3d0c7e161c8ba874314a21cdc20383fd101a1b040948123144e24bc1cf83630e0e069c43782bf0ea207ac89b46c1a2de1d043a28a4f0e861b04528480da2de1d043a38a4d0e8a293c8ba874314a227543398c4d0d831b7c0948a26897f02043a08747149a1d1452780d7147a18fc2c385390e6e0d9c38388710ea6069c0ef8777125e028c46b830d020d069e04087410e8e29343a28a4f01ae28f431f85870e86294439b918b034e19c446b80a7147d107600c842681af45d43a08745149e1d1c526874314a245c451f867101ae291c0dfc6dd189904b600c842881af1d043a38a4d22e228fc29a874314a219c42e586c1006245d43a28a4f0e6e18d4318812d081a035c240863d037e107446b830d0d8e214c3a8880d097e0214497812f144e1b7c626441d8e821d1c526874314a245c451f86710d8200c48ba86350812101c08b80d301aa27d452286b50d3a312a0dfc6350d8200c431880d7090218f4096841d081a1d043a38a4d22e228fc29a874314a219c42e587370812101c8cd8081097e20343a888530d8e0c3446b90bf022d035e096841d081a45d43a08747149a1d0c5289171147e19c456c85350b961b040188745149e1cdc203840307ea11940168c410c82267412f825d043a466c040895f097e06fc40687510eea209c429861b01ae235c058830d02060a7c8bb40d78e8218d42048407022e036406b9164a3371d048b88a3f0d8200c431a8409080e04648d688d6825b1d043a38a4d0e8629448b88a3f0ce21b0401891750c6a18c4204840708f600b48cd81191672235c04291ad025a24ba8cdc6c1006218c431a847b2336257e01687410e8e29343a18a5122e228fc33886c1006245d431a8409080e01b40359139022e2d9c4af88d7017a291421b8158a337004436080310c6218d4524847aa33301c48b9c011149300b4003443b8022001a0dfc7410e8a293c2be8a490876001a0d3c7430e8229441d285cf0e8e293429e830d03c21d14527873708121c1c43788710ea21d4c3c687771052069c081861b02de06fc05c913912bd1b068ba87410e8a293c3a38a4d0e86294420384030d8218f4320899d22e62c2412f867313aa07e451386df161d45ce3a08747149a1d1452786c10c8226748cc919b00ba013402d80551202235c0ef858b0a7a45cc51f91ab235b1d043a38a4d0e86294433891750c56102420383fd16720214043892f13aa06e48ab82baa2e71d043a38a4d0e8a293c3608641133a016c46b805d1202466c8cc91750c6a18ac8d6917309cd46c60dc91af80f6001a8d6c7410e8e293429e8745149e162c0ef91ab810246a608391a78eee46963a991978f0a057a8c8c09b000d1b068ba87410e8e29343a18a510c6a18ac36086730ce2275451f91a52322465c2738081014e02ac46b892f03c20c342e783a5230e1dd43a8878d035146963a08747149a1d0c5288671147e19cc4ea91750e8a293c203840307fa0d941b38363233626744808a2703f244ec09282bf0056468e04e8006a3231d043a28a4f148e1d0c52886dd161e1d043a28a4f148e160c3a18a510dba1cdc38388710ea61ddc3a38a4d0d8219c451f867313aa45d431a862b2332461c27384771889461e04080a711ae07848c846c1a2ea1d043a28a4f0e8e29343a18a510e6e2c24620846d08ee466436088550ea621c48cd9187148e1b742c18706a30f1d043a28a4f22ea)) (q (ReplayFast.packedGroup 6 0x4f409a40dd8e8a1d0431a86230bd217b455889850a46038406e80068aa71d143a0862b0c46154c2d98ac88aa715743a287410e6e154c2f68ac1130a050409a40cf8a6214f438b8ab111da148c06780068eb7171c39b9195104d0e8e3a287410b8e1cdc1fe83e3074a0e641d1894914c227bc2b0816f031a061c0c58ac9130a17b438b861b104a1d6c3cb81c28e2f1d043a28747159a18d431185310a7a2ac447680d50a45159620685c70e6e1b742c18565103e1d4c4408716a20f01f400350f182c624322b1c30707461c7c43e88810ea21d4c4138853103e186c361856309f215bc2174c3582c224bc0d4486590f6219206dc409043a054406d8c34989f1024221815301ba30d60c29138953f01b489c4a9b82c6055a46bc6bf08b2235a482cc1b186a15c462741bd8e8e1d0c3a081bd120a2b3a473c40707fa0afc0de88e6952b0044536c071000d20364068006945719144e24a07805609724f2c641135526de01b8b0692df1d0c3a0874515a21d1c56786350c62120c547863f006a2c1a49ec7450e861d0456886ef1585241633a89f091cf1d0c3a08747159e18d4204840707fa046415f88ef13e2021c33a8b38837b1d1c3a081bc91af113460c47198e8e1d14318863508f619643a08a8d1216271c01c86be84eb1d1c3a286590e822b3448489c51512191401c8b06837b19c433b89ec81a71d1c3a286350c6211ec32840a3837a45043a0874715361d0c5508a6d0ce627944068275000e43c43a3874115361d0c5508a6d0ce6279436080d30146239c0f087190c7a1d1454f873722162a542c186dd220e1c1c515887702421d5c482878902b9034e13a81bd22821d043a38a9b0e862a84536867313ca203400386c101021c643a28a9f0e6e18d42048407127a02bc0ee85cf074a06a43c688d70ea226dc32c87d70616011c08b80d301a2281c4b783c906ca0faa885c7190c7a1d143a08a9f0e862a8439b8123025e2414515858b220d235e31a8409080e100c02288d704a9441e36f839f06661c1c3e2887f10dd43c63a28741153e0d9c1b089050286035a849c02b000d314e23b8424975f45ec0f94b098e8e1d14124865294db450462846c184ea06f48a087410e862a843a38a9b0c56102420383fd057e2794339915b14da239c360893d037201e4003801f04ea06f48a087470e822a6c3a18aa107fa101c15f89e50ce6456c315840914da239c360893d037201e40038b39175e100c58480f516ce009c12a8bd5044a26da536c1bd22821d1c3a08a9b0e862a841fe8407057e2794339915b04ea18d42048a4d823204544afc07520d909d60de91410e821d0c55087471536101c1fe827500220afc4f2867300162c223bec7590ef909d600880310806101c0de874112be26dc12a8003000245043a18aa10e8e2a6c31a862b08120ff415f811913ca239c339915b1672020c07a893d16ce06e416f8275030e039a4afc031037a45043a0874315421d1c54d86350812101c1fe8011057e04644f288e70ce62ebc59c81ed010628ac095893c8e3306f48a087450e822a7c3a38a9b080e0ff438c82bf12be26dc3208a4d22a2002404f8a6d160e00dc4734a4d8e8a1d0454f87471536257c4db8641037a2eb48a08719101a293256cc22517a52936003802b17a6089400f8b06947f00cc583495f837a450438c880d07fa101c15f840304be095c01087bf8012001a38cc1bd22821d043a28a9f0e862a843a38a9b0c561024203840307fa27943398c410c7e190453689b7148e097c018805b00aa239c360893d0e32456c8ab81b88e331d1c3a08a9b11ce14f48a08743154227943398ad907460c1c39b808112be041c3ba875110fa1c62334d0650c7507f60138218837b0cfc0de81fd0026080a0dec1fd010207ac3a08745153e1d0c550874715361cdc0de8a6d0b0e14e431f866913ca07e451586df073e0d8c383886f0ea244da334c3070ce60e8c14a86c721e21efa0dec1fd010207ac3a0874315421d1c54d81bd0062016c47381e1061a14f408387750ea21efc3348a2b03f2279433983a3052919a63a081bd00ba241402d88e70e8a2a7c3a18aa10dbe19a20dec1fd00261d043a28a9f0e862a840de86df0dba28ac54a81f90f4f04bc31a8409080e02dc05a806b022d06f60fe8013010207ac3a28741153e1d0c55086350812101c0de88e7022e01ac3d3893d016a173c1d281f914560d8c51ec1dd220d1e9e0fe91410e821d0c55087471536028c51e41bda2821d043a18aa10e8e2a6c0de81f9147906f63a38741153614f418681e103fa02040f58745153e1d0c550873714560e7c1b183350f8a1f1c3a887530eea1f5c3c7810307d606f48b1893c837b02e43a08409035644e44b781bd171d19a63a28741153e162c1b1874315420e7c0f081eb066a1f143a8918c83fb07ac8a087450e822a7c3a38a9b080e0ff4334863f0c8229b44db87a711ce07f40f08a3f057607e451587450e822a7c1b1874315420e7c3a38a9b0c8226dc31f8a6d22820cd43e287510f062934018805d120a293e2c58160949b18f4203840304ba313435d905518a5291e31a8631080e100c026910a948b00bc12e4a3f83fa1d043a38a9b22821d0c5508a3d93ca19cc62647f1802e08120fec7410e8a2a7c3a38a9b0cd218fc5368641136e1e9c47391410e862a8436f86dd1456) (q (ReplayFast.packedGroup 6 0x2abc89081228fc700cc3a087450e8e2b341b3858b03be465a3a6c1df235106fe55a812f145d048e3a087470c6a101c204811711d618c431185330a7614dc5578a890146148c265847a81ff02043a187410e8e2b3c3a28acd0e6e18d42048407037e04f400f8143028a0094091898301ae2af408b894703b60d841e2857d0be61bbc47585cf074a43dc88a80ff162106fe00887470e82001c035806d00e206fc4a3874d0f2b1d0c3a08747159e1d1456686dd0dbe2ad40948a2e8eb70b345ec475991121f2a3a6c7410e8e102489c89830c56188c5c781750e9316dc56341238e861d043a38acf0e8a2b340918ab50dba1d043a28747159a050c0a280d7157a1bbc62c41bf8e861d043a38acf0e8a2b3404d809901461a3c4f681230cee06fc55a47198cee313238bc82f0f111b8e2c286bf0896413c5e946bf97922fa41648c1c8bdb0b2457a458597ca302c1648bc48acb01dc4fa45638c8626da2b0c7470e820bb435845539832309c2788c42860f0e940d440cf8dbe463a02bc8d70d7e300c22a8c06808715748a080cf00861b7418380570c6218d423d87470e82101c2018b0f181a307c2268a890aa615844d580d304bd15863a38745043e190432c8c448aa7005c2b0800680af0c1c02185830dba033c8a084a70aba18d4318800b0aa611e456e8c45181a307c0c6844b000e015c5da8561867e18d431583fd0276081405587590ac1015e3a087471512087c00585c70aba1cdc20987e30fd61d243a687ef0f4207cc0f8832d0ac604e429e805711c1154e2538c0d183e2c245ed8add0c7a1d1c3a286510ca6111410f8251176a104c3f187eb0e921d343d287ef0f420834105843303e607c417d839f222d0c1e00f8306874719440268652860f010c36e80cf0c6a18c4203840308f603746228a07031b1d1c3a0818d0c7e28aa0c6c7470e8227945444189880e100c892414b8c8228fa06ec7470e8a1942021c0cf2282171c2ae87470e8a1d0456683a30086242c2c28553000204d409c86e301ba020426780ab014a06ac4f788ed060e1c5c3a287410e6e18d431184092272148c4c28ab10bee02f430d81030eae20aa06ec6e3000a1d143a087370c6a18ac204840707fa137c0dc816f0e2e052c08a84a5156223b40c4818d130a29842fb80bd077e186c0e280dd1049052e3a087450e8e2b3439b86350c461254564856511da0c3429486910d86215c3aa882b0c36179c2f68ac10296261238bc7470e86100c00e80270e3244ec34445658c6a102420385648dc71d043a28747159a18d420484070a6214f438b8ab111da133c2b2c0d50229154e8a085650016154c2ae86350c56137c30ac62b08120ff48d881348b531e1443988288acb1d043a2890b0c6a18c4204840708f62a342a9811911da00d406986be8aa7450400891910aba04d2021c3a30e8a1d0406791410b8e18d431584090aca25241d285530dc628c40928043000e18544c281630b52137c04e8097223a01ac89c475980f6137a30ac7450e8218d43158409080e1854018875909be01ec3ad849700ee2d1c5588115017a23b23acc7410e8a1d1c5668081013a025c0d489ef11da1e44183853d020e1d5e3aa87788c2b1d043a28747159a1cdc31a86310c56188c23d8a8d0b0214e42d484df010201ac88a85230bee2ac22d4c7450e8218c431a847b151a01ec3ad8b7d1702113457440438e8a1d044a48747159a1cdc31a8631027a2614021847b151a05142c08539158217cc88a80810c2a16a2021c7410e8a04f44c28005129218d4311801d00862ac42918495099e065c2d446158c6a18ac26f80050e8a1d040dd8615032e125455845a98c6a18ac26f84850e8a1d0409e89850c2a2ac424a8ac902ea17b45be81a50abe1e542d48759104118563a287410c6a18c42048407008611ec08c8a8d11da051401280bd158210b45ad40438e821d143a38acd00860074025804911da2a344e38659017a190c5b245538e8a1d048a080cf0aca25241d283a30b8e157439b86350c561c7c44287570f2606a40d2808109be1854092875b0aa6001a3adc16f0e8a1d04204849900ee2b2489c8175130918563a287410c6a18c46068c1f0276002c23d8b0f089a2a322b2c7450e8218d4315840907fa047c0908a310dc6154c003809b09be01ec0dc4553983e303431a86310aa6012c23d45538e8e1d143a08a8d089a112c5878c45009219621d1c7450e8207740ef89491216048456e86e31461033e8a0855d0e8a1d0431a8409080e006426c84270aca033c0ef81e1121623b402c8118819f1d143a0856500321574213914109b2033c30986190af61614560890b0aa605bc3a087450e8e2b3439b86350c6210242038163028e050408c848101ae2614476863d078a0e8a2a9c7410aca1d14067857b1582161448586190c2600642ae842722821364264862b0c4610241fe81b9129216cc3a2874115921d043a28747159a1cdc31a86310812101c0b181470282046424080d7130a23b431e83c502ea0e8e18686c70386038642880dd91121e5a067c7450e8215943a38acd2282132400c85c70e6e18d431183a30eb60374067861a81bb45042068019099215942ae84d90c5610241fe861501ba06e42a940dd8e8a1d043a386350c46037456480e1130a17dc55885210a4601cc00380e30d6103860c88189000e) (ReplayFast.packedGroup 6 0x132c05847d796b6431c5a742758e821d0c40e88ef0e8e101c1fa8ab30fae00ac13a886f8e861d045598747144a1ad405f8b6a904b216c40fc82f0ef520762048635080e42423ebc7430e82033c20383f50d221a74512802b05ed01163a38745081218d42038117008e011432c47c7861a14f408147c583be057a3cbc097000d052e477814b13911e5661385b3170e1e4e2d38aca8f1b0d941b389c90f07017448647798af22b0a3b9c5b10932001a3a9c00b000d049609280068ea31d1c3a286350c46148c21c8650838b078405e85f702061dcc3bc888910b21e5c3c881c507c6068a3a4c0bd130d158e06787430e8218d431884070806097c24089c90ac62a3a38fc28917591c6e036843a8e07006400341318e8e1d0c09880a28dbb033c3a187410ce6020c4a546c1801e119c2124613a1820ad22e3c82f0f2506fe3a387450ca506060df8945126e060448b41bf8b8e25940ba8a5c837b1d1c3a180a30d1e06f40df45f3a1e61b1a2e3c17b02e626021f3c74107ce24b21f4c7470e821aba1f3c7411436459c4fe41bf8e82101c1fe8b39057606fc4538089119106fe04280871245033e62d87410e8e033c4a38743159e1d1456686dd0dbe06fa19ac07321010c2600b907082631a3c0de8b3881ff003400340fb817a2d9a07cc2b50d1103de1fe8407056a1d1c3a180a30d1e06f48ad40cf8e861d043a38acf074a173c39b80f70ea221f406786670e39033e07b87510f1a03e409887410e8e03fc1fe840701f60afc4f6862b0c6a033c271840901060a3414888eb173e046403e90ec82631d043a380ff07fa101c07d82bf13da18ac31a80cf09c6102459c915b010601f447590ed0231033e07d80ff0e8e1d0420383fd0146033c15f89ed037a022459c40cf814603ec07b875110fa1e343a187410e8e2b3c1d285cf03ba03fc3a28acd0e6e18d4204840707fa199c34780cf0e3e0ad451786dd156a04c41838085149a23aa0e3c075000d040633386350c56101c1fe807900f60aec27181bd014503ee0f580f70ea21f143a187410e8e2b3c1d28745159a03ec19f8a2e81fb01dc00340fb8dbe0d8c19a40f98e821d1c3a18acf074a173c0ee81a881ef1d043a381dd0e8a2b343c180f71212162c1b3815c81ef03fc3a087470c6a102420380f711d6058c08c40f78e821d143a38acd02022af42be88270f321d0c56785cf03ba03fc39b80f707ca0d8406b813f02c6260c2f9861b038e03f407c8ae281ef21bc3a0874701ee28bc3a28acd02022af42be80fb0fae1d0c56783a503ba1cdc1f587950e061bbc06b813f13060efc1918a5e81f71d1c3a083e906120c144e289ed0e821d143a38acd0e6e1e540b180fb0e0d04063a0874701ee28bc43787d70e862b3c1d281dd01fe1d1456687370c6a10242038141028e260c06b8361078a0fac3ca81630252046455a88eb0b060c241828707138a27b407dc63d031103de3eb87990f061d0c3a08747159e0e940ee80ff0e8a2b3439b86350812101c1b181011212171c309857d157a05040a3898301ae0f141f581c70172045447580fb0e8e1d041f380f7038e05044c140fb8e821d1c3a28acd0b8e161c544857d157a184c3c1810112120d8c3eb87990e862b3c1d281dd01fe1cdc0a081471306035c1e283eb038e0c2407d89c500ba2b8a2e3c7410e8a1d1c56683630e862b3c36f873710de1c1c3c181011212171c31e87410e8a1d1c56683630e862b3c36f832d074a173c0cf80ff0e6e18d420484070806058c08c88eb010a1b0438c818d04be07ac19a87c70ea6220438d47198c6a18c42418019083204ea2e3c63d0e821d143a38acd06c61d0c56786df074a173c07f8407080628f40b181eb15c6097c11989c482030d8c0ee858b02b903fe3a187410e8e2b3c3a28acd010203fc48481df0b160d9c41280110202001c3a187410e8e2b3c3a28acd0b8e28bc36f8099013627b434787190145171e3a4801102021d043a28747159a03fc48483670b16077c0408743159e0cfc2e3800700d620740b087830f0a1d443a9878d0eee0c1c4a380990126026c4f688eb01460c1429b8106903b1d1c3a086350812101c201803104be045c4e2803311d51d2600881010e821d143a38acd01fe24241b3863d000e01b40388749103e2ad23a4c7430e821d1c5678745159a1cdc31586230dba20745c78c2d0b4e1d2240fc7450e8e1d042e38acd01fe24241b3858b03be02043a18acf025e207c4a347af8f0e21643d748e183be30d22e3c7430e821d1c56785cf0b8e251c0978ab48fb30fac0af87d911af21cc3c2482b8a7610ea412c9470b9e207e183892f02b91d563ec83ea8a7710240358a9e89f31d1c3a086b08203040401286350812101c00f81168203007c08041238e8e1d0431a911f0d69040608087410e8e23ac31a8407080600b40918a890a76009406e825d00ae084c88f84f8824700943a38101005a18c431a847b000a0004311840708060fd409184f90a46447c265821305de02c414f825489f304043a0874711d61d1456680ff1212162c0ef80810e862b3c39b8aaf0fc6288435a80bf05fe2dac5ad810309f213c43bc8b5d0eaa132c41580a30b96186a3f1c7470e82101c1fa821304eb1abc17b41018e821d1c4758005000203fc48481df010227140198309003e09d43f187530eee041c08085330172)))) (q (q (ReplayFast.packedGroup 6 0xd9422fc46501b90d9657c8b0f0e861d04318862b160a08de2b5855f156d026e58787430e821d145688b070df62c4202cc1eb0e861d043a28ad1019e00c404d830b08be016c02c89c9121a19041b2823703be162c3d7816088bf026c04a8467014a0c2c018801704ea1d0c3a0874515a2033c39b840707ea23bc0f085630c82272402e823d121a15cc5ed83670b1605843a68b6d0f120404417885b08be1b0a2b9c7410e86026c3a28ad1019e158c32089c900ba243411e88ef03c2025423380a5061600c400b82750e6e101c1fa87010dfe05843a687890f0a20bc439885b0eee041408086c30d220bdc51282cf059a2f548558bc0820302043a187410c6a18ac333810109ce252c0428aa08ac71d043a188ef03c2026c052830b006207ac3a28ad1019e1cdc2b186910d8a215c42e88590fc21e1c3d98237139201743bc890c846f0d9411b4563812a026c236801704ea103c11e816300bd103e6218b650e861d0420383f5081e2f4a04dc031002e025421582750e861d043a28ad1019e1cdc20383f5151e14e431f858708ba1ffc417885b01ba2d9404d88ef00c60c3411e86c517a6117e348840f859e207204dc0dd0e861d04547801704ea102431a8407022a026c00b8427084a025c05390af0409026e06787430e821d14568863f0c6218ac603856b156e1d0c3a0840f0f2e2a8204ac7410e8618d42038409012a045c47787470e8a117c2b18573013619422b9c45f080e0fd43a087430c6a102404a811711de188c294886f05ea2acc2b982750e8e001c138807903ae1a244c380bd1019026e3a387410e8618d42038409012a045c477845f0ac61d1430c86530c7a026c067853d061a2b4439b86310c460ff4348812320aa1b1410882b510ae29444f8885906c203dc43a9133156e160c3828579127918663a087430c6a101c2048095022e23bc2b187470e8a100c30bc2550ca5117e2b987410e8618d42038409012a045c47782750e8e18c431183f50c2e12043a5845f02460bbc35791070a45185e04d87410e8618d42038409012a045c477874515a2033c547863f01ba2d9458380f5166d18563a387450c6211ec547865100ad15ce3a087430c6a101c2048095022e23bc00c8017038b034c2b1409b84ea1d0c3a0809b1056261a04dc275002229b43a187410136252c04080cf0c6a101c2048095022e23bc29e830d0c56188c2918ab3038a05bc0ba815f8b6e2b2a07dc4cb00e202ba04dc2750e861d0407d8987013610ea07dc2751055026e3a087430c6a101c2048095022e23bc06787470c4601c404c809b0a4627c43478aa1156619d407d40958e861d043a28ad1019e00c404a863f0c822a3c4e4830b00ba016c48688ef03be0d9c2c5853d23521d043a180cf0e8a2b4404a863f151e19044e4805b11de017402a86350c6218f423c830b006209d40af823d08be1a4404080cf0a7a1d0c3a0874515a224342c5836703be1cdc0b08789105e216c361810112961b7404289f1154207e420c81388203102431583fd03720404003415f8102033c3a087430e8a2b4404a863f151e19044e4805b11de14f402e890d0b160d9c0ef80550c6a18c431e8479061600c413a84090c56188c1fe81610f0a21cc3bb810502be001c09a86150372148c0c287491565057e04087430e821024315840707fa10645508085010e252c4f881b922ae0ad204ac7430e821d14568815f0f1a057c2b987410e86025447781e10062185c41787890e8a2b4430c89c900ba293c4864619843e06fa30bc7410e860254477815f0ae6029418580310e8a2b4406787370f62216c362869108be081c12489c906ca08d204ac15f006209d43a187410e8a2b442048635080e014408a805b00b2272448683650e821d0c3cb8aa10e8a2b442c58081000e024c04a894b13e217343c540a580621d0c3a0874515a2033c2048635080e186430b853d0a6a23bc550811500b6016405380a50102272448689f112960d943c5c3a111c115ce0af830b019e1d0c3a08737081218d43188623080e2d9423c8c190ae61e2c362853d0a6214d44778ab31542045426585228f1700c43a1874110ae2164878878715ae1d0c3a0874515a21de61b38a4e8617033c3a1874106160c344e4805b11dd057e3a1874102be43c22b9c7430e8218d4311869109fa14a4559445f8c6a188c20383f510f9057e06e87430e821d14568873706ce2a3c2c3803103be057c3c4882f10ee1c1406785390f161f84400845d106218c4311845f0c3615cc3bc445f819e1d0c3a08a8f0a7200c43a28ad10b0e077c1b3815f0f161f84400845f02b609d42048635080e002c0308007022a025c0388aa10956309a453c667232520365a582750e861d04003880d13e22d9c1488289163201bc5a94275803e09d243ec52905ee21ba13ac02d04e9207617b8a2484eb033c3a187410e8a2b4413a8a8f0c7e18d4311887d16ca306440e8c270a4613cc559487d84ea0372437c7430e822acc0678a250d3a21ba40ec7410e8618d42038409022e23bc067874515a209d4547863f00022d94583805701ea10942658b3684eb1d1c3a187410c6a188c40e88ef04ea13a421c8523003e447c3ebc2c1103a1d1c3a286350c62101c20183f5090211ec329821304aa0bbc3eb887d114e431c57880f51645229e57e80f5165d21f60008005053e) (ReplayFast.packedGroup 6 0xd40198667151e2724273847b154206f401488e703f6040207bc055012a01d4008815e812b01540128095002241ac02a4095812a002c315863500b203dc26f805500ee41b404a40f780aa025400e87430e821024315840707fa2a848a082bb13e204c407b8089001a252c8a181b88347310c1648bd2812b1d0c3a08747081218d420383fd023223bc0d18095037b1d043a18aa113e2021c09841a38c6a101c204811900b201543a187470c6218ac1fe83f509be139c03b81a30052144407583e905e210fc241874b01f1068e3a087430c6a185402cc7410e8618ac02a801902be01cc1fe840900d606e44a58635080e1d143a3805900ea01dc0d1811911de033c0ee80b90e6e18f40de86672326216c417877b0f8e020c4f880851542117c31882350ca644cc884813a837b18d4315840707fa0aec27181bc846b037402c41a388ee19420c8d0cd0419016602c801902bf001c0128054814b001c00e848080b3016402a80b90e861d043a28ad1019e102431a86310c560ff403580730372252c0ee80a50c7e190454789c90902016c018830b00ba23bc486853d06ce162c8d38104814b015403b8c2700e62e1c3a187410c56188c61985b30f25016620680550e861d043a28ad1019e1cdc204862b0c460ff42158029014a2a3c29c863f0b0e116c56b87fb10e620a402c90bf000e2cdc0398077170e06e4613894b0342186c2d2815e80b3003c00d8058831f0b7c13e40a588ce015401480590036102431583fd217e001c039807503721d1c3a1840707fa0cfc1028719012b1a1c15d405980aa1d0c3a0874515a2033c203840307fa097c4e48641175a006400390bf00ea2cdc15a8bf3050e27c202ac7430e821d1456880cf080e100c04a805900aa029422f8b650c7e190454789c908ce097a0a5c99d0829029602a8b5716da1d0c3a086310c5608dc5b1409b856a137c3474055812a09d43a18741081218d4311840707ea026c02a846d022e23bc052814b03ae050409f8a51127a2c4407a871b167d052e02c8095013601542368403080e052c12a81be831300440b0c06f000d052e3a18741130e026c04a8635080e102402a846d022e23bc05e8ab3086e09d406dc35702b1029602c8403080e025404d805508da1d043a1890d0c6a102408b88ef08ca0d9401989c904aa081c07a874515a2162c1b381e104ea188c1fa835702ba29440a887810f0a075c444887302de1f2c3c7834707c60eec0d18a63030e252a02ac09b0e861d043a28ad1019e036c32089c9019e09d402c84070806097c02a809508ce1d043a1805b11de0c2c05280310e8a2b4402e890d0b160d9c3a681010e6e07840b08789105e216c361869104ae102431183f5000e0d5c10e815105ea01e40eb40db813601643a18741080e100c5d680db121a058c583825f02962b644e440db8e861d043a28ad10b16036a0a5c059188a09d43a187410e8a2b44203840306ae311c10d86fd04be1e0c06dc14b0062029406d414b80b21d0c3a0874515a2033c2048635080e100c08b825f0295036e3a187410e8a2b441b38059175a2b5c2228095019e1cdc58381610616119c3c48c07105e1ec442d86c70d8a1a4420790bb040e20ec4198235104621e43f5879b082619d40f8409b812a10ac3a187410e8a2b440678a8f0a7218fc2c3809b08ba1ff442c878701ba2b5c06d890d06ce058206dc7410e86033c3a28ad1151e18fc04d80dd02c62c1a04dc7430e822a3c02c87450e8e102431a8407080600c408b88ef006e2724328825e80b309d43a187410e8a2b4406784090c6a18ac3118407002e016408b88ef0136001c06d8a8f01ba18fc5b280f5166e454c03887951865036e06d815b013602543a187410e8a2b443a38445031e1194329821f03122db45ab80410ec61f4c3f684150dc20cfc51941898e8e063c3a280950ca611940c4844501b6056c13a87430e82005c003809b0c6a101c2048059022e23bc0f583f501ea064429d806f130e0bbc05d8a248323087c3a187410e8a2b4420183f516562cf402087630fa61fb42098415094e1b840988b1d1465063e0c480db04ea1d0c3a08017000e026c31a84070812016408b88ef0e8a2b4406786310806120c12e89c904060804320812916ca10a407a809d166d062613a87430e82005c003809b019e18d4203840900b2045c477853d03c202543a28ad10e6e18c431183f50e96120c2b18437158615f42b981d7030a063c0c8894b14c62b2c1cb818901ea44f22b9c74b01b609d43a18741002e001c04d8635080e102402c811711de1d1456880cf130e05640c480f50176289410889c9040608043208129166e027421445638e96025406d87410e8618d4203840900b2045c47782750e8a2b4455984430282261c05e818996da2d9437d8b6e81b709d43a18741002e001c04d8635080e102402c811711de025431183f5121a00d40198a8f1392158c11f896f0ae610dc437821102a2036c0c445738c6a101c20481170c460fd40a98c4f0313075c29d8135026601e420c81890379158e3a087430c6a101c2048059022e23bc0f0874515a2162c1b3815d0f0a21cc3bb8789105e216c04d8033139200d45478275002e001c067853d061a025439b862308060fd412e863d08ca1b1c36281010d221f1c17b8a2510de0b3c29380711645026e02c80950136)) (q (ReplayFast.packedGroup 6 0x35e4258be100a6315c31a8623126e14a45b984fd01ad252623c8947801e120206bc6310c4615e43a3874518ba31243c980d7154e1e345528641042226e243ac6350c4614846188ac50c4618ac2d986310af230c461f879310ea2e5a41ac5a12111035e06b87450e8220d206dc02b01b518fe3a28741019e2ac431f8a72928b0a9c13d493d8ffe13c45ae493786ae102616f80270439047e31886230af2102431585b100560d5c10e815902ae0b7c89c80790722066c08f8006925f0e442da492d86520872495d19f0861248e8ce8412909721bc42586310c4615e41038053080e0fd403c827d0f960bda471c1c922a9215603a827a90970e44437482f883611ea3fbc00922a51f5e22587bd8abe1052029d05517c21d043a386b10d5e0b04274805306cb431c610405398421d043a386af09d21ac41608053068a1e4c3c140538c62188c3a087470d5e1ac431a82e70a4601f4029839104f615e419588e306ca303c62e8c490f26112c3de43658c6a188c29190b921d6109c2128365025e066a3b8c8230ee11ec600590ac80a718d43a087470d5e188c35882e70a4601f431585b50946129c2049139058213a482a87450c6215e43d887f7068a06fc029865108f60ca420d84cb04f6001c13f87d71096083c86387ab165e208c3b4808e8fef1d1c3a284090c6a18c4315840708060ff40ac801f01ba11ec89984cb0ca606e42b182548f6341543a087470d5e13a4358840905ce44e462e86310c4615e43d8884b068a0b0410787ab10461fdc3c988548f6318d431884070806056400f825d090220bc3d8818c90ab10d442a491797d22fcc2258be481af1d143a089172116035a48bc6eb0de2290a486cc1d0d76306a485c0212185242637d86f68f2b1d1c3ca89090c8a190453749098e8e1d14555864314e11ec63d8878090d3213c43447b18de21ec2477c7470e8a26445078641141923b60108006906b20d455448b3817e030445947fd8e8a1ff23cac7470e8a1e523c9cc210f263172471c6350c6211e424090b921d642b23ffc8dd11c630723fec7fd0ffe265431f898c91d71d1c3a18a0d0ce628423adc75b058e0b3c5fd475b8eb62f02467c22913191e063a28781119d239e83187b691bb13dc27e8c128f7b1d143a08a3711ba2a0a3c9c571187d014e00f90ad00a6054a3c0c7450f261ef43c048e389e630aa470c00102b1237637686f11501233e3c98a810c82269a464c1f50f3718ec8ae879a9163047c0ca48a798ba1bec62d4889895a301a41ec879107911fe3a3874108fd21f6874820e90ef219c42648758b4e2a8a438c57120cd21be61f811b172d217682b87e490af457c20b47ad8f5a1f4c422864c90ab305c08d8b8090972f4408d8b788ffb1d1c3a287fc83ef089c0fb483d8f36089c0f847eb804a1faa3c6c7470e821e3450548398e8a1d040678ac10c7e2a0a41aca410dda2a9a3c9c7470f2520be619811b170d20ae3319060903b13a4406c2c10d69200687384348f2726fc3de8a7e831b1d143a080cf031a1e4c3218a8c8fff19043218a028ffb28744c9864514011fae0e481588f9707240128007032a047c0a947b3907218ea3d8c7470e8a1ec45258a390c8228ea3d8c7470e8a26644cd863f132d1ebe00790ac8f2f42941064795937626f431f89a28f271d143a0818d138d1e3e3a38745141e283431f89fe8f1b2aa434d8aa48f1700940e480f08f130dfc830478784fe1a223c2c87b10951e0e867820e8f0318fc4e0477ba14a083a3bcc83d0c751dde41a863a8e9b15b421a474980260802052c0a508491c6662584f118351c1e33290868e0b274434c89cc8dfb1a6450c46dd96460a345ea46c58e8227ac31a84850c56138c3a389db13ce273434d86188d43112c209469d847a080230ccb3b0966312a30acb43096631422d2c5a50b531a8434e80ce8b4b1d1c1f3869913f6459c4954583919e238c06088b08afb2f6411e8b0c8ae71d1c3a0897512e61a6c4ab4563867e426229dc63b20ca10c229cc0a30e8e1d0c548869913b619cc549447f93fe29cc34d8a6e80d3255446e406780d20004033447d8632045222dc6050af1099e82c8266881f1544190811687c711f4317847e86cb14fc89443638a8e174c31c43478e7e1b12185c54f022909d618086c2846f176c391423586320aea0e2c3a50e3906f60078c528353187431084e282bf163c30185410c71050601280e6826307741cb817b0349049e00b82028203078404285cd035102560ee83a1010606a202cc3670b16186c2d4815c80ab015402c801d012a03de03a875280b31d0c3a0874515a2102431a840701ee046447781e100b224341b3858b020221cc3c2815c80b318d431880590262120c31e8055004a1d043a18407081203dc08c88ef012a01d43a28ad1019e1cdc31581251466001c1b1811f024e252c55b85830dc22cf4383808510e22a8443984e710aa229a098c055004a1d043a18635080e102407b811911de025403a80590e8a2b44067874708062a3c31f8131121a04945198007002e049c0e28ab70dc2311401280750cb2095416f84410282039a098c7430e821d1456885870c6a101c20480f7023223bc0f08367020200d48d241018e821d0c31a8407081203dc08c88ef00b225bc31e80cf0a7a0c340f0805501721cdc318862b0eee215408287c72326) (q (ReplayFast.packedGroup 6 0x42042f68bc5177e422e33191608bdb42042f68c48a10f18d431184f9004a14a22f6c7fd045217b2840cb0d188608a45ec507f894e1a1a83ec4a7228141b60028003022a044c18e8064876306e41d88138a0d717741d581b8a0cf006c2125065876a0aea82dc02f0439413e17982f5005e0c4410d4e6787ba075a72bc6bb161e19ea6cac6fb0c91314e2228654954f20dc3dc880710ee2a9a627c0f101d231361898118988f1be437b4c458ae210d261ac571154930ce278848e954f2a9c1344be986ae086a5edc27f040a0cb42538677085215743744a4b84fe292a5c2c3af061e102a59acb351662102a5c1cb851706102a5e8c6fb0c992f062af86e896c7006c5b1831f084a2ed62a4912c975b20dc31d880721ce24f25c7c1510b2615e25c3c4f3091d2e062b8843296fb150c21f4b79847e08625b7c37104b92d9e08d8e8696c7006c36d831f063608025abc54b08f92d2e009906a956f0a34515480b956e202a553c48f0cea1a9205bc477154d02ce05b800301652ace2848ab2968f08444fd4b3f86de1c3259ec50908d210fa595c445043e275249ec4f3127a10c258ec06b08752c662328424934f11144d34b1186f21c32587c8470d3d2c1e129870c960b00542124afda12a2aba52ec8370c76201c8bc8a5c95f3155c20b4af1821602b2574c445087d2b8e31d84f310012b76123835104352b6608d8e5095af13c45134ad18236394a567c5430dad2b36873843295971aec3254ac985b6090c10c41b1832e07940d88638958f1dc43dd49ff906e27fc34f4ac3843e2b060158218957b00bc54d4ab78e9e09a255ac00f08ce109a559c461087d2ac6232843e955f08940f84aa9859a09a2553c00f084d2a962788434885f13c42174aa3a0b209a2550c2c7041d2a7e00c8424953711942204a938cd210ca547c4ad144d2a362c8870c8fa31f448934a89a16609a2541c16314ff002c0324a738452428a538c55d084d298e41b82c70f7209a2530c2c714bf08948514a5d882e155c2484a51858e09a2527c6f70de61ce41e389b70e5d293622a84329497087c1004a43868a087c10d4a4189e641fc2474a3f8392050251ec4e9144d28e62a58116946f167c09c434386860812519c2db04720862518c4ad0abe1042517c4b3145703d40474a2585122862510c44d0865286e2a18a1a934f269c21f4a1b863e44b250cc23303e1282e38d8d94940f00ac4f64a038236395a4ffc7b9212a27424fec2ed043127ee10e821b0582087c13489f5a16607c24f8c2c10d721aca4f7c7a10f7627424f6c357043927963a789d183e209a410f82c104312736036909a9393005442f49c78df627163bb88650ded26fe1d482ba9373046c73349b7905a223a4d5c01b08511b9637d86e50ce2191a439c02d10e5269e274848e933b006c102499b89e610cc83e848e927b123c48bc445094e109243fd0b1082d21ee03681ab033521e6233802300c121ce009915290cf1c9c3794861823639a242fc02d22a5216619681f4909f13cc21a48498356004409d47738ba61dca2d2c5a10b49077e0ee911480b3077c02c46e380a61b8a420c6911279010e02180549047014c48b42758e7e09d20e2c73b03891afe02986be860f077418347d386e244120d2c1dd03491cbe39c872e8e5b1ce4396410783c2041a081c1e102051b1e39f86c682bb077c0ae471d8e761c72361c73f0d851dae3e9876a8ec71f4c3b1476990461da23b0c8230ec1204642c88108f8721643e147fb90e61fea3e6c8730f99047643f811c8fa321fc3e8483f909e218241dc86710911d9e4338766906321ec420475f90f61d7a414c87910bd209e43c883e8c7720ec31d461b9062186a3eec8290c351f6e413861a87d71f741f5477f8fb60faa08ec77f0239070e0ed81c2820b078408242378e8608da23ec1e908f90c2e0f4830a81f7005407d49998036109a3e3c1e10f8d04c62e18130932f1cfc8c949958b2a44ca4c9c1e3227d261e00b9100823307a408c411383d2044a088c1e90221045e0f48116822b07a408a41b983ca06e236cc7470db11b5e3a386d68dab1d1c36a46d38e8e1b4a4c2c66509211c3e3a2870e8e1b1d14386470b8e8a1c2a384c7450e11075e0f181d68e6b1d0439a47338e821cca392c7430e491c8e3a18722928b01bc4a2440f83d2103a4c1c07d094926060298be892eb007c54d47df87d6186c88d87de92e70a24419496f82360e0a3eac7d507d51f861f587e10fbd25960e480e892af1474014844290eb01ac08480b0909b089c106478b8cc6196c7d5452b80e61e2a292c63b20b6213217cc52b0c421492179c2f307e20be2417c4ad08251f2e330865b1851034e58480d28f1b00743a9411f8862035e831879c80a7308406b878d0e96188c31a80530f9614a4315840707fa047c03e84a1094a16d41c8827b105e0afc0549092905f1d1c3a286350c6213243288b0908f51e363e5805307ea101c17b86230c6a14a4315878d00fa1294497827c8f1b1f2c02983f5080e0bdc31186350a5218c42bc8c570f2624f43c647cb90ea01d431886230af2035c3a387450c5620bc03a83910f9520be2da84a3004a06fc00386510c6a18c48b5882e90eb18ac31185b100a621d41c888e290671e6c0f8469f906618ea34ac69f0d2a033a06bc0d71841063e03a818e929701e4425c39104f9) (ReplayFast.packedGroup 6 0x1af20fdc7470e8618d4318862b09be026c0fd868e8d33014408c463fa2be1052309c699143d16963308c3087cf1984513405d87ce18fc3a187470d0e129c02e8c0f18ba316c264845f1862312433086fb1022289a24bc4950b610f9e02e802d0e861d1c34389d30c7e01741f384970a22169413e8329064e416c3098b73059e2f82309c62b081a18c42b587450e86316c61f855f142a285c36f89f28b4b274c1f387430e8e1a1c24b84cf0d12101c1fe861287cf18ac20686310ad61d0c3a3868713a6133c31f83fd07ea281403d807700fa12640dc839307ce30fc6008c5b16e6157c1668a0887cf1d1c2d485a50dfa0f9a502c6230c62017421f87430e8e1a1c26786890c6a18ac20383fd094a001c2da884b056a07ee0fd800d037e120a4e9c40d0e8e1d0c34486870c6a18ac26f80a9234523761ab905a8fb345f40f847058eee20c4326418d829a03ba02ec4f90c6a188c0c6852100ba1c1460e87d917b221045b58c370a562e2a420c0530ffe274a3ecc0530e8e01743a1840707fa1d2c3ec80f88e0b01743a387450ca211140c6863509f2188c29080530e86101c1fe884111ba1c143a582b50d1e1b8c2538a05140313c45004a0593022e941438b2e940319844fbd0d5091d1c1602e87470e8a19444208653043e11143828c210cc21d1c3a184310fe6201c83f848e8e0b19843a387430b5213c44c08705179127ae27b84f116b526a6029840708060ff41fa8c2113522d4c5df89d38eb6431a4d4c98d218e2f824c6c2cd05922d3a46ec7450e8e0174329821f0ca211140c6863509f2188c29080530e861f644d48251211e11dc4e990ef041626343d58c0316b645e446e8415142245b450749d38fb22f824d4c7470e8618d43188407080611ec12a84d905661a3a3ecc74700ba1d0c3ec80d291df00ac4e648418e8a1d1c02e8653043e1944222863509f2188c0c6852100a6101c1fe8c1317da23bc8ac82b5108216a416682c916ba2f348478027211a2c04079803f0862239e3b187f890830ff4029818d00ba23bc2039159056a09fc5f6866318261d143a38651088a18d427c86230a4226345e680d31352210421888e704d126a601390be931b1d143a38653080e100c10390c704aa423c42046e38e8e1d0437148ef80a62fb433187450e8e194c10f87430e962f34164870584161ea43dc868904fe09a202ec18d0c6a13e4311852100a61d1c3a1840707fa01745f68c2b0cc61c14344827f056a23bc0c58bcd11ff0b2482e48ef9826309c31a86311602120422a847e91a30c8c10247058e0a1d1c3a187d989b21a1a3c7c28713fd1af6253868e8c7f13e462b405d89f2315c02e84f91589062e11e858480bb014c600805d059218d427c8623031a1484318863f08fe12040c5858517c1062e31a84f90c460634290805305920b340188741080e0ff44c68b7317c21a6c847823d16860ad45de828713d5017638286350c6213e4311818d0a4218fc23f8481001e00c433080530e8e1d143a187410e6e284c5068a11141e312447786bd148e016c02e88d111fe07841b3858b031627dc1cc83c10fb1062e60083fd07ea0dfc1c9826d03161eec49389cd10122d0c042848e8c7f063431a84f90c4614842228c2109e218fc3c78c488c7f312431a84f90c4606342908c2109e21114029850108aa18fc34d898d8e8e101c1fe8c01162a0b341648b7317c2423c11e8b43056a2ef414389e6902316a43a387450e82287434c8a228e0b18c431a847909f2188c0c685210e0a11fc3fecc21181e112c624470589f2310c27c8c0b183a112c0298bfb031a30ac332915f0e8e1d0c83f841281371d1c3a186350c56101c1fe809a8dc71a5438289d28d2b16a43a3874113ce1a6c4f5457d889627520d3c071099e12820c6c6bf034e18c431a90b908f2121427c87470e861a24343827f094e133c2be818d08fe015c41186630b0a1b8c4c7458580420862280c7fd0b521e520c6c6310c6a11e46058c1d18862cec22584130ffa06343ca87e70bea0f2c3b3808f0a6602fc3978501102222322bec3fd00a6101c15a827f0c6218d423c8403043e44240fd858500ae0974103869508fe302c2be84130fca1f9c3af8767008202440ad819f026511fe3a3874108fe16a4500869914091a56203840307fa0fd45938b3b21162ca22c2c031043e16146058c1d188615f422584130fca418c82b88310866083432686ef18a9161611e821f00a616145f98bd30cc6068c4c64585847a087c2c285a90d2a263e02988370c761ee48bc826917ca208c20946bfa172014c3a387450e8618d4318840707fa194434486870ca611ec2678251056917b61438832834f42e42f686230c6a13e4294807700a61d1c3a1840707fa1a2434384cf056a07ec0d380068b0b16144c086bf0cc641722c2c0530b0a208c371844b0cc62f144c6caa30415161621887ef0ff241ec868898d082616124c6c20b08262f120d3c027034d17b683e86230c6a13e4294807709d2014c3188479210e08642f6909913522fcc0d1898f131a420402b49a98c6218d423c87470ffa0634371869b135142666058c1d1886248e2258922a123467421845ed80a6188c31a84f90a52421c8a0907d0bda01dc840c4cf0e8e1d0c20383fd21ae1a22491c923086117b602982190c6218d423c84f9080e100c1fe83f500ae))))) (q (q (q (ReplayFast.packedGroup 6 0x18d4318862b09ba11e44cd805d181a12b40518a690dd6316202ec6350c56010c26e86310c7a11e402986bf00b9266e2e089050c6a18ac02184dd13361e4a02ec0430e8e1d143a1840707fa299c5358a6913da1b7c32089d700ba28a24cdc6310c6a18f423c865d00a6010c20383fd1462307c60684ad13da266c4eb8b6d056e0aec0128b4a946319743bb863b20c645e42198c171462300a482c7930b8229e4021890494f3014c0218bf70cca2a4c60d4a75a28e048a527c4ad13db1d1c3a18a670ce629aa41cc043080e0ff41608695056e0aec0c5908f1319017602e89a08f27014c2e0804318522fb432f879309d230bc0218c290e8e1d043578777185620c435d86470df630b23c9c5c100a62fb460980431852197c29d45eb85da009c4f645c1946a229c22280430e8e1d143a186310c56188c6288c3115be308432e8451089e16c42bc8c5d0f262aec55f883915721aec2e085eb0eee219452745018e8e1d0421f85012292291635a8c56946b1114522804318a230c432e802d14692916618804318a2129c35f8b050c2928f601784408e930a7c3a44a3b8eb62daa51aca3d087d287625386c10d7d2696021840708060ff41fa8c5117720a246004823a2b6208c5cf828d163d208e1448291164d1e06010878090230b34506479596d62c343c3c01d217d1e06006823d00c91af6006869c8a0318f435e843f2292140235ec40708061af235fcc31095a303a35ec43f0046291233ec029087d16a600784248ac300b421f40f989d203e440840ff961e19f206ec8290d3d01760fc82b68087010c618805d180203fc3a387430d12269406e8c4881bf09fc557405d81be017427486bc81ff037c02e9141094e03fc51e434b803245a207fc66118ad026e113820a80bb026c222805d07d203e650e843e81bf308406f80530ac20fa406e809b088a010c07c8553085a13c4225845518162c3407f84d9001e017420383f500a615841f482f5004e026c22287470e860ff434482b5047a0d2c03281470f0103e602e82c10e8e1d0c2d480df0ac2014c06e809b088a1d1c3a1840707fa208c5f980ff09b2115457a8795047a03e22b0c04301c718d431185210ac2148a06fc05301ba026c02e82c10e8e1d0c20383fd07ea0bc417783e92282038c34484e901be129c13f87cd1046136415a81fb8036001a06ec09b088a037204dc05d0e8e1d143a1840707fa0fd404d81fb08be194402986890d0e136420d82b50e960bc417783e901c6037c00345a58fe610c20fdc5a51891026e02e86350c6228d43c38a7522921afc51d84e907d2110c21f81fb0906001c02e840707ea0bd4021806b019a026c11e834b028e017a53ac5a50f0e28ec02184e907d2154a51dc5a5146a1e1c5f980430d7a309a3c3ca3500ba0b043a387450e8618d4318840707ea194c328821f0f0e034c23d82f104a20fa48a0868909d2129c13f8a3b13aa2e6c8638ba49477034c60190c717891e1e8a084a7146a1afc3a587470e8a194c10f80430e861e1c344827f14ea28ec4ea8665175129d6602866517c91e1e8a084a70e8a1d1c329805d146a1afc108874b22921d0c53a8be517421e1c4fd4a758e8a1d1c32986bf0e96087c3a1878700ba0b0451d90d904d128ee4ea8b9e946b010c3a387430c6a18ac3448687054e137a4a4c6350c6225222d2c5a518b51f3633287cc934b09fc02e82c1215641545de8be1131f089c0f8880ba1ba082a2d2c5a507d213a462e880b00ba0b0437d86bd180242ac82a8bbd17c2089c326820b1117434442246bd80ba0b043a387430b5319943bc8a270e9e1af22d2cc3f0c56010c31185b110160174160840707ea315c2d2888b180216a417a488b98ba316c37d804318ae169402e8053215628745de87771062193410f822717d22f822d4c779106e1d3c2d4826d0b4e0dfc4718b969017010c61847cd9016123a35fc05d0e8e1d0420383f505e20bbc28e86ae83f7010c8a881fa8d1f008c3df434b880e0fd417a82f1004e086a07fc7470e86101c1fe868f20ce109400a82b4808703fc35f8c4920ba263c02e80ff00a62f3410386310c6a42e435f847918b61d1c3a287410c56188c2b58579008629d453e8a7914ee17c437d87010d26190439689a5111608443e68a35078e0d2a021c6230c6203fc2bc90b918b61afc580905d00ba014c5e6863508f2199c3a2855f1872010c37d8a810de20d5c51d505d81fe1afc85c87fc986f310c2258c1c979b1d1c3a0840707ea0bc417785170d5d2e2e03d90c0931f42e407f86bf00ba0b043a387430d0e1a24253827f131d2d76225853a960342e460740ffa17203fc6074a178df61bca0dfc66304d103fe02e8aa3143a42e431a8631080e0fd40df90ab05ea0bc403b85110e9610fc07f8482837f316c3a387430d0e129c0df84170abe30fa0dfcb010e861d1c343868904fe0ff42678407056a01f402e8aa3143a1fb43d181f1043e06fc6248a19142e001a580c3fd080e100c1fa8bb895471d1c3a0850f0d5d291e87384309447112c8b04a1f804e430250ec40707ea00a401782f6942f002c58a4a15894e104a509c2cf0415283e2af855a9413008c220475380461d4a502c00b12bd27d6153806f04f103de01480f693e712bc51349d38592082a2d4c7470e861ee44038493130a16a435e46fd93ea09aa35ec26904fe) (ReplayFast.packedGroup 6 0x1d0c31a862b080e0ff406782b713d2279c33889db0f9a138c1608695217e048c62142d180ba306461887470e82154c27986b505da2d92067c21300a60114021840707fa0fd400d80cf0d3a062c15d90bf05a1033e00d805d1832014c5f980451862010c31a86310c56120421284a709c642fc5b280cf09e60b043e6421380860174620805317e6011420383f504fe12c41468b3700261a7410990bf019e0b461f482f4842718d43188481008601746208c310c5613746038057149d015602980451862010c3a387450c6a18c4203840307fa0fd4329865100aa2efc055825108f6084c36e90bf1792010c5ea8053080e0fd41778b4f024613cc3ad88ea842701545e4804317aa0fd420183fd080e014c5df8c3104260bbc5a7812309e61d6c1d1421380aa30c40218bd5042612cc59187450e8e194c1fa840307fa101c0298bbf0156094431a86510c6211ec02290be842701545e487450e8e30c41fa840307fa101c0298bbf0ca21994222874104260b0435a8bd909e227da109cc310f9a13c41f48bd88157010c5ea87470e8a19442228653043e101c2018b9b04aa0a2423b8811178901561f4805307fa101c021874b056e1d1c3a28651088a194c0228c310e260154055871904261c041448b470dc5084e05587ff008630c438c87470e8a19442228b090e96034c02a871300a60ff420382b70ca6087c02286350c5630745868bb316d613bc14481f113f61e743cf82110ebe1ee401f826904d603cc85f82ff077a0b440c684e30c321f0c4ee80a313c22234375873081571d1c3a28651088a1d2c02a8c310e26014c1fe840700860adc329821f0e8602ac6258bb30512279c4f481f10ce21cda055cc310e8e1d1432884450e96034c02a871300a60ff42038043056e011431183f50426306c21887f30f72201c24980ab1046273485f81d717120bd40bf857284271d2c3a287470ca6087c02982130fe61e7c23f8ba5051207c223fc7470e8a1944222843084270ff42038043056e1ee44d280ab8d2a09a202acc310e26014c4c08bfb09e214ea022cc3100861d1c3a2840708060ff41fa80050002015423f802d00a601744c08bf7177e2fcc01386530e961d440228b5304260adc2798123127202aa23fc02d004a01544c080530e8a1d1c23f8653040e18d431185230fc62d4c091884088ff0154016805300ba2fca02ac02d004a01521d1c7470e861b14508405588fe0e8c13f8c310cca098400080430e8e1d1431a8623080e0fd417785230246259413487b70f76418c82b88090c2e194c328821f088a1e5402a89eb0d8a10c460d46c58f9a19c4506461780ba30c40218c1916ca31042a9893d1112123a23fc26107fa101c02183a3056e09fc61886350c6200bc01080270e96017460c848116ca310427980cf05821f3425384ad20ce301a067c05d183230c45b284f30086310431a86310902188c2918123188611fc067906700ad0e8e01589430d8a1d1c3a2802d00ba185c1d184b092cb09844c68a3a9287000483a46178e8e1d1420384030c2e12c23cac20b17b11b16012802d04c229d431a86230a46017400080051862010c20383f50f2a0bd45b58c4b18861ffc02286c51273033c058490d89d20fa2482c07312c91496292912291bf296c0b9894290eb01e40ce47c780221f1a35fc0430d7e314238fc71f153120e6203840307fa0fd441c84b3165212b441cc043181212bc59c4811895a27523e5c35702a11f1e03780b08f2b18d4311840707ea149c17a86e28f27002443a477583e21cde24788090f411cb684a81f28e3f1d143a18a9d0ce6278238ac07504f11c4e021865d0f96312a380cba909e22e9237fc02f0435184e03681ab0169170620991790cba18ea29cc64303e112c6021871f1881015602a87470e86184c50844a9907619ea217c07d04f50f2e03e827c860f01c426584a085fb01dc3d841f98252054a067c4a70cba289a055c0430c6a18ac20383fd0576138c36288eb01562cec1668b26815712cc146853917f501763a3874101561abc61080cf00ba1e4c482865d0b8218f431a862309d2148c05284a713ed029603580150c6a18c405240cf815624143c985c107d213a4610865d13ee12cc5a140ab98b624143c985c1008618d431586230a4202ac27180cf145212cc59740cf80a6101c1fe8043057618f43a386350c62033c2788539133607e424040cf880e0ff402182bb0cba1d143a18737167618645fd8adb144e0a3405184eb09de278c25489e0815718d4311852118b601743c989050cba170431e87470e8a1d0c3188081002a0f2c2408425094e10bc4cd8adb144e13ac27984ef019e0bf454586730e26276405580a71272237c3e3877521ea0c1a067c7470e8a1d0c39b80cf150e2a14254c7130df61bfc4db872c885f010c3a3890d158a29ba1e5c05300861d1c20383f513da0f2c4c0890d183a1e1c5ad82f509ee20421e5c03103f21e5432e853a85fb1bec62a41f9896212a432e80430e8e1d143a18737080e0ff435d84f1019e2aac55687010dfe19dc36f871513ce28b441b8777056e07e443b90631376448c21782fd079620e42f88ad50fbd28a60218747121a2b1454849ed8cba27b460e8a2709ee1e1c5ad49ed806219744f68a270f2b13cc3ca49ed8cba2b5a4cdc6bb09e229ba02ec793120a170431e80430e8a)) (q (ReplayFast.packedGroup 6 0x434487380451892194c328821f088a10c427480a517c21d2c10940a58e8e1d0410582c905822912022c2d100aa30840218c5100a6300432f8777106218ec873883710761de43d1840708060ff41fa863d06ca0e8c222894908222ee402280a50d76315c1f484e9086102963258a4b0cf50116203840307fa0fd42088bb90c7a01540298c010086314432f8c5b0ef21e8c168836507462524222877710621ecc41f874f17b60114325821f04020aec0528b7304d20b04166812318ad0116203840307fa0fd42088bb906ca0b4431e805500a630040218c510cbe316c3bc87a307462524214855d0c6a18c424087b3107e01143a387410d7619c462b86e9065a1ac4101823d179910461b282d10c7a01540298c010086314432f8c5b0ef21e8c1d1894908521574222877710621ecc41f840707fa07ac14482b708221b9462e44118e8e1d0c23f89df13c6190436f81ee8747010c628842520ce003c5de8a2516290d96168804318a2014c600865f0ef21d3c02287470e82129c2658b43051a09a472b82c10d62315a168c0531802010c628865f00aa316c31d91790ef21e8c3a387430c6a18c43158c0f05a211e43fe8c3f0ad6157c2088a7b0ce229da168c7470e8a18d431886530ca2087c23d825104272ef44d281f081f3132c0de4055808631440298c010cbe1d1c3a280551892194422f8445181e18ec8bc841309722d0c8cc8044819f14442524055808631440228aa318ae1aec0298c010cbe316c62e86fb106e1ddc43b88310c8e111428080f90a22448c1668b7280a7033c6248053008a01f402a84a7094214445b984e9008631445518c570cb620dc43b912305820b3c13e8be1005e24b2067c053008a01f402a84a70942010c62887470e8a194422f8439181e12e421d8b4280ab010c628804500a62a8c62b865b0e8e1d1402a8c490ca2117c2229161181d01560218c51008a014c5518c570cb601f43158623106e395c43b827f04f609e4160912309d224bc2524045808618d431580450426138c2588161019e015431a862b0086084c26e845f1892129c618865d0e8e1d0460082d1134a1de45138e570e9e13a462b880d04d10b4602a86350c56010c109836509c5084e02a82d1042630c4021861506cb21cc43742d180aa084c35f845f019e312450e8b15186219742038403177a097c16883650f3628621b2c7470e860e8a109c3650ae6033c10984ef181d0d961b28213088a303c06784ef8b8230c2109c0550e8a101c201845f0d82312458a84ef04262f8412e82291365084e067805508be31243a3874509de2a6435d8c5708fe1d0c54e82131862010c3158623080e0ff482a82bb10be2e5c2db8a970b4e30fa277c05509de084c212844508be312421486c11862033c32e8407080613e413f82050402087c12e81a318ae4154600828d0f4e2d0a27cc055019e117c6248c310cba1d1c3a0869f108e19ec35d864118ae18ec3bc880921a21d3c27c8c0104d2207424744f989f24154160820b17c113be067805508be1b04618865d0e8e1d0c2038403177a097c16889b1136a19cc4194213842600646074213880e100c1fe83f50426005c5dc421380222d0c27780cf00aa010c3a3840707fa07ac14882bf0426277c2b989d513ae154c320846d189115ce3a38745088a229c3288c488aa71d1c3a2821f0ca60b42277cc3100861afc00a86148963010c31a862b09c6005426e447f8e8e1d1438f43a38cee19d44e1436580aa1d1451a8a6885a3312458a82331779084e06780430e8e1d1431a862b080e0ff427182bf0e3d068e3bb8831159505ee49d896d02e6294a071c90f12a605ec4a840d38eae1e42067c04318a102ae10f864c814720c4432864d14861bda02ec2290415015e00d820080ab01746248055040e014c3a38741080e0fd405182f101c6015a051c0551862028c06780ab18420b2486340cf8d222b12051c7470e82015c2748a4480af30c402b80a30e8e1d1432884450156199431a86310ca6094423d80450086308421887f3100e123c85f86148157014c600405780aa081c0298c310e8e1d0431a8623080e0fd429182ef0d6a015c05580cf13522fea051c05307fa101c02182b700aa081c02e8c310e8e1d1431a862b080602e40d182130ca619440698255006211dc26e87931072208c4e588c30146277c180869b0a7a0d1c41281048427017462441a380aa017416081a306ca31220d1c055040e101c02983f5121a0bc2071c4e90d5d034e3a38745080e100c329865100b60952067c053040e101c1fa82ef00861d1c3a18965218e28345088c1b0ce61b12055cc3113d61ffc5b5405780a60154103840707ea0bbc31a86230a460174618804317e631042a981a311d60e8a02ac0ab0e8a1d1c02b8653043e18d431180550a4613a402980451862010c5f08c010e96034c3328bbd217e18543ba40ab80ae18d431180550a46014c0228c310086101c20183fd07ea033c5df86dd169602aa067c05300861d2c06990bf1045015e02a805d01c62f4a02ac05d00aa2f4c10982d1019e015a1d1cc43008631045f9840707ea2d9417a82cd0745015e021805d1882014c5f98c310e8e18d4318862b080e0ff426e8479180e12b405189db0f9a2a4453282bb05821a6c61b8057211e048a067c2d10426010c02e8c4100a62fcc0228c310e8e) (q (ReplayFast.packedGroup 6 0x1a9c4fc8a5505fe17dc29987de8e4b0fec31687248383079c58489031646296457081e5126a07a446d81e312c607641fd862d161a0c342c58367074a2c9c0e08a64964f173c29e8058961b1c9446f45898e2e16245864b238c6610043864b1f83c60eec4ae8b158c662cfa587c637080a1aa436b4b0d806a1f12584c17703c6079448ac17d122925f63ea8759069125064a0817312f923e60b985cf12fd23ce0f181e503ce23e40b988f2960b0c3c15f4b01850e07c257ec44b15252bd60ee81e101152b7e16686630d492b6e2eb81b895af0c6408c4ad58992128a562c2e704f92afe2208541088519b633686e895770edc18782b49573128c29f84a4955b003c2114aab90621e72551c5430db128261598a4309b21bde34586f70d19212e2338a088e870e4403c8017067e0cac425827b04060c3c1eb829d0e852a762ae813a95330e44217460d8c1a1cca54bc6630c752a4617182d507e92a2e2318426950f104c2448430950b00248374a818c6217f42514a7d88ca195253dc29103e129e617086b294ef05440aa802d0af129d601280e894df111410f865694d707a40f180290a2203a2405c22510162aba534c22513a9299e5f3844d15e529960ae88d70ea9296e46b815c94a70cb409b436d86da086a4c0c5451301293e1b883690435292e1d783b30d19291622c86fb082a27b43264a4380260acc10240ef867e049a076c0ed000a03ba23ec46d004610fa15ec05f00ca153c23e42b985720fe415e4a3b86d2080a51ac06500be163c2a783fc946313f484e4a2d8cc230ca514c30d0a7a0d1a50ec58f0af1171629b85c50fb9286e1b5831104220972508c5950b1a1102506c5d70b690abe15882ab07e90aa615482af07e927f61d9823693db45e442149eb80ee144425049e9886e057c83385d913311b6e36d8b7d2259279e2c7848293c70c54372886f1119278601389fc93bf145c25049dd8b221c224edc75d007d276601583590439275e010800d047a1af40c58a3304060bac4da8042938715144ddc5fd0a5102c600984cf056602c24dbc21b07ae0da402149b5804200343c08373040526c6037829f04f51e0602f830b0f0126a61f0860d03ad248614b8920903b2044169826f1039204611f8003000a08041388b7886df08fc1ba836f1022080a490c29d047e09bc5bc821700020f3c101836907e9207611f827904f620740ff82dd06d224824c6c29f131926962a186e504f20a5c150912c93370a84345498d84f209ec277874893030c4c06c811492cf17fc399496587be0f541e5495387ae0f3c1e548f7803601f44608205040209ec1d388f68c73182431c495187aa1cca4a4c07d127613924a1c6af0d6e0c54896415f82be180c4cc858d07f924ee00d84290946419c2ca85fd0ba215041fe493989ca260c497c43f08860d8e2fd8362925b12bc20948c385421a32450c6071ccd1d26009829f0e922284461820492430e9c1fa490d80f209ea483c2c104f123ae002800104f609e4100820511820e9c47548c3874e230a47bc42f04f223ae1e888c386220fd2460c20506e20802126c00d049a080a453c4590825228614f80130e920dc410248978c0e075a446c02f087d222607a803e90df153436c4863801a08f44114841804e0bb410e45f58bea0f1c3ef48398bb20ff2411c201075e080a40ec23f04022046000821a901b00bc22144e580fa1282270c4e50c5213823ffc7630fd91ff622684128fc70ddc0a8476d8dbe19320c7c07505be009c3b6818e8fa709f41d482788f970b4c18f831b0f8f086400282788f870b8413c47a7849216121b1c58f06c51e5627b84928eb700bc10c875b04f91e4e15387c68f23131c23183fc8eeb01f401783cb0edb08643adc279079e0dac3a2475184fa1d1413c474789ee124c3b680c88d8b0b843a586c507a6264c13c802b043a08641a887448d8b0b843a586c504fa0f643a3474b8c16183435b474780f2075a3a2c31707520fd23a1c36b07e91d062a684808e6f10dc291471983d2079c010800d0e311cc60f181e70f951c7e0f181e50722065238cc23d00bd1c4e0f481e30e251c5600b81e503ce43fa389c2df01cd1c3e57e87a48e0307a40f181e7120e225c05e88f68def006c1d9867f046e10a2377c6890d160ecc375c5df0e451b962a186ab062a1b62371c44b0c9610c436fd0e710851b7634486d38a921b62362c2e104fa001410e46bf803e454a34ec60307f91a6e35886b71436086234ad05720c610cc377820c8ce7046408983130e2919c62e791890e391906302863987b61cca31ac65f04d118c626484a08c5718ac0428089118118ae49080871141188e19081188c3308a4326888b041916762c7859d02ad185e0d98615802204ca2e0c607132515ce2cf870e8aa711cc32b450182da11d403044f989b22c12277c06f04f20f4413d44b18d9211fc1ef86ae88ff1b243594479816a02bc18c811688bf136c208c6c90d15010e0218b848363010c0d8436380860d8a0afc04302bd102e0218966880f010c898440380861f4a1fec0430c710fd6021840a87d31b64369831507470a6c13c4365808609e410c821d05360dac20542d1894e084e27484a08247237c4bf40a5843e20ca02ac6e922fe218a029c32d230501165d784148087010c62880531802197c3a3874500aa30843bc863b0f46) (ReplayFast.packedGroup 6 0x19ea4bdc2e1043925e60b1897511420542442c44509d222321f2c02f08fa09242c2821b07ca2212081c1030c9525de1138225190d25c60d5813492db129425085fb0ba616d2056c0ad147202d2049c0050022164c2c78135012601824b4d15f068d1cd639a8e2a92cf07940f480ac92c7144c399495d8ec21e824adc4a10bfa16d24a7c247042d136e03787b0836b004426d81b5016924fe3318778927700440d982a3015924d61e783d120b524be4978e270cc637fa497c6610cca381a34ec4a515721a723f1c02b06a21f8c10d491587a20872488c0210435241e0108903848a086a47cc4f11c4923ce32d863a91d7142436586b2910f079c0f28132910b10dc4428886916b0c4c08b4887886e19642a186ab0dad221618a865891070b843e948818b4e124243ac2e10431216e28784a5125e1282429c11b1b9120fe164809a905b0894020481f889a1052235c02d08d615d4220480f861e0bda3f4c5d10bb2128a3e2c22717a11f0633284928f23046c6eb44c580e2141426284a08f0310548ce8b808eff1ec4648477d844a2abc105877584fe241a3adc7b1191d1d5e3bc834521a208323a4c02308da1102374c02d0e3519de01684408cdf439c8bc8a868cdb07cc370864c8cd709fc2e340558cee015420b87ed0fd21e8c41f866d03e90156337866b00a919de3d9877910ae20fc3d186e90cee07d239dc4ad0e5e155c84247358cca382a397c65d095a215a38fc2c101351c76225863e8e2f38ac32e8e428e27089c22580448d8f0d8c25246c59c16197c72146bf85320b5c13c46ad8cbe27ea354c23d0f01149632d85248347196c0d146958cba2a9a342c65d151d06c603681b08d0308f44da45c583c2171233fc71913ad19ce1e887488ce311843c846238eb6416a30dc93b0941016639e805882070c34081461386d628ea308c4c91501140600c85008c1b002435f45f385ba08622f8cad70ce5096e3ba905a84b3096c1ff82588b9f0a8447545c78022184a058c0710161063e0c788408b7701d438945b983c61b122c5c2e10d6d16261c888748ae7199424744ff80ea2b1227ac07714d50f861f0860c897b01e438f43eb86f615ca1f2c591167d0f062a88622877b0f544b3438180562b721b3c6950c990d1e22c84148603151408a429380fa128a0ecc6c90ca507161c28a90820714f408188250e5d07062dd861d0b71068601582db04390606002816312ea17040a8417f8baa1c8a0bdc30f05dd048e1d68722820f004c159820082030c041a340b386220f5c10882ee812b173c04a8183012a173c0bc85cf01660252071c61b0efa0412059c1e303ca05fc488409583ca025449a85cf03c6245204ac5cf0382199c0f1896311e605cc08080b3012a0f9458f89030b16038c09188f9038a220446b87c50b9e258c0b981e303d222d44798101016602541f281c10cce038c47c8123038a22142c48969110624041de895b077625740188033129e286c31e864f132e24fa071c5cf12c623cc0b981010166025458f89030b16078c0f283c103020ef44ad83bb12ba0e040f488b5072e0704333862503b218dc0bd893f0a7a041c071868512da02142e681a110b6207c407882d020612f427a80b9090a25c43568526834307a40f188b50a7a18941f9897b0e5d041e29e808305261f04889881f10a6041c3638031006618f450d894e82f718941f9817a816707a40f185cf12c605cc45a81c103ca1cfc39d893f12fe19fc340896d01660214569417b8d521cd2080c1e903c6173c4b18173116a0c3449f81c103ca0c14071868312da1a0447c8123072e199c0e288850b8e040204ac5cf12c623cc04a858b1646240a04ac1e30b9e258c0b988f3012a0d7c1b3895d162a240a04ac1e903c6173c4b18173116a0e5c47981c10cce18cc0ec81e50c6e1dfc3f0912707d6240444390f50e2e16244b48671034202543ef88f90b9a17240bd87c512ee19fc0188419127e120c31e85f2812b173c4b1817303c625a41cb81c10cce184427f86c3127e1c740f481e30b9e258c0b988b503820794340809501c513fe05c81e30b9e258c0b9862503ca18dc1f9869109fe25c4294843712f217c439a8180834307644b18397224e19c43f088870efe1d5c0f481e30b9e05cc45a81c10cce07940d081030c22020c04280e302f61a1438ec71d024525ee34887348ce307a40f185cf12c605cc45a83970382199c0f285370a7a05ec49f867f0ce2048a0d0c77f0fbe1d5c0d0810292c7173c0f1817112c517ce186853d0be524fe0f181e5127e05cc4bd49038b9e240c52c41238b9e078c0f2812292830a8413b490383c607944a048ff83c6079c000815291bf01c425140a38df6028a46dc66311fd224636486b0911f145c252472f861a1b0a392c071099e128a353c1e303d205022fbc2510401173e0f181e503322e522bec2270af90f2616387cc874b13dc16687cc8383078c0f2819903822e5217fc3eb0b8e06920e0c2ff0306070217fc1c103c6079417f817912210bfe0bf81c183c6079458489630382295c17f83cd0792060458789f885ff0794584893503c6258c31b84050382295c36b872511be0e942e7869103ce240c5918a590b160d9c57081e911b607642fb81810bf21cbc4478891105a1f8429982ff14aa1aac4fc45f78c6e101436b81e911b6078c4b181d9161e)))) (q (q (ReplayFast.packedGroup 6 0x30924ebc1e903ce007c4eb4bcb95fe2e9c200840504aa2f2c534844508b2309632a8c24a1ef046c72750f18ace15a41fe50ef862e097207ec01d01f943b61ea8392946f165c51b50d7802e435a875d0d3043a0f741fa46758036092c33a8066a1bf112c8d050dd8b32055286bd0d7024d436600d907d21af1d1410249819302019a59fc59b167d435603b80f0a1a7086c188821c97d300ac5f450cd847e049a863c31d0231430e1ec8156a1770ecc39150b9804a055a858c01f02a1138629f84df09c2177c34445a79fde3fdc2d38e90a15f0c4c17a506586261ad20dcc1d70c3a06e2647c18503ad240600590908f930ed415a45518aa2323a371c2970496080234bc31720c919d618c82008a6b01c43d8436182c604ca0a1c143000d09d6113844b12461b8c33a8431125614d43f787f920c6425441390d103e61934106820b07360d8437083330f92240413a86970eed19d649186750dc542ae36686eea13b0bac4ec509b8ec245e4020841502b642662ae8138857b007c00581630579424609981390bba06e2847c22521bd090e16d8243042d30b61728c2ca11b3a247e885a71f91422e3e586b0a10f443c730508180fa0e2c16e827ca0ff00ac0a8507d8036080a5b2cf5316ca39b262ac7e918a941de03e8278a0eb00b442d4aad80f22ab40ca506f89d218c282ec34f06e6054282ac1c10b6a174c272501f853a09ea3e3c2390f8d395e01382149baf0e1419545e38bc606e26e4c0792159323e19081148f8f0a5c16987c698bb166c3844c5b815e151406a847898b31b2462bc68b0d0e0edc11b4c558b1a1a725bec5d10b1a17ec1fe4491895e124241cc427084a163441c446988d22df43284c5389961092628cf69059e3c92625c2c11295312612880ee98870b24869893e988331f41678cd8987f06ac0564b6b80f601f472746a980421aa22f9c0210be5127e2a0849e961b01ec5b540938b1a024a4f7cb0d13dd2f862428b72831700840c5468187fe1a02481c01f12052de632f8b78972f197c5cb49eb802e27aa586c65d161924ee037893a8d7f01bc35f4879801e21e22ddc07917c1063e0c780270b751cc60158730987301ec03e8e62986f00a407e4c3383560652618c0c90b420dfc0dd819c985f01c442d49a5934a1ac2616c2d707e9016e0178b3913c2016c615c31f0db52cde01785bb00ea2cda614c50f087d309e22c823311113086253849c983f196c7024c1d8a1e110a60dc65f1a3124461248910931b01bc4c64c1984a2305e0068202982701f4150827b0d161a2426681228d8f01dc28880290d8d303e288867c901b00a4406473f80ee1cfa5e4cbc910c52f66364865090c7418c82b843117b2082a350c44b0eea439c8bc86a08e3309fc34645f390c61c6411e86bd052e17ca606c27f131d302e77886611dd130261649076980f112c1138190980b08fc10d42678406081410f827f04ce082a36bc3471ee915262a486d68be717cc1fa4c038cae1b5e18f86d698033fec1a38cfc97f7197c7ff4bf79c8e19847154bf38cb63d623bac7a10f561dd25f6cfef0cca3dfa5f3d0010cc63dfa5f2d0d10ee92dce5b98ea697c30a941c4827a8927169c24948eb8a8a0c7408b405b8a3a255c176805b087e163c475848297b71b2432a4bd9843e314a5eac2c71c612f4e18e8256979b0a9c267868a97931ae4352418d831a1b2459c4bc584fe1a2a5decf8b0cc6407a4f7c9ef1f092ee610f820c976708fc1004baf85421f0a5d4c2a708bd2e967cc8ba18cc640ca5cfcf990cca40325cdc5d50d0d2e5e331904297132de47d54b85a03a19848214b798cca40725b9c6611d252db6166826c96d7140c28683fd099a16b42514b658b4e3d425adc7ab04192d4e32d90208d8f10fc3638442965f168459749eb853a0d0a24fc6290c42151c2da849e83171c640c5462385c2188a363c4f50a221b1c4f54b4f8b42127a5a3c2c121450a7e14f82048317218c0c5823d0d7a086c101830f07ae293c1fa4b438a3a11f24dbcb79047e080c4db82009677293c0214b398a3a0bb43594b3785be188a50ac4451429274632f89d0965f129c149490386a2240a29cc4b9052214e2595c65b206527be33190168a37199428d89ee96530a241344b278cc21de2591c4ad0cba269a570c65d15c1146e25689a68a17146c28583fc963f1e844d3d1791012269c2094b158cc22c3e27b9088961b19843328fa494af198431d4775844e1dd24e8c28913a10f961f28748831b255c28e82ed1082278402d8a570319016e4ab851d05da21044f0818d00b610fa570c65f15c12c261eb82ee8e7f13d439f480d8a2213d449c4363894a128424a888d06c6203239fc9eb0a222234363880c8c931cfc39e864895c3196c7c34add85ce27d2569c7690f411d36274874c958b089c5804aad876a09ea180c31d06010c2e02f830b00c92a9e87e8430951f17fc2da4a878cbe09aa3fec44d0ff92a0632f8f1893df0a244f74213894e084c2184a6b88961fe43f686a188620b443504a598cb63f723bac1f10eea026a52bc31d1471295611e89e094770cb40f947fda1221ff251cc219043a0dac12f4a1b9e3e196c78c466d846619b24fcc44d0861275e0308b2b00bd14e631d88370d3e45e441d90950a72104a0a5c55f029526d62b38475155912a625487e692ff113449545398a72) (q (ReplayFast.packedGroup 6 0x79431681e7012a00dc01c8893112a05d42da8898812b101439884010062025438a8254812b01a40f181e503ce025401a88f102e223d204ac1e903c607941fd40698e6200cc25e840103d2078c0f2840503ce01a404a80310e2a095405e806f002204d40578189005a2dfc5e38ba3132a089435340bd880a1cc4200809500621c5412a806903d2078c0f280bd01fe0fcc5968bc7174603d411283fb913a05c445443f381fe10041fd840507e6124c08d8b34892702f404a80f503c6079c0168151068a03fc38a87310a421f341e4c2252296083207fc095017a1c540348731006612f40f181e716ee2dfc58d8b75005a03d41128151007e0d143b08b5a817b01a401984bd01fe2dfc05e8b4481ff18cc31281e303ce03fc01281530af202f60198075004a02f4003409580d218cc31281e303ce025457d801f0af2054a04ac09500061d4c1e48032817b078c0f3802d02a213d4194889a812b079c0f1802d02a200cc25e86250c5a441c2d980bd01290f2625e819195ce046c581406983ce18cc31281e300d20f243988bcf0792078c0f381910ada054c0128b5f03ce078c0c8856d02a6001424983c9092a1fe421884e909e60f2401984bd0c4a18b42da84a51845125686884950419064624983c903221256112896689270f2421586330c4a078c0f3857911462c0a1e4c42b0e6200cc25e86330c4a078c0f3857914ee054c1a2801f02362ddc5738b910ae20f240c843cd844a07ca1e4c715121d098e000842682e701f43d8414f805a062208ec4f70cc2124a07fc11b16bd027600588cc806702740028033012a0fcc1fd81e303ca1372060c28901fd0276019809503c6079c1948150806707a40f1840507e61cc44ea8033004a01dc0a083c901d100ce0198c3d03ce078c2b68153000a055447f81e5013a065405ec323110d02760f381e30ada054c01689d70ae2046c5bf40338066002c01980110e622f745ff8b1303c600cc001840507e61cc417781e903ca0fec04e837f032a02f408d8b450e2a0b1c15a8b75163603d414388be817b10040f481e303ca0fec20283f316be2cd45c182c701ea227c0b988ac813b078c0f3800102a210040f481e507f610141f9809d16be2cd416380f5113e22b446583bd11aa05c408e85f9079a1e640e1409d868a000c2d081e303ca02f408d83230e2a00640ca8b1b16f62dd45c6809d141d02f62d08b4103ca079c38a81370aba156c40a9057013a2a845a4409d90264254044c287155d00ce319862503c6079c0198069868a29da019c40507e61cc417789d50c6618940f481e303ca18dc0f38a77006601c407d80af000e42b404e8495005a053c5f18bc316aa2bdc23d8701058e01a401a88d2806710141fd80330e2a0ad2019c1e70c6618940f18a77080a0fcc39882ef13aa07a40f28033169a2c8405e84950936001c856814f15da03d445288c70112239205ec73103d2078c05e8499000e42b40a78aed0f0603d445988e88067079c319862503c629dc20283f30e620bbc4ea8033235e001c24c849b01822d7c08d8b44818302f4598811b163502f60f481e303ca03042c180bb1396020c49240bb817602fc4b54033880a0fcc39882ef13aa07a40f181e5005a007c0a7803316a22c94579878301ea22cc45288c711d2022424a88e4806707a405e8b59162e2b943c18033118e098c14388d911a22d22019c1e7125223f401a8033032124a60f28263050e020c5a488d112651e0e0f481e51252234c04189ce817b07a40f181e5058e24a44ac88d3139e02f404187831659275e08d8b9093ab189431685b092cf1c545d5409d83d207944b3809d015d23360f481e711992646264842492ab1d8401f4919818e43e4105490f844a2dd2462c225041522ae23284269147007c0a9489b800618940f181e50c5a02540ca85b2818307a40f188a3118a226c04488ab018222fa44dc1e903c6079444f80c1113523160f181e5010e02f4042890e9147228c0428918914707a40f288c50112228a4a6c02b2181249e33282688c331bec30c491983c6079449380bb1225233600f8060915f198c5544835858e263a3e6c11b179d1c1e00588ec8d4f25340b889188a43046c5d544dd832e0e4a034c1e903c601a21e4c51705e10e96163820a813b1c5404e40a9805e30a2034c95500d2233406088ae80d307a40f18068813b027405483a5094e0fec20282b7099e1a0c4ea43a5881a18dc316848509be02a404e90930c5a18dc206848509be027405484dd0d060a9c159827f094e0fcc1d2852102f61acc27486a717322e741e48b488d4f09fc20083fb080a0fcc4eb82550d4e2efc5798a6908b2111432a8bf08d4f1994383837f106a0252290c62d0c6e103424284df013a07a40f18a75094e18dc316840d090a137426f82b3054e02a404e83a504fe13a428e86a705821f345ce89d714cd0e96242862503d2078c31b840507e60bc41d280e701da00a429043a584fe100420283a513ae09544c843a5973a2ec41d28b489323189431b84850a4e10141f982f108020fec5448bf915e62efc5a884f7059e08944c84a898cca2a241d28b0b17ae2abc57fd0b314a12a265b48ae5169a0b245448aae94cf10041fd840507e62bcc5df8a6714d1275e13f89d693ab09fc5d389d7174e2f2c8818aff081a18cc31b847b182211344ea821f0466) (ReplayFast.packedGroup 6 0x2d6e2a0854f01d12d6647984fd1001141e28384a0913b110421f889d10292d560b190b096a31b9c2504b4d803225d40b188e5143a109a48ac98700560d5c19f89148f070f4c3c1491980e224625a4c025217d235628c88d4916b008c42588b5087d2d1600c856902712d062ec83fc836f06dc1fa40d98a8a036259dc5dd0ad52cd619f8a429663133c34643d9879e0f640ca469b92920f740ca42eb85d61a6c1ed821c95e3112c5c0440f80d62bc2159c1a7099e0acc0588517081e1a2a3a6c52b0e9a1faa596c33700852cae3179110819b092406640e58c022cac2da81c100ee03942e984a08f2b19843ca47478cc21d1a595c6011ccd2afe1a783390655033e03b80ce914b0ce4452435f88862afc2fe85d114220ff20aec35f02b917262e480830742077a312c3d10c492c962fe853f07f90f7e14b83f507aa0f7c13e4a178b361c3240ac603102923b60078749016e1b0423e858d0bb2180c44e83fc819b16140108477001e06f4031854b11da033404b8a16842b0b6410a4b2189b206f2177c3ed07f20bba58dc4f308612c5e4fa8bcd0dca069a589ca9b1562119445ac60315cd036606c88b4961b0c4417783ef04b91c1637d870496170a1c4934b038a1e160a0dfc2c9037d2bee1aa8af787160caa579c01713d6080c102831707e9044618e811095db01e4478c2a100d209ec13c820511820c444a444638ac2451423188f0823f115408f8a18883310641d84ae780321094213853f1025191e4468a3d0a7e191a33ac41902c621e433a854b012e0454409857715c900f60ad803c95cb009400c8163113e01840e9810d10252b86525820495bf0d145dc48e791ce0102541c01f15052b4e25c8856959b0e946974abb854e171a556caab0c992aa68be81f294af13c45238a5695232cac8184a69a1ce45e421882d185a2104a109c7771446418c10946e7800229a205fc75f20c6115405f843081bb037437343b1876204d2544c63b08aa2b3253ac20b017f02fc01f4a698356316a533c0f51b5128d600284cb0945100e195840304f52636250849d00f62632023c54f008e045a514c3ed07f20bd250bc313022927be1ef873293d31a1c55d868a93bf0fc439949d7915642a453e800106f22a3454d49478852251c21049d58b1e0ff21d6c3ad07e920962ff85b0861b28a4412830c939f0de41fa49cb863e193c4374321864241924dbc473084d26560128b1c931b18040eb4985917e34f4727828d1cb1142e1fe850b12d715dc22149678bb2167e2a383fc897b152c25e437b8b3e0dec386430d8a7a0c324acc96712b23ddc1488d7092cf3bbc6ab828d1d89256614482871b2125261d383d107e924561028203065624543124939803600bc10c86ff20fa08041eb80328c4701e431149338d921aba494c00103e610541969098924b18c456a840b132110e621c85410901248600080050942102c251491989961482487c6691701240627e82cf123123fe2cd854107f923f65b28225210d23de0e4815091eb16440ab48f18aee0ff2474c6070af1239630390b091b313a429d48d58a120ff2468d0c303ad233608d8e58919705941fa48c78392065245fc8bf05220a1c73b48bf9a920a2469f430d861a04122dcc2e1031e16e413e8279043227643f18624876b17f422140998006058c0998099076a2402456c0250392054a452c3910796010c54c48a387122ab244fc16302a50916120824507e9227629f889b88de109244cc603084a14fc40a48959a9e01ac6ec489388da008c031488f87ee0dc484848878b1a15e243bcb79171219747c6486b9ce2046c7b9448b909e1fbc3fa906320f6205c3bb84170916283a42dd0cf041520e61148a44806700cc59d481d806630b240ac0331071204e01990f08f9b00cc62a469d80661a723ccc03316f91e0e01990d88ea300cc83a47458066435a3a1c03321d51cc601989b68c4700cc311471580662c32380c03313190d8e01983628a1700cc28546f5806630ba353c03310b5071601981c48d2700cc3a142a980660aa2157c033055d173e01985ce8ce700cc51a467180662a42323c03313d118de01989208c6700cc40e462d80661d42312c0330e89186e019867282bf00cc0af45f9806623da2fbc033129116ce01986708b0700cc49c425b8066096a290c0330c350d960198364808700cc021440b8066102a201c03308050ff601983fc87eb00cc1fa40ab90d6210c37d80ab0d263654323821f088a1bfc51e83450ada2422055c6fb005e21ac4218a170dea15b41a284410dfe111405544618982118421ec0030941107e019841f08c22ac421e80050a41118623084c1084914865be84a489eb00cc26484290842000c000846508c61184308885b15aa0ff42ea86870d1a0c6c437441f8006107c25044dd80ee223a25ec0a715ad126e00d820120ce1a0c32a449985560c7c100449590ee1ee427e82cd0cc62b7c13486b91789073e03981cf189d124e2b88a40880b324470f847d1c7910065698a2a87f7006409943f3899218c4001842483d3003c07e41e795c227ba0f2c00500c1078e00685f68323048c344417580ee277a07fc00b026902f62578984813b030c0b8808c812b05c404540698542080201cc65d170900ce0198039097a06440348445013900e601c8033097a2e5201cc069006612f431281e903c6))) (q (ReplayFast.packedGroup 6 0x3d4c10f803d1b7228ac33d8fd11c6e1ae401389e114fa40cc7fb8a2d201a01dc381403d850e02143da909503ea0cb43dd87690f6e1d7c25384b91fa2031471b80f50116067c00c8a9f0266111401e40c5810a1ed484a8c191ea6009c1ab86ac810b021432f828704d20b0406287a1183207c45618f52818b197c143826905821da45158e37018a0a1c60c81f11ea6087c0fe40c58cbe1e6a042c65f050e09ac1bf84a70966403488d879d0f42432c88b819f010a44540cf837f02ee3a5c03d8195094206ec062511b8966403425c8fd1094e0a1c32f8269058230640f88f53043e086400080271242109288bc4b3201a12e47e884a7050e197c3b4808b01ea38dc03b81752066429c7a980270e0544560bb8e371d2e01dc4635111a26a0aec18d86b2a21f143c20f510b858e0172186c30d0cf50f3e1eb83cf04f908e611c823b07e9279614387a313c944262258a68920303d44804db98f761ed43b49179212a023c209803703e1357e6be8d5f051236e247ac70d06f623d286ec58d21b9273e18b89cea20b0dc41bb8136878f1ce41e382fe970b0e2c1fa4b5380ee05d426e85170ba614ac83281d30b69213e2b8884e807300e45a98b8492931fa42ca83fc90ab0b54171804312922152881c89702ad07be14481eea2030b4c1c283f4a1ff112c48750fd888a2a0a336c827212a1164119866d148903fe0b180fea1e708cc52245038a0643ca87cc227058e428a06bc0d714991e062af87808edb08cc22a876d149943ce26184a0a1e30e1403a90df87460fd2647c20f09d2437a032c163003e0794032831d0196095c1f78371191e04ca875c1390266284459d50df858214aa86cc21f01dd047e13a811ea1af2a0c0f28bd3869e2f4a861c44d16bd42fe3208639088542ce144865f106542961779134a13306ec5aa509385822c2a845c7a10f561df258fc4af163e2c0283fc00914d9025614380f5155e0b1c3ce87a121961da404a80c2a0eb08941d24c3f802230fa839c4cf0b8d0eb61e883aca0cb0094078505b854601bc13d4b57814e2d5a82cc3730085407e7218fff09e64072108c36b04213e9625c8291080229ea619c4cf02e9161612285848dcf1b9c38d488980da30ca412c459111106761f08195033a175c4124ab99572128c26683fc9e7b08a44e940c589d20312709c4cb02e9384628983fc958f2b1c063436d86ee0db26faca29147136461f7825e9aaf19947e44c5b8f0a1a92628c2cf0a492f963d18be48a93195c2a48650980708a45094aa998061942361caa90d8637d2554cc51058e0b3479e48318452116484d436788aa08a44188366902b089455447378a7e20543018736862334c41438de484230c441088254965308cc0f9469b87e21a6a245c55f0915142e014850a82db18bc0b643df853a0f7a373c06d0dcd073e31081ce838f00a40e34a55800a316a354c00d0d511bde37b899c916b197c594489d88ce22d20c6c027031919fe52a867e892f125c592457f802222720aec57f02b9062e007818a96db198c5b64d3d8b9e441a44fc01f113d126600d84988073121401c4d2785a6422a629c01518a51b8e00686e29a270e1480f4ce7801a062a33ec51d0cf92c962e98b2492cf16544b34c558baa048a356c2890d5930f616983a2985f24fc3a788ae985b00ac1ab81569337006c4cd9066985303f4003806100e241b2612c97b1ba5153e2a78112984719947a84c1985222aba179c2f3062613bc17b4c1184be09641b5905a97ff0f741eb815097572eac14382891a692fe630186050d6d2fc614382911c0923e647c8e3e822b04540304be38c0618143574bdd89c21a2a5ebc291050e3e92361ce13059237ea339d0f30d8504561fe8593022a044c18e8672979f157c86f4bcd8b32055a47dce251c2212bc69a485b858e216a1e9d0a5109900d64d188bb006a23ea0c9c60107a6064c0eb48a983b607844544bcb87a2010a5e3c11b19392f1618d86d8978717ec2bc4bbf8ba617ec1fe42d9972a339c1138cc0825311dc05b8c1904a204a4033421586ae00ac03981c90fc641fc5dc8125071a0fd410a82d9063a039a092c12506552ee60d6838703292ec600490829757349c1468de8974f132489789908a83132431886110a81186e03b80290d4d15060968a9f0a82204a109c44b042512fe0388013020e12fc0584553928a186c4fa453b88aa14ea26bc4d707fa154c2cb89b6897b0b9c03a8279097a03aa5ccc62117312e8e1c8832a933701a44e5899a95cf0b1c8398a5094ff00bc10c4915802e24524ebc02b0e6124a61288477093522760d5911c837f274c82c81be8b4b1194328859713ad14063ae909520f601040ad8928892b1434281801910262b9c2d9842888eb119444e424189fa000c4c884c9088a12542d241e582c607920b6c02108ea14040b68115048229fa54ec76520f6024420b819f153928be1488a2e892f187c3138496973b1274250807b0b69079600181e49733144c4a14b95995a3b741148eae91a323440a94b919d5e3adc2258eb0971b08941138cd4971308941138d12970700140ab4b7f9d923b442af8ec296fb35cc6ce82891ab11c2e38583f70e12189c3914b7b80361cc22c8c58f0b222f625bbc80520c62a925bac4c107f92da618f825496cb12743cc844288c3140c2304b5f8abe468230ac1ab0c29) (q (ReplayFast.packedGroup 6 0x11d23f0c1c5071643c2328c79b18310dee0ad837b02ca194422288e71701194632b8b690ca11ce60168b128e5715c45e747298ea607945418bd30ea6002c4ba8b550aee0192378c7bd13da2f42049c01f0016058c4ba8b5511ca23a444386270762024c00346ed8d12177c26f4685889a1e022d5c01713ad168e300889e8aaf2f4455581f289db418c82b843314de08321bac37b06ea04e2202c34710ba0172126c34104990f1e5ec89330df2219a1c1c4f70d090c1632f8a62851f13c416480e2851715b4141c1bb01b5078629f8b40833f17ec4ea417987c21ac20b7d0cf0419038e22a90e900b9032e1438ae6811b083c378820b160613dc046874f041e0d14105835d0e561ce470a8025019636240bc8f6f124e0a0c145826d02de038a0bcc87301c73a2406ec11b1fa1032e5428b4b19de0894773408d868a1bb43788b0309da13dc1ae87290e561ce406580dd011a046c6d889951c6d02363b584af0d3e421483d85a302f2104c20b808d012216040f08305006e038a06ec4f109ee1e8c3b584e9068a0d7410f87390d22081c1e38383095e037411081f510ae421414785570b7e16ac4108c3b0fc103760cf80dd1c16028429580c506260f44178419f81de398206ec07917460e4413d827d01ba09fc59683370122067c34d4383880a21541c18d4f1a7621ce1c880c487072154037838290ab39fc7bf8d7f10e63b52202c225044e101442a8f7f1afe2ec466f485580ea0e0a1e3c76b068a0d7410f832d01de2154110822503da089c41b8405100e0f1c4d88a85194e2e8c66f43c7895e023c248809103c2170c1ce83c6936335fc5d18d4e90ab3b545d18e6087070e0c42a8dd91d22353c0128bb11696329c1e68e6090ab2e8c1c8827b04fa09fc0fa80dd066e26c442a8d3a81bb3c3406e8f20870739fc7058d7f004a1c6a065c74f124e0c0c136839506fe1ce40b783830656032c3e8c11b1c6d032e196821f004a0cfc3e8800b02c62d543d880cb00bd1f463d1811b1a220f34786438387062e4c3e8416f86fe05bc1c187cf0faa03145b840dd8abe0372581c21f160603bc7814b0389d2087c11282271a0e405431d847d21ce3fbc87e843295370a8437b45e395362c621dcc3b90bc52a8e6628d09044e32ca482c49d0b2b141470845438a8615341f940b5802a02d21dbd0a115aa0edc345418ba0ce26ac0c58b7b0b2a12021dbc3b702fd1b5655183f30da91d460ad803a863b0054038892482331394205829281430094482404f863a152c050804f02311aee35d87509537000454d4aa9948e36a41438f06948f0a348878d5a937f0c5c4df49df8056007c12c48b7802a29b2238c01314d9043684083f480c3003c00e8471021a01823a8c05d11161a9a1bac37515191bd62328aa88db7131c5ba469980f61a6434ec07b0e2a128234cc4cd09862efc34e443789ea1324230879915aa127400184371321186e2fd86030939141e03b85068b53134423885a881d345a4039852b01d20c4c34c450f8542267215ccb77145906fe47984fd148d031601281c902a201cc09240a98656002c0b187b116aa007c0c080cb00c1021603d85ad094900f601e811b005a1bd428781bf160603142b080a90c9e45142bb854d0db6436c30d803d0ea201ec2a8808505721ae422289851cfe3a846a7865f222d0ae615c847d023632647288dcd1a82261407a88b7044a39941ab86fe8db71b6c4ef8942818b143c8a285750aee1584054854d07fa00b40df80c5099a12745b285d71aa91ed608d8e6e85b30b645ca87b504663ce22d9c11b1d1100f62d9850f007a260c2528005087e30742c78445093a129c20991790c7615dc5da90a6807b16cc20681bf0a1e1d44002807b087e30742fd858f0b6a18a42eb85d1007a03145ce403d807a1d44002850f087e01f403881bf0152436c327c64f1855436e1008823222100f63a885b3000a143c21f844500fa01c421590db007a1ae4054403da14e445401e8f911aea443c88b403d807a36c288acf071ab63b2488a828d0951445e25c84a8a1b71d4403d85b3000a30742fd85b50c521034287843f0b1e031424185d10bae06fc86d51159e0e12e46ad510f85220a246ba50a7a062197c7cc44a98952104a5ccc5ff173127c602e89f10d4d36e60cf808c8153143c35980a90d5d355627a8b9da1b6120a2d9c50f0b6612742508005183a17ec5ce85d11fa206fc21445b38a1e45146aa850f0ac216cc7e84d558a1e13348a2857504c52ed626684c307f918165da89428b6702142d9860517312ed64f787330d660fc45da4bf18d721aba5d5c4cd04c521fe2af887f141d1ed61128b948d4f08a4325459f975634a45f88ddc84c715848a285770b3d07f631a828d051235520dfc00300021a9a062c50f08fe24cc36480a993de143c5f185ff183a001425240858a1e11948878263156100f67fb80a920560214287803c810b02147a9828711b640ca054c0851ea60a1c1308835158a38dc3cf861b0f7240cc5d290a6807b02147a9828703d60204130847d1a2200f41128aaf206206fc3d090330ed21b1c364847f1c6e27a4051c4a714550216017828704c20d5c46e86ff13f6087c5d2865f160202a42878c1d20621e7481b84450ada15dc81a80a313de24cc815403d8cbe0a1c04287bb0f6a1da44049095108e289460c81f12056) (ReplayFast.packedGroup 6 0x198c1648a5e95cb008c83f4a87843e17b253ec65f15a520d6143883494af01d41738278944b003c2714a0788aa295a4f1cbe50ef1040e332863b21ce1a7c41390950eba08cc22a8a25007e295c2f68b1b020524fe0089070912b19a461a4841850e236a34ac01920e1016e34a805b00c224dc0158357043a24fc10d4729805e2d2c4bd46f986da097a34ac06100b614e6015838106ae1ca410e440989e21a521d4c6f9068a271202dc4090a723aac749805b00c239845bd8e7f00560d5c10d821f0e060ea431d85ed21ce213c44a43a980560d5c10d821f043a0b0486987851d1e427442088a106da058c1fa825f067a1ab41958e8d07520eb44f0c6c90d1114e62048e9316f6016c0308e551ce63a2c41b863b0f72201c873801900560d5c10e893d058237445858b491a89102602d8061005e2c4c44e802f06ae1bfc869825f07de0fdc1c98abe85d31bec119864c81af035c50c405b9d2e016c73080611d263aac1748b9d0c761de487387a3186a213c0158357043a086c160821f03e60cb4195837f20c239fc4bd84091ba50ba61748b7b17c20d961708a0685d318ec3bc90e70f4630d4427802b06ae087410d82c1043e07cc196832b06fe418473f83651849016e7308e911d123a4c174853905d20184749805b12fa2cdc017835711ba434c45082dd13c60db488083f506560a94377497d85c2237202dc02f00b60d5c46e86ff127f434c450836d02c6097a02dc05b16f600bc73f8ea7164e279453e42e980c20ba44be893f1d25193e017867d1672193c4f04a7d932a353a174c06105d225f6017838106ae2374394d0d305ba189688083f50a170cf419542e99d260184174850b005e0e041ab88dd0dfe434c75386c9213a18941fa450b96f61a44234c69f212a0d5c46e86ff209e087c49a872885d32dec017863b0d3e269c84a84a7005e0e04235835711ba1c3437f90d305d211a410f83f50a1607c43908718924f09fc16089268a732e7429c8e9c927f39fc28d8ea086cb00ac16f807513b21f4c1b247bf80de1efa45eca290e862d521e3c4e9088a0f1a44cc4f313f1146e017851a8247048c195426391aa098a3c2c93f20c21e8c397c37f0e5307cc320c32d0655153e10f8a14885b1364096437b8e9e2a1a197cdd9065e329a198c63b22f220643de9089085a283a197ca851a9d024e3c28bc880c339b40308eaa811b1de43d1877720ae01745948b69155e0f0c198832f05f625f2030ce971cc20234030809306f6153a2c7c34500cb42b45aa897500ca163c474454f994e3aa47488e9d001e089c36f844509c742b4032d0d700c90dee112837a88b70dfc195437b9d523a444338e9c812701840468093194e119c39440939cc20184046803104b2006411280311d263aa474e86fb005a024c5bd81c7031237643978d4f0a9e317407a88bc812700641128705088a10fc44c844080c33a5c730808d1d261ce41bd8ca708ee3a4c0308be114de2e72030c0b7037a17642538e910ae211dc74987770926418c6ec8435154a058c0498b4900c22b942748ea709c61904499437b844a00c439c8e9100320dec22d8be116f62e74537844517021fbc3fc909521a22abc0f9820b0efa09fc19682c100de2cfa537c019084e2f645ed85671621116e00c8e910ae21ddc5b48a5f121e418c1a282c1088a213c21a8aa5084e37642748ea70ace41c435b845b1705181e25381bc80cb2d544ba860700c9169653e90a90b4a2c4239bc02916251cbe016842508821cdc2b046a597b62c1c5ec46a3844a17b2276c86509d902360468e8881530cb4054408d9d560234736468f831229bc3d842538d9224cc23f914517c627ba046ce97011a094c74e8e9108961e0475442539d263a443478b9d16f62f842b886a3194e3aa45af848b088a37645ed84ff04a61f82351c6851d511a3e2b88777121e418c4328445086a2a942748ea7078e1a8a046ce611d2e02343528ea88a733a8434f863b095a14e483d88a70d1d1a9674e82270abe1bc441c84450e52329a046ce93011a1a8e750872f0abe3aa2046c08d1d523a4c5f08b7b0d46157c0168b3d0312353c25784170fca1fb482b87a30d4a329c236875314df058c83681e48d4b1b241128aaf041609fc160841109c211fa351c51d05ce11fa046c7790f461ddc82b8e930d46023473f8ea90abe215c2578d4f09b601bc3be8ca68d471a7c83d8ea90abe29bc3de408d9d261de43bb878520ae18ec753802d0592236c4d3827f094e1a2c35c86a5011a1a8a50acbdb142a1042347cea1194e1a3c6a74bb1895a2e1a5cec65d1d411a3e591868e972b0cb484d4b9384fe0dfc377832a905b056c4164b7b8cca39fa591c005164513b662384ec96ef11145bac21f15052dc62af872e93db129c4f64a6f888a29bc10f8bda9683087c5a04b69844a1e5a5b2c55f14892d2e170802f113a42fc53f8d27182118e6448863908fd2d062228bda967f04cc09c906b04ed22860a888a102ad2c6622a890e8c8f191c8334b03805e2c4a55ac35712212aae124846d17b5189619e832b0c4a0eb43444a6f8ef2215c3d184a703e227b613f841093ab18ec87389b18ae228824cecbdb167e076233ac6c1156a19d43d848e7867e02644ce4873888a2e0236fc6df1701219e2b88455149a1b7e36f8bd090bb0cfc57d8af290ab01d48384821805a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23365ae843108aa32b2205c6bb00fa18ec3bc90e721a2102c6018a311959102e8848dde8347068c00790f700fa42b20d1cb910816115411481a3119a13a429d48cd80ee18c44664c43823639825c8c40b1722214a205c11b1925038e0df8f0d1e22038c778840b1dc2112c539c90f1e39102e03d840b1d9e252c1608a731885102e03d840b18871ebc65c440b845229cc16082c71bd618ec3cb90e7217d038e77a807b081632dc071894b05821e34467c88b0896243c85182291975222e6568e4d1dc9038e65b840b00f61e3403d83e31bd2038c57e90a91885038e164825900f6222c65680e3119e13a425081a70986313662680a09bd3084c7614cb788162c465888ddf21fe37ba588c4fd16ba3b9a467c455119d1aee7618ddd09fa2d72205c40b03d21aec588894b0582428c1148cbc8d7707a465e82c900f6115479e86bb01c61eac27490e70c622e0478b4b1183d201ec65584550452068c2a08ecc881701ec65b8b111532252c18782f70daa0fb41ee83b7160a16242058306996f1ebc1648cb718f6115435d80e320de37a265bc2c909fa038c5df8541196d2c466ee84fd059e2efc0718ecd162232aa445ccad08aa222a8a0c07b0f5d3af6534863a9d732ed42504439800200143188ba708722642726c3670eed2e4627e82cf01c506fe7598eb11d76393403d8eb5037e1c0c5c88eaf0c7e157c75e41bf80f63adc00091411d5e00946ed89251d7206fc22a87af195145060008b5d09fa45a46ed4e4d9c9a046c75a475181ea1d4289fc0111b8d44f603c805aa1271c6c6c44c318e362db608d805a88eb000c00284748f2b3c1c4fa8d5a8ddb1b2437684108c9f01e4553426384c6104227bc79509ee0b346188b6c831b06343274a5d895e29724c0c4af0cca26020f2c1630046079421f854520d930be1438c2e963f0a1c135447d8ef217b43a7821f08f904562c98627022929fe1a28b5487cf13dc1f34981963e269c10f87bb08fb424c53f41c78cc240ca03fca43040a0a8403f40098e9211b423e81c7122209243d381470012260289dc88f0615222e16c8edd1dbe3b844458ec2a273198c6ab803d1fb92de65bc803d172d0a7e009829ea26f0ab478149d393a63d425f9cbf31ead27be23f89ef126544d614688daa267199481250c993de1aba125c24b219144c64f486eb0d1143be7c686632041364601691ae933700b48834879a1a61bfc6c8904e8d83080c8778204863f006c150899b00d21a2418f86d2812f008c23386c110f2001c2a5809720d944be32e8fd8a2531b242d2469784061a5c10241278682049a892c6651edd448e33286611f6144863328ed4a23f197478c42ad8cc23c7a023c2ad008d446e32e90469beb0fe46fa511787ea0b6c2c2482b859a20aa442c4af1109440610f8824910b1a7c83d8a27110a104a867c4af219d30fe00b8aec969b19947994ad78cca337a551c1eb1545046608c8424955309845544a4784c2291a567c4c918ad0ede26483b6959701b461f44d3802a134a34dc3ef0d35223e1bb888e95570b7488046d590de1b521dac5fb076929560008a5489af132434642b3897e0aca17fc357169907760ee82fe89a7134c26b470d80f21c0a37ac5a50dea2b3c1ff870c93a719847ac43e58e3637120e3caab07c9027e25788a680a3071c28e867d00ea0b9c01486b301d609e42a68051013e2b5a445c9d311162b2a3c3cd751ec61e1c66940e996b603a288ac7ab108627c287ec073217943c62228a24a1d3089c2f650db8cca19847b450cf934e18ea862c4f10ab142fe1a2874c963f199458f40e9839203a2854c56d068a1faa2acc7772112418c2ac8434a133415c84a877c9b6f26546db4ec5945a280415c8805088a15b482b89ec9d2f18ec87389f892c313c44b089d29d1b0cb484d87aa9d1725d45aa859111d1249e253847f124e1042739c56d088a27b272ac9770bda317a708c06d09b213e40d5846f08f12b7e03c875286031d4c23e846d03ca0c0454149ed95062b7c4ba4401895e10040f8486389e61b24163866510c61edc402826913da15ca427c669109d02ce059899c9ba33fc47e5889d1a111db637d876c9aab11143824961a18a27e2489c66504d9138e00584e282e305c4489817712c1095e12b830a9a8b0b3c33090a29763089c3824931888a1b7a449c65d0ef105c60be81711261149e32e8bb0812713f416780928013002423e87491126180c087852698bb0b3c3308a5e9547081c1128aa2967704cc59d8138939f2f6c4e78bd898a30a1c5314c4780f61ec261dc07b0ea530d63d583a498570a442008c18881700542058c52985339c401e8e78984b197c3bc4c1d844a1f6225ec0250979304600f8c108e1f0a1c112870f0749304600c847702c606f42608c2893b7276c3f74aa7805a1c0a353c4550d4d12f628b84bd02e921f627e82cf10fa2a9c1a2909897cb08a44124be19d8a00f47674bd3889a29a249fc229164d22ae1468a62883f006420f88aa892b01c449f40a7814e12525e7c7b119c91b3e36785288d2b01dc34a4bc9a2121e825dfc4fd18a12e0e0f287b0860b0a241824b4b844a27e42268a74967f002c2c74b399c5a2b14698449585e609e220fc495083d2cde00a84cb060e237c2058424965311145e84b278592198c8514b1380ee1502588c00f12491ad61de86b4960f) (ReplayFast.packedGroup 6 0x3c8a2c7c34b16d9124e89b849289ef01e45b642f185e2163c06242f182361f040628e6112962a6417884f707da2c123e9c94b160a2a623e0c0c50f4f01f4561476fa1020d5c4a58a99005600cc5d1461180fa1c0a294c6310c220edc2a1852887db01f41f683f905ee1f4a36dc4f109fa378a27bc0250e19124e44a8f0285e34504538411589ca260c2d786da818b031478f40f980f61c1a062cf0d05e212145b680f9018a0bc408a801f1dce0f5c2498ec5095e1c6c6b144938cc2376c75f84930e3612bc6a843d78016007c8a14115890a2db41ab801f0856058c005821512ea2d5447288e9110e287431789710229017e0058163003e244412487a706b242bc02f42f19e06031408d8c471cc103160628f0901f23b8465c8f1d0d0a3c6a062c0c51d9203e40df8ec3195611344878ed2818b0314242880505e2016c1eb848500b613dc242805b09e227e408d87f31d6a201c4b088fd0f810f5e33183d709ef046c65942f1900a031427b82f1196513de43e84f1089a27e450087f3095e1dbc3dc8807119e356c27b8de4919f13c44fc87ef20f611343de8f2090fb13c410a887d0fe61ea455289f90ada32a460487ea90fb1ee440387c10b42238c1bf891305923b02402c0f9018a3b6c178c4f10cc61562062c0c501f20bc478643d7889a18ec8738761086615b4616815b00820c4e10f8be885e3046c7288c931cbe0a3e3428e5c818b03e40628ed91962113477b89090ae23c02062c0f9018a3b9c1478cbd0cc63a5a147c4fd0cc60c4a062c21501f210ac06284e90a2a3b9c178834507ae10d44fc828e87af1fe486890511d810c4e6f28c7b13aa37ba178c02503922e3c3f540c5804a072486a80a106260bc41c683d701891b9e26786e6851f32cc2b88cba82db152c59280a081f33c7c76a887d01f20a3c0b68f0c8c0f10ac17fc35702c60bfc4ba88e5110d10262b680da82db05b45b6800f22d22c4475f86071bdd05b65b6890b004210ac3fb807306ae05b45aa88e912e90a3e786887d01f2233c5b6801922d22c44278866300323afc65d8def05920a3c2048f0f1e2e201406380f51c22358227bc06d09ed233e467887c9623198c44a48cf81f229cc5b6801900561c6c27886631be232f44678d6294e708545b648f3a1f6031a43ec0f91e05181e762860710f9233e16680f5018e20163b790cb0fe6201449e46bb80e21502292c07b0e0503e607c828b98863c3207cc07b0e0600ac14580f9037e01ec2a080191daa149475d8f131aba0a3453190711bd5149676a8ec11e3244d46b140f981f229c2145c485085601740df828a88170e34195428b95e2233c57880190aca0a2c20584c90a8210942228a730d7643da205c28b08160a2c58885250ae223ca5a3c4fd188914966f78f1709fa0b342924b119d9a3b4c6ee857116b10a2e7848ec91bca20dc31d84fd059a1dbc873843505160322578c07b158700ac3814a7189961b9c18348f39e3223cc5ac90e71be229340f48cbc946300ac45b4a2585822b0a02ec05d1de924265af8efe80bb017478140e38452219a02ec0e300b9163e03e854081c7038c7868f111e42163c78689091daa01f45188541144928c600c8e1309960462512c07d0e06288e6218a0380fa252c54c82e5160a22945dc814917452426540854100f6310a467ca031e0923361c8894b0b76222e55f881c90a7207486f472789922b5430885b50c4e18a43f4894681c73c440df8a1b1e42038c786858f9dce1cac79141bf9e3e198c76a40e380fa0edc2a183e880bb038c0df805d1dd1138e00f91ae80bb3ac47758eed00ba3b5c34f907b09c6157c77944e382360d1c7298c47195d01767758eed0d2200643bc90d115a201ec8b487af1bc232bc885805d18962f820dfc0e3037e3be477b88cd1dee3c047598ef91c9a243c8788cb0837f06fc7868ebf0c76439c75b8571121e293422284e3195106fe786858f0c7606fc3938de71dba01dc3c68bd319691c9e31d87271bbe01dc3c6888a8e4f112c534807b00ee214a0dfc77921a218ec873858f037e15c448784450e4e3b7451084e319691c9e48784450c76439c7268af109c632b20dfcee51e1e1c9c0df8ed28e4f0b1c5508b3f119d019600580648b1f1c9c00c8a230ae2250c3d988691bce37b472689090b1e31ea511cdef128701dc83847279e2218ec3bc90e70ec2206486880190e4e250c03e8571121e311422284e9094a1684538855a928701f45128a308e4f00643bc90d11446298c88583a515421c9c03d80711e46243c222811b13222612393c0190f6621a431d90e7017224945188571121e3114870844509d21bcc54f87270982250a518c7b11975288e511811b16d5288e5118ed2944b11541148a750861288e72687b1195506fe03e8212834701f43d740e3837e3c340718ee91dfa068c49fc11b1d25068e77c81a3119b3b64225890f1e01068e77c81a31d8e01e446687af196123367638229168e252a0d1cef9034632c443e90fd1bc521f6512844510f9068e22a8f3d0f56439c5c08f0081c73c340718a0301c63c340d1840b8236396a0d1c0e31e1a2b440df8f0d0346102c46682fd162123360f48df10f5e2efc1208f188d770904429440b927e32f20d1c1bf01c63c340d1840b05fa1aec03e821315b1102e20580771bd218ec87388cd09d213942538a2315b1)) (q (ReplayFast.packedGroup 6 0x67e0db802b06ae427410e821b0582087c0cf8bed0e5e3dfa0cfc02b06ae087445b819f12b23dfc5fd89fa833f00ac45b84c913d2150c37284a1093a0fcc4c680032256067c06d41b785c2252c0db800516da16e6170827d07161f0c441894b14621c9c15f87cb1a4e258c53c41b785c2252c2dc8b6c82c3058408e81b70b4a3f42059c0b30c7106de08e8161036e3f420b0c11d0f1205823e0c33d06560e1c5b64789805e2b2401e8357213a0e0408d83f500b6142e1c3850a8b4b00bc55888dd0d561692397c69f20c24254397447d84be293c3c4832a851f418412f837f157d07360178ab311ba0d5c16d86ff113a097c147836d149e2d14231416182c2047401e802f039a06dc7b7912508fa046c849805a836f00bc0db41cd807a00bc7e481b7956623741ab909d05b61bfc44e825f051e0db43f18463114207340db416192fa04760b086f90a72047237ccbe71efe40042c4c02b10e1100e03e908100560d5c3e083811556086a169c39110f504760b08fbd05a605842018ff717ce18ec404811c890f0a1c4fd411d9efe40047f78c2f023a365c4778e9088070584169834da0023fbc58a85a10b4e16241c8807900560d5c0e5840304350b4e0b08fbd0f4e0b4c7fb8021001e46bc243831d069a046c6a182871ce1121e1a6836312b10d365f387790f460c4e18981f085a71e9c67e8f7f1ff640041198c2f2166365c18e8ffe82c305841a68b0305a6121c0178fdd10e23dba1a6c8bd02c2096c169cfd108c22db2019c02f072201e42dd894b04f630f416e803307ea0d345d1425b805e2374230835705a6228437f889d0df10586483816104b637a26c3c35713f61d241438d869bd300bc7b791391bd20a1c6f78a951b0937be89c8ded805e21c26f4c02f13fd096e840807d04b60d5c1c08de8920f37ac45ec02f06ea23741ab8907117937ae017908100fa118412d85830a1a399c1ab87e31bd31bfc555caab08051cfe85085430e7d2f863da8f62849309245f04de7a25a29e26f2d11f1e052a065408ed49bc744847814d9f9b3e2d1c6d14de19f0e3e2c5a38f808833058c20c868e9bbf3dbc32f8fd89bbb35d408d8d3e983f35fc32f8dbc954b391c3318e0a890f121c55245b980fa16e25c8cb91183e381a6edc6651f6936ce1438b7c9aa339fc32f8ea09977197c8224cb9a21e2aa47c84cb780f6249265ac01509b231642144caf8bda2c2c10f82c1133a085a654c66121891b9e37381a69927439c43483c698f701e42dc4c5b85b618e412148af850e22ba627c6610ab131362798558981301ec294494f929e0fd2280c44d0a012b1e5d28ac71f250f1e2b88c45078e2e02601cbc51a75200627e8801152d2b1e3348c02947336a407a8d0a94333f746c48fd914323f5a294ca390a512866267841092bb309c4ae8a188d9f1a2c20886ce915f13f41668ac7115d0ba622a82e885a311343fc87ed05a227e251cc9250c620edc00086cd0d921aac51c4c0389fa27e25f4cd07089a3f225f0c63904392cf659e86ec979311ac0ca4bc580561c6a5a8c02b0b7129560388b50941b29542fe8a0c8e9300ac54a4551852212e4047446d8cb64002124c6c913d1019e3a48249122211b40a380670caa14d42a84bbf8cc2341a5dec65b1a3d2356015915288c723542314b97849226744884b918cc6197c71f4b8f930a286474d4b29843e2ca2055c0ab0c7528be517876b11252d56447825e964b0fe48484b119f6a1e2e331904885db1e2c1764ac38f1a325a453d15f114d06de00c8813168a04d452781b6957b210c5e84aa5a1b63d82539c6651779121e33286631f890cc631d833122f215642438af8943b0a1c6d9490b850e36aa39fc4d7178a42822f5cbc91431035e14380d686f73444488902a831b0a241bd8c24809f013c2f58995031a1cfc48589371f3223f4806847d1b61242e0278f0c8e7f1cfc2f5c9370bd6013c48549d5862617b22f5c04f0bd62392485c9d5004e2c747cc878f1b61013e10a8b6d0d8e29cc50e8215126e1594027800b023639fc6538e911d4e242c7554a1d842a2db410a8565003216ca500c11b1cfd27667cc8db1130240324eacba5173e25d6027856492c31a147da490b8cc62752484c45504661b7a47ec1c7201923960628eea919f448c87748878bfa073a43ec911200d21e618990b290e30d5c37ac21d04360b0410f87848db7316c3bb42ed972e3ec2027c0770a2e0bb4027817489cf021427384a081d7198c73f404f804e03ac02782188a2b16d403b86210a2a313a230c07907220d5c46e86ff076b0b742014375805e0d5c43c88dc86c7008483f40cf8052144406783b520a90bc67638d59051a3bea147c02f06da15d41a88156832b1c541b14161805e2ac42308abd08d610dc37a412f989a14aa095c01502c1031678f8f0d018a04ac89b811b00b604bc2ac812f10e23c02097c39100f213a436d81c90a562afc5dc86708257046c06282f1051e046c05c80c500fa1214215805d1cc20e4454c894b0f622afc187825505ee254c1ee8afb0b12065409785af025604840aa8a1d06ea195a178c76f1cc10a3e6f880c505e2046c03e84931cbe1e341478c92900b113475e47f38abe2b4a179c2a7099e27d417987928f830e0403e89d90c5a2b02178cf1f05e23b9a249c3910392252c4518abf0ce10bc678682f10926) (q (ReplayFast.packedGroup 6 0x24d45ff807b116246ba055c0ab02360474130802f1d4e01ec1ab88bd08d61ab40ca9042823b00bc33188708157021408d811d0abe09b4055917910321ef420b8445094e28f42b68a0f0b420a4c73f807b094509b6017826d08c201ec201c8dd06ae413c49a8125824a2ffa136c02f04da30a2055c0ab0c760d4c230807b1f462f2417643539cfe100c74e426d91ba0d5c450807d21021bfc1b68aaa823b3ed42308ea8810b02147e880851c2a04741a9808516da09b42048fc909e644942ac440985c2252a136c11d010a0d4c5b68067119e09b46268fc684db233c1368fdc86a702147e880851c2a021408e83530b663f8407c8409062700ac1ab909d07020c4a204c5711fae3f7c3b68cee86a7021408e8353025610241368f6d0056361a204c12b1ed200ac1ab8a95090e36121a9c40306a6008400580f906c6441c08d8e6f1d0e30bc6a04353881204ac21c8fd519da0d4c7ed443984da3f4c58c8cea88131dbc2d9426d8cd22d1a095cfdd0cc63dba052c6651b49021608e8607023a02140958365085602941218b9f04da38846428e01020638b43bc8cb50e9e32bc698426d86ca10ac1218409173e1de431d874f101209b465a802b06ae09244fd84a7050e2e1c6cc426d80560d5c0d0821b043a097c1608a4f08b609b2204cb9f1f0200ac2798bad144e10e400a84a70491090e12186d0863b12042a18c56814b02140958365014a380443c8e2e814b0474042812b06ca029418e90a700560d5c4fd8cb9051200545d69008863b429c6698f811f2228bc5d680151ae902961b290a7014904ae042811d02560c745cf84091c0216247184409973e3e642c4900b1a1a040c814802b06ae0e0410e8a290e861024571441d81ea22ba18ec12b010a2e9420e8e01093a0c744ea8d30893b38c42a48e00883b0214095811d174a107418e849d1f2627546d5449d88563e6412085288873334c29d8f8e883b02140958ba5014b00ac1ab88b71972029410d412b80ce14e4015812b06ae00ac869821b00322d5216dd1331f6d021604286070239070e48787908147046c0758ea6810b047416d81c3010a028c39a81b71c150ea62b8890f088a0ea472140a3823a0b6c0e18085014610740db43c78ff221b41e3441d8cca21dc8118189204a006408d805b00560d5c46a821b1b4a087c58088670f3a40548318865078d086631d8c930f65028e04280a30432046c0158357213a0e0402d83139592142c1fa4219893a31347c540a390ee06240518c5b0d92046c02d8357213a0e041fa838706560ebc37740a39f6a3e8c22a82330dbe3eda042c42b010a028c12186c50625028e71e8e4b1922242472440858856149410c8b370486107408d808510f22bc474f40858ae2243c3bc863b088a1dac8738819188a13a41d480a300f6021425284a10b4216bc260855b07fa157400c89b68147352445f80a3193d0ea63bc87a30512063485981f506fe087c196832b0752195a20ec11b087215c448787790c7611143b590e710323114274860500f612942d0855b0aba1072302cc971bba22fc051c0a3153d0866292842b04321b4431d90e70c6a01ec30284e9188a21e468b853b207118d63bc811b0e9e18d474c8c9f16323a7a31ad0b3144a22d210cc525085618ec873811b043201ec604860509d231147d0853b19b9181625284a1173213043024525885618d42928243966e14a400282428a4b00ac08d85251aa11b4629484c9000610a42128ba70e822b3a31cc65f208e40ec65d89091a3118d601583570342086c10e825f06da293c3f188a10b730cac0c383fa843339f473a8e7b1212325a0e1c2db023a08640e185b9125e39148628e288b7316e45398c4d0236016c0158357139a086c5438da28b733ebc7c584fd189d070e0e1892f0ae218ec87384351c5613c472341c3838616e4467857115c618ec48790e7088a13e40158357090e367a2dcc57103cf233c2dc41c383ce070c31a85710c76439c21a887911f118d60f38e07112a37fa0e1c1e70c7218d2070c0e1038518e62b88ae3100221e480b463583ce15c42dccae30c76439c6f0449d8ae22b8c4878cd108aa3e0a10cc2db023a086424e8e091c8a198c2dc831d13aa34e22dcce090a93198c189449d823610e424e8af11d4912764008a97059a13f42b6877105070a0c064443995e239f21a9c4fd0a75086616d811d0856086408d8353181237621a9cb9106271e6c01588b70b3e0c4a10cc2db023a10ac21c849d099214a40018005084a10a456789cb0da2086c10c835305e9127621c82ed121e11140158357070223d42a48a9e887310ac21c811b093910e621c84c90e7e37d429487230006176c214449d85da1de431d87a321ce2d1c00c802b0e9246bc5c78ca0876b341c2798c4f1a3d0b6e3d3825b8236016c033c39100f200ac1ab821b076a0872004c0670011062656b8d0682c3062463b411d823a058470f41b780560d5c10d821d043e0b04397419f80fa06dc2dc4161823a058470a85a50e5223741ab82db0dfe067c44e825e833f0d5c0178a4f06560dfc46e82c1007a1cd48308e0a82c3047470a8b0304b622f208ec1611fee058408e8fbd033e00ac1ab909d07020d9456483f50f82086c10f821d05822cdc121895903e21e7c3dc8f7f0c6a3ffa121c4c9049106de170888304fa0e2c1948243129d) (ReplayFast.packedGroup 6 0xac1ab821d05822b8c3bb856d21960a0a042c033010a011402f80ab11fa0d5c2798e9716ba0dea055c8fd20160d5c27e8e9716ba21f467f403380be40dc02f8ff700660214022805f201a0d945cf802f1f32276481a851b06ae237481886ff13f60b0410f827f05ea098c4d3902b094e1c1434584450d562232019c04500be40340198f99038e017c6f6903280670214022805f201a02ac8188033005e0d5c46e90d305ba22841b6862481570e0c819405f81ae017c0428045023a392c0c080ab1c921994198418197ee2254723411d81ae017c042804500560d5c714825b1bfe1cd4243811b0c7634bc02d90e71362183464140d780be387c042804500be38ac06b802f1302046c601805a81af011402f80d704b6382206bc05f01ae0114715811b00b6188c10b40d7808a017c5fb8085005e38ac08d805b00ce1c6c52e8d2880bf035c08e805f09e619942ac405f81ae0474654805f008a06041b28fb68303096c7d7411d80be011481240d7810a011402f818101ae401401789810236016c6e3913f10bd035e02f804501ae04747db418180be01140c082611fda00bc16d835713f60a1c6188da28303017c02280d706ca3e2a02fc085030206dc2b8805f0916376c427405f836e0214022805f03ce103401583570436087c81190b30f0240742258be9172e40520f3c05f036e060404280450236016c7da878108960c4c7c1405f836e15c40c08045010a079c40088cf121e2bf4226901100be341a0dbc181010a01140db82cd04922fb47f78b6d00560d5c10d821d13f6087c160827f050e0a2417a91791416157c20b84a71b2e3ffc3068411180109260428045036e0b34124851b16da1994017898105a20d5c46e86ff13f60b0410f827f05ea1dc48bc8819134e1ef42538445147a22342b685770aea13a428486ab141e032434585a1037606c46de42d1805e260416842f58f421eec0f980e112250b4601783e48493021402281b705a20924811426388be11ac131424986ae1bfc10f855f005e0c4c38d901521e61bc41248d0685a301145b642cd83023dfc0228181036e0b3408d805b042f00bc022808505a2085c38d8a5d1afd085e2af802f06ae1bfc189871b043e3e8c37890f3088a085c0c442d1805e376c38d88851af90b360428045030206dc5b683571f12157c37f821f005e0c4c38d8f8321e61bc46688249888a085e0f287b0836f060402280d7119e06da08ec40916d9035e06b8ab5023a0606022825a81af011406b85390df2233c23440d781ae047645e8f7e81af01141a68045005e0d5c37f90d304be293c5d18b6c808b011471b8045206e060408e80d7008a021410b8249172e00841b1902b206a36c41ab844b0df60a1c10d821f155a07c2124c02106c609848538cb913fd085e042804501ae04740c08261042e0b3405982cd04c21034015838111ea1d2412442cd84c2429c41b869f0ef21ee484a802b13ca27446858da900e2201210bc0d7007a00ac1ab81a10436087412f87e306da293c61688a1065623a40c3858d2209060606b803d008a3fda08ec085008a035c08e8181042e3e5a0c0c085008a035c08e840d042e00ac1ab821b043e3e540c08f8f0702244447a8cd30e9235d41248fa51f210926488802b007a2f642ce847b098609220c0c44b0aae2f441968843065629a400181812136334a123c4e909cd085e03e908105c21f0c441858504fe0b3410b821f0c5a07c412387a10f462f4c5358d08859b0b8419483ca823b00f41b28f7281af011406b8ba100560d5c37a835713f61d2448540d7823a3e64022c085059a01147258e490f021a142258e3d156a3242055c3651c15011616680ab010a011406b811b00563aac03d91af227e0c4c07c8287208217ac69140d781ae1e04342844b023600ac1ab821d05a201ec4bc8ca685a30b4438383131a290b463838ca681af046c2b88ea9062603e43a4903f1a42035c6e24045859a02ac04282d10abe0bd41b2811b1cfa01ec01583570436087c02283131f410116225892b14d201142748843065a1294325832b077a2fc217ac7810d0a112c1b2811b05ea01ec64b8ab51ce90bd63838c9706263352168c365023639ec03d811b06ca39ec07c8365023639ec66d82d106261d243b18f9f184e35f2166c0ab010a046c166855f007a3a4418980f9200a3fec8798cfc859b00f480140e1865a116a055c2f504c2021405580e1154a1ddc83182cd1c8a15c45108c8b00420d8c3c78d36859b02ac04282f501c20984552858881c30384825811b1d4e03e468f86852091038627e86631056046c5ae82cd0cc613f454b88010ef21b6c3b8856f0e9e031c06488b5132e0efc07042f58156021417a811b08722a947048dcb121e01ec383844d18f910e63b78dd885eb02ac04282f5023610e47d78e7900f61c1c66c86851f5910e608d807d0e0e1dbc7528ca10d0a3a8a17ac0850156046c17a8e7f00f63edc383896119bd0bd63b782f506a715c475542f589fa10d43f7835320f61f5c754426d865a2e8a0cac11b1cf102ae055819504c22f9c0db419581563dfc08ec06706ae00ac10e821b11420db403e9081155502ae055904b023a09840178663023623741ab88bd145227ec1c0846b152a1d0c143828901b6353434c8dba823b046c01788dd06ae434c6f588bd14520bd473e83810e86)))) (q (q (ReplayFast.packedGroup 6 0x199c10380191f6e337c7bf8571067e03bc48c8205043e35fc34b90a5137e044407a813306560d140a3813f02de22cc46942ef85de0bc6121885c85df0b4439c82d285bb0d1422d42d38cba3edc7cc884f1efd04a60de81e316ae04a2168c65f059b006419f82ad840a41f404bc27f043e2b9a03fc00300fd003e007809682db18bc0b642959bb6408a147c2430e890a2e35480088507384c59b425f802225c212dc6810011090e1278126809f013c00441cd8cc61e12022c0451be105ee23f84b105de05ec89840459e1a01140048ec0808f1c6c27c84d9035601b405780470b8d011602281cd0485092652e8d5c848b00440db4243890a3c841218245055a02ac6f2418187220602122cee70abe121452e863b1ac645e408d805b20d2105c78c84a71575090e773855f176e2eec8908ed514ba18ec3bc82c714c641848bc90d121460e54550830307760d74893911320d20a520e6c045039a448476a82c7176e2eec3bc8a6320c2428c868839506062a841dd835d0faa08763e7896e836f046c0db421789aa15a409641cd808a073424281c68303222c4a540458302085c7818f21008a08748cc8ef4846f09fc531421d808a3bd401e81bf1dce358c2af863f02361fcc2228e611e3200b421f84410aea1c5210bcf03008a01f410b91731de9085e03e8181008a3bd410b821d059e1d4c7738cbd1e42157c2028f11005a11ac08d85830e2a398210ec03d0012046c72d802d1532252c2c1829b05ee1c540b38bfe842f00f450d8f211dce3c643f98d628303060478141b790be016a0c0c1b7039a06040fec02d116d06060f3803d037e06020f3c03d09ea10dc2648acf0bc61b5439f83f9046d060608d8181154d07360228ef4836f01140db8ee9038f046c327805a836f06dc0168610836f01f40228009166e046c729894b153215043818b0514060fb20cfc38920b5045630f85130229066600a806f09b225141538429016a1a342ee83ab0e4503e600f868e80c313cc8444045808a018407c81991e1a3c8c540863b103245e48738571188a13a40cf8f210343283c2d08c2115f1067e0048a810c76439c62284e90ef21d3c0628eaf1dbe3b0c1638a6303fa2b64830827f06fe14d4444857f15960f84190419981f200242158061090a01740228f23018a3c341e390d11dce3c847608571018a1a145af844517b22f6c1bc8a8d043e0e944f68caa8323298c5c9906081f301840228f0d1e4615c47738f2101f213a44c184e50b42129c43f40f98abe10d43f787f520f6205c20b8b2f141d033628986c903b22f6c2cd88ff176a2e6c55c408593f203d447940678c76428c5a08a6880c3011400480611bc63c8c033863b101203e406640679bc6019c6f180c51d6a3b6c77b8ec909e6218c5ae8f1080c3011400480851bca18ec40480611dca3c042938f1680c3379431d8809019a20647908571109e3b6477d855f0236283c56980610b420b4c6ac40cd9db63bdc2938f06810b3c347918045001203142158f210ae2021476c805d16be1a142228cb10d4a187c59589ee810b15c42458ee680cf031410c8066808b002476080cd001203142158045090a017459b805f150202140c88f171da622ac6b04191818a017c54085710c76243c8738819088a3114274811b0032109c2ae855b0b4212940c0c07b16d62614531412180321304263811d902626dc1fe40859e0e3b245238a62808b03340228f231bc6021407cc84f1e0502160428ef6808b3c8c0668de30012011407c8f03018a218c76a40f98856213c02e40459bc6031477b8ec910c6011478840cd818a002421580cd090a017402f8b3700fa1c0c5118f0c81af0d1419540cd9e063c8c0668de5109e379404240cd818a3c34055c11b119a016a042c4f31e0e289c5d684b3002a356a022c4f30a76213c022405f89921b2462c83b7000610a2019c47f1122144c017c9650e6500863648945054e2ea40c84009805e00cc78680331be200cc7918021001200cc02f8b6d0812378c1898067909e243c76c844b1df1017e01080090066017c2048de300ce3b5c015909d06ae237410d82c1010a0d5c01590d3043610247618313051d0216285824480cf019c204802b06ae086c10f808519562dfc7688a4506263b2a042c4091bc60c4c0158357043a0b0410d90d308f9019e84e83571206142c88b405f96da008601780090066008402f80f90066310a02fcc4300be32f44d8802b06ae1d2418987ef0436358c788875d2201017e656802b06ae086c10f8ee310ce0c4c76e4021801200f401040459966003c5d6402f80663c340178009008a0c4c17f802b06ae068410d825f06e20ddc2dc87e2808b2db40048045019a00bc019819f04862a040158357213a06841c08703043a0fd4160833d06560dfc08d906116d5011601782ff001200ac1ab81a10436087412f8377114100be00485a50399002600480331be1002601980c5001200860198ef4801300bc01080090ea601e445e4021805e00841ab897911b900be01980c51dea00cc78f8033008a0214017871b00ce44dc1ab88dd06ea017c86982c11452413c1c08003056a1d0c49a8bff01b60cac0908577033216840bf87730d1a1de4587874f05e209a47634085808a01ec230805f805e100a022c28b006700cc02f8e36806700cc02f8045010a40342798365173e) (q (ReplayFast.packedGroup 6 0x4040ce900f1a024064174901a833b40ec0818d1882033fe40fe90f9132a386a060c2890d3e4254557877921a206341bf8d15109a07dc1a28640816f04441088019018206740808477037a02dc0d48569023a08762a58b8282033e6443b821d05de21dc080421d99a23e143288d72833b26540608877022206720dbcf731f022eb4700419d80323e34080c63b10121ddc8318f7f127a382a060c1b7037a02dc2b4819d035204742a5847710ee084400c80c1003a43f4031805b043e046c2f68db0818306dc0de80b70ad206740d4811d0a5a21dc0888211018232e453182671c5d03060de84a710ee030443b8779069a1d3c7128db314a103060de84a70c7a0a24612818d01821a7c46d874f0732211c134867b058a040410e8850836f067443b8211003206dc17783631a161a8c6d443639a2208944b943618eee418c34f9095044a2da4557811b21460d1445f82f585821d320fec959155e33da0dbc8770222084400c82f5033a044410881b710ee07f41b08d011c4a1c3c6ce43618eee418c00c834d094e2a7c2228bad170239020fec95914c6386a0dbc877036e08420cec877022208440ce8a8500320d8413381fc86c3046c306805a869b407c5134321a1a20e920cec019033a2d2417ac1b703fb40247178bad1fe506764ca819d036e390c16390a3044a0ed467b419d836e2db40ce8e1b075239020cec06d0ef21d3c1638a6321c6428c13f837f043e171c565857f10f6067426985fd064106de34f909505120c145578c90822306dc01e81110e7208441a681fd05ea2e34176869f214642541aa8a7b1f550d566bd82cf1a5107f60fe81b6869b06dc088803d05da1ce410881fd05560bd6088800e836f1ce410881b705ea3e6400c82b9001e21dc34f90951f562e3453d8d7e85eb06dc108873910ee0bd465c834d08ce0d5433e869f11b642548148ac51b550d5634f8a63212a2ce21a6caa310650bd617a800f05f343f45b6400f82c6003a17ac1b704221ce443b801905560ae6014914316d90aae15582ad12ee17b469a42ad94c643e450e42ab8d3e42541448305155e39520dbc2ab036e3e62155c019210621dc39c8211036e0aac71790f9204d0aae0db82110032420c133c3051c6d06de00c81b6823b006408e41d5922e10c20e0c4e92229057e5d68e0a828b05145048217040e006419f820520fa0aac158872302be099c17a86c1161a32dc1a78165157e04e409981870ace055453b856d17f2188446786d90d0e129c0e081d5055a3e246688f8b1f06038c7c042ad8572290470341d59ee23de41f38dfc8383081c19f907d02be2c3400c86c1069e059409982f5157e061c0aa81390ace29dc5fc88cf03aa0702133c33f049a1ec404c82af06aa102a0eac019067e0ab4103815f040a09fc83e82f50d822c341a78165157e04e4099837f030e159c133826b02aa29dc16487b70ada2fe471d9063149a322a0e0d07d043e081413f8bed05b9057e00c820520e245a404c82f4828b006419481d51252090c5048217067e03bc0fc8205218e070415882af21220d540b3832b07fa0f443c190ed1122051401280ed02be05620a2c07f05f21c0c0a2860e8653134444d41f984860cfc147820506560d5415741d5848600642648b131322017c166812d0dee315c490861b055e272c0ea81f9040504a629a8128859b048483389ab08de204a138c01904e2250c138833f20fa00641028b370d2e26fc099832b028601ec1664303823639da138c271003245a4166d03102363a82138cfab10ee0b347214147828e28241038019104219d41389169067e0bd600c832884e3081c00c88210cea2a9c016827085a300b4559846314222a2a138c019067e41f43608377069e2afc0a885c102ad08460228207042209c4242811100b909c61388f0c84230114026873704222c4c7838eef018a13740ba8121023616bc72c4211809a0b440228737003245a402d81d3023623920e9c025042e1b24537846f08ee11cc1fe8be30a3e074c359815904222672168c04500320bbc783404d809a0b441a682070606006417a85f713d6132c349833f06ba441c83e804921210d7600c8693067e0ca6194907c869b0bc417ac3030032250c33386c500320cfc0778205043e09fc17a4329911e1b02181c30300321a4c19f907d053e223c42e431382363762181c66700320cfc0778205043e0c0c4ca89bf06560d1433388770f2d0c0e00c833f040a09fc077821f0cce21dc3ab832b06fe21dc41b87b904d6382a147c33f071a0a3a17fc75706550bd670582dd8f2e0b7482f4147840e0064410814684e3046c138805a85a3006416842ef82360aea168c0451e1a046c8b48e60857745a402d427186960112088c019186d013605c8045022201344f58667040e0064349833f040a41f414f9091043e2d8c44786c115e601241c591070e060cac138834507b60834358905700721dda026c111057602e40268044825301c46298a71216e127c2b38480809b199c1038019067e04a483e82d105a6314c0268a6c85a70cfc34b836085a30b441698f8c8577044405c8045040e0aec00c8693067e41f414f888f113a1b0215dc2070cce02e40228111028f2274094c019067e081483e86c1062e0dac1bb83ef07ee0aec19586150725044605c804505e20b447cc82d10e720bbc7c680b90252) (ReplayFast.packedGroup 6 0x210469940b7808e02240268211040e02dc5cf877921a2032c215902b21d221346cc83450206019463540cb842e006406590e905a23632065c0cb1fe102de02380890422163c05b4101884a129c05c8dc71b4a3714174916911020cba065c21700320b4205bc0b70cca1cd480a88351b4902de05b8e3d21d234ea05bc01921f20236531808d050e2eb46cd408da1f20b1c53190a3050e08946c7800f18d9011e044804d0422011c46780b7011a38dc87c902a816f10b42b384d909f2006405b854d18ad0236046804c8183046c63c4047809a10b42b384f9088a136404482110032315c36580b7008e03040658295173e199416d9015044e1b7a065c0cb020238b47198bb11c69040687c8bad200d032e0e1890f21f22eb480940c181120134216856709b2315c3658211042e03042318bec8183006427c842d0ace136462b86cb016e1ae4206808d0d3e209c060803108ce374487c8e1681831114551864b205502de8418a85090102260268211003202242648b130d7632dc4c881e700be06f422280b710d6032c05180c081973e4c6ba8e0119a6089448040c1832a1ddc04981c2816f013404484c9037a017c35d8b13042202dc55286631a3e1c3c6e140b7809a02242648019132211140de805f03ce2c4c65b86bb124a084405b80cb018209040e140c182f6243c1128d1c816f06f40604089803201341948217023a08441038089119e2e7c3648cb52252074c5378be301660b6c5f68111088a11dc1e3860b03121d8c4168154811301340448019016e04040948f811f2613c43bb8a2720c60752094c04d011202dc080801902523e1c3bb811b00b645a40498dfe825343145d6811b0576381a080c42b0032074c0db8e0b04322eb47c540b78112084405b81011ee63e047c9873711da380462e8cd28203040409487391ee104a609488ed1efd04a6108801905de337c62e8e0a82031ce47bc40b7809a02248948f7e811301341088089119e199465a81d314de369439a84770e1e0622044c0b7009a08440808129033a20dc4038089037a129c0f4903281131a7c84a808910820b2452f8c6a811334340448daa83d321045168d98833b00640ce847705f22dd40bd419d85de05ec112819d108231da0cecd03175a322a0bdc77921a22c9c2f683a51a6d02de0268211020204a405b84f9088a1a7c3bc87770eba43448318431132a13e42228b211a22089453a8b271c6104a61038cb503a629bc22288d902231b240bd4101809a04045f69129119d0406108804d0202044423b8b2111da29bc6c688411fe904460268211022204a467986a31b1904a639b91290197032c112819c81972c9c71880cb1b55044627c8cb508ca3fd45838cf2820300640268329016e040423b8019215a058c5c182f920d904060268211016e1ce400c81010222319c4208cf88223089408d8b2700b6364c8b4828716022bfc70e410183a603060608c6718a23202060c2250bda428c1638d2c816f2d24046c019008e2db2026c08d03d60134138408d8422030405b81011f3604447bb8f91011a3e9c0948cd722820c0a094c22710ce3ea2080c111016e03047bb8f91011a08440808d7902520bb47d481e91822335a0f4c01903d2250c70241e9844a03d408d8e7700f607bc84a8a3b03d107be00c87ef0f4a2e04622820b088a13a41608425094a1adc2ff812083d300643ae8765007e00ec222815b084a0fec2538db882532fd45fe80190d3e1d7484a8c111286335c702822514be2da455780f5058607cc1e1839b007e00ec1ad845314c9030606080b7042204a40f490a71f1e32e441e869e83d304a41088111011a02dc0608f7f03d23e8c6bf822714f6425408d869f22823542094c08d022204a4060c0b7042202340608f99020230440f4c0191286337c7058d7f18563064253879d153e418c4398fb6820301c4265843b216e314c2378813146a17f425040c1816e04447bf40b7816e023410880c1020207a40f786c5207620d429a8c1e83df14d41568d3521d238e2080c2110222023405b80c10202429c8138ff3205a342c55184550e0a40ba080c2110222023405b80c1020218e47ff41018422044404680b7003204a44a182aa818303040f4865f060a04041138e3c8183197c00c83050202250c4bb40b7811a044410880b7206207bc23b81bd094e03020f7c289184a1e8c5578d10833b31ac4208d0c816f304405b8019033a0bb468c82831b7a1c3c4a186c4833b1a7c84a819d03de250c6448a63166e0a1c63741ef8ef2434411285ed074a2c9c0f78db705060d820f7cb371a69067667b81fd05062c1c7fe40b7982202da060c65f05121a7c423867b02021ae410f8654816f197c14480190d3e0c1484a8aaf12863242046c0b701822ff443b81110422081c3bc90d1033a3e6c5fa8f911eee3e9c4268345011a019466b419d816e030443b869f212a1ddc2068111042200640ce8f731f1e089c53d81ef0f0e06da0f7c3671f2d067610880b7018221dc088819d1f461de4868820703dd06760ce8fa2811b2c64046419d9efe3ed466f80e31f6d030643b8211022202dc060819d0ef24344103903b03df2cfc426419d833a04040d4c227205506761828101044e38f487e818d82363a72060c0b70222030410841018d3e1e5c84a818d068a03840f740c190ee030434f9095104e))) (q (ReplayFast.packedGroup 6 0xf47e7409d8eee415c31d90e715c639cc58d405985660162044c24d003e058c00b8205148604cc09c82b1055e42442ee856b0b1a072c0a94059834e02c44e18724809b0724012815080973fac7f387f31b1501261648bd4808f3fbc32e8ffe801f011c00c8855001e011c103804b00920064034821715da143c2e7855305422a6c268888f0dde126420c825c8093012c0268047001e27ac00c820700b200e4349833f20fa0a7c848821f06ba012484b82fe80b3081c007804b008e1c041ae80470096003c4f586e3049a0fd440e833f071641f41958b6307b61ac2026c00f008e081c2fb84cb00960d742fc829713d609341fa8953067e2bda025c04705e2003e023801910aa003c02684cb060e237c45b804b0111013604e804d001e011c03e8541042201645488779028a00644f190ad1a11016604e804d001e011c03e8541042200f47fb80fb01f2129c02c40f99c6e03fc55190271a1628e422a89550ee90276026800f008e01f42a0821101f602745488779028a344204ec211001e011c03e8541009a2cdc00c8119094e03ec71b80f90a2604544c185ff0d6e0b0404e80ff9a2230ac6d8409d9a163a546d48a3921161da43b8809c81f7011c0d1800e809717f40258629021e16d40d580fa809717f44da80191026101c211804b026903e600c812102310226265830711be22dc5388a0c809b003c023807d003242b4026405980320462026c04d008e0064007807d0a8208444a1820707da2cdc08c84a70fa6046c6538dd91d4230ac6a7404d808e0064007807d215a011c108800f009a03e400c910713be01646908d15044e022469186df088a109a044cd151a4200f403e85670e12348c37d857113822f0c3e64059808e0844007804d00fa03e400c8225016e051484587f9103621143b08089031a115452686a7086200fc32680410ade14f4274815b00b20c1c2de83b0811315742b380890b42260c149851303c103e601e8cfd016e023608d8e90809b006488384bd00fa150414181191406129c26381210a26260c2d085ff0d6e01342ae83b102ca050c40e833d1bad0136046804c8157046c652408d80fa022440d8145019502262ad811b06a5013625e803d19fa3ffc70f8c2b1b2d003e007900d001e0064023821102020132032c55d0ada03fc0dc889e809b03e4683400f811a013400c804710aa084410380650112003a032d0331c6e3174688404d809a18f400c804710aa081c055800f89b642b40b1801f001e01e4032834f04ae0fe41929090815701341088047011a089c00c88550156347c6a28c908157089c00c88550156281c22a8e47020613cc6e18559033200e2055c01910aa071c055404d8032011c42a808d0422013409484f7215904a681e8e3d18ba3452026c019008e08440468855011204b402686610252347a096c0890032208442a80aba002387c62e8cfc811b02ac046900c8203046c6e48e9281f302dc49f40ab8422040407c902b206a02ac0968d110032084481582270856081c8568065206e0d1486b86fb109a11143d6412d844e011c00c8455025a36c408188551c6d04b60378199028a224c81840f9820208440558047003204b44af8161028e05bc2d4815f02f6046c1138ea90dbe111407c417b80f2252c1c882c1181a09ea0afc8cd02bd05be32e82270856081c88d901f0ae22cfc0b74147808e0844055810102c200644af877921a2051c189811b109e3aaa0b0c01912be38f427985590cba40ec466818c825b00640b0812d02f6065646680ca82f702dc08d8eab01c63aa20afc11b1d5504b60af812d00ea01e45d6831282c3345405b818c82bf197488d904501c63462096c77921a205140a380cb8236329a055c0cb015622747fb40cb81563fdc00c80cb042e0b42065c0470422014468890311c6e053c0658db08157011c055812c828f1c7c4a5412d825a04041088207113a3ffc7fd865d167e0f4a0a2c7a321a21df2096c019025a051410b82d119f905160808047042204b467e8d191a2a224c11387a314f600b40b0412d8422011c094c0b716d904760b2813882030234080900c822311fc3048890820304040468211008e022400c88551a2238dc1128bad0cba40c465a8a6f1b621114081c0f513b62c6a080c08d003220847fb408d811a011a026c04d175a3242065c4b3185502de03c894b07220b0413d827f1015023600c811b00b601e48ab894b07220b9416b827b157e010c1fa8ba30292228a044c01910aa11dc0de821d01f101363bc90d10d3e425427b877c808f013402381470289011e02682170032022404680471f32011c05b8089042200647d182ef044e233c3bc90d101963ec46a28e0a81973e1c5098dfe816f011c044804d0422085c00c8207016e0a545cf8fa305b6089c1688bed01c6062485680651262435a05bc0471f32011c00c80b722d2280205bc04d008e085c00c8f8d02be0b447bf40478112013410b8019008e02362648991025a315c046873f10de0fe4391408d8992085c00c8ba7025a315c2a183fd0c3626440f384810b462412023c0890422011c05b88cf011a40ac8748db0811b023400c80cb044e43a434f8779106e209c86888070572040c41f81011b7e35546e041039b260b240e683450411032e6da8841207902363bc90d1011a43a487c883f1a6d023600c808d1c76) (q (ReplayFast.packedGroup 6 0x20dc3dc863b10121dc4873808f189a0b1c53184f300c22b8c58d80c9170e0e945508b0b050a0a042f38449088e076c1e284ab04462ccc3ef408f811e34ea069c99501a50416112850081a702e4047808901a6046c02d80730f1a07f463b40d3817236c4047c69f212a20dc3dc863b10121da414385ed13e612bc047809109222c7c55781f5044213ac08281770b860e7406981a484971a7c41390950e3a112c11390e9213e19343708dac843308640448191040e092c02e877701123bdc06280450236016c0e4818d0486227c658424b83220864044824b1ac609441988f2084a30224022806b1e161e3441b87b90c7645e43bb8089018a32cc2268e9706ce104c27489271e09092e31d880922f2011452e892d017a113484383d719650866044819104323bdc77d8089008a3bfc3f989951ab1086604482191e0e0cc478a421981121cec7864217858e298c0f690a28323022410b80450432003c70a81911f760b1c08d8e8100f61ec41254191842e08640078e150112011487c825104a606443bb825d01262d9c7e8425d8eee298c049827f050e41cc6c241918112011412890f904a6098436480b3058e0642129c2c70112081c7e5811b1d0601ec3d882d92145094618282c71f9a046c742807b14be1ec4674424d858e298c3bb90a3050e08940498c708433085c0078089008a08647dc8e0d058e43e41828fc11f861ddc85190610126087c1bf8fc5157e03ea10cce151f7a13cc2ac8fd0842f003c10c82168497297c670421984323ef2121c6c90b222f8c2bc41fd844a1ddc5b490a320c607f2120c1c914fd08667e88219150a3f846c4890f046b2ddc2f6421d8112016a10cc9951b121a8c67741a39a82360c0d18d80842f003c0448ee6842302245b64209804a03920fec34505e903c6014851d01e10636831818d215228820fbc1c9020107be00688f083d3138c6a841e396f22fea0f0c85f1d1107563068dd880b312fc02c41d380fa344c1509077097a0b54338833703fe093c60983e90da6141a0cdc2a10a1e015c377849916dd041e1c8890c81630e4403c819a80b3004c02c80b1020e069c84188ea839f003407e41cd8abe215c253843c81cb04bc26e817516a6174c0728514839701cc0744063803e018a0e3c3f5055e092a031c929001a09440f18477104608d4031416d993645a4640412f8a2e05d426e816d025d070e00d84c9174e017c4c8831d085106f600180e88373132429041b7807a1b1c64540e9839200a433e851d01d106be235869d0e2a2eaa0d1c1cf13dd05ee03d817b094105be03d816f09490676097854b0141066628b89ee831b418c82b8c8f13f1061e28b817502f7130c097416f8b5e27ba07fc44b01fd058602384bd08da3ffa0afd1251aae3d8208ec017068204720a9d12f1f91051e52c8fd8828b40240a1c65d2019050664288051c2d0226044833f053e0224349885d002e0d044478202825319c41fa81d10201040e37786d90da618a485d88c2820301d483281410a8a17c2077c1652121025e5de8d188113040419f8089002e003c081803d186e04ac0778f63012e383a077c0890202040c00b8c37007a00b48d7800f040e1b0c095833f002e03bc102821f04fe082c3d487b904d21ed2081c101001e3f4404481290202003c7de80890202003c1038145002e003c0818ddf03f216ca081c143002e250c19f8097001e03bc10f833f02361e5c0818dcc8287003c7b58f6d199e038c7b281471bbe050a0a3c01703f21ed20a1c0ef043e003c19f811b0f2e39bc081c345051e0caa080c089002e040461b803d020643645d28f990092428a080c0890252003c1038145002e0cfc08180891286051c077821f164e040470b8c85028638c2080c097214e01640808ff6828f040c044801712860cfc7b98f9519a63e5c700844d158e050c7c7822910622af20a1c44d067e005c12180ef040a087c84d87ab0c76082c10690a705820d14157889107aa0caa081c0890286040c01e8017005a46bc05140eb81d639e2081c0890286005c01691af020628020a1c0170112250c04481290286005c0078207028e040c32f8fff028a07e404641478286003c10381470cc6197c0a28017067e054c077821f02be324468f8d231a320e9486883c682bf0cfc00b844d0d0a426c61a8e4a82a73924690904d1362080c3fc821f0641051e0818142828b005c19f82030d820fbc1fb837706d62afc1c98b3b026604e40c390dc828702240948f7f1f6a337c096c6851f6d04a619f801701320812080c2c71b62344407a914e81331ec403d809881ff113466a4089811203fc19f8a4310ee040a07fc089067e290c0808f991f1a3ed45b88faa811302245cf810301fd022607f80890cca040a044cda501fe04040078089002e0cfc101821f20464094683855f0d0a2c9c53e8a451fde408480e9015005a094c0fc80070a3a01fa07fc101002e0cfc102827f02522e7c6ba8f81095e03fa094cf8d0202003c0448d7f002e0cfc101821f1f6a3edc66f855f148a2dc452e811b1f463eac0fc8b7a821f059447b4089802e0cfc04482d2820304040078d570207005c19f820504fe080c10f82dc8203003c7b740d591c601cc01281c9118e06bc2d885fb113e221a02cc05908e2069c06a80b081ff2a7434f40fb97b6285c0ec40978406025c10240f99f7e) (ReplayFast.packedGroup 6 0x46c02d871b039505f65cf80491f3105b60c4804919bd057e0078e148283003c6774131801e057a091c11b1cd90426289807b0b5e1292082c3850716214a06ccfa30cca4052069cf491bee0bf466340c985ce2d4a05ec11b1cd5027604488431e1a1f1481b4093894626ec250409192b6128a030c9f5099e069c3c982f302120362025c6ef0245012603080910096024c024809d01920b1c10b830521f2298c08d908f050e466405e8c6d18c206bc63740c9813a00f43bc87a30192034c1128b07155e42cc71f811b04fe133c2e38dd281a72b9464840c9813a00f406980c9023604144208c3b1ba5041661d8d2481a7089458385ed1a6d032662f884119150276044809d058e085c87c8a630236423c143805b0dd231dc05ec3011b69027604e80890489027605e809d1a7643a452e83011c4502f611285ed1a7502766418a5d18bd0126049806100961de4868874f013a00f402480bd042e0c145318aa121c6423c13f834506fe0cac1118ae51a16133c3928b31149605fa05ec03d1c622c1c4208c8515ca34c204ec09300c20244025809d011202f402490611c6e085c8478d1100461fdc02d817d030640343a39032817b18ec8bc8e37058e0c1487c8a63214609fc10f9031142a40aa04ec7790e9e0274024822104d1027605e81db004618ec8bc80890d22032416390f914c6428c13f82871552087c04e40c99a62433c71040bd8ef21e8c04483cd155e085c1884093809600a458e809280d701ac014867d12ae098c5ad89e68127012c0308091012602f417e80930112030608d83d700b502f602580610122024c17e80610122012c04980291b6243a442090cf200e2d0c8054093812602f401e8511186e07340608225160e17b46df40c198e6210468d40bd8126046c04480bd044a2c1c2f6805b066a06f46e140bd8ef21d3c05c8ca718ee297458f837f01a5024e01480b9017a31ac0498841036d02f63bc87a3044a2c1c5b483cd0bda428c6d58345065a0b044ab851d17f21adc4a8832a812731ac8678cfe8123012c0338091001e004408d81e08123019c030804b0126003c048828714c63852048c091001e34ac87c83011b01024e025806100ce024408d86c707ae0872048c00f0122024c14386a314c631fa049cc6514c234aa048c00f19de089404885ed160e3612048c00f19de08942f6867d088a14740078cef044a00a434f811b0ef242cc41390d113e2068a033c00f1fa10186025806101121b1c022406181120114025806100ce265404880891e050246044809301220922049c089008a00a458e8089001e3b84048c089008a046c829805b06fe0352033c04b00c2019c04489950089019e04480450236072c02d40618096022477b800f1db601144ca8d5b0052433a025c06700c206440258093023602443bc87a3017a085c1e685350432326a05ec535092a08646e74091823602f406082250122298c1438d43188e319a060c5ed164e364a048c09110823a3c70e8cf900f61e3205ec63b22f2098404480bd058e298c87c90a304fe0a1c4ac854f1b1d02f63bc87a304c2022405e8031044a2abc2f689591a5a061c6a140bd8d2220dc41d87790e9e1e8c31d876901220a1c87485ed163e07d410f837f065a0cac05e80c1133a386c17e8cf68183386417e8cf4817b12e41868550812701847fb40919a5a0bf4633404b832201840339003009602247fb811b0abe215c253805b01261834048409390ae129c3bc87a30cd62aba048c0110b8e08dc0b6404b8c761de43b4917910121e8c3a78d97050e43a42f6884101222c7c0fa821f1fc6012c7f28fe906fe0cb44ce832a81230a1c57a892d017a12bc20b857301222be42c085bf0a5e17a460a87db0fba43d43fd813108ba089437e406780c2022477a406183220184064869f03aa06940338a95020a14d4038869f1052024c5318305042e09fc688811b1946327c5e087111661024e060814080cf1ddc82b863b22f2098403381fd0446046c11a8a63074a09fc14388bf043e351c50a80931a9508d631d91791baa349411a87bc844738dc5318221850e36c20fec71d15fa155412540678d3e425431d80670006023c0ed811b18f2314463040678c76084c4028a6903fa111403341a5932a01dc3c681d5100a06941048c771082046c65041d580f607543d882198356004454a8a55094e215c2ae8135109204f4193888883ab075431d807b04262014534844503fa1ec4033c067050e17b44208a63043e322c6438c8d17b61fcc644406798be31b41638305049a019c63741fd8f62076e6428c5118d507564ca807b0f1a18ec41b87b9100a29a4222820918ee0a1c2f6884104d2087c5c482c10caa0f0451f41a598d621041048d0c819302240308191008a01dc3c68089008a01dc4028cbc80c3064410c80610192403434f90950c760044047811b1d2601b48568d068193403431d811b1d261ddc82b869f212a20dc3dc9179081a032414390e90bda210458f8a63155e07d410f837f065a034c0058a9d09720f5c71182bd1c4e285447d40d381aa320a064cda11b461ef4342844518d22a0c005821f22d22b32030c19100c2086204ecdab142a369a030c63b0d3e425406980610022023c04e811b189a0754648409d8c761a7c84a80610022023c688809d1c6d023e112844d172a0f32030c77720ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9e4029808901ce02741c88195803e05a41a788a082d7016415383910112039c029809d003e05aa029c08900b201fc029818f820a062613d827d054a207204ec02f03b601640ca8d1080ff00bc02c807900fe016c04e811b1a210276017805900f201fc02d809d0236403204ec02f00b201e403f805b0312016403a807f00a601e40378005023602742158db11c6e13cc03384af124640ac364824302c6227c46889a90c161aba04ec05900ea01bc08d8db103123fdc0078fd1206a07941808445205624b48bc809c8313016403c809702070754736407f80b201e403a8003012e00bc04482a100fe274c460810303122502081c02f0112040c02c807500f201fc1d38003054223041c581c68207333404bc02f00b206dc04b85cf05421af40ed818f05c22ebc4bd8c7b12820c8c03f409780b206dc017803905c2025c002881110ea0bac11c829d070a09da04bc059005e2d4401c4033836e1f0c170827d0c6e26942c5402f80b200bc0198701036d00ce01780330a6a3332017c033005e08d4666402f80b201f402787c701d6040c04b87c305c200bc1e586210a2618dc6f34103847a17cc006820304b60da416f8e5681d71f1c03e8baf054241dc217863301d60eb411d810303fd03ae15086dd118500be03e80eb0f860b841e58637005e06f20c0c03d162e069c26782a70a261b3a08bc00f19c901560078ce08067016403e87b11a220164019807d0f62022407380530d7e131408b893b0236060465340338112014c02c80e7008a00f403e87b119fa003c10c8cef00aa34446908d230066046c3c082e5194e11142dd89cf1531086603e8cef0d42345202ac05900fa039c0228219046e1ec463b84b91a22348408d855f194e015420b894b065a1f941609079174508de02c807d0f62346210cc05900fa1ec40a0405380b2086403e82370236014c02c81b7199a05cc10c405380b2086403e80530f62347a029c21900a6016403e82378f623442029c21901ce014c02c807d0efd014e0738219046e01640228235194e08fc68a821900a606bc67e423f859e263c13f810680a70864073804500b206dc54c894b1a4609fc14d8b4705ee1fbc0298afa846f025c11ac17300b1088e03c87b08433016410c8079044307f45b942198f62076a087c0c51de9039e02c810f01ce086425e8221194e046c686422189260162073c05904420b9c0738a0500b2341c32e8c7713ea3462073c0590442295c13f84ff07160e4417380510432329c07381110446046c67f422380b206dc6668cbd19fa3454111814081cf016411084ff0102295c1c282e700ea0afc18d8319046a00040bc80e6846b215402c4223895e15f2110c1db0433281402c41fd823623f2087c10f00b207a603a81c58f1a3442087c05903d207f40e2805900ea1e3408d8ca7004a0d3c08741fd8cb6016403a878d1a3107160e287e1054a19c41e541c5a0ee071421741e9977e002c02c895f177d076e5df8d1e837b01f44d286b68333046c64a4189867620720b5c00b07fe05ac89d40eb831e0022052c0c518150266225822714d629a43d190d11086427c0f8809b041a1924325835b04ea0e6c17d83c30a6219ca02cc0a51f32029402c80890312026465582fd0089026604c8189014a046c0758c471cf503ae0528cda813306240cc80a500b2337c2af81bd085603ac04c87130f62046c03d80771aa207a473a4099823603ac19687b100f6354404c8e7d0e5639d2075c11b188e03aa0dec1bd17ce046c61d80ea837b1a4408d87b100f630a20c4c19900b206240de8bed0ea6002c14a80230112378c08d805b066a1c6c16d830103ca036422282270de106f616d82950856233c04488770e561e0406c84450d4a046c30f805b13de002c8b48b2a8333016409880a500b205bc0078f63188e1ed20b7c00f199d0266005853502c60264271813307722782052c1bd00b202940c48219007a33f4688811b0282329c690816f0e56348a0b7c10900f600f467e8d1502de348c0cc84e9019a15c4648821f10b502960de80590112076c6f18665173e046c749800b03fa0cd442f8e2b0602029441a901483fb19940ed8b9f001e3f240b1801f02363a4c0448de3119e2fb40fe88ad11ee15b41a28c07048603620fec665119e02246f18e2b0f6201b4052883503d203620edc089001603f402284e302c614d400f866303fa046c7538dd91a9e00f441a81db1d223a743d183c71d5507f629a800b01fa02240228ba51b6238dc01e8835205607a60598e8a837b306c0058877214e046c0f44059837a07f402c82ed12ea002467380591836337a02cc1bd00b2013a0e1d03d0cc63e8a02cc1bd00b2339c10c4059844207f40de898700b219fc01e80fb038634546918d2119fa34443958cee838700f40e14221837a261c11e8221055e08e419d87f08443086484e81bc8433337c3318d1e842f08e4157834283fb06f40c481e199ce013a0dec1bd184607546668c471cd9076e143808100162c040fa81d9843e0cb4592830a83ab046c7a941bd997e075479581bd0f6107565a68f28839b398c0e5c11b1e5506f608d8c38836f24dc00441a59232006c11f8bb3034a208c88885130599069611f849b03b20dbc50b41a3809e3ab20c8c9e10dd61042088c1110e6622420c3c04515ba358a0c1c03d00a205f40448029007a) (ReplayFast.packedGroup 6 0x12c00a8045016606fc153817b0a22043a06cc03301ce378c07380d90e6a01cc07840d981ce03a4017804b04fe2abc3ce90570ebe418c06c8bed169604c206cc02f044a2abc3ce905704160b044678015005a2e7c16d82950262157c0a58a45088a0364220811117b20fbc54640f181d200bc112804b04fe2abc3ce905704160b0483187d9068a039c46781c90e9a03c45f640e781d2025c0734105805e11642268ffa81cf00cc02280e7226d03a601980c3007200cc06180150b76252c1c8888b13a5039e0258015054e00bc01882e703ed038e03d810481331504792406b801e014a025c107006600bc035807b009606fc0618053044a0264007812b01c6039c5f340e3805e00cc0df8ba50186014c112800f0256198c00a81af0386412c22c86f10f1502660258033020e030c0298099001e04aa04cc033020e01ac02581bf005e030c0298ba5002a02640e181af1f6e2f9c3428b10813300bc1128b11005e11643788fb6809700cc083806b00f600bc0598045001203a4086804b01323cb47a98f2f0466219c798409980962ff400a802f0d22199c07180991f3e3e3c342904081c7012c08e80e3001e3daa08ec00f1ec9038e00a802f08aa038c7cb8f630c32132456a84d7068a31540bf8a4b0655038e01780e3001e3f82086c03d005e3c9c7b98f7b021a04740078f5e823b157c41c8f7c821b012c7ba40e980d600cc0598009005e011401e801501d23d1c70f8225058e082c3d29095160241cc6cb40e980d600cc0598009005e01ec0748f531eb6041479f86851eb904162a0801481d301ac01780330166011403d822501d21c3c580815f17a61e82074c03300d602cc02280150d2201ec07490731a7503a60178225074a1eac8738bd300ce003c01780150cce3f8450c8455170102ce00a802f006230cc097406b820e233c08380331bc600bc0198107018600e4112806b173e0b6c14a804b01b22d94098404b802a10444f085df0d9202cc025406b820e01ac0828b9e80d701cc0e48015005e00c40748b4900d5041616d8033018600e45f68131005e1a1414a40c3842a002204ec02f00ce2f4c7fb4033806600ac04e90c0806700cc00a802f0062005c0fc80a7867e1b02029c0531e650276044807b00f2245401c4033806601660018613000a0d040b28133030a0542019c089024e08ec02c80330071016600a81b9024e0dac1bb804d06e2290c127823b043e022408e855d1e7e00bc6b68f551bf220943ff834680a7198c7ac4039969a308c7944033987e005601780150072029c01e805300663d1c04e8e6d00fa252c1c882e5114a2afc5d1881d033e228c0d68149027e02c438681370b5a01642ae856b12fe18bc12340a7802a014c01c8bf3036e1f1c03e8d13130e0432019c1b700fa00ca04ec0a7013900ce3e18033130e0f7a053c053122a06da04ec01503a9016679f80158072027400a803d1fee027401c8015007a014c02c811b012e3a4200aca91002a046c0614015811200e404e8053040e00540a3810507da1f4c029820700720fb4017807d00b2422c8bc80310e36295425380a7082e15fc2ae829904be21241968373211e0fd4160838f0795041601c8053005e00c4082401580720274017805300620054082c80d02c10056044803900a6081c1f687d30072014c26580150231030e753865b1d41027604e8053007200bc03e805921162f4c05bc11b00cd0276017803900a601f402c908b17a6025c0078e88812f02dc0174059811200e4029802f0062286c25e804480a700e40178059012e030c029809d044a377c853811b1aa201ec073cbd30f421eac55782650415014e02980590cbe3d5a061c05300b2197c0078f56813b0224540409783c6016601c82ed007a3dfc02c80971e66003c6ef4097805e3ed409690a680b33ed401c82ed12ea002402c802f012e429c7db81a50ae2430c6ef405980b2025e01c82ed007a3dfa02ccfa300a63ccc0448a81005e11541768039214e046c6a8807b001e377c5e981c1023d014e853803905da25d4004802b02362e2c6a84047922a013a01cc03910ee014c023805912fa025a02cc0590112027402d80c30236050a061c11b2011027602c80891bca00bc01c887700a6011c028871700f2053c4a58107211636941608b050ee203d406181bb1145016601780891bca08940078153007221dc029804700a21c5c32e90310236016c0a781071b7a09fc200405380a6016404bcf510cba3d5a02cc03906ca21da029c02f10ee02240078de502a6089422680590e2e014c02d80792116439c3b09179113200fc020881f01ea056c2ae825f1b490166017844d01123794112803910ee01d452b908b04fe439c3b087d9144201041a2856d02b642e2029c02f001e054c08d805900a627e202cc02f089a02246f2822510ee1fbc873875d211600fc037814314cd014e2798144805f00bc0298143012e00bc04e8f5101122db4017809d00b2341a029c053005e0274804809d005e014c04b8f4b01122db40178053013a340402cc22300b1027602980590cba3464818811b04462e7203fc3ef003e0d3c0b48157112e0542029c05900fe02740f780e700a6025c01789d300b2233402c802f012e01fc04e805313a6007c0b5810502d20d3c858838b220505ae13e81950311014e0b58abf00a505ae02c807f02d6)) (q (ReplayFast.packedGroup 6 0x3d41e4914d007e0b0c1e1875f0eba1e743f287ef155e07cc40f841313f228841cd835b096a12dc27d85550af62fbc3ef40918066040a042c0330112040a003c015005e00c40428007004a30cc0724007810a00cc00a809d0942128c04885050c4e1fa400385d50145001e0498009000e026479f40a3807a42843648946813300cc0038098813b024c0048007006600542648f3f013316cc0334093800e005404481b9129a3cfa003c0850066001c251817501221fa42eb80930ac60112049c085000e05d4019802f0062128428284a30122175c04c85d5012600f404e80a31cda37643878d4e814700bc0638bd30f56046c7a990751c6d0276042800702ea00bc01884a10a0a128c01980910bae0264089804b0baa024c01e840d0c4e11ec2748691039a027405180c782363fda051c02f002a2f4c3d08719155d02760178c291a7e2f4c22687fd0f42037c3154099802211e2049c015009e014c158868c800f00bc04280150062133c10480070126021401e8ff6812b0114004802f1c3e36c474880951e8d001e049804b010a005401984cd094e00bc0188bd3089a1ff43d5841309d21f942529063086615b404c85b50bfe180435b86af05820c54341800700563d4c04e820b044a011204ecb0d161223841004099813a0052049c085002a13342538033005e026404987fd09d2129404eca8f126502660428015009600cc26684a7005e00c4049844d0ffa104c274811b0fca12944b6875f0b6a17fc30086b70d5e0c543418007000200ac5868b0904020554022815b008208941198e68800f05640038b08812700f40464085809600cc030c0a31749013601280068097005403e804b009a2c4c492404d810a031c019804d01c6046c7a9807d010a0134075802f00c22f4c01980dd01c5018603e8085009a03ac3b08015009634f4087802f044a00cc063806110aa0fb470f8d9701ea02fc01d815b21220cb484782c107960e8c5c2404d9336012e0008093002a01f406680c7010a00cc06783ed009601840268bb515720ff456d817f0fd2026414d809d03ae0fd482e8165026d027603e8953071604941e54093810a01f401980e70126038c08d80ef013a03aa077c0c71ea503ae075802e81c7031c03e802f1cda038c075c0892116043a073c0c7010a01f40198015005e00c40e9810f01ce39b4845800f01c5039e08d80c71ea6021400a802f0062074c087807d013a422a071c02f1d122f4c74840d9901600ba066c50d12d5024e00a84c900fa024c3148090818f005407581b6810b01f404280c3802a0d3c0c74085805e00c425e801500fa021400081810066063c05fc33907ee03ba042c015005e00c425e807d006602141e5818902ca2282042c015017e00bc01884bd04de030c063829303260212063c513006600543418bb502ce05444d486b0818709bc27289830d061ad205fc015005e00c425e807d006609e445080b382ca063a04cc68d0029014e0158a33213a0fd41a88052800f001c04bc017009d021601e801502b205442c9857917c61a0c30d4053a13a08e410d404d82ce15d4468404b8a060052019c0530066025c07340338066012c13f80c301b2039c0268053002a0a9c04281f10f421e748658d6d005e1da46fc80f51456129c27284e91896031a042c0e7005e089401980c3009609fc06c804d00a600541538233010a02640d78f47053601ec0718f3f17a61e840fa894b065a2bec17b4099805e08941198f54810b087c03d8015005e00c401e8109016637dc7a28d6b0132139427480850a820b62042c02f1896021204cc015005e00c425384c914560b643b3844d0fce104a029c0e701b201ec01780330186014c0848099043e08cc1128f55016700543648bdb0ca603342cd8eb881330364029803d005e039c03d80330186012c13f801503e21e743d09057013202cc1d28f4717a6150479f40b3809609fc01780e703e21e7482b87a101b200f4026807b0066030c00a8e1f1bf22f4c1068e15068a02ca04cc04b04fe00bc07381f10f420364029803d009a01ec01980c3002a02646f98dfd01d22f4c1a280b31bf50266025827f005e039c0f887a101b2014c01e807b0066030c00a80bf1e4e2f4c04c40bf805e036400a80310dce005406c804d00a6012c13f80e701d20d14059802f03e21e7482b820b0f421da43af9063007a00cc06180bf094e28ac6b88b4b1acd02fe00a80d9009a014c025827f01ce03a41a280b303e21e7482b820b05821e848bc810900f600cc25084a30a0a16b42ca80bf02ce03c409a813700020ebc0a882b5063605e2078c7c907e20c6c39986b0817f00f44a4802f20ae082c3af9063002a15742cb8bd9017e2d2c36b40bf805e3d9405f8f5e816701ec31884c915aa32dc28285ad000216542ce84210f322f32029c04d01ce036403d802f0066030c025827f002a2a940298aaf0f3a418c3af905701662f9c5a58541025502ce01780330186014c0268aa501ce0894025827f155e1e7482b820b058e284c3af80e9068a036400a81af005a070c059815b02ae15d434c40b3805e005401d804101ea111422c8d7b09f204aa026c0e701b200cc061804b04fe0054059849300a603a41a2804d0fd603c42c9869917cd03c601780e7009609fc557879d20c603a41a282f5101503a660e802e81cf036401780310066) (q (ReplayFast.packedGroup 6 0x3ee0008e4c81e3000445340ef8002433a075c001100903a6000896881cf000419840e580022972071c001109d037e00089c481bb000431f40d980022da2066c0010ca1031e00085ec8187000425440bf8002297a05dc001138d02de0008b5c8167000424840ad8002417a052c001121d028e00089f6813f000457e409d8002215a04cc001211102560009084812700043d9409180021a7a047c001106d0236000867a810b00042474083800219e2040c00104d501c6000826880d7000474b406980021de2033c0011191004e009806d03560cfc1018615040a0ddc154838d07b20caa029c0011525012e000879680730004851403580021dea019c0010c7500be3238b29127100ae000877680432a5442486150b3215ac30e86290b5a005609e81b0801300041094007847a305a000c0070002011c0048de3011200e2004c007006607ac02d80090003001c019806700e200bc0258225006a3a4c0158001068a030c0748815041a000c13f832d02361eac0298fbf1062401a000c007006600840348067009600d474980710112011c0158015005e00c40008339067a207408d806b07e20e2c12a827701f609fc7df90071c4225746cc406b80020cf40338339002a0fd414d90aa800301a403380210056001c019801515f60cac1c28001031e20741fa82730d9a2f74359400182ca02fc000815111421d2c0eb406980ce01c402580890042011c00a802f0062295c173827f054a0a6c08080e9025207441a2816521720ce4088825913ba0df2033c007006a00cc0fe8e928097001c0388089226e00d40388089004201140178031008e0054173810103a2011417380510222017201ac071011200ac003802f006a011402580511dce3bd47918f210d0a3c32025c089226d00d60388089000e012c0fe80710112012c0178225004200d413f8aaf01b2046c3ce87a10582418c03481831b62019c2008e3680d300540388089009600bc010806b09d211fc034406b80e200bc7fb89f900cd00d60388089009600bc1128021000e295c029803500d60204291860b0c0601a43d5908b041a00148724081802a1b2c29f868a80d700bc0188a5700a600d40388089008e09640258225004200b428485190be201a43d087ab1086422c55781f3041a082c1cd834506b60f0c16082771326254417d88a902a21ac41f586b922321f548938759221a0d241998d95023640aa034d179023636c4033809f205500d6029802b005e00c401a83e3005a110c2ba85770906153486486b2806b00bc01880710112011c029825914ae0894010802b00660054034868d0d160ee41e0870b006a179403589ad131622ec48e89bd1346021c29b83a10b9a1cf42c381de80d7179401782250912123445c89a11366262448d89af0a661cf42c380830c02172469d8db51b1202ec2024035802a01a434586cb005e00c401083c100e20224023805304b20894003803300d60ff42db8167006a122424689ae80d70054034868b0d9a0084019868d077201c401787210bb601ac160881d211e0594529406980e200840158007002a00bc03484df0c3a17842ec85df0d121b3403582c1211e0cb409d8137000602ca035ca5704f209dc0018005132604ec82e83a7170901a60038033002a18a431086cb0b6e1a24359802100660ee4017803100e20224023805304b2295c025822505ae399c03483ad02e2123448f8177133d01a61fb86ea80a701c40448021008e00ac0038015005e00c436484110dda13842a3847f17b62f6416b837904a900860358007008e01a40a780211e8200bc0158f37089a3d3c7a687811ea50086035801500d227d4160814f00de014c008802b000e00bc01080a51fde03ac112820b0f4a42540478fc880430054029806913ea0b0403782a7036a13bc0088047005600bc01886bf14ae0114056908f03660cb442980c302ca04e4010856b04b228dc1be406b805e01c4035866100d2053c0378081200203ac226866e810300bc038806b002a01a44fa82c1054e053c03780530022020401886bf14ae061c05682252116423c0d9832d213606440824071808e0242035c04700563cfc02980b7009501a60348665000e00cc0048e7e80d300cc00380091d25018608d817c80a72cd400a402b801e00aa025c0070066016a015c02b000e274c01c804b002a0a84017803113d606440cd404b800e00ac01981d500b500ae02780150036014c015801b0e62018400a804b09a2001c0178031119e01a418f850f13fa0ecc4cc823909020d642ce4061800e00cc00a804b09aa134411082d108c6106c2ba86768097001c00a800f0096233c4e98a9b036d012e00780070066012c0078007002a2a6c00d80850071012e02d804f03a9002608d8b9e800f005401780310096001c001800500ee01842648429174e1094038808d0902017c035818b0011023600a8543159d01c600a81e700c3012c0198071007a0182038c09300e1014e02983f70119024e0038077122a0022046d09d00a6085c411408580a60ac45704071810a001c0388091011a012c0198077008a2f840178e150e1e3622046c00700ee011403880030066024c04c808d012902660178225089a026416383a51d1a423a04cc7d11bb1024e025803310d6001c0388077009600cc6ee80931b96046c7004093805e11340258bfd044a) (ReplayFast.packedGroup 6 0xbf402e8cc481070bf4661805d809e0d5c070405580aa01dc3c68cfc80ab013402a80770389015603b857100aa1e3401990e722f2206408d843509d213940d08995033a328a02ac2fd0ae200040448cab011e00cc08d876721ce325c21a801309d2318c05680a119ae03cc2a8404d809a003c026805500ee1e34672405580ee01543c6811b0926326202ac00100ee1e34667404d80ee1e3403b8695009a3302004c0970162012417e800900aa33b40078cca80ab121402e80830002089c02a81170066439c03487a30ae200e421a82c109d207c413f9077023614ac64b408399863304662809310d200cc873808f107615c402c8cbf15d62bbc0528435088a113c22884e907e6332414490b300ce08b411886430c8a023404180df0de60e7c2e585f4801301dc04b82fd01a603540048cf281ab041467e40d3801233ea058c0d5009d025e04b82fd19aa34242498bc6812f000424280b91286025c0694043805a01e41c8894b020e2afc172881d00862ee40d68ba3029a04fc058835f026d01860788061006f004c7b78113006e35fa089cd7d095e044a003c007021b011c792400781e20184003804f1e65001e009833f000e43347994007802e0cfc08684af1aca35dc6be8203000e157c7db821f148a318a086c9150219044e0848fb481e301847b18f81002635d4257817d1e56013c19f8007219a334c0788f8e8217011c08d80ec81eb011c076811b001e3caa076c21d1cc5018603080ed034603d4081c9151e5503d60d1811b122a398a076c1eb009e072c02d40618112018402d40e1804e301206ac0170ac9031e5be828705223e1205dc75b0f1a265463a40b7801e0162053c0a700b102d6009805a814f024484c802a806b09fc1608091006a42541a2826d03e901c61a2803480b3016402fc915003101660db8018806f12bc0844021865a019a00cc0191ea23d4c01b80211d82006c081805f00b23d1a02fc0211d8200dc00c8f511ea6006c05380711bf1008601b80191ea2017c0108f4680e300948a1812280bf00dc7a9805f1ada046c7368aa70e7201e47ae8f551eb63ccc14380c7017608cc2b6884b1999017e07680379e7e3d4c00c80b51ea1006600c8f53023639b403d87b1199a00dc79f844d014a3d7201bcf53023639b403d80371d820064215805e806f02dc79f81d51cda01ec0dc8f570a42129c01b801b00e235b43d78943199a37e45158769006502de05b80e11ea502de00c80711ada129c25c8f5703aa39b403d84a109d202dc7aa801703f100de0388d6d04fe0a342fc8f3280333d1c00c8f3f006e3d6a00cc01903aa3644736405f8f5e017a068c19d087900de7a980710abe00da057c01301a902b60d3817a811702e4022406d8516095a01bcf471ea6046c736802d015e3d448d78c3b002e333476080e901ba3d54222856109d23d4c2af8ccd006e3d5c0388d6d023639b40d7806d1ea101c60858f52806f00dc0858d6c806f12e420b87e70fda1d9c3d18551006e29ea02fcccd1eb63d1c0388f5500be3d44010c1d5014e008473640719ea608cc4338f5c80bf3d4c08580d11e663d4c6668bdf1ada044c7ac820900be37e47ab80f5050e024404780c7015a1d943dc811b045608bc55b808b00e212ec1cb82cb03b9044e20e86951bf1016602c81228207040c33a8f468207029c6fc90fd0205042e08d80131cd903b60ea89c91cd9029e7a980e31eb90166524847500b2029a068cf5302463d4c7ae864f1e8e03447a880e3003221546fc40d181a2107c7a340d180f203442a08f5681a33d747a985710032250c6fc811916b2048408a8f58816b046c7368013015f043c6b640959dd602247a140858e5a0242040c8e501920112036c4af082e200c0424021869637e200acf5100023dc2009c0130722044c4448a9907960a6415183dd157e0fd2009c095178a01b40098021002a004c2678a950a6a2952010c00f0a823d42009c06d0026273405a833d177204f430b4013802a0084040800100262a540d5806d00220cb408580ed01a24474057827f094e01a401987a322f207d45bf84171d85042e19680810002004c54a8045064e222403487a31ede07d413f85c7027a129c12f855d01390206040811d111103b6444838d00da06ac0cb8bb900220ce41fa811f081e042c24b8bcb01d902060108a95010215fc068812704be171c00980450aba2f1419684a7024a3ccc144809d1e750206093825f0aba2f1419e832d012a004c008827f056e020408f8317063616b430084a70ad6259c2cb8659024a01748418044824f04f454a408180da06ac0cb81c910f6004c13f837f00da06ac0cb8bc5008a049c1968f33216a0202093ca95027a185208ec327004102d604a8bc5002606ac036800f1ea2132c05a4095824e1854242871b023a0e1c04a838d11950256093871b0c2a06ac03680950b4204f40cb4095823e129c04a4127890a0c9c08e871a824b460479f40b5816a0adc08fc1ab00da004405783190b8d005638d811d064e212430a85990ad6187431485d10029047643d88890c0216c42e8813d04bd044e0d5806d072202c444486010b6217442e9825f1092171c1b9833d05320fd434d894a821f12bc070410d9e5603860848f5a817702ec0568067068a0382084c55f0139041622580a4809301dc184400180020122080c0011511)))) (q (q (ReplayFast.packedGroup 6 0x3404880a7000a01bc0778dad1b5e19b46d34011801e003402c8089008a00a44ca8d5b002203bc77b4011801e003402c8089008a26540188039019d003e02c8089085611340078011010201140628ef705ce295c00b84e90d66006425784ad0f29006635c827f00621034044820701863c1c23f86831e0a0f8c12c82291341005e02c8089002201140628a57001e10ac0408ef7089a27e43f7907b105e3c1c1538d5b095e028a008c06b0056113402c800f0022005c209822520c61d7c82b84331696010401f820d0ada15ec2f7815b068a00642e288d702b9006685c8b60802f45e40194011889a0372007c44d01ba11342aa8052800f006c0448007002e0034008800f003203fc22689d7197d006600b800d0032003c01280a51f6500962af80dc8037001c00b800d001e103401b8cab089a2dfc06e40078022003c01b8007008a03f402a8ec6800f022467380110032003c206811b1cc6138c0034017808e005c0448026802f004400c80370346011461b83350421004600b800b002200dc00c811b1c9e068c6558d53008a003c072802b1d8e063401c800c803300dc76480890205003e007801b1f1e0244413800f006e3b240448f2b1f2e3d8c7ca801919a61bec017800d08aa0404326856d043e036c560805720fa0f745964019801e00dc764808919ce3caa007c037001e3b0c044810c801f003c0128089007600646fc403b922a0092007c047001d009601b8048803700dc01d801b1e4a0224761401b80760092007c00f006e068c00d804a804b009400cc0370116022400c404b823645a47314025806e0094024c00f03450096044801b1bf200940fd914300ee03d201dc5ab009d00e628880d1186d00de7cc81eb0236013c00c803900b6003c0418bfd006e01845f58d731f1204242af80dd088a00ec6688a83043e012c0428345015100ee03487a30ec607ac0278019044a036405f8aaf079a115c1e182fb0736021c1ad875514b600ea01cc1eb009e012403181eb009e0064024805f010600e403d807300ba0032024c1eb009e0064007804880e7020c01c81eb009e0064007807300f60122039c083007207ac0278019001e046c04984e9015a325c0398e6e812707ac0278019001e0244015804920f6418c21a8555012d020e08d81eb009e006400780131cde017c02d403999be07ac02780190072003c024806180c23d8201cc1eb009e006420680690f462abc01c8061018d00e60f5804f003201a43d18aaf012241ec86882250072020c06e881f088a003401e8c0f06aa167c5098bd6810707ac027801900be01a43d1855f1f4e336c0098aaf019a357a03dc1eb009e006402f80830abe35f403d80690ec607ac027801919b639240758be5012a0032041c093102e0274253805f00f6128c2d0855b012241ec03490d1012e003401e80830129025e40f857119b9025603490d1007a025404b81af1f39025e50981af1c0502560d78b8c810703a4620809a80c70064623805f8056418c03490d10f461d8c031811b0106372c02f8c970016007c0b1808d011e07cc84f821f1cea2a0c1808445001a2e0473e408f865a07b409c8133041a41ac06b408d801607d40ec81f0810701dc561807380ee03ac00680290a2225b42214063823600ac831806921a21d8c29a8c9700be26546e5405f844a2d2c5098c2880931ed403490d100320124006803d002630ec6b78ccf019a23147b386c300bb1444056404980f60064015906300d2434400987b11ade333c11280cd01b223140428f67068a0b041968f6d0e9a0cac07d86c3071a04447b240079ea20164003402780b23cca00ec01d00b9003600e804f001a006200ec08900bd00360008f7f00b2003c02c8207001a025400e806f014e136c679400d803a01640448049003a265400e806f00b202240228063001900767de8ff71b2e0074013806380c6016454c8035806a252a031c0590112124c022402780b202240138ee9095e04247794027803a01e405380e50f6233c200ec01d0b4e023c40380b3127d007602c808915a201f4006c0a702361ec464d4009802a01740138083002a002448a8f5100c601cc7ad803322f2003400e90fd017900763eb8fe0801b3d6c006801d0e56046c04691431cc9023685e90fd11cd018e0048015122a3d440418cc3150a025c87e89b8804f009c0f08027011a2a14041801500b2027c87e806310c1027e00480151ea202340138a850106025c7ad80e718923ce204bcd69021e3cd2046c01500b9009e00a805d0106005400480271ea2330c039c08d198200940fd8073033102360738f5a804f020c013811b042a0d5c6028c9c8107005404180471989020e02e8ce7003101760278018802b0024000801500ba334c0418f6321fa03d2041c0551f01017600a81e88093046c05a40158012012400a804d8112046c02d8391015d00560008207009a05b402e80150ae2027c0158f8302160904276405d800201562068060809b00040b780010112013417c8f60809b0004103811b01da43f40304049811200240608001001202e466e8d0500ea003c67680e50175002600480490002013417e8cdd092602aa026c0770f1a343a024c0770092073c50f8cca8093013c3c68cca80130134004805501060174024804f0ae201dc7ad80330212439c40c84a7086a283c2748b4e80bb) (q (ReplayFast.packedGroup 4 0x872008c075014d003e08d8007043a0162001c0070006003c02c8089002201140048059011203dc02240118026003c008800d002a046c02c8089227a1d4a00ac00d00461efc02c808901ee005403f800b0602058c03683f921220cb40d48084802b2b7c0064011801e10ac004806921a2024484a803322f2004402c84db003e002c0b1808d011e021410f8a83061611141f883f9082a0194029401382e6003e68880cb0026003c0728c76801f003c00a80cb0032341a00dc07900b2081c5d183cf020e203c4a54019872201e402c8089008a081c54c803d079609fc187806705ee0cb41e78ba2802b0164044800f008a00cc40c917921ce046c0088ca5001a01640448571188a13a402d81a11945004602c8035020d003e02c800f101a0052007c04d00b1000e0038059001e00340448019008a00a40018391020e252c16082e300d2434410783450656416447b40038022016410880028033004400180170422016200bc079014d004602c800f001a022403e880d000b029c02240038022000c03e80a6800700cc02c8011044a003c006840d0ec2005c0538085000600140378075065a43ac6cc87511c41005e00b800f001a01640088225081a03640538085068a0014037807516460cb419580ef1a6209cc6d48d45167a36aa00bc011001e) (ReplayFast.packedGroup 3 0x502002c00500220024001800d0ea633ba006c00700b2022427b4005800e016404484f7000e016404480048013000c0088fd100060044006800f0012385400180e31fc1003e001801100263efc007801300060044004800700b202240228079014e1ec46714013800e01640448009008a000c008807d014e004c00a811b179d004e03487a300b202240228a99002609fc42c801a802b000c3d88c98802701644a582c105ca22940388ba2802302dc0034009800e02dc004800700ea003402c80890022032405380c480230024003807500b2000c0448011014e3b6a008c009000e016400680890022031427f811b0722))) (q (ReplayFast.packedGroup 2 0x240028051008a008c3df8003005601a482b87a30ea6002c18080791f96089c04281f102c6023a002c011000a000c7e84005800e0024002801100b22034044804500fa0034053811b00290036003805900120014044880d008a2a6400d827f00410016002800700ea00440048059000602243a98ee7014e) (q (ReplayFast.packedGroup 1 0xe0038059011200240028051008a00f43488011000603e4707800b19ca089400b908d005a00ac04c875f20ae13a45748a748017004400380590112) (ReplayFast.packedGroup 0 0x740008003000e01640448009000a00f408d804300b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36570 : (runProg 6 (evenMask 217) (s36570,get4 s36570 0) p36570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h74 h75 h89 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s36570 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R (R Z7793 u61 61) u125 125),(R u65 Z19 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5547,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R (R Z6492 u61 61) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R Z7111 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1096,Z5776,Z1096,Z1096⟩,⟨Z1869,Z6739,Z1869,Z1869⟩,⟨Z2775,Z7444,Z2775,Z2775⟩⟩,⟨⟨Z374,Z5001,Z374,Z374⟩,⟨(R u32 Z1210 32),Z6000,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,Z6858,Z2001,Z2001⟩,⟨Z3067,(R Z7544 u123 123),Z3067,Z3067⟩⟩,⟨⟨Z634,Z5306,Z634,Z634⟩,⟨Z1480,Z6316,Z1480,Z1480⟩,⟨(R u48 Z2253 48),Z6995,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3432,(R Z7660 u105 105),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R (R Z7814 u61 61) u125 125),(R u65 Z117 65)⟩,⟨Z990,Z5583,Z990,Z990⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6600 u61 61) u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R Z7145 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z286,Z4758,Z286,Z286⟩,⟨Z1128,Z5816,Z1128,Z1128⟩,⟨(R (R Z1920 u97 97) u117 117),Z6789,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2807,(R (R Z7482 u61 61) u125 125),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z497 74),Z5092,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1247 96),Z6050,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,(R (R (R Z6882 u61 61) u122 122) u125 125),Z2024,Z2024⟩,⟨Z3204,(R (R (R Z7565 u61 61) u122 122) u125 125),Z3204,Z3204⟩⟩,⟨⟨Z680,Z5373,Z680,Z680⟩,⟨(R u32 Z1533 32),Z6364,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z7013 u122 122),Z2295,Z2295⟩,⟨Z3495,(R Z7676 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3794,(R (R (R Z7842 u61 61) u123 123) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1021,Z5681,Z1021,Z1021⟩,⟨(R (R Z1815 u97 97) u115 115),Z6656,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2646,(R Z7165 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z320,Z4803,Z320,Z320⟩,⟨Z1148,Z5861,Z1148,Z1148⟩,⟨Z1951,Z6808,Z1951,Z1951⟩,⟨Z2862,(R (R Z7500 u61 61) u125 125),Z2862,Z2862⟩⟩,⟨⟨(R u75 Z545 75),Z5184,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u74 Z1347 74),(R (R Z6098 u61 61) u125 125),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z6936,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7597,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z5405,Z740,Z740⟩,⟨(R u32 Z1576 32),Z6404,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z7032 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3533,Z7742,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z189,Z3847,Z189,Z189⟩,⟨Z1042,Z5751,Z1042,Z1042⟩,⟨Z1845,Z6716,Z1845,Z1845⟩,⟨(R u49 Z2693 49),(R (R Z7410 u61 61) u125 125),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z344,Z4867,Z344,Z344⟩,⟨Z1187,(R (R Z5951 u61 61) u125 125),Z1187,Z1187⟩,⟨Z1973,Z6839,Z1973,Z1973⟩,⟨Z2962,Z7527,Z2962,Z2962⟩⟩,⟨⟨(R Z591 u10 10),Z5260,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1420 32),(R Z6143 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2158 u10 10),(R Z6957 u123 123),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5478,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),(R (R Z6448 u61 61) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z7086,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3620,(R (R (R Z7768 u61 61) u123 123) u125 125),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7798 u105 105),(R u65 Z62 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5559,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z6552,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R Z7116 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1102,Z5785,Z1102,Z1102⟩,⟨Z1874,Z6743,Z1874,Z1874⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7452 u61 61) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z380,Z5053,Z380,Z380⟩,⟨(R u32 Z1218 32),Z6012,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2009,(R Z6863 u105 105),Z2009,Z2009⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7548 u105 105),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z648,Z5318,Z648,Z648⟩,⟨Z1500,Z6332,Z1500,Z1500⟩,⟨(R u48 Z2260 48),(R (R Z7000 u61 61) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R Z7664 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7819 u105 105),(R u65 Z127 65)⟩,⟨Z999,Z5608,Z999,Z999⟩,⟨(R (R Z1763 u97 97) u114 114),Z6612,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R Z7150 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z292,Z4768,Z292,Z292⟩,⟨Z1133,Z5827,Z1133,Z1133⟩,⟨Z1927,Z6793,Z1927,Z1927⟩,⟨Z2822,(R (R (R Z7487 u61 61) u122 122) u125 125),Z2822,Z2822⟩⟩,⟨⟨(R u74 Z501 74),Z5109,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6062,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨Z2028,Z6889,Z2028,Z2028⟩,⟨Z3228,Z7570,Z3228,Z3228⟩⟩,⟨⟨(R Z697 u10 10),Z5378,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z6372,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2317,(R Z7017 u105 105),Z2317,Z2317⟩,⟨Z3501,(R Z7680 u123 123),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3813,(R (R (R Z7850 u61 61) u122 122) u125 125),Z175⟩,⟨Z1025,Z5697,Z1025,Z1025⟩,⟨Z1820,(R (R Z6672 u61 61) u125 125),Z1820,Z1820⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7171 u61 61) u122 122) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4812,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1161,Z5867,Z1161,Z1161⟩,⟨Z1956,Z6813,Z1956,Z1956⟩,⟨Z2867,(R Z7505 u105 105),Z2867,Z2867⟩⟩,⟨⟨(R u75 Z555 75),Z5191,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R (R Z1383 u11 11) u25 25),Z6114,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2070 112),Z6941,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨(R u75 Z761 75),Z5417,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1580 32),Z6416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7068,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3568,(R (R Z7747 u61 61) u125 125),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z193,Z3855,Z193,Z193⟩,⟨(R (R Z1065 u5 5) u17 17),Z5758,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1850,Z6723,Z1850,Z1850⟩,⟨Z2736,Z7417,Z2736,Z2736⟩⟩,⟨⟨Z348,Z4877,Z348,Z348⟩,⟨Z1191,Z5972,Z1191,Z1191⟩,⟨Z1977,Z6843,Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),Z7531,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z599 75),Z5272,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1440 96),Z6154,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z6962,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3378,Z7648,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5486,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z6460,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z7090,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3637,Z7772,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3684,Z7804,(R u74 (R u65 Z66 65) 74)⟩,⟨Z967,Z5564,Z967,Z967⟩,⟨(R (R Z1733 u33 33) u50 50),Z6570,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z7132,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3886,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1114,Z5792,Z1114,Z1114⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6747 u61 61) u125 125),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2787,(R (R Z7460 u61 61) u125 125),Z2787,Z2787⟩⟩,⟨⟨Z400,Z5062,Z400,Z400⟩,⟨(R u96 Z1232 96),(R Z6024 u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,(R (R (R Z6868 u61 61) u105 105) u125 125),Z2016,Z2016⟩,⟨Z3158,(R (R Z7556 u61 61) u125 125),Z3158,Z3158⟩⟩,⟨⟨Z659,Z5332,Z659,Z659⟩,⟨(R u89 Z1509 89),(R Z6342 u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2274 112),Z7004,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3455,(R Z7668 u105 105),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R (R Z7826 u61 61) u105 105) u125 125),Z141⟩,⟨Z1004,Z5651,Z1004,Z1004⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6628 u61 61) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z7154 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z296,Z4775,Z296,Z296⟩,⟨Z1139,Z5836,Z1139,Z1139⟩,⟨Z1932,Z6798,Z1932,Z1932⟩,⟨(R (R Z2835 u115 115) u117 117),Z7492,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z505 74),Z5140,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1325,(R Z6074 u105 105),Z1325,Z1325⟩,⟨(R u48 Z2038 48),(R Z6894 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3236,(R Z7576 u123 123),Z3236,Z3236⟩⟩,⟨⟨Z706,Z5386,Z706,Z706⟩,⟨(R u96 Z1557 96),Z6386,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R (R Z7021 u61 61) u105 105) u125 125),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3514,(R (R Z7684 u61 61) u125 125),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z180,Z3826,Z180,Z180⟩,⟨Z1031,Z5707,Z1031,Z1031⟩,⟨Z1826,(R (R Z6688 u61 61) u125 125),Z1826,Z1826⟩,⟨(R (R Z2675 u114 114) u115 115),Z7401,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z331,Z4818,Z331,Z331⟩,⟨Z1173,Z5872,Z1173,Z1173⟩,⟨Z1962,Z6821,Z1962,Z1962⟩,⟨Z2879,(R Z7509 u122 122),Z2879,Z2879⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5211,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z6122,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2076 112),Z6946,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3331,(R (R Z7611 u61 61) u125 125),Z3331,Z3331⟩⟩,⟨⟨(R u75 Z767 75),Z5427,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1600 96),(R Z6424 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R Z7075 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3591,(R (R (R Z7753 u61 61) u105 105) u125 125),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1071,Z5765,Z1071,Z1071⟩,⟨Z1857,Z6727,Z1857,Z1857⟩,⟨Z2748,Z7425,Z2748,Z2748⟩⟩,⟨⟨Z352,Z4905,Z352,Z352⟩,⟨Z1196,Z5980,Z1196,Z1196⟩,⟨Z1989,Z6848,Z1989,Z1989⟩,⟨Z3018,Z7535,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z619 9),Z5287,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1450 96),(R (R Z6165 u61 61) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6973,Z2203,Z2203⟩,⟨Z3388,Z7652,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5508,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6470,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R (R Z7094 u61 61) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3644,(R Z7776 u105 105),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3704,(R Z7809 u122 122),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z985 u81 81) u115 115),Z5577,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1749,Z6580,Z1749,Z1749⟩,⟨(R u48 Z2465 48),Z7139,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z281,Z4746,Z281,Z281⟩,⟨Z1124,Z5811,Z1124,Z1124⟩,⟨Z1906,Z6783,Z1906,Z1906⟩,⟨Z2795,Z7474,Z2795,Z2795⟩⟩,⟨⟨Z405,Z5078,Z405,Z405⟩,⟨(R u96 Z1241 96),Z6032,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,(R (R Z6877 u61 61) u125 125),Z2020,Z2020⟩,⟨(R Z3180 u61 61),(R (R Z7560 u61 61) u125 125),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z667 u73 73),Z5359,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1523 32),Z6350,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z7009 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3462,(R (R (R Z7672 u61 61) u105 105) u125 125),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3771,(R Z7835 u123 123),Z161⟩,⟨Z1016,Z5668,Z1016,Z1016⟩,⟨Z1798,(R (R Z6648 u105 105) u123 123),Z1798,Z1798⟩,⟨(R u112 Z2487 112),Z7158,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z300,Z4790,Z300,Z300⟩,⟨Z1144,Z5854,Z1144,Z1144⟩,⟨Z1943,Z6802,Z1943,Z1943⟩,⟨Z2840,Z7496,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5154,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6084,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2047 48),(R Z6899 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7591,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z721,Z5391,Z721,Z721⟩,⟨(R u96 Z1561 96),(R (R Z6398 u61 61) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7028 u122 122),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3521,Z7733,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1038,Z5744,Z1038,Z1038⟩,⟨Z1834,(R (R Z6704 u122 122) u123 123),Z1834,Z1834⟩,⟨(R Z2680 u114 114),Z7406,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z336,Z4853,Z336,Z336⟩,⟨Z1180,Z5934,Z1180,Z1180⟩,⟨Z1969,Z6825,Z1969,Z1969⟩,⟨Z2891,Z7523,Z2891,Z2891⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5229,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u75 Z1403 75),Z6134,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u9 Z2096 9),Z6951,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3339,(R (R Z7629 u61 61) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5470,Z777,Z777⟩,⟨(R u96 Z1604 96),Z6436,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R (R Z7081 u61 61) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3616,(R (R Z7762 u61 61) u125 125),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5771,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1865,Z6733,Z1865,Z1865⟩,⟨(R Z2756 u50 50),Z7430,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z357,Z4932,Z357,Z357⟩,⟨Z1200,Z5992,Z1200,Z1200⟩,⟨Z1994,Z6852,Z1994,Z1994⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩,⟨⟨(R u9 Z625 9),Z5298,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1457 96),Z6300,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6977,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3395,Z7656,Z3395,Z3395⟩⟩,⟨⟨Z920,Z5537,Z920,Z920⟩,⟨(R u96 Z1649 96),Z6478,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R Z7106 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3651,Z7782,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R (R Z7795 u61 61) u122 122) u125 125),(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5548,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6536,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z7112,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z261,Z3877,Z261,Z261⟩,⟨Z1098,Z5778,Z1098,Z1098⟩,⟨Z1870,Z6740,Z1870,Z1870⟩,⟨Z2776,Z7447,Z2776,Z2776⟩⟩,⟨⟨Z377,Z5007,Z377,Z377⟩,⟨(R u32 Z1212 32),(R Z6002 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,Z6859,Z2004,Z2004⟩,⟨Z3075,(R (R Z7545 u61 61) u125 125),Z3075,Z3075⟩⟩,⟨⟨(R u9 Z637 9),Z5309,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1489 u25 25) u61 61),(R Z6322 u105 105),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2254 48),Z6996,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,Z7661,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R (R Z7816 u61 61) u122 122) u125 125),(R u65 Z118 65)⟩,⟨Z991,Z5585,Z991,Z991⟩,⟨(R Z1760 u97 97),(R Z6602 u105 105),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2475 112),Z7146,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z287,Z4760,Z287,Z287⟩,⟨Z1129,Z5823,Z1129,Z1129⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6790 u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2809 u51 51),(R Z7483 u122 122),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z5101,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1281 89),Z6052,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2025,(R (R (R Z6883 u61 61) u123 123) u125 125),Z2025,Z2025⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R (R Z7566 u61 61) u123 123) u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R Z692 u10 10),Z5374,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1534 32),Z6366,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,(R Z7014 u123 123),Z2304,Z2304⟩,⟨Z3496,(R (R Z7677 u61 61) u125 125),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,Z3799,(R (R Z7845 u61 61) u125 125),Z172⟩,⟨Z1022,Z5684,Z1022,Z1022⟩,⟨(R (R Z1817 u97 97) u115 115),Z6660,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2647,(R (R Z7166 u61 61) u125 125),Z2647,Z2647⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4804,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1154,Z5862,Z1154,Z1154⟩,⟨Z1953,Z6809,Z1953,Z1953⟩,⟨Z2864,Z7502,Z2864,Z2864⟩⟩,⟨⟨(R u75 Z546 75),Z5185,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u74 Z1350 74),(R (R Z6100 u61 61) u125 125),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),Z6937,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7598 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z747 u11 11),Z5413,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1577 32),Z6410,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z7033 u61 61) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3540,Z7743,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z190,Z3849,Z190,Z190⟩,⟨Z1044,Z5752,Z1044,Z1044⟩,⟨Z1846,Z6719,Z1846,Z1846⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z345,Z4868,Z345,Z345⟩,⟨Z1188,Z5956,Z1188,Z1188⟩,⟨Z1974,Z6840,Z1974,Z1974⟩,⟨Z2965,(R Z7528 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5263,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1426 32),(R Z6144 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),(R (R Z6958 u61 61) u125 125),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3359,(R Z7645 u105 105),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5479,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z6454,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),Z7087,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3632,(R Z7769 u105 105),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3670,(R Z7799 u105 105),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5560,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z6556,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z7117 u61 61) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3883,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1103,Z5786,Z1103,Z1103⟩,⟨Z1879,Z6744,Z1879,Z1879⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7454 u105 105),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z382,Z5055,Z382,Z382⟩,⟨(R u32 Z1219 32),Z6014,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,(R Z6864 u105 105),Z2010,Z2010⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R Z7550 u105 105) u123 123),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z652,Z5319,Z652,Z652⟩,⟨(R u89 Z1503 89),Z6336,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2261 48),Z7001,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R Z7665 u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3761,(R (R (R Z7822 u61 61) u105 105) u125 125),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1001,Z5624,Z1001,Z1001⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z7151 u61 61) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z293,Z4769,Z293,Z293⟩,⟨Z1134,Z5832,Z1134,Z1134⟩,⟨Z1929,Z6794,Z1929,Z1929⟩,⟨Z2823,(R (R (R Z7488 u61 61) u123 123) u125 125),Z2823,Z2823⟩⟩,⟨⟨(R u74 Z502 74),Z5111,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6064,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2029,Z6891,Z2029,Z2029⟩,⟨Z3229,(R Z7571 u105 105),Z3229,Z3229⟩⟩,⟨⟨(R u74 Z702 74),Z5381,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1548 96),(R Z6374 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2318 u61 61),(R Z7018 u105 105),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3505,(R (R Z7681 u61 61) u125 125),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z176,Z3820,(R (R (R Z7851 u61 61) u123 123) u125 125),Z176⟩,⟨Z1027,Z5702,Z1027,Z1027⟩,⟨Z1821,Z6676,Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7172 u61 61) u123 123) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z328,Z4815,Z328,Z328⟩,⟨Z1162,Z5868,Z1162,Z1162⟩,⟨Z1957,(R Z6816 u123 123),Z1957,Z1957⟩,⟨Z2869,Z7506,Z2869,Z2869⟩⟩,⟨⟨(R u75 Z556 75),Z5192,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R Z1385 u11 11),Z6116,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2071 112),Z6942,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩,⟨⟨(R u75 Z762 75),Z5422,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1581 32),Z6418,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z7070,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3572,(R Z7748 u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3856,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5759,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1852,(R Z6724 u105 105),Z1852,Z1852⟩,⟨Z2742,(R Z7421 u123 123),Z2742,Z2742⟩⟩,⟨⟨Z349,Z4900,Z349,Z349⟩,⟨Z1192,Z5977,Z1192,Z1192⟩,⟨Z1978,Z6844,Z1978,Z1978⟩,⟨Z3005,(R Z7532 u105 105),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z605 74),Z5277,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1444 96),Z6156,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6965,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3380,(R Z7649 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z883,Z5487,Z883,Z883⟩,⟨(R u32 Z1642 32),Z6463,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z7091,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3639,(R Z7773 u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3697,(R Z7806 u123 123),(R u65 Z67 65)⟩,⟨Z968,Z5565,Z968,Z968⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z7133,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z275,Z4733,Z275,Z275⟩,⟨Z1119,Z5794,Z1119,Z1119⟩,⟨(R (R Z1897 u5 5) u33 33),Z6779,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2789,(R (R Z7467 u61 61) u125 125),Z2789,Z2789⟩⟩,⟨⟨Z401,Z5065,Z401,Z401⟩,⟨(R u96 Z1235 96),(R (R Z6026 u61 61) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2017,Z6870,Z2017,Z2017⟩,⟨Z3175,Z7557,Z3175,Z3175⟩⟩,⟨⟨Z660,Z5336,Z660,Z660⟩,⟨(R Z1516 u125 125),(R (R Z6345 u61 61) u125 125),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2275 112),Z7005,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3456,(R Z7669 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R (R (R Z7829 u61 61) u105 105) u125 125),Z158⟩,⟨Z1005,Z5652,Z1005,Z1005⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6632 u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z7155 u105 105) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z297,Z4778,Z297,Z297⟩,⟨Z1140,Z5837,Z1140,Z1140⟩,⟨Z1934,(R Z6799 u105 105),Z1934,Z1934⟩,⟨(R (R Z2836 u115 115) u117 117),Z7493,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5142,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z6075 u105 105),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2039 48),Z6895,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7577 u61 61) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u74 Z714 74),Z5387,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z6388,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2343 u105 105),Z7022,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3515,(R (R Z7685 u122 122) u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z181,Z3827,Z181,Z181⟩,⟨Z1035,Z5720,Z1035,Z1035⟩,⟨Z1827,(R Z6692 u122 122),Z1827,Z1827⟩,⟨(R (R Z2676 u114 114) u115 115),Z7402,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z332,Z4820,Z332,Z332⟩,⟨Z1175,Z5879,Z1175,Z1175⟩,⟨Z1963,(R Z6822 u105 105),Z1963,Z1963⟩,⟨Z2887,(R Z7510 u123 123),Z2887,Z2887⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5217,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1397 89),Z6124,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2084,Z6947,Z2084,Z2084⟩,⟨Z3333,(R (R (R Z7617 u61 61) u105 105) u125 125),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z768 75),Z5430,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1601 96),Z6428,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7078,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z5767,Z1076,Z1076⟩,⟨Z1858,(R Z6728 u122 122),Z1858,Z1858⟩,⟨Z2749,(R Z7427 u105 105),Z2749,Z2749⟩⟩,⟨⟨Z353,Z4916,Z353,Z353⟩,⟨Z1197,Z5982,Z1197,Z1197⟩,⟨Z1990,(R Z6849 u105 105),Z1990,Z1990⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7536 u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z5288,Z621,Z621⟩,⟨(R u96 Z1451 96),(R (R Z6168 u61 61) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2206,Z6974,Z2206,Z2206⟩,⟨Z3392,(R Z7653 u105 105),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5514,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z6472,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z7095,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3645,(R Z7777 u105 105),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3706,(R Z7810 u123 123),(R u65 Z71 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5580,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1751,Z6584,Z1751,Z1751⟩,⟨(R u48 Z2471 48),Z7140,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z282,Z4751,Z282,Z282⟩,⟨Z1125,Z5813,Z1125,Z1125⟩,⟨Z1912,Z6784,Z1912,Z1912⟩,⟨Z2796,Z7475,Z2796,Z2796⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5079,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1242 96),Z6042,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,(R Z6878 u122 122),Z2021,Z2021⟩,⟨(R Z3181 u61 61),(R Z7561 u122 122),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z669 u73 73),Z5360,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1530 32),Z6352,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z7010,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3488,Z7673,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3773,(R (R Z7836 u61 61) u125 125),(R (R Z162 u2 2) u3 3)⟩,⟨Z1017,Z5669,Z1017,Z1017⟩,⟨Z1800,(R (R (R Z6649 u61 61) u105 105) u125 125),Z1800,Z1800⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7159,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z308,Z4791,Z308,Z308⟩,⟨Z1145,Z5857,Z1145,Z1145⟩,⟨Z1944,(R Z6804 u123 123),Z1944,Z1944⟩,⟨Z2841,Z7497,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5160,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 Z1338 89),Z6088,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2048 48),(R (R Z6900 u61 61) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7592,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z5393,Z724,Z724⟩,⟨(R u32 Z1573 32),(R (R Z6399 u61 61) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7029 u123 123),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3524,(R Z7734 u105 105),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,⟨Z1039,Z5745,Z1039,Z1039⟩,⟨Z1839,(R (R (R Z6708 u61 61) u122 122) u125 125),Z1839,Z1839⟩,⟨(R u49 Z2682 49),Z7407,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4854,Z340,Z340⟩,⟨Z1181,Z5938,Z1181,Z1181⟩,⟨Z1970,(R Z6826 u122 122),Z1970,Z1970⟩,⟨Z2892,(R Z7524 u105 105),Z2892,Z2892⟩⟩,⟨⟨Z565,Z5230,Z565,Z565⟩,⟨(R u32 Z1414 32),Z6136,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6952 u105 105),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3341,(R (R (R Z7631 u61 61) u122 122) u125 125),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5473,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6440 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7082,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3617,(R Z7764 u123 123),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5772,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1866,Z6734,Z1866,Z1866⟩,⟨(R Z2757 u50 50),(R Z7431 u122 122),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z359,Z4944,Z359,Z359⟩,⟨(R u32 Z1203 32),Z5994,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,(R Z6854 u123 123),Z1995,Z1995⟩,⟨Z3054,Z7541,Z3054,Z3054⟩⟩,⟨⟨Z628,Z5303,Z628,Z628⟩,⟨(R u96 Z1458 96),Z6310,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6978,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3397,(R Z7657 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z921,Z5538,Z921,Z921⟩,⟨(R u96 Z1650 96),Z6480,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z7108,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3654,(R (R Z7786 u61 61) u125 125),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R (R (R Z7796 u61 61) u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5550,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z6540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z7113,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨Z1100,Z5783,Z1100,Z1100⟩,⟨Z1871,(R Z6741 u105 105),Z1871,Z1871⟩,⟨Z2780,Z7448,Z2780,Z2780⟩⟩,⟨⟨Z378,Z5028,Z378,Z378⟩,⟨(R u32 Z1215 32),(R Z6004 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,(R Z6861 u123 123),Z2006,Z2006⟩,⟨Z3077,(R Z7546 u105 105),Z3077,Z3077⟩⟩,⟨⟨Z646,Z5311,Z646,Z646⟩,⟨(R u89 Z1497 89),(R Z6324 u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2255 48),Z6997,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,Z7662,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3758,(R (R (R Z7817 u61 61) u123 123) u125 125),(R u75 (R u65 Z125 65) 75)⟩,⟨Z992,Z5586,Z992,Z992⟩,⟨(R (R Z1761 u97 97) u114 114),Z6606,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z7147,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z288,Z4762,Z288,Z288⟩,⟨Z1130,Z5824,Z1130,Z1130⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6791 u123 123),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2810 u51 51),(R Z7484 u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 Z499 74),Z5106,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u121 (R u89 Z1284 89) 121),Z6054,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨Z2026,Z6886,Z2026,Z2026⟩,⟨(R Z3208 u125 125),Z7568,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z694 u10 10),Z5375,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1535 32),Z6368,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R (R Z7015 u61 61) u125 125),Z2310,Z2310⟩,⟨Z3498,Z7678,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,Z3800,(R (R (R Z7847 u61 61) u122 122) u125 125),Z173⟩,⟨Z1023,Z5686,Z1023,Z1023⟩,⟨Z1818,(R Z6664 u122 122),Z1818,Z1818⟩,⟨Z2648,(R Z7168 u123 123),Z2648,Z2648⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4805,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1159,Z5863,Z1159,Z1159⟩,⟨Z1954,(R Z6811 u105 105),Z1954,Z1954⟩,⟨Z2865,Z7503,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z547 75),Z5186,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1360,Z6110,Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R Z6939 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7599,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z748,Z5414,Z748,Z748⟩,⟨(R u32 Z1578 32),Z6412,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7035 u61 61) u122 122) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3564,Z7744,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z191,Z3852,Z191,Z191⟩,⟨Z1046,Z5753,Z1046,Z1046⟩,⟨Z1847,Z6721,Z1847,Z1847⟩,⟨(R u49 Z2700 49),Z7413,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z346,Z4870,Z346,Z346⟩,⟨Z1189,Z5958,Z1189,Z1189⟩,⟨Z1975,(R Z6841 u105 105),Z1975,Z1975⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7529 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5267,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1431 32),Z6148,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6959,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5480,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z6456,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R Z7088 u105 105),Z2401,Z2401⟩,⟨Z3633,Z7770,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3672,(R (R (R Z7802 u61 61) u105 105) u125 125),(R u65 Z64 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5562,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1712,(R Z6560 u122 122),Z1712,Z1712⟩,⟨(R u112 Z2437 112),Z7129,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3884,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1105,Z5787,Z1105,Z1105⟩,⟨Z1885,(R Z6745 u122 122),Z1885,Z1885⟩,⟨(R (R Z2785 u114 114) u117 117),Z7456,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z386,Z5056,Z386,Z386⟩,⟨(R u32 Z1221 32),Z6016,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,(R Z6865 u105 105),Z2014,Z2014⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R (R Z7551 u61 61) u105 105) u125 125),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z654,Z5330,Z654,Z654⟩,⟨(R u89 Z1504 89),(R Z6338 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2269 112),(R Z7002 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3452,(R (R Z7666 u61 61) u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3762,(R (R Z7824 u105 105) u122 122),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1002,Z5628,Z1002,Z1002⟩,⟨Z1770,(R Z6620 u122 122),Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z7152 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z294,Z4770,Z294,Z294⟩,⟨Z1137,Z5833,Z1137,Z1137⟩,⟨Z1930,Z6796,Z1930,Z1930⟩,⟨Z2833,Z7489,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z503 74),Z5114,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,⟨(R Z3232 u61 61),Z7572,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u74 Z703 74),Z5382,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1549 96),Z6380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,(R (R Z7019 u105 105) u122 122),Z2330,Z2330⟩,⟨Z3506,(R Z7682 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z177,Z3821,(R (R (R (R Z7852 u61 61) u122 122) u123 123) u125 125),Z177⟩,⟨Z1029,Z5704,Z1029,Z1029⟩,⟨Z1822,(R Z6680 u122 122),Z1822,Z1822⟩,⟨(R (R Z2652 u50 50) u51 51),Z7398,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z4816,Z329,Z329⟩,⟨Z1164,Z5870,Z1164,Z1164⟩,⟨Z1958,(R (R Z6817 u61 61) u125 125),Z1958,Z1958⟩,⟨Z2870,Z7507,Z2870,Z2870⟩⟩,⟨⟨(R u75 Z557 75),Z5198,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1388 89),Z6118,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2073 112),(R Z6944 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3326,(R Z7609 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z763 75),Z5423,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1582 32),Z6420,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7072,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3575,(R Z7749 u105 105),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3857,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5760,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1854,Z6725,Z1854,Z1854⟩,⟨Z2743,(R (R Z7422 u61 61) u125 125),Z2743,Z2743⟩⟩,⟨⟨Z350,Z4902,Z350,Z350⟩,⟨Z1193,Z5978,Z1193,Z1193⟩,⟨Z1980,(R Z6846 u123 123),Z1980,Z1980⟩,⟨Z3006,Z7533,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z606 74),Z5280,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1445 96),(R Z6160 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R (R Z6970 u61 61) u125 125),Z2189,Z2189⟩,⟨Z3384,(R Z7650 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,⟨(R u96 Z1643 96),Z6464,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z7092 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3641,(R Z7774 u123 123),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3699,(R (R Z7807 u61 61) u125 125),(R u65 Z68 65)⟩,⟨(R Z983 u81 81),Z5569,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6575 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7136 u61 61) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z276,Z4734,Z276,Z276⟩,⟨Z1121,Z5801,Z1121,Z1121⟩,⟨Z1899,Z6780,Z1899,Z1899⟩,⟨Z2790,(R Z7469 u105 105),Z2790,Z2790⟩⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨(R u96 Z1236 96),(R (R Z6028 u61 61) u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,(R (R Z6873 u61 61) u125 125),Z2018,Z2018⟩,⟨Z3176,(R Z7558 u122 122),Z3176,Z3176⟩⟩,⟨⟨(R Z665 u73 73),Z5337,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z6346 u61 61) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R Z7006 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3458,(R (R Z7670 u105 105) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3767,(R (R (R (R Z7831 u61 61) u105 105) u122 122) u125 125),Z159⟩,⟨Z1014,Z5665,Z1014,Z1014⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6636 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z7156 u105 105) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z298,Z4779,Z298,Z298⟩,⟨Z1142,Z5849,Z1142,Z1142⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R Z2838 u115 115),(R Z7494 u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5143,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1333 u10 10),(R Z6076 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2044 48),Z6896,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3261 u125 125),Z7588,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u74 Z715 74),Z5388,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),(R Z6392 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7026 u61 61) u125 125),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3517,(R (R (R Z7686 u61 61) u122 122) u125 125),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,⟨Z1036,Z5727,Z1036,Z1036⟩,⟨Z1828,(R Z6696 u123 123),Z1828,Z1828⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7404 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z333,Z4825,Z333,Z333⟩,⟨Z1177,Z5906,Z1177,Z1177⟩,⟨Z1967,Z6823,Z1967,Z1967⟩,⟨Z2888,(R (R Z7511 u61 61) u125 125),Z2888,Z2888⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5225,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6130,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u9 Z2087 9),Z6949,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3335,(R (R Z7622 u61 61) u125 125),Z3335,Z3335⟩⟩,⟨⟨(R u75 Z769 75),Z5453,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1602 96),Z6432,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R Z7079 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3614,(R Z7757 u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1089 u81 81),Z5768,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1859,(R Z6729 u123 123),Z1859,Z1859⟩,⟨Z2750,Z7428,Z2750,Z2750⟩⟩,⟨⟨Z354,Z4921,Z354,Z354⟩,⟨Z1198,Z5984,Z1198,Z1198⟩,⟨Z1992,Z6850,Z1992,Z1992⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7538 u61 61) u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z5291,Z622,Z622⟩,⟨(R u96 Z1452 96),Z6294,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),(R Z6975 u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3393,Z7654,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5531,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6475,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z7097,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3647,(R Z7778 u105 105),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3708,(R (R Z7811 u61 61) u125 125),(R u65 Z115 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5581,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1753,Z6588,Z1753,Z1753⟩,⟨(R u112 Z2472 112),Z7141,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z283,Z4752,Z283,Z283⟩,⟨Z1126,Z5814,Z1126,Z1126⟩,⟨(R (R Z1918 u97 97) u117 117),Z6787,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2797,(R (R Z7478 u61 61) u125 125),Z2797,Z2797⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5080,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1244 96),Z6046,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,(R Z6879 u123 123),Z2022,Z2022⟩,⟨(R Z3182 u61 61),(R Z7562 u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z670 u73 73),Z5362,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1531 32),Z6354,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z7011,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3489,Z7674,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3774,(R (R Z7839 u61 61) u125 125),(R (R Z163 u2 2) u3 3)⟩,⟨Z1018,Z5671,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6650 u61 61) u105 105) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2628,(R (R Z7162 u61 61) u125 125),Z2628,Z2628⟩⟩,⟨⟨Z309,Z4796,Z309,Z309⟩,⟨Z1146,Z5859,Z1146,Z1146⟩,⟨Z1948,(R (R Z6805 u61 61) u125 125),Z1948,Z1948⟩,⟨Z2847,(R Z7498 u122 122),Z2847,Z2847⟩⟩,⟨⟨(R u75 Z543 75),Z5164,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6092 u122 122),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2050 48),Z6932,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7593,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z5394,Z738,Z738⟩,⟨(R u32 Z1574 32),(R (R Z6400 u61 61) u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2348,(R (R Z7030 u61 61) u125 125),Z2348,Z2348⟩,⟨Z3525,(R (R Z7740 u61 61) u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨Z1040,Z5746,Z1040,Z1040⟩,⟨Z1843,(R (R (R Z6712 u61 61) u123 123) u125 125),Z1843,Z1843⟩,⟨(R u49 Z2687 49),(R Z7408 u122 122),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z341,Z4860,Z341,Z341⟩,⟨Z1185,(R Z5942 u122 122),Z1185,Z1185⟩,⟨Z1971,(R Z6827 u123 123),Z1971,Z1971⟩,⟨Z2958,Z7525,Z2958,Z2958⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5253,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1418 32),Z6140,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,Z6955,Z2136,Z2136⟩,⟨Z3351,(R (R (R Z7632 u61 61) u123 123) u125 125),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5475,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),(R (R Z6446 u61 61) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7083,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3618,(R (R Z7765 u61 61) u125 125),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5773,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1867,Z6736,Z1867,Z1867⟩,⟨(R Z2759 u50 50),(R Z7432 u123 123),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z360,Z4960,Z360,Z360⟩,⟨(R u32 Z1206 32),Z5996,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,(R (R Z6855 u61 61) u125 125),Z1996,Z1996⟩,⟨Z3055,Z7542,Z3055,Z3055⟩⟩,⟨⟨(R u9 Z630 9),Z5304,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1463,Z6312,Z1463,Z1463⟩,⟨(R u48 Z2248 48),(R Z6979 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3399,(R Z7658 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z923,Z5541,Z923,Z923⟩,⟨(R u96 Z1651 96),(R (R Z6489 u61 61) u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z7109,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3656,Z7787,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3665,(R Z7797 u105 105),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z936,Z5558,Z936,Z936⟩,⟨(R u96 Z1656 96),Z6548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z7114,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z263,Z3879,Z263,Z263⟩,⟨Z1101,Z5784,Z1101,Z1101⟩,⟨Z1873,Z6742,Z1873,Z1873⟩,⟨(R (R Z2781 u114 114) u117 117),Z7449,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z379,Z5030,Z379,Z379⟩,⟨(R u32 Z1216 32),Z6008,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,(R (R Z6862 u61 61) u125 125),Z2007,Z2007⟩,⟨Z3078,(R Z7547 u105 105),Z3078,Z3078⟩⟩,⟨⟨Z647,Z5312,Z647,Z647⟩,⟨(R u89 Z1498 89),Z6328,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2259 48),(R Z6999 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3436,Z7663,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7818 u105 105),(R u65 Z126 65)⟩,⟨Z993,Z5597,Z993,Z993⟩,⟨(R (R Z1762 u97 97) u114 114),Z6608,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7148,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z289,Z4767,Z289,Z289⟩,⟨Z1131,Z5825,Z1131,Z1131⟩,⟨Z1924,(R (R Z6792 u61 61) u125 125),Z1924,Z1924⟩,⟨Z2821,(R (R Z7485 u61 61) u125 125),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z500 74),Z5107,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6056,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨Z2027,Z6887,Z2027,Z2027⟩,⟨Z3211,Z7569,Z3211,Z3211⟩⟩,⟨⟨Z695,Z5376,Z695,Z695⟩,⟨(R u96 Z1546 96),Z6370,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R Z7016 u105 105),Z2313,Z2313⟩,⟨Z3500,(R Z7679 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3810,(R (R (R Z7848 u61 61) u123 123) u125 125),Z174⟩,⟨Z1024,Z5692,Z1024,Z1024⟩,⟨Z1819,(R Z6668 u123 123),Z1819,Z1819⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7169 u61 61) u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4807,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1160,Z5865,Z1160,Z1160⟩,⟨Z1955,Z6812,Z1955,Z1955⟩,⟨Z2866,Z7504,Z2866,Z2866⟩⟩,⟨⟨(R u75 Z548 75),Z5189,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1381 u11 11) u25 25),Z6112,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2067 112),Z6940,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7604 u61 61) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z749 u11 11),Z5416,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1579 32),Z6414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7036 u61 61) u123 123) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3566,(R Z7746 u123 123),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z192,Z3854,Z192,Z192⟩,⟨(R Z1064 u17 17),Z5757,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1848,Z6722,Z1848,Z1848⟩,⟨Z2734,Z7414,Z2734,Z2734⟩⟩,⟨⟨Z347,Z4875,Z347,Z347⟩,⟨Z1190,Z5970,Z1190,Z1190⟩,⟨Z1976,Z6842,Z1976,Z1976⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7530 u61 61) u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5269,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1432 32),Z6152,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2177 74),Z6961,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5484,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z6458,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z7089,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3635,Z7771,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,Z7803,(R u65 Z65 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5563,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1723,(R (R Z6568 u61 61) u125 125),Z1723,Z1723⟩,⟨Z2453,(R Z7130 u105 105),Z2453,Z2453⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3885,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1112,Z5788,Z1112,Z1112⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6746 u123 123),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),Z7457,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z392,Z5058,Z392,Z392⟩,⟨(R u96 Z1229 96),(R Z6020 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,(R (R Z6867 u105 105) u123 123),Z2015,Z2015⟩,⟨(R Z3103 u123 123),(R Z7555 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z658,Z5331,Z658,Z658⟩,⟨Z1506,(R Z6340 u122 122),Z1506,Z1506⟩,⟨(R u112 Z2273 112),Z7003,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3454,(R Z7667 u105 105),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R Z7825 u105 105) u123 123),(R u65 Z130 65)⟩,⟨Z1003,Z5649,Z1003,Z1003⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6624 u123 123),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7153 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z295,Z4774,Z295,Z295⟩,⟨Z1138,Z5834,Z1138,Z1138⟩,⟨Z1931,Z6797,Z1931,Z1931⟩,⟨(R (R Z2834 u115 115) u117 117),Z7491,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z504 74),Z5137,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1322,Z6068,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z6893,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3235 u61 61),(R Z7575 u122 122),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u74 Z704 74),Z5385,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1556 96),Z6384,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R (R Z7020 u105 105) u123 123),Z2336,Z2336⟩,⟨Z3512,(R Z7683 u123 123),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,⟨Z1030,Z5706,Z1030,Z1030⟩,⟨Z1824,(R Z6684 u123 123),Z1824,Z1824⟩,⟨Z2673,Z7399,Z2673,Z2673⟩⟩,⟨⟨Z330,Z4817,Z330,Z330⟩,⟨Z1167,Z5871,Z1167,Z1167⟩,⟨Z1960,Z6819,Z1960,Z1960⟩,⟨Z2878,Z7508,Z2878,Z2878⟩⟩,⟨⟨(R u75 Z558 75),Z5203,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6120,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2074 112),(R (R Z6945 u61 61) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3328,(R Z7610 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z765,Z5425,Z765,Z765⟩,⟨(R u96 Z1599 96),(R Z6422 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7073,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3589,(R Z7750 u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1070,Z5764,Z1070,Z1070⟩,⟨Z1856,Z6726,Z1856,Z1856⟩,⟨Z2744,Z7424,Z2744,Z2744⟩⟩,⟨⟨Z351,Z4903,Z351,Z351⟩,⟨Z1195,Z5979,Z1195,Z1195⟩,⟨Z1988,(R (R Z6847 u61 61) u125 125),Z1988,Z1988⟩,⟨Z3009,Z7534,Z3009,Z3009⟩⟩,⟨⟨Z618,Z5284,Z618,Z618⟩,⟨(R u96 Z1446 96),(R Z6164 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6972,Z2200,Z2200⟩,⟨Z3385,(R (R Z7651 u61 61) u125 125),Z3385,Z3385⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5507,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),(R Z6467 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z7093 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3642,(R (R Z7775 u61 61) u125 125),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3703,Z7808,(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z984 u81 81) u115 115),Z5570,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6576 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7138 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z277,Z4745,Z277,Z277⟩,⟨Z1122,Z5808,Z1122,Z1122⟩,⟨Z1901,Z6781,Z1901,Z1901⟩,⟨Z2791,(R (R (R Z7473 u61 61) u105 105) u125 125),Z2791,Z2791⟩⟩,⟨⟨Z404,Z5072,Z404,Z404⟩,⟨(R u96 Z1238 96),Z6030,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,(R Z6876 u123 123),Z2019,Z2019⟩,⟨(R Z3179 u61 61),(R Z7559 u123 123),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨(R Z666 u73 73),Z5353,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1522 32),(R (R Z6348 u61 61) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R (R Z7008 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3460,(R (R Z7671 u105 105) u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3769,(R (R (R (R Z7832 u61 61) u105 105) u123 123) u125 125),Z160⟩,⟨Z1015,Z5666,Z1015,Z1015⟩,⟨Z1796,(R Z6640 u105 105),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R (R Z7157 u61 61) u105 105) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z299,Z4784,Z299,Z299⟩,⟨Z1143,Z5852,Z1143,Z1143⟩,⟨Z1942,Z6801,Z1942,Z1942⟩,⟨(R (R Z2839 u115 115) u117 117),Z7495,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5147,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1335 89),Z6080,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2045 48),Z6897,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3264,Z7589,Z3264,Z3264⟩⟩,⟨⟨(R u74 Z716 74),Z5389,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),(R (R Z6397 u61 61) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2345 u125 125),Z7027,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R (R (R Z7687 u61 61) u123 123) u125 125),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,⟨Z1037,Z5743,Z1037,Z1037⟩,⟨Z1833,(R (R Z6700 u61 61) u125 125),Z1833,Z1833⟩,⟨(R (R Z2678 u114 114) u115 115),Z7405,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z334,Z4848,Z334,Z334⟩,⟨Z1178,Z5930,Z1178,Z1178⟩,⟨Z1968,Z6824,Z1968,Z1968⟩,⟨Z2890,Z7522,Z2890,Z2890⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5227,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6132,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u9 Z2090 9),Z6950,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3337,(R (R Z7626 u61 61) u125 125),Z3337,Z3337⟩⟩,⟨⟨Z774,Z5464,Z774,Z774⟩,⟨(R u96 Z1603 96),Z6434,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R Z7080 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3615,(R (R Z7758 u61 61) u125 125),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5770,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1860,(R (R Z6730 u61 61) u125 125),Z1860,Z1860⟩,⟨Z2754,Z7429,Z2754,Z2754⟩⟩,⟨⟨Z356,Z4931,Z356,Z356⟩,⟨Z1199,Z5990,Z1199,Z1199⟩,⟨Z1993,Z6851,Z1993,Z1993⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7539 u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u9 Z624 9),Z5293,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1456 96),Z6298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2233 75),Z6976,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3394,Z7655,Z3394,Z3394⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5534,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z6476,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z7101,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3649,(R (R (R Z7781 u61 61) u105 105) u125 125),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3710,(R Z7813 u123 123),(R u75 (R u65 Z116 65) 75)⟩,⟨Z989,Z5582,Z989,Z989⟩,⟨Z1756,(R Z6592 u122 122),Z1756,Z1756⟩,⟨(R u112 Z2473 112),(R (R Z7144 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z285,Z4754,Z285,Z285⟩,⟨Z1127,Z5815,Z1127,Z1127⟩,⟨(R Z1919 u97 97),Z6788,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2801,(R Z7481 u123 123),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z496 74),Z5083,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1245 96),Z6048,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,(R (R Z6880 u61 61) u125 125),Z2023,Z2023⟩,⟨Z3184,(R (R Z7563 u61 61) u125 125),Z3184,Z3184⟩⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R u32 Z1532 32),Z6356,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z7012,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3491,(R Z7675 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3793,(R (R (R Z7841 u61 61) u122 122) u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z1019,Z5679,Z1019,Z1019⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R (R Z6652 u61 61) u105 105) u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2645,Z7163,Z2645,Z2645⟩⟩,⟨⟨Z310,Z4799,Z310,Z310⟩,⟨Z1147,Z5860,Z1147,Z1147⟩,⟨Z1950,Z6806,Z1950,Z1950⟩,⟨Z2861,(R Z7499 u123 123),Z2861,Z2861⟩⟩,⟨⟨(R u75 Z544 75),Z5183,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6096 u123 123),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2058 112),Z6934,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7596 u61 61) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z5404,Z739,Z739⟩,⟨(R u32 Z1575 32),Z6402,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R Z7031 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3528,(R Z7741 u105 105),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z188,Z3842,Z188,Z188⟩,⟨Z1041,Z5749,Z1041,Z1041⟩,⟨Z1844,Z6713,Z1844,Z1844⟩,⟨(R u49 Z2688 49),(R Z7409 u123 123),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z342,Z4865,Z342,Z342⟩,⟨Z1186,(R (R Z5950 u61 61) u125 125),Z1186,Z1186⟩,⟨Z1972,(R (R Z6828 u61 61) u125 125),Z1972,Z1972⟩,⟨Z2959,Z7526,Z2959,Z2959⟩⟩,⟨⟨(R Z590 u11 11),Z5257,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1419 32),(R Z6142 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,(R Z6956 u122 122),Z2144,Z2144⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5477,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),(R (R Z6447 u61 61) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z7085,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3619,(R (R (R Z7767 u61 61) u122 122) u125 125),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1095,Z5775,Z1095,Z1095⟩,⟨Z1868,Z6738,Z1868,Z1868⟩,⟨Z2774,(R (R Z7433 u61 61) u125 125),Z2774,Z2774⟩⟩,⟨⟨Z372,Z4971,Z372,Z372⟩,⟨(R u32 Z1209 32),Z5998,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1997,(R Z6856 u105 105),Z1997,Z1997⟩,⟨Z3066,(R Z7543 u122 122),Z3066,Z3066⟩⟩,⟨⟨(R u9 Z631 9),Z5305,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1466,Z6314,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R (R Z6981 u61 61) u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3403,(R (R Z7659 u61 61) u125 125),Z3403,Z3403⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5543,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R (R Z6490 u61 61) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z7110,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3658,(R (R Z7790 u61 61) u125 125),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36570 ok36570)
