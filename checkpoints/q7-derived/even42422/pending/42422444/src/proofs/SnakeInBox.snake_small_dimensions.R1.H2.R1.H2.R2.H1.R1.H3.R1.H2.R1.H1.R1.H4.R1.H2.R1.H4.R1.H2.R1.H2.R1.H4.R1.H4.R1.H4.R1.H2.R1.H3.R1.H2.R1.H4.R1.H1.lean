import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s37560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 747675612864626700) (lf 90117)) (node (lf 31338833174565) (lf 981879287706239020) (lf 891806191687614506) (lf 31338833174565)) (node (lf 1564861) (lf 9297996775047603634216) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1157560353560641548) (lf 8523604047) (lf 8523604047))) (node (node (lf 13624500363) (lf 3522875) (lf 1071933684510982156) (lf 13624500363)) (node (lf 11142328850567662002218) (lf 1135019267223158860) (lf 130849266565224) (lf 11142328850567662002218)) (node (lf 1053962173263995018) (lf 8043618181331607306286) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 66528037642281) (lf 90166933094433) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3441009) (lf 1108000966584483922) (lf 5570207763)) (node (lf 64324987412501) (lf 7600833256674315042832) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 9371927874227233570870) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 1157562555134066738) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312397) (lf 927831143637172248) (lf 7748398213060121411620) (lf 10537312397)) (node (lf 94905178124558541550665770) (lf 8043555121041219354652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 9372062995410194464846) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 738668413341433864) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1105927) (lf 3375389) (lf 7305577262904345001996) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1135002774548742190) (lf 891810590002561074) (lf 6789194545579406164104)) (node (lf 14295867593) (lf 9371927866530652176424) (lf 14295867593) (lf 14295867593)) (node (lf 778321) (lf 141299190710322) (lf 778321) (lf 778321))) (node (node (lf 112711552835723) (lf 3424585) (lf 765702106136264740) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 1080981569252753494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 9371909855430677545006) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1157522971909570598) (lf 8389501005) (lf 8389501005))) (node (node (lf 116558702772373) (lf 3187075) (lf 6125057704176870785044) (lf 116558702772373)) (node (lf 9002857885867424759972) (lf 9371864802941729341456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 9298086856935755857978) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 945866983227408458) (lf 2023543) (lf 2023543))) (node (node (lf 14966579343) (lf 918823944650850332) (lf 9076689887159191650340) (lf 14966579343)) (node (lf 8389107771) (lf 7822338307344378200092) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 9372026973210245202010) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609606975676) (lf 9076464691784659927048) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 8781388846397831544844) (lf 22541666230281)) (node (lf 129205167038635) (lf 927841589735833654) (lf 1107983372787744818) (lf 129205167038635)) (node (lf 1035945575865450695) (lf 7822230229749414133804) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 141303217242222) (lf 1810593) (lf 1810593))) (node (node (lf 113811198713999) (lf 3457359) (lf 1107976777328672806) (lf 113811198713999)) (node (lf 11879702701) (lf 6198790635077291409424) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 7822338320538517733428) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735727) (lf 891806195512819754) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959279750) (lf 3473791) (lf 9002776801278559600660) (lf 117659959279750)) (node (lf 135801968418983) (lf 6420178589958019465240) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 8855365006862502707272) (lf 16443416725) (lf 16443416725)) (node (lf 9372063017957968232630) (lf 1157559258746617938) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078370853) (lf 927831144039825438) (lf 1071946878650515492) (lf 29140078370853)) (node (lf 16980091037) (lf 7379472335485979164702) (lf 16980091037) (lf 16980091037)) (node (lf 16846119115) (lf 747672307484598280) (lf 16846119115) (lf 16846119115)) (node (lf 140204578824383) (lf 747672311913824264) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 900812294115631238) (lf 3506477) (lf 801717706734059532) (lf 900812294115631238)) (node (lf 90673421238059478307602444) (lf 1135009371618508858) (lf 945866979402203210) (lf 90673421238059478307602444)) (node (lf 972891882211819656) (lf 8043708252224643252268) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 860197) (lf 88520618999828) (lf 860197) (lf 860197))) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 1071954577379409970) (lf 82209907429036952849055752)) (node (lf 1378131176279400466) (lf 8043483056850111528976) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 7583965263) (lf 9297996782744185028662) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 1157533967831318578) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550643851) (lf 963859940119330832) (lf 9076743921558627172372) (lf 12550643851)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 9372062994310682837068) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 141304022384748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1324083581899038726) (lf 954855490918711336) (lf 9076743931454231822374) (lf 1324083581899038726)) (node (lf 17114325179) (lf 6862963506918730334248) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 738678858970333196) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 891787500258377736) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 909805199450259468) (lf 155659)) (node (lf 31338833174537) (lf 1144008874291871788) (lf 909820590465564714) (lf 31338833174537)) (node (lf 2105535) (lf 9371846801737359360040) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 81373390970900) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143932939) (lf 3440961) (lf 9076870017950147264524) (lf 42333143932939)) (node (lf 97318524477583) (lf 981897979403911246) (lf 1108016358136594536) (lf 97318524477583)) (node (lf 51132458688525) (lf 9371783754641110941742) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 90167201529889) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 3539313) (lf 134149948997736) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 7895990169053459496976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1522266157846528083) (lf 9298276005921082507318) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 945864784204152902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345229) (lf 1080953530968047640) (lf 9076563786369625047076) (lf 14832345229)) (node (lf 12819325099) (lf 9371729701549977747484) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 9372026969911710318676) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501002938) (lf 78074453262344) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 666609717912698892) (lf 9597689991)) (node (lf 828759099802173576) (lf 900818892459933748) (lf 7748542335944778924082) (lf 828759099802173576)) (node (lf 1736908) (lf 9372080988917983051816) (lf 1736908) (lf 1736908)) (node (lf 761889) (lf 141300801323082) (lf 761889) (lf 761889))) (node (node (lf 112711552966797) (lf 3162443) (lf 945846091231412260) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 1080983768276009050) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330887) (lf 9298239972726016966702) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788193594314162220) (lf 1157536166049300518) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 12282224793) (lf 3277179) (lf 7453223277486374420500) (lf 12282224793)) (node (lf 9002857885867424645268) (lf 9372080975723843518480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368595) (lf 9150548933142830039098) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 111061479817290) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270365) (lf 981874339434151964) (lf 9002920925262728740900) (lf 270365)) (node (lf 4094009373) (lf 8043708243428550230044) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185298) (lf 9298276037806919712880) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2089087) (lf 7305649318299359805448) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869319544422404) (lf 3424553) (lf 7453232280287582666764) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 1080963977066709046) (lf 9076897060438632464434) (lf 8633859947400709554314)) (node (lf 1035945575865442438) (lf 6863008545114027376684) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105553) (lf 135250735906934) (lf 2105553) (lf 2105553))) (node (node (lf 113811198828687) (lf 3227987) (lf 909820592747266090) (lf 113811198828687)) (node (lf 11879686313) (lf 6862873421732043227152) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 7822347327737772490804) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 1157540564364312618) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028833030774792) (lf 734172510832263184) (lf 801722104780570644) (lf 10330573028833030774792)) (node (lf 16577388711) (lf 8855148807692109463576) (lf 16577388711) (lf 16577388711)) (node (lf 52232641470535) (lf 9371909869724328706120) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7248609313) (lf 2039929) (lf 2039929))) (node (node (lf 3557072901) (lf 1080953531370700830) (lf 9003083054849314373668) (lf 3557072901)) (node (lf 4228341807) (lf 8855211861385427648542) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 74773770280968) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 6567806576947399835656) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2885787659) (lf 3227955) (lf 891789699281633292) (lf 2885787659)) (node (lf 97318390243469) (lf 963880282359513160) (lf 1098989367538286666) (lf 97318390243469)) (node (lf 1486230763086635018) (lf 9371900847131911159852) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577847527) (lf 1098966829697499156) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3473761) (lf 945864782929084486) (lf 97316511015049)) (node (lf 837769598330101922) (lf 6420178585559972954128) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 7583965257) (lf 9371846809433940754486) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 1157540564901183538) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698143883) (lf 1134996725959720976) (lf 1107966880113328148) (lf 14698143883)) (node (lf 16711622839) (lf 9150296715071022415900) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 8043744299713359953998) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 1157560360539963508) (lf 2056315) (lf 2056315))) (node (node (lf 96218610196615) (lf 1116985077504344104) (lf 1098969576329019430) (lf 96218610196615)) (node (lf 12819226783) (lf 9371720700947792756776) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 801729253753634828) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 945830695518486536) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 1071934786035892236) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 900815593925050414) (lf 1098971775352242218) (lf 89462576903014139050622984)) (node (lf 2105533) (lf 9371864816135868874792) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 90169483993124) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3547567) (lf 945837295138390036) (lf 42334217805837)) (node (lf 131403384971431) (lf 1144027565989544014) (lf 9224480056511715786868) (lf 131403384971431)) (node (lf 14027432139) (lf 9298077843139431333934) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 1098968479837356068) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801122309) (lf 3309943) (lf 134149948997740) (lf 46732801122309)) (node (lf 134702322573461) (lf 9371756716550672252944) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410953392339) (lf 7822338323837052616762) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 108858899480609) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288081174635479071) (lf 734173611149213724) (lf 7748434241857140441124) (lf 1288081174635479071)) (node (lf 138001260109995) (lf 9371756723147742019612) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885015) (lf 9371927891819419615318) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 6051198663690790535176) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3440927) (lf 9224038646573628030988) (lf 1171591)) (node (lf 10994520702001000833034) (lf 963869287243235380) (lf 945853785531105330) (lf 10994520702001000833034)) (node (lf 1468216364308684806) (lf 7600842279266732589100) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827037) (lf 10805690472) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453707914) (lf 3293515) (lf 1098968478562287652) (lf 918828892453707914)) (node (lf 3288719377) (lf 1117024659922944112) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 9150404814656219037748) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 141298385092646) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429905049) (lf 3441021) (lf 8781388850795878055956) (lf 14429905049)) (node (lf 65424633258023) (lf 6862891440528599253016) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 9150566947541339553850) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 1157562556744679498) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319069) (lf 1144003926019784732) (lf 945846088949710884) (lf 1319069)) (node (lf 12685107373) (lf 9372026939125384740892) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 17247862817) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634747998) (lf 738665112927502344) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110511187370119) (lf 3162411) (lf 7305676342096147333132) (lf 110511187370119)) (node (lf 26941055131685) (lf 900822190994817082) (lf 108858899759174) (lf 26941055131685)) (node (lf 12101532535098593320968) (lf 7896044227642150830124) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990887) (lf 747686058761961492) (lf 1990887) (lf 1990887))) (node (node (lf 7600842271574581174410) (lf 3391829) (lf 1071950179332898858) (lf 7600842271574581174410)) (node (lf 16174686377) (lf 6198808649475800924176) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 8043735278220454035508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 93465736462369) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14563877013) (lf 783715955024183312) (lf 9002902902068126203924) (lf 14563877013)) (node (lf 3825655849) (lf 7895981166252251250712) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856315822162) (lf 9372081006510169096264) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 141303216980072) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 94569275629730) (lf 774711505823563816) (lf 765703203097755686) (lf 94569275629730)) (node (lf 4228309023) (lf 7379508364282998194206) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1098966828892192776) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 801715507442368520) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1155211) (lf 3391797) (lf 8781559983183671934988) (lf 1155211)) (node (lf 792728653582860428) (lf 1135017068199903304) (lf 1107996566927278154) (lf 792728653582860428)) (node (lf 129206509478091) (lf 9372080991117006307372) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781927) (lf 747687708901818404) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559501) (lf 3178861) (lf 1107994369514717254) (lf 114910844559501)) (node (lf 1089973376620322978) (lf 7822131135164449013776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027448521) (lf 9150512902146787754038) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 97867340283954) (lf 16846348531) (lf 16846348531))) (node (node (lf 119859250970780) (lf 756694357796782104) (lf 6567788577942053109796) (lf 119859250970780)) (node (lf 12416524441) (lf 7527028272577902870556) (lf 12416524441) (lf 12416524441)) (node (lf 16577716439) (lf 9371909873022863589454) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 6051162634893771505672) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875364007) (lf 810742501865848876) (lf 7305712387385840779306) (lf 127005875364007)) (node (lf 516153) (lf 9371756729744811786280) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 945832893064945676) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 1071931485487693832) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483101701) (lf 3408153) (lf 6051198665889813790732) (lf 2483101701)) (node (lf 101716168335525) (lf 963865988708352046) (lf 9076897056040585953322) (lf 101716168335525)) (node (lf 1450145) (lf 9371873823335123632168) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 93469294051370) (lf 17114587295) (lf 17114587295))) (node (node (lf 86321394720907) (lf 3260743) (lf 1098959682469265428) (lf 86321394720907)) (node (lf 131404458746023) (lf 1117009266760155220) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849485) (lf 9150512897748741242926) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1157560355171254308) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525703317) (lf 3449251) (lf 1108016359747272814) (lf 117108525703317)) (node (lf 134702859460773) (lf 7896044212248988041232) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055269994707) (lf 9371864826031473524794) (lf 133055269994707) (lf 133055269994707)) (node (lf 1135043461982863540) (lf 1157559257941311558) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1826975) (lf 810737553593761820) (lf 9076599815166644076580) (lf 1826975)) (node (lf 1548349) (lf 7896044218846057807900) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9372062999808240975958) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 7748299118475156291592) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1630343) (lf 3178789) (lf 7453223273088327909388) (lf 1630343)) (node (lf 1342104577880973322) (lf 1135006073083625524) (lf 1107983372787712050) (lf 1342104577880973322)) (node (lf 127007486189767) (lf 9371729710346070769708) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 17248141420) (lf 1826977) (lf 1826977))) (node (node (lf 113809185431691) (lf 3490125) (lf 91268995416102) (lf 113809185431691)) (node (lf 7583703085) (lf 1144050655733727352) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 8043618184630142189620) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 1157559255793827878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100066162573446) (lf 3359103) (lf 747678908983590932) (lf 100066162573446)) (node (lf 11437512784544570728486) (lf 7895909108658213191704) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564368533) (lf 9372026955618059157562) (lf 14564368533) (lf 14564368533)) (node (lf 140204310192311) (lf 115459526328402) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 810737553727979550) (lf 90167202086948) (lf 1368227)) (node (lf 12685058205) (lf 6862945487022662680606) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 725160912994074632) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 6567788562548890320904) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110512261177481) (lf 3309867) (lf 7305712370893166362636) (lf 110512261177481)) (node (lf 59927477723179) (lf 963872585778118714) (lf 1071965570348187718) (lf 59927477723179)) (node (lf 114912455614601) (lf 8043699245025388494892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 1157536164841340948) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398537) (lf 3473751) (lf 909824990793777202) (lf 44533509398537)) (node (lf 32439284441139) (lf 7526974222785304559632) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 9371927873127721943092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184944) (lf 1157559256062263338) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7969822190145161560200) (lf 900809545336029200) (lf 8781559987581718446100) (lf 7969822190145161560200)) (node (lf 3825639449) (lf 9372080980121890029592) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 9371900864724097204300) (lf 14564384979) (lf 14564384979)) (node (lf 136905775554745) (lf 141304022384744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30239724216359) (lf 837761900606865448) (lf 9076599816266155704358) (lf 30239724216359)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 88520216641548) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 9076599799773481287688) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11476787339) (lf 3424567) (lf 76973062553612) (lf 11476787339)) (node (lf 1433647) (lf 963882481382768716) (lf 1108000964973756498) (lf 1433647)) (node (lf 129206509461643) (lf 8855256906177794457646) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584161865) (lf 801730904430362660) (lf 7584161865) (lf 7584161865))) (node (node (lf 7674638256168252850316) (lf 3309935) (lf 115458251227218) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 9297870661063897497616) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 9298122883533751631926) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 1157559256599134258) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478020867438799912972) (lf 819744752580083736) (lf 9002758795676143108132) (lf 10478020867438799912972)) (node (lf 1531963) (lf 7527046286976412385308) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 9371927887421373104206) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140411) (lf 630578721601978376) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8486322021408760414342) (lf 918828892922937388) (lf 801734199408476202) (lf 8486322021408760414342)) (node (lf 499745) (lf 9371765736944066543656) (lf 499745) (lf 499745)) (node (lf 6376087583) (lf 76973061971980) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 1107960283043561480) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 765690011374141452) (lf 155653)) (node (lf 22542605918217) (lf 1080958479508570156) (lf 891806191956049962) (lf 22542605918217)) (node (lf 1564857) (lf 9371783751342576058408) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1157562552583929868) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155085) (lf 3350935) (lf 1098955282677858316) (lf 1155085)) (node (lf 11142328850567662002214) (lf 1144026466477916236) (lf 134148204101736) (lf 11142328850567662002214)) (node (lf 1053962173398212746) (lf 8855274920576303972398) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129453998121) (lf 90170758856740) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5570453523) (lf 3457393) (lf 1126015365093998674) (lf 5570453523)) (node (lf 64324987297813) (lf 7895981161854204739600) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 9150666024534118629430) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131061) (lf 909835981346619425) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861589) (lf 954852741401444376) (lf 765702103586127908) (lf 12684861589)) (node (lf 11585104751533025091634) (lf 9371720694350722990108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901717) (lf 9372081009808703979598) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 747675612596191240) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 7453151215494289850380) (lf 2617319431)) (node (lf 828759099802173604) (lf 1144009973803499566) (lf 8781541989675883348018) (lf 828759099802173604)) (node (lf 14228750536) (lf 9150666016837537234984) (lf 14228750536) (lf 14228750536)) (node (lf 1056863) (lf 108862456840262) (lf 1056863) (lf 1056863))) (node (node (lf 95118293082253) (lf 3457353) (lf 801730903155294244) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 1117010366271782998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 8855419035764380090414) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389500973) (lf 891803996489564198) (lf 8389500973) (lf 8389500973))) (node (node (lf 116560313385109) (lf 3195259) (lf 6272631656766815633428) (lf 116560313385109)) (node (lf 9002857885867424759956) (lf 8043708236831480463376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 9371873833230728282170) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 945866981079924810) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14966841503) (lf 927831143905607708) (lf 7748542328248197529636) (lf 14966841503)) (node (lf 4094074925) (lf 7896125283639350624284) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 6125057697579801018376) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 9002749775282748817420) (lf 40133852274697)) (node (lf 129204227498123) (lf 954863187500105782) (lf 1125997771565662258) (lf 129204227498123)) (node (lf 963883583378350214) (lf 7896017206044386557996) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777873) (lf 134151224279156) (lf 1777873) (lf 1777873))) (node (node (lf 113810124955787) (lf 3539279) (lf 1125991175838187558) (lf 113810124955787)) (node (lf 11879702697) (lf 6346364587667236257808) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 7896125296833490157620) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 1157533967294447658) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 3506559) (lf 7305712375291212873748) (lf 1253401)) (node (lf 16577388723) (lf 6641539518842936737816) (lf 16577388723) (lf 16577388723)) (node (lf 9003002018649834406036) (lf 9371873840927309676616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150697582724241866934) (lf 1108000967859552338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3557105701) (lf 954852741804097566) (lf 1098968476817391652) (lf 3557105701)) (node (lf 9298010295745849426076) (lf 7527046288075924013086) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675210) (lf 1157516372826439688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388959) (lf 8781397851398063046664) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 900812294652502150) (lf 3457327) (lf 9002812825677532119052) (lf 900812294652502150)) (node (lf 97318390292645) (lf 1144016570873266234) (lf 945866979670638666) (lf 97318390292645)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 958573) (lf 141297177133076) (lf 958573) (lf 958573))) (node (node (lf 79724190736521) (lf 3375457) (lf 1098976175143682098) (lf 79724190736521)) (node (lf 1378133375302656018) (lf 9371648630159615164432) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436465169) (lf 9371783759039157452854) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 909824992068845618) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14698127499) (lf 981874338628845584) (lf 1098959680724336660) (lf 14698127499)) (node (lf 12416639157) (lf 7600770212876601507868) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 9372081008709192351820) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812229816) (lf 1157559260625666158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1324087979945549830) (lf 963862690173468712) (lf 91266713714726) (lf 1324087979945549830)) (node (lf 12819292335) (lf 7527046293573482151976) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1157515273583230988) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 9076689871766028861448) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1161938600137375748) (lf 3457297) (lf 945833996469288972) (lf 1161938600137375748)) (node (lf 57727112241161) (lf 810743601377476654) (lf 945849387216158762) (lf 57727112241161)) (node (lf 1548473) (lf 7600977385056530694184) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 141297177444372) (lf 17114587355) (lf 17114587355))) (node (node (lf 24740957921293) (lf 3473729) (lf 801722107062272020) (lf 24740957921293)) (node (lf 131403519221927) (lf 1080977171206242382) (lf 1108019656671527016) (lf 131403519221927)) (node (lf 59928551710733) (lf 7600959373956556062766) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 90170758889508) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 3211639) (lf 135249460641896) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 7527082309176361648144) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522263958689046546) (lf 9372062982216054931510) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 139104933028083) (lf 1157540566243360838) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414157133615890572) (lf 1116982327987077144) (lf 9224137738959569895460) (lf 8117414157133615890572)) (node (lf 138001528610987) (lf 7527082315773431414812) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 9372081013107238862932) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034554964132026) (lf 1071934785767456776) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122439) (lf 3522845) (lf 8781316788803793485836) (lf 1122439)) (node (lf 828759099802157192) (lf 918833290969448500) (lf 909824988243640370) (lf 828759099802157192)) (node (lf 1630279) (lf 6641611587432091074604) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 115459526606930) (lf 729121) (lf 729121))) (node (node (lf 774704907479523466) (lf 3195211) (lf 90169483788324) (lf 774704907479523466)) (node (lf 1450033) (lf 1117012565295038554) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407095882) (lf 9372026949020989390894) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1957999) (lf 945847192018108454) (lf 1957999) (lf 1957999))) (node (node (lf 14429708441) (lf 3375485) (lf 7748371182666264117268) (lf 14429708441)) (node (lf 1499191) (lf 5829873772398985314328) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 9298122885732774887482) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684412239320891446) (lf 141300801044554) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 270361) (lf 1080953531236483100) (lf 9076707901557701165092) (lf 270361)) (node (lf 8389107757) (lf 9371873816738053865500) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185290) (lf 9372063014101892137072) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243729007) (lf 7453223270889304653832) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 84122371432583) (lf 3457321) (lf 747674510937079820) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 1116992774085738550) (lf 945864780378947654) (lf 8633913990596238000266)) (node (lf 1646665) (lf 7600878308063751618604) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 141303754113142) (lf 1712289) (lf 1712289))) (node (node (lf 6420178585566483398790) (lf 3277139) (lf 945849389766295594) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 8043465042451602014224) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 7896134304032744914996) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 93465468026913) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84628054252200188107194376) (lf 734173610343907344) (lf 7748524305053594992660) (lf 84628054252200188107194376)) (node (lf 9076653869361651925158) (lf 6346436649659320827928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907539) (lf 8855419050058031251528) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 10805411944) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418941878276) (lf 1116982328389730334) (lf 9076870031144286797860) (lf 10773132750418941878276)) (node (lf 4228341791) (lf 9297933719155262193694) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 141296371826696) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 765686710423339016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033271307) (lf 3277107) (lf 7748542315054057996300) (lf 5033271307)) (node (lf 103915460010125) (lf 981894680869027912) (lf 1107996566927245386) (lf 103915460010125)) (node (lf 1486237360156401674) (lf 9371909854331165917228) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040911047) (lf 1157559254585868308) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 3490145) (lf 108861181460550) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 6641539514444890226704) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436416017) (lf 9371864823832450269238) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 97863514603553) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373279) (lf 1144003925214478352) (lf 9003083046053221351444) (lf 14698373279)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 8855401038958056620110) (lf 16577650899) (lf 16577650899)) (node (lf 69827377979483) (lf 1157562559563251828) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100616656707719) (lf 1134999476013858856) (lf 1107976775717978150) (lf 100616656707719)) (node (lf 17114325167) (lf 9150368779262130241576) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 891789696731193356) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 945830695786921992) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 10872766598) (lf 3195157) (lf 1098956383800164364) (lf 10872766598)) (node (lf 89464347826477860678582280) (lf 918829992434565166) (lf 1107978974741200938) (lf 89464347826477860678582280)) (node (lf 1515697) (lf 7822347321140702724136) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 91270270795814) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 81373390766100) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 963886879429279828) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126030764498567338) (lf 1157559255659610148) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 83417800140907063963435012) (lf 3342711) (lf 135249460641900) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 9371765723749927010320) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361361107) (lf 8043699252721969889338) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641074869) (lf 141300532609094) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1288081174635479071) (lf 756694358065217564) (lf 801730900605157412) (lf 1288081174635479071)) (node (lf 16845856947) (lf 9371765730346996776988) (lf 16845856947) (lf 16845856947)) (node (lf 14564384921) (lf 9150666042126304673878) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 6124985639985762959368) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 6125057699778824273932) (lf 11208351879)) (node (lf 1342104577880981547) (lf 981883685752750132) (lf 97863783481394) (lf 1342104577880981547)) (node (lf 1468220762355195910) (lf 7822203208151649861676) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827033) (lf 9530515560) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453732493) (lf 3342667) (lf 801732002666922022) (lf 918828892453732493)) (node (lf 7583703087) (lf 1135039058432458864) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9371765743541136310324) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 141298385125414) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282224775) (lf 3473789) (lf 9002749779680795328532) (lf 12282224775)) (node (lf 65425170161703) (lf 7379400274593406222360) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916693) (lf 9371927876426256826426) (lf 14295916693) (lf 14295916693)) (node (lf 140204444672183) (lf 115459526295634) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319065) (lf 756694358199435294) (lf 9002956954059747770404) (lf 1319065)) (node (lf 12685107357) (lf 9372080982320913285148) (lf 12685107357) (lf 12685107357)) (node (lf 14967070931) (lf 630578723279699976) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 8781388844198808289288) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110512261111943) (lf 3195179) (lf 7453250294686092181516) (lf 110512261111943)) (node (lf 33538124898341) (lf 918836589504331834) (lf 1071965570348154950) (lf 33538124898341)) (node (lf 14027399367) (lf 8043618180232095678508) (lf 14027399367) (lf 14027399367)) (node (lf 1892515) (lf 1157516373631746068) (lf 1892515) (lf 1892515))) (node (node (lf 7600842271574581174406) (lf 3424597) (lf 1098971777097170986) (lf 7600842271574581174406)) (node (lf 16174686353) (lf 6641530507245635469328) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 9371900851529957670964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 93469293772842) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393353) (lf 810737552788455440) (lf 9076689878363098628116) (lf 12416393353)) (node (lf 3825655833) (lf 9371765728147973521432) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822150) (lf 8855365009061525962828) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445145505848) (lf 134151224066152) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 98967322140834) (lf 783718705078321192) (lf 7305712385186817523750) (lf 98967322140834)) (node (lf 8523341879) (lf 7600869293167915466782) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1157559253780561928) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 801715507710803976) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11476770955) (lf 3424565) (lf 945832894810177548) (lf 11476770955)) (node (lf 846773498580123788) (lf 1144024267454660680) (lf 115455969525842) (lf 846773498580123788)) (node (lf 113813212455051) (lf 7527082325669036064814) (lf 113813212455051) (lf 113813212455051)) (node (lf 15503777959) (lf 1157516374705487908) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 3342701) (lf 111060204716106) (lf 114910844559497)) (node (lf 1482805) (lf 7895918111459421437968) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 9371873831031705026614) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 141299190431794) (lf 16577880275) (lf 16577880275))) (node (node (lf 119859250954378) (lf 774708756306296856) (lf 747687705076613156) (lf 119859250954378)) (node (lf 16711622825) (lf 7600815248872875294748) (lf 16711622825) (lf 16711622825)) (node (lf 16577650887) (lf 8855419053356566134862) (lf 16577650887) (lf 16577650887)) (node (lf 1702428837122097210) (lf 6124949611188743929864) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6715398561535624495238) (lf 819749701120606252) (lf 7453286339975785627690) (lf 6715398561535624495238)) (node (lf 516145) (lf 7379517376979811090472) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 945844441829752844) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 1098953083654569992) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409392645) (lf 3424537) (lf 6124985642184786214924) (lf 1409392645)) (node (lf 92919941079177) (lf 981880387217866798) (lf 7453376416366379712562) (lf 92919941079177)) (node (lf 2105521) (lf 8043735271623384268840) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 141298653839402) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95117487743115) (lf 3293511) (lf 1107966881724022804) (lf 95117487743115)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432077) (lf 9298086850338686091310) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930637) (lf 765703206922960934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 3473785) (lf 1126030758256787566) (lf 117110136316053)) (node (lf 134702859460757) (lf 8043618164838932889616) (lf 134702859460757) (lf 134702859460757)) (node (lf 133055538430163) (lf 7822347331036307374138) (lf 133055538430163) (lf 133055538430163)) (node (lf 1117027414004367540) (lf 1157560357452955718) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12819095695) (lf 819744752848519196) (lf 891802893152731172) (lf 12819095695)) (node (lf 4094124085) (lf 8043618171436002656284) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9372081014206750490710) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 666607518621007880) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 7748371178268217606156) (lf 13356032135)) (node (lf 102816082665643) (lf 1144013272338382900) (lf 1125997771565629490) (lf 102816082665643)) (node (lf 113812943986823) (lf 6862999537914772619308) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 130851414065185) (lf 1810649) (lf 1810649))) (node (node (lf 113809185431687) (lf 3359055) (lf 91268995448870) (lf 113809185431687)) (node (lf 3288670225) (lf 1144052854756982908) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 9150422829054728552500) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090831) (lf 1157560355305472038) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117658348617862) (lf 3383707) (lf 9002758786880050085908) (lf 117658348617862)) (node (lf 12416639143) (lf 8043483061248158040088) (lf 12416639143) (lf 12416639143)) (node (lf 16443482325) (lf 9298276008120105762874) (lf 16443482325) (lf 16443482325)) (node (lf 135805189939383) (lf 141301337915474) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 837759151492251678) (lf 1071946878650482724) (lf 1400995)) (node (lf 16980091061) (lf 7379454321087469649950) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 1157506477221642248) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 7305658325498614562824) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261243017) (lf 3326251) (lf 7453286323483111211020) (lf 110512261243017)) (node (lf 59926403964941) (lf 981886984287633466) (lf 1098987168515063878) (lf 59926403964941)) (node (lf 119310502125705) (lf 9371864818334892130348) (lf 119310502125705) (lf 119310502125705)) (node (lf 133056612319394) (lf 945844442366623764) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 10035244966473436856328) (lf 3359067) (lf 945853787812806706) (lf 10035244966473436856328)) (node (lf 32439150206995) (lf 7600761199080276983824) (lf 32439150206995) (lf 32439150206995)) (node (lf 1712209) (lf 9372026952319524274228) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 1157560355573907498) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10671595659) (lf 918823943845543952) (lf 945837292588253204) (lf 10671595659)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 8855419052257054507084) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 141303216980076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 25841275035655) (lf 900812295390167080) (lf 909818391173873702) (lf 25841275035655)) (node (lf 12819325111) (lf 9372026940224896368670) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 141296774774796) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 7453376393276635529224) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13624270987) (lf 3506487) (lf 1071933684510949388) (lf 13624270987)) (node (lf 26941189349415) (lf 981896879892283468) (lf 1071972167417954386) (lf 26941189349415)) (node (lf 1053962173398221003) (lf 9150404811357684154414) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8121032777) (lf 891802890870751265) (lf 8121032777) (lf 8121032777))) (node (node (lf 7674638256168252850312) (lf 3342703) (lf 115458251259986) (lf 7674638256168252850312)) (node (lf 64325524299827) (lf 7527028265980833103888) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 9371909859828724056118) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 1107983372787269665) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020239958036) (lf 837759151089598488) (lf 9076545771971115532324) (lf 10478164998020239958036)) (node (lf 33539064487979) (lf 7600833263271384809500) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401673) (lf 9150666037728258162766) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 630578721870413832) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8486322024707295297670) (lf 927836092177694764) (lf 8781451913285289263146) (lf 8486322024707295297670)) (node (lf 466977) (lf 7527109343968265453608) (lf 466977) (lf 466977)) (node (lf 6376054863) (lf 141296640294924) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 9003083039456151584776) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 801718808393170956) (lf 90119)) (node (lf 57727112241189) (lf 1116987276527599660) (lf 9002902914162754109482) (lf 57727112241189)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 81373390184468) (lf 8523603999) (lf 8523603999))) (node (node (lf 15944059559947) (lf 3375425) (lf 1107962482066817036) (lf 15944059559947)) (node (lf 97318524510351) (lf 954876381639639118) (lf 137447141638248) (lf 97318524510351)) (node (lf 1679437) (lf 9150422825756193669166) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 90168611373092) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3482023) (lf 9530343528) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 8043555114444149587984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 9298239977124063477814) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 909835987185123398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832345237) (lf 963859940656201752) (lf 765702103854563364) (lf 14832345237)) (node (lf 11585104751533025091626) (lf 7527055294175667142684) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973385241) (lf 9150548947436481200212) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 891790800672309256) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 7748299120674179547148) (lf 4764803079)) (node (lf 792726454291169416) (lf 819754099167117364) (lf 9002902918560800620594) (lf 792726454291169416)) (node (lf 1671368) (lf 9372026945722454507560) (lf 1671368) (lf 1671368)) (node (lf 778273) (lf 141300532887622) (lf 778273) (lf 778273))) (node (node (lf 112710479126669) (lf 3490121) (lf 891802895702868004) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 1135024764781297750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534087) (lf 9298140893534214635566) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315497005) (lf 1157533967026012198) (lf 7315497005) (lf 7315497005))) (node (node (lf 116560313417877) (lf 3219847) (lf 6567779561946705330196) (lf 116560313417877)) (node (lf 9002839869819446395028) (lf 9371927853336512643088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8043735281518988918842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511223) (lf 111061479784522) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1318945) (lf 954852741669879836) (lf 909817291662245924) (lf 1318945)) (node (lf 4094074909) (lf 8043699236229295472668) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 9372063002007264231514) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606779068) (lf 6272631650169745866760) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 9076536751577721241612) (lf 40134926016521)) (node (lf 129205167055019) (lf 963870386754863158) (lf 9003083062545895768114) (lf 129205167055019)) (node (lf 1035941177416278150) (lf 8043591158634331406380) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105561) (lf 134149949104244) (lf 2105561) (lf 2105561))) (node (node (lf 113811198697611) (lf 3162451) (lf 801734201690177578) (lf 113811198697611)) (node (lf 11879702673) (lf 6420151563962208682000) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 8043699249423435006004) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407411798191) (lf 909820594022334506) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10330428900450345582600) (lf 3539327) (lf 7748434233061047418900) (lf 10330428900450345582600)) (node (lf 12819292327) (lf 6862900447727854010392) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 8855401035659521736776) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1157560358258262098) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3557138469) (lf 963859941058854942) (lf 1107975676206350372) (lf 3557138469)) (node (lf 1564735) (lf 7600833264370896437278) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 801729253485199368) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 9002758780282980319240) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812294652559497) (lf 3522863) (lf 9224173754562449391628) (lf 900812294652559497)) (node (lf 103915460059301) (lf 927851485340483656) (lf 9076743951245441122378) (lf 103915460059301)) (node (lf 50033081294923) (lf 9371873825534146887724) (lf 50033081294923) (lf 50033081294923)) (node (lf 892965) (lf 141297177165844) (lf 892965) (lf 892965))) (node (node (lf 97316511015053) (lf 3408225) (lf 1107983374398439474) (lf 97316511015053)) (node (lf 1378133375436873746) (lf 6198817656675055681552) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965261) (lf 8855337975369133785142) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731607728) (lf 1157536166854606898) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14698373277) (lf 1080953530431176720) (lf 1107966880113295380) (lf 14698373277)) (node (lf 12416639145) (lf 7895918118056491204636) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 8043735292514105196622) (lf 14967038163) (lf 14967038163)) (node (lf 1153058410315055288) (lf 1157560360137310318) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1324087980348203014) (lf 981877088682983464) (lf 1071947978162110502) (lf 1324087980348203014)) (node (lf 12819292319) (lf 7600833269868454576168) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 765700456734605324) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 9224263824355973709832) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 78074721665036) (lf 1138823)) (node (lf 26940786647049) (lf 819750800632234030) (lf 945849387484594218) (lf 26940786647049)) (node (lf 1548465) (lf 7822338313941447966760) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 90169483231265) (lf 14967070879) (lf 14967070879))) (node (node (lf 42333143965709) (lf 3506497) (lf 891794099609845780) (lf 42333143965709)) (node (lf 131403519221903) (lf 1117005968225271886) (lf 1126034055449444456) (lf 131403519221903)) (node (lf 12249052440094493458444) (lf 9150485876150976970798) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250187) (lf 141298250907684) (lf 16846250187) (lf 16846250187))) (node (node (lf 46732801155093) (lf 3252619) (lf 137448483930216) (lf 46732801155093)) (node (lf 99517816152213) (lf 7600869285471334072336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1522266157712302098) (lf 9372080996614564446262) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 134706483601589) (lf 108862456528966) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 157234323783711) (lf 1134996726496591896) (lf 7305712384087305895972) (lf 157234323783711)) (node (lf 16845889723) (lf 7600869292068403839004) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 9150566962934502342742) (lf 14564384981) (lf 14564384981)) (node (lf 9298289549712696230074) (lf 1098956383531728904) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 9002677717688710758412) (lf 11208302727)) (node (lf 1400875) (lf 927840490224205876) (lf 909824988512075826) (lf 1400875)) (node (lf 47834058006599) (lf 6862972516317008347180) (lf 47834058006599) (lf 47834058006599)) (node (lf 663585) (lf 141301338194002) (lf 663585) (lf 663585))) (node (node (lf 918820095555379338) (lf 3244363) (lf 90169483821092) (lf 918820095555379338)) (node (lf 3288719405) (lf 1135026963804553306) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095878) (lf 9372062977818008420398) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574799) (lf 1157540564095877158) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282175623) (lf 3391869) (lf 738671709728833556) (lf 12282175623)) (node (lf 31339772796967) (lf 6346382606463792283672) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 9371909862027747311674) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684415537855774774) (lf 1157555959674814538) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270353) (lf 1116982328255512604) (lf 9224281854147646013476) (lf 270353)) (node (lf 8389107741) (lf 8043735265026314502172) (lf 8389107741) (lf 8389107741)) (node (lf 14832853203) (lf 9372081028500401651824) (lf 14832853203) (lf 14832853203)) (node (lf 69827243663455) (lf 7748371176069194350600) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 92918464454791) (lf 3506473) (lf 747674511205515276) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 1135007172595253302) (lf 945864780647383110) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 141304022548602) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7600770206283894702214) (lf 3293523) (lf 93468018671658) (lf 7600770206283894702214)) (node (lf 16174686381) (lf 9297843639466133225488) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 8043708256622689763380) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017710) (lf 93469293740074) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268876937) (lf 756694357259911184) (lf 891794097059708948) (lf 10268876937)) (node (lf 1515577) (lf 7379454317788934766616) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 9150566955237920948296) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 8657928296) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99517413531813) (lf 1134996726899245086) (lf 9076897052742051069988) (lf 99517413531813)) (node (lf 8523341883) (lf 6641611579735509680158) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 141296371859464) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 765686710691774472) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5033517067) (lf 3309875) (lf 909804097522712588) (lf 5033517067)) (node (lf 6936768500368374268044) (lf 1080973872671359048) (lf 1071967769371443274) (lf 6936768500368374268044)) (node (lf 1486237360290619402) (lf 9371927868729675431980) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911015) (lf 1157562553120800788) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559503) (lf 3514795) (lf 108861181493318) (lf 114910844559503)) (node (lf 1089971177462849698) (lf 6862900443329807499280) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965201) (lf 7896134305132256542774) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 97867340251186) (lf 16443662547) (lf 16443662547))) (node (node (lf 102265185861770) (lf 734172511369134104) (lf 9076897043945958047764) (lf 102265185861770)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 9150548944137946316878) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 1157562559697469558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127004935774343) (lf 1144006675268616232) (lf 9076870032243798425638) (lf 127004935774343)) (node (lf 17114325151) (lf 9371729708147047514152) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 891801246301208588) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9076743914961557405704) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 872488965) (lf 3293461) (lf 1107963583054921740) (lf 872488965)) (node (lf 89464347826477860678565896) (lf 927837191689322542) (lf 1098971775352274986) (lf 89464347826477860678565896)) (node (lf 1515681) (lf 7896134297435675148328) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 141298385403942) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 81373390798868) (lf 81000834017446539126980612)) (node (lf 131404458746027) (lf 981901277938794580) (lf 131404458746027) (lf 131404458746027)) (node (lf 14832738507) (lf 7896134300734210031662) (lf 14832738507) (lf 14832738507)) (node (lf 8389533805) (lf 1107975676205760545) (lf 8389533805) (lf 8389533805))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 137448483930220) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 7527109330774125920272) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970954121427) (lf 8855355991966666555450) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 1157555959406379078) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302671) (lf 774708756574732316) (lf 801730900873592868) (lf 1302671)) (node (lf 16845856939) (lf 7527109337371195686940) (lf 16845856939) (lf 16845856939)) (node (lf 14564368585) (lf 9372026971011221946454) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 6567707497755597504520) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 6567779557548658819084) (lf 13355835527)) (node (lf 1342097980676988938) (lf 1080962877555081268) (lf 1071954575231877170) (lf 1342097980676988938)) (node (lf 1468220762757849094) (lf 7895990184446622285868) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827025) (lf 17248141416) (lf 1827025) (lf 1827025))) (node (node (lf 87420906365067) (lf 3375437) (lf 891803995214495782) (lf 87420906365067)) (node (lf 3288703017) (lf 1144046257687216240) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 7527109350565335220276) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253550) (lf 1157555957258895398) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14429905055) (lf 3506557) (lf 9076536755975767752724) (lf 14429905055)) (node (lf 93696104730989123407855654) (lf 7526974227183351070744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 9150666026733141884986) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775308983) (lf 141301337882706) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319057) (lf 774708756708950046) (lf 9076743930354720194596) (lf 1319057)) (node (lf 16980091067) (lf 6346436652957855711262) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1157502079175065608) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 9002749773083725561864) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001391241) (lf 3244331) (lf 765688909715030028) (lf 92919001391241)) (node (lf 24741897609229) (lf 927843788759089210) (lf 1098987168515031110) (lf 24741897609229)) (node (lf 14564270279) (lf 8855274919476792344620) (lf 14564270279) (lf 14564270279)) (node (lf 1990891) (lf 801729254290505748) (lf 1990891) (lf 1990891))) (node (node (lf 7600842271574514024582) (lf 3359063) (lf 1107978976351928362) (lf 7600842271574514024582)) (node (lf 8855234388183685070992) (lf 6862891436130552741904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092566125297806) (lf 8043744285419708792884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372022478413690945710) (lf 141298653560874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563877001) (lf 819744752043212816) (lf 909808495569223700) (lf 14563877001)) (node (lf 8120639543) (lf 9371864807339775852568) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 9298086866831360507980) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 141303619682408) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98967590576290) (lf 810740302842593320) (lf 801732000116785190) (lf 98967590576290)) (node (lf 4228243487) (lf 7896017198347805163550) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 1157560353292206088) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 8781451894593591590920) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13624254603) (lf 3506485) (lf 8781596011980690964492) (lf 13624254603)) (node (lf 846771849111306380) (lf 927853684363739212) (lf 1071972167417921618) (lf 846771849111306380)) (node (lf 129207314784459) (lf 9371756733043346669614) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720617126) (lf 765702099425329185) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6493974569610265067656) (lf 3211631) (lf 111060204748874) (lf 6493974569610265067656)) (node (lf 31339638579237) (lf 8043492064049366286352) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 9371900852629469298742) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 1157555958064201778) (lf 16577880243) (lf 16577880243))) (node (node (lf 119859250970762) (lf 783715955561054232) (lf 747687705345048612) (lf 119859250970762)) (node (lf 16711622809) (lf 8043537106642709839900) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9150566958536455831630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140459) (lf 6567671468958578475016) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8486322024707362447522) (lf 837764099630121004) (lf 7748434245155675324458) (lf 8486322024707362447522)) (node (lf 516129) (lf 8855256902879259574312) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 1157540562351046668) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 1107960283043528712) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483134469) (lf 3473689) (lf 6272559594774731063308) (lf 2483134469)) (node (lf 97318121808009) (lf 1080959579020197934) (lf 7748524321546269409330) (lf 97318121808009)) (node (lf 2105505) (lf 9371909852132142661672) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 97867340562482) (lf 778333) (lf 778333))) (node (node (lf 112709673787531) (lf 3342663) (lf 1125981280233537556) (lf 112709673787531)) (node (lf 131404458745999) (lf 1144030864524427348) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 9371900848231422787630) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930605) (lf 1157518573862993958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3506553) (lf 1108019658282156148) (lf 117110136348821)) (node (lf 134702322458773) (lf 7527172381168909221904) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055538446547) (lf 8043708259921224646714) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135041812513849524) (lf 1157562556476244038) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14966579343) (lf 837759151358033948) (lf 891802893421166628) (lf 14966579343)) (node (lf 4094124077) (lf 7527172387765978988572) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9150666044325327929434) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245789) (lf 8781316786604770230280) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1122313) (lf 3211559) (lf 738667311682322444) (lf 1122313)) (node (lf 96218878664843) (lf 900819991971561526) (lf 1071954575231909938) (lf 96218878664843)) (node (lf 118210990497927) (lf 7527082324569524437036) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810641) (lf 130852689395822) (lf 1810641) (lf 1810641))) (node (node (lf 96217938927759) (lf 3408207) (lf 1071947980309643302) (lf 96217938927759)) (node (lf 7583703081) (lf 5756068777307456864272) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 9371783757939645825076) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 1157562554328760358) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117659959279768) (lf 3408255) (lf 6567806583544469602324) (lf 117659959279768)) (node (lf 16577405111) (lf 6198817661073102192664) (lf 16577405111) (lf 16577405111)) (node (lf 14832803989) (lf 9372062984415078187066) (lf 14832803989) (lf 14832803989)) (node (lf 9372063017957968363734) (lf 1157555960211685458) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1466531) (lf 900809546275553310) (lf 1098968476817358884) (lf 1466531)) (node (lf 12684992669) (lf 7600815249972386922526) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 738665108095639560) (lf 14698569931) (lf 14698569931)) (node (lf 140204578889951) (lf 7453232278088559411208) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 756688309946753158) (lf 3391789) (lf 7748434228663000907788) (lf 756688309946753158)) (node (lf 59926403915789) (lf 1080966176089964602) (lf 1107994367904022598) (lf 59926403915789)) (node (lf 14027399305) (lf 7822347323339725979692) (lf 14027399305) (lf 14027399305)) (node (lf 893033) (lf 1157540562887917588) (lf 893033) (lf 893033))) (node (node (lf 10035389090458612408332) (lf 3391835) (lf 97866065182770) (lf 10035389090458612408332)) (node (lf 11289668611578937106450) (lf 7822122127965194256400) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436465229) (lf 9372080995515052818484) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 1157562554597195818) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12550660253) (lf 927831143100301328) (lf 945837292856688660) (lf 12550660253)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 9298140910026889052236) (lf 14564384967) (lf 14564384967)) (node (lf 136905641107641) (lf 141303619682412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10846928735012546469894) (lf 918826693899681832) (lf 909818391442309158) (lf 10846928735012546469894)) (node (lf 12819325103) (lf 9372080983420424912926) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 666609719321985036) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 7748524298456525225992) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1400971) (lf 3391803) (lf 1098955282677825548) (lf 1400971)) (node (lf 34637770743847) (lf 1080976071694614604) (lf 1098993765584830546) (lf 34637770743847)) (node (lf 981897982156300426) (lf 9371765740242601426990) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121032745) (lf 891802896977936420) (lf 8121032745) (lf 8121032745))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 1071972169565454418) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 8043537100045640073232) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 9150566945342316298294) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1157560356110778418) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958028) (lf 900809545872900120) (lf 6567806592340562624548) (lf 10478164998020239958028)) (node (lf 34638576115755) (lf 7822194192156302082076) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 9298239990318203011150) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 8781280757807751200776) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1384489) (lf 954857689941966892) (lf 9002812842170206535722) (lf 1384489)) (node (lf 401441) (lf 7600896320263237877800) (lf 401441) (lf 401441)) (node (lf 8523604055) (lf 1157555955514064908) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 666610819571810316) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3408145) (lf 891790800940744716) (lf 155655)) (node (lf 57727649128487) (lf 1135001675037114412) (lf 909820590197129258) (lf 57727649128487)) (node (lf 1564833) (lf 9150485872852442087464) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 88520619311124) (lf 14967070935) (lf 14967070935))) (node (node (lf 42332338626571) (lf 3408193) (lf 1125976880844734476) (lf 42332338626571)) (node (lf 131403519221931) (lf 963883580894396494) (lf 1099009158747635816) (lf 131403519221931)) (node (lf 44535388921869) (lf 9297996778346138517550) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846282987) (lf 141298250874916) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944596496403) (lf 3506545) (lf 130851414065256) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 9371720687753653223440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033618231379) (lf 9372026953419035902006) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566517) (lf 1157536168196784198) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 981874339165716504) (lf 9002776810074652622884) (lf 12684861581)) (node (lf 16845873339) (lf 7895990175650529263644) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 9371927890719907987540) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 78074453229576) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 666609717644263436) (lf 4765048839)) (node (lf 828755251310133384) (lf 837768497676632116) (lf 9076689894855773044786) (lf 828755251310133384)) (node (lf 1736904) (lf 9372062974519473537064) (lf 1736904) (lf 1736904)) (node (lf 1056861) (lf 111061480095818) (lf 1056861) (lf 1056861))) (node (node (lf 112711552868493) (lf 3539273) (lf 909817294212382756) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 1144031964036055126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 9150666020136072118318) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 909818394999078950) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671562887) (lf 3244411) (lf 7305649324896429572116) (lf 10671562887)) (node (lf 9002857884217955877012) (lf 9372026932528314974224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711230484) (lf 8043744288718243676218) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440148023) (lf 141300801011786) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270367) (lf 963859940924637212) (lf 909817291930681380) (lf 270367)) (node (lf 8389107765) (lf 9371864809538799108124) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 9372081016405773746266) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 6567779555349635563528) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 6567788564747913576460) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 981884785264377910) (lf 9076870038840868192306) (lf 6862972516324592599178)) (node (lf 1035945575462789254) (lf 9371756731943835041836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1777825) (lf 141303619895412) (lf 1777825) (lf 1777825))) (node (node (lf 113811198697607) (lf 3195219) (lf 891806194237751338) (lf 113811198697607)) (node (lf 16174686383) (lf 6641512492847125954576) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 9371864822732938641460) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407143362735) (lf 945849391041364010) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10330573028833030774804) (lf 734170311808974864) (lf 801722104512135188) (lf 10330573028833030774804)) (node (lf 16577454263) (lf 7379409281792660979736) (lf 16577454263) (lf 16577454263)) (node (lf 48934106587207) (lf 9150548940839411433544) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372058511608756486326) (lf 1157562557281550418) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3020201989) (lf 981874339568369694) (lf 1125990074984267812) (lf 3020201989)) (node (lf 4228341815) (lf 7895981169550786134046) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 945844441561317384) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 9076545756577952743432) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1138699) (lf 3195187) (lf 891789699013197836) (lf 1138699)) (node (lf 95119232770189) (lf 954873083104755784) (lf 111057923014730) (lf 95119232770189)) (node (lf 1486237360290627659) (lf 8043735273822407524396) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 958501) (lf 1157555956050935828) (lf 958501) (lf 958501))) (node (node (lf 114908697059469) (lf 3440993) (lf 1125997772907954226) (lf 114908697059469)) (node (lf 102816619602099) (lf 6346391609265000529936) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 9150485880549023481910) (lf 5436448785) (lf 5436448785)) (node (lf 140753663295664) (lf 945853789087875122) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12550660235) (lf 1116982327450206224) (lf 1098959680724369428) (lf 12550660235)) (node (lf 12416639129) (lf 8855148809891132719132) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 9371900865823608832078) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180837560) (lf 1157562559160598638) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100617059377319) (lf 1080956280485314600) (lf 1098969576328986662) (lf 100617059377319)) (node (lf 17114325175) (lf 8043555127638289121320) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 1157518572118163468) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 909801898499457032) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 78074721697804) (lf 1335431)) (node (lf 57727112224777) (lf 837765199141748782) (lf 93465736970282) (lf 57727112224777)) (node (lf 1548449) (lf 8043699242826365239336) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 90170759168036) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217707533) (lf 3522881) (lf 909808498119360532) (lf 42334217707533)) (node (lf 96218744414351) (lf 1135020366734786638) (lf 1126034055449444460) (lf 96218744414351)) (node (lf 12249124504285802504204) (lf 7822338317239982850094) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846250155) (lf 1157555957124677668) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 3277175) (lf 130851414065260) (lf 46732801187861)) (node (lf 134702322573477) (lf 8043591143241168617488) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846519826) (lf 7600977394952135344186) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104933028053) (lf 141300532576326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 157236471267359) (lf 1144003925751349272) (lf 7453286336677250744356) (lf 157236471267359)) (node (lf 12550824107) (lf 8043591149838238384156) (lf 12550824107) (lf 12550824107)) (node (lf 14564384969) (lf 9298140915524447191126) (lf 14564384969) (lf 14564384969)) (node (lf 9372076526007534436538) (lf 1125977981296001032) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 9076464693983683182604) (lf 13355786375)) (node (lf 32438747504683) (lf 954862087988478004) (lf 945853785262669874) (lf 32438747504683)) (node (lf 1468220762757857351) (lf 7527055302971760164908) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 9530310689) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648401546) (lf 3260747) (lf 1071946880798015524) (lf 918828891648401546)) (node (lf 3288719401) (lf 1144034163059310682) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 9372080992216517935150) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 91266444738593) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429659271) (lf 3416479) (lf 738671709997269012) (lf 14429659271)) (node (lf 34638307680295) (lf 6420169582758764707864) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804051) (lf 8855419042361449857082) (lf 14832804051) (lf 14832804051)) (node (lf 136905775538359) (lf 1157560357721391178) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1319071) (lf 1134996726765027356) (lf 945846088681275428) (lf 1319071)) (node (lf 12685107381) (lf 9371927859933582409756) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 9372081032898448162936) (lf 16846135515) (lf 16846135515)) (node (lf 69827243663423) (lf 738665112659066888) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 110510650499207) (lf 3522857) (lf 6567806579146423091212) (lf 110510650499207)) (node (lf 1417261) (lf 1144014371850010678) (lf 9076743949046417866822) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 7822257251347178405932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 738678859507204116) (lf 1925351) (lf 1925351))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 93468018704426) (lf 7600842263877932630150)) (node (lf 11879653521) (lf 5829873768000938803216) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 9371873829932193398836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 141298653528106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393365) (lf 774708755769425936) (lf 891794097328144404) (lf 12416393365)) (node (lf 3825655861) (lf 7822176175558769311768) (lf 3825655861) (lf 3825655861)) (node (lf 12617996333166656897094) (lf 9372026963314640552008) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 113643749955258445950943288) (lf 17247862888) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810742502202319010) (lf 1144003926154002462) (lf 9224471005331995918372) (lf 810742502202319010)) (node (lf 4228309039) (lf 6862999530218191224862) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1157555955245629448) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 7305712368694143107080) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9597722763) (lf 3326259) (lf 909804097791148044) (lf 9597722763)) (node (lf 846773498580123812) (lf 1117002669690388552) (lf 1098989367538319434) (lf 846773498580123812)) (node (lf 120410416455883) (lf 9372026947921477763116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781959) (lf 747687700647411745) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316510998665) (lf 3539297) (lf 1071965572495687750) (lf 97316510998665)) (node (lf 1089973376486105250) (lf 7526983229984559317008) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 14027448525) (lf 8855364996966898057270) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 141299190399026) (lf 16443662515) (lf 16443662515))) (node (node (lf 119857371906186) (lf 734173610880778264) (lf 6272640672762163413028) (lf 119857371906186)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 9298122896727891165262) (lf 14967038151) (lf 14967038151)) (node (lf 68727731871803) (lf 5460866824533992112136) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 9224471006431507546150) (lf 100617059360903)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 9298154428528259072156) (lf 909815644810723340) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3350935) (lf 74774039298056) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409359877) (lf 3326229) (lf 1125977981564436492) (lf 1409359877)) (node (lf 97318121824421) (lf 954858789453594670) (lf 1107978974741233706) (lf 97318121824421)) (node (lf 2105529) (lf 8043708250025619996712) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 93468018163745) (lf 14966972575) (lf 14966972575))) (node (node (lf 81000834017453136196747268) (lf 3227975) (lf 1071938084704993300) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 1080980469741125716) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980237) (lf 8043708253324154880046) (lf 13758980237) (lf 13758980237)) (node (lf 7584194637) (lf 1107975676944629796) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339658901) (lf 3424633) (lf 1099009160492515438) (lf 99516339658901)) (node (lf 103915996881045) (lf 7600896307069098344464) (lf 103915996881045) (lf 103915996881045)) (node (lf 119861130461395) (lf 9298077849736501100602) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135043461982863572) (lf 1098987171535028294) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1564831) (lf 783715955829489692) (lf 9002812838871671652388) (lf 1564831)) (node (lf 9224227824150620029098) (lf 7600896313666168111132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 9298276023513268551766) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 7305577260705321746440) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 3522847) (lf 7305649320498383061004) (lf 1368199)) (node (lf 1342104577746755594) (lf 1116991674574110772) (lf 1098976173398753330) (lf 1342104577746755594)) (node (lf 118211393167559) (lf 8855220876281263800364) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 10805690476) (lf 2105567) (lf 2105567))) (node (node (lf 96216999387275) (lf 3391821) (lf 909818393724010534) (lf 96216999387275)) (node (lf 3288702993) (lf 1135043456478969976) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 7600896326860307644468) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648379043718479918) (lf 1098969579348983846) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14429905031) (lf 3539325) (lf 9224110708565712601108) (lf 14429905031)) (node (lf 11437512784544570728498) (lf 7600761203478323494936) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443449557) (lf 9298239979323086733370) (lf 16443449557) (lf 16443449557)) (node (lf 140204310323383) (lf 115455969345569) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 783715955963707422) (lf 9224317882944665042980) (lf 1351843)) (node (lf 12685058221) (lf 6420223629252828135454) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 88520216608776) (lf 14967070923) (lf 14967070923)) (node (lf 115457138711704186097745982) (lf 9076536749378697986056) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110511187435657) (lf 3260715) (lf 8781415867995595816972) (lf 110511187435657)) (node (lf 59926403964965) (lf 954865386523361338) (lf 1107994367903989830) (lf 59926403964965)) (node (lf 13490512009) (lf 7600977387255553949740) (lf 13490512009) (lf 13490512009)) (node (lf 1925283) (lf 1157533965818052628) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3424599) (lf 891810592284262450) (lf 1187857)) (node (lf 1466419) (lf 7379400270195359711248) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 9371909858729212428340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 1157555957527330858) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14564139161) (lf 837759150552727568) (lf 909808495837659156) (lf 14564139161)) (node (lf 3825639465) (lf 9372026936926361485336) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 8043735291414593568844) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 141303753916520) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1368103) (lf 819747502097350696) (lf 9002812839971183280166) (lf 1368103)) (node (lf 8523341871) (lf 9371765731446508404766) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 78074721083404) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9002812823478508863496) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1171595) (lf 3359031) (lf 9076743917160580661260) (lf 1171595)) (node (lf 846773498580074636) (lf 954875282128011340) (lf 1098993765584797778) (lf 846773498580074636)) (node (lf 129207314800843) (lf 7896026214343152943150) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 1157518573728776228) (lf 8121098345) (lf 8121098345))) (node (node (lf 7674566190327676371080) (lf 3285391) (lf 1071967771518943306) (lf 7674566190327676371080)) (node (lf 31339638579221) (lf 8855148803294062952464) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 9150548930943806783542) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 1098976176418750514) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 810737553325326360) (lf 8781397866791225835556) (lf 1286173)) (node (lf 9150418326558640242840) (lf 6862963500321660567580) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 140204713140443) (lf 7748263089678137262088) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8486285992611741450374) (lf 900814494413422636) (lf 801734199140040746) (lf 8486285992611741450374)) (node (lf 1056831) (lf 9150404808059149271080) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 141296640262156) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 1125974681821446152) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483200005) (lf 3490073) (lf 6567707499954620760076) (lf 2483200005)) (node (lf 101716168319113) (lf 1116988376039227438) (lf 891810589734125618) (lf 101716168319113)) (node (lf 9445588753034933305504) (lf 9298140890235679752232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 97866065387570) (lf 778329) (lf 778329))) (node (node (lf 112710479093899) (lf 3375433) (lf 747687707626749988) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 981902377450422358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 9150548926545760272430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 801732003941990438) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 98966516727957) (lf 3539321) (lf 1126035156303298678) (lf 98966516727957)) (node (lf 6936804533563976614036) (lf 8043699229632225706000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 8855364999165921312826) (lf 1744981) (lf 1744981)) (node (lf 1135043461982617780) (lf 945866977925742625) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14966841503) (lf 900809546141335580) (lf 9002902910864219226148) (lf 14966841503)) (node (lf 4094124061) (lf 7600977378459460927516) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9298239996915272777818) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 9002677715489687502856) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 738667311950757900) (lf 40134925950981)) (node (lf 102815948431499) (lf 918834390481076278) (lf 1098976173398786098) (lf 102815948431499)) (node (lf 127007486173319) (lf 7600869300864496861228) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105565) (lf 130851414220910) (lf 2105565) (lf 2105565))) (node (node (lf 113810124972175) (lf 3440975) (lf 1098969578073915430) (lf 113810124972175)) (node (lf 7583703057) (lf 5829855753602429288464) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 7600977391653600460852) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 801734202965245994) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959230598) (lf 3441023) (lf 765693307761541140) (lf 117659959230598)) (node (lf 12282388647) (lf 6346391613663047041048) (lf 12282388647) (lf 12282388647)) (node (lf 134705007206549) (lf 9371864833728054919240) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372063017957968363702) (lf 1098993768604794962) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 918823944785068062) (lf 1125990074984235044) (lf 1351717)) (node (lf 16980091053) (lf 7895963155152276619294) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 1157515273314795528) (lf 16846119123) (lf 16846119123)) (node (lf 140204578824415) (lf 7748380183268449107976) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 900803498022609030) (lf 3457325) (lf 801717706465624076) (lf 900803498022609030)) (node (lf 90673421238059478307651596) (lf 1116994973108994106) (lf 9076897071433748742214) (lf 90673421238059478307651596)) (node (lf 14564270217) (lf 7896134299634698403884) (lf 14564270217) (lf 14564270217)) (node (lf 958569) (lf 81370840047636) (lf 958569) (lf 958569))) (node (node (lf 10035389090458612408328) (lf 3440987) (lf 97866065215538) (lf 10035389090458612408328)) (node (lf 1378133375436881971) (lf 7895909104260166680592) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 8043618185729653817398) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 891810593559330866) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14698143901) (lf 954852740864573456) (lf 9002956945263654748180) (lf 14698143901)) (node (lf 8120639529) (lf 6420178592157042720796) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 9372026965513663807564) (lf 16577667287) (lf 16577667287)) (node (lf 1153058410315284696) (lf 141303753916524) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1324087980348211239) (lf 927833893154439208) (lf 945847188192903206) (lf 1324087980348211239)) (node (lf 12819325087) (lf 6420241649148895789096) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 738667307118895116) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 891787499989942280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1663115) (lf 3506491) (lf 1107962482066784268) (lf 1663115)) (node (lf 61026049810471) (lf 1117004868713644108) (lf 1108000964973789266) (lf 61026049810471)) (node (lf 1053955576194228362) (lf 7600896323561772761134) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 66528037642313) (lf 945846092506480676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422724115) (lf 3408241) (lf 1098993767329726546) (lf 3422724115)) (node (lf 64324987412517) (lf 6862963493724590800912) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 9298140897932261146678) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 1125997774183022642) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736230924) (lf 918823944382414872) (lf 7305676355290286866468) (lf 85837127663781805736230924)) (node (lf 67623924949035) (lf 7895981168451274506268) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 9372026966613175435342) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 9076428662987640897544) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 26940786663461) (lf 963864889196724268) (lf 9076599818465178959914) (lf 26940786663461)) (node (lf 96718788214909369626001440) (lf 8043618178033072422952) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 1157559254048997388) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 738668413609869324) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50029ffc7f1104605f29e1c7d50fb6341c3eb8d0d0d3633ac34e8c4d0fb2342c527841b082e10441af835b27fe2fe465981cd278609dc01b94038142004aa00cdcb0faa1f646858cf50b061f5c68686ff0f961d5448d87f51096245c3f988090fb6341c7a7869b19d61a74626841b08224ff49fb8277037e3d5410a871f039a2fe29fbc083014e2c4c0d693f6a7ff0d7c1b08bf900b62d4a9fec2bd057e2fe402c8b12a7f71f543ed8d070fae343421093f999d61a6c7a753f789da03829fac2bf09da1b7a9f9c3a70f354fc63ea87d91a161f5c68686450c7e1bf437f854319e94fbe1d685d90eaa1e6c9f5c91527c724bc4964ed98c92107420d80a701f93a4e37685310e2d39ae03792b497af33cc3018bd69bff3dac76c837f1df11b4e76a8dfb04aa3a32368c6d30c9e1b423f2c7d5149e4f8c73587d5082218fc20e818b17264fac7498dff1db201a400d8a4f0c92191420d841700424fb45a981090216041c6598cf500160c8c2a187e30df61f94178885506f208dc127808b03a22c4c02680fca7d71f54208863f083a062c5c98e6b149e191420b93eb27da2d4c084810b196633d41918543071e1bec17853ed8c8a107420b802b02b14fae3ea8a4f27cd4f9603c80129d273b646ff87d5083610449f28e92a7d3313413993e780fa004a9f1d3e300254f96136825518994f8e03b8e46a79f1bdc9e753e1837a1be41c982f0a7bf3b547ad827f1d654f7678e84a71ecd4b1637792c4a7b7040c97153d980ee05d29ebc39702e94f5628793d38016232c47b87e6a7a319a43654921872605b23fec9210ff94f3e3eb87d50b7e1e12987c845261e10ca9e6c56908914f2e01c8448a79301dc00953c78b4e14329e2c7d50c2a19329e1c2c9039a08829e0c7d10afa17cc31753bfa6ea22229ded37302fd1d1631b87d50e894eee0b08012a77301c405753b789de10929b8c62f26e2149a9d9c62f27661ed29dac62f26724ece9b388e2a73706c42f0939aa76321c418553afa6d21ee29d6c939127624aa9d5c1b107660f6c20f53a98bce4e9e2f58428a74b150409153a38232109a94ac41308064a529d0c6eb0cb54e7e1608272a73b2254219539b8c1219329ccc5950a854e562789394a6bf1f6c9af53978c6e18e420f46e78fb61b9a9cac60927264dfc9be85950c994e4e2ed85dd08514e4623784d0a71f1a2c366538d910e0ffa9bfc4f126fe19329c5c59d084d4e262ce93878b32109a9b4d36907fd4e160dc8012a70706dc0dc8220a7031ba439f537f88aa13429bec46f085110ee21d80128e8b134426b86890d991d063a086510e894dee03880aaa6f31bc439e53778ff223ba9bac7f3122d4dce3178823125e239274ece9d02f14dc6472936f925e2342475c7f711d618ba9b6c3ab10c122e631984d090c317543538261091e218447688b8a6d70ffc99c9369910a4d9e49d8938a6cb24bc4385363845200ec23053618b361d929afc4fd0dcd4d7616483b7039a37866f18de1083d4d6e16483b7039a09b29acc1cd04554d5e0bf830b104a21ce48c8872a6ab1bc432d53538d1e196a9a8c1cd076e0c829a7c6730cb53a7641483ff0fee2232729ce511ca6107a74dce9b1d3a107a9a6c8f710ad4d2e242846aa6930c3408f52c388d24b0c11b5347915a23229a2c66b0cb54d0e348865aa66f0eb499b53418d164cf299fc69109054cf6334865a8fc322543f088ab08d14cee3dd86690e8d1236232848c8f731f3430087b8a6731f343dc53378f9e17641ff817f110e4cd64978822a6671f4c36e933187fe240c482888aa65f14cc28d4927921a249a996c07304ce02aa995c6f50cb5235649d88d4917724ec45d48f1924223c2994d2c325954c9e18e81d4a64b19a43a1462790e221cc3f887f3110e20941ff862702fd4c8e3ed87d70faa360c3578d7ca64309fc70d52df8de64b7a986d30d0861226e470889aa63f11b49618238a63b1184213531b802600a4114485b8cc63d523f7c7ef10b54c6642c931780161fae3f587e8a62b4afc21853138fde2112988c845086a4c3e3f7889ca5b74b6c0f2530d91362384421530b88961092681c7db0fb21a0c3428d02a61310d4983c895124a231a456c90d11594c1619882e4a6071d2c7a85301892e10a2408c921102133be35986af19dd4bfe32f8f50a5fb118497dc02b00254be60158228a5ef1c0437f92f585c64b8428652f391c22332978c08f1bf54bbe47b88caa5db00e422252eb8cba3d52974c02703c54b9e13f8234a5cb115c22252e38a1e0b94970c8cd11c221b296fc7d90faa4b762b5873ca5b720f43f0886705c94b6632e8e34a5af009c7124839924220e296ac2ff05c51ffe49087fea5a723dc43552d188d64b3e00588ad121a1f8a966c72919594b2e036846aa5931c9c6c052c78cbe3d72962c7d90fae0c3c38c52c390b2309e47088b0984700d40094beb8fb61f643ea8c2718461abc5f552c18cc63b6295fd2a91155159e3ec87d50ace1cf295ec6631ec54aee3318f68a5733d7495bc65f1e9d4ad60188012a56701bc0148012a563095c74752af80de004a956c6651d0d4aae0f2929f04714aa64928894a54f243442a52a59af21abc6b952a38caa4a862b4851ca53f214c94ec92510794a6e3ed87d505221b3294cc02703c94a5e20d8409252b06e40dd829ea52713a415e86830db9) (ReplayFast.packedGroup 6 0x357c4388bf89a1701046e5487190e21f54685841b082e08ac111802d16a62a0c0094d0b90e21f5454187d91ac21f5c6b187db1abe106c20b8c5b0d3a3d3c33f86811a7e3044029822b00b24ee49f386d290e31f643ea8d610fb6357c4388bf998221a045fc487190e21092674c03101f52d56324841d083602cc058806f01f52c4e0d4935690e321c403887d51506014c0094871837e1f643ea8d610fae358c3ed8d5f0c92191431f841d0836105c2088ce90cfe1a0469f8c111a162c8458981ad1b6209cc0e68cc7074e21c40c58ba72536118411481590ce62d5476c81091cce1b5c732529b86b600f402d8b550b1604240a5830b86164d9440c48718fb21f546b0835b0fae358c1d387db1abe1a04608867f1a7e041418588710fe2206494d803d00b62d542c5814aa5371924322841b082e118411484290ce615047ae86d71ec63b66345929a80a71924322841b082e014c9b14dcd807608a26d8cb130faa1f646b087db1abe33a433f8d3f0d0230446858b2115061f5c6b1863f083a104462d869d1bf63d740458ba7264e062a589c7d50fb235843ed8d5f19d219fc69f86811822342c59087d71ac618fc20e84110e021bfc6638d59039a316c5898ba7023a062a685c649083a106c02c80fc9a0f3acc1a58cfb8662027a674c7d50fb6357c5fcc7d71ac61a547a74bd780ee0a425c9c0710025240e3fa890296a7106c208827700e609ba589c177049e1a7404580b31bf5228e3aa845110bb246c425c90511451f962258426852300cc00942618836105c98d409f8fb61f643eb87d50f9634346838d0b013e33a427485870cfe1f9462682b90d3a1b7c48087f31142114413080830faa0a445a9809f19d2192420e841b007a010c07e8b1284c31f543ed8d07013e33a427487d91a1619fc3eb8d0d0fca313434e87cb05721b7c47f87f110ba208c4258f5d0e0232cc1d5829116a606ac5eb8417082209840df8329023a4fec5c947e58faa1f6c68387d91a16027c674867f0fae34349fc87d505222d4c0d587db1a0e1f945fc80830152029c5c98b13057e4fdc40387f110464fea5fcc7e50faa1f6468587d71a1a33ec3808cb305222d4c1b087db1a0e027c674867f0b0e13a420d841104ee06fc0e6845117f2229c15e8215109f1fe44274cfb8faa1f64685829116a60d8442587db1a0e027c674867f0b0e13a43eb8d0d0f963d743aa869b123633ac3fa88a308a21f963ea829116a6027c674803d00863b64589429197ae1f543ed8d070fb2342c04f8ce90cfe161c3eb8d0d0f96106c20882911b621f94082811b023232cc5c983a706b61d5467d891504ee1fc40df93b08fcb1f543ed8d070fae34344258db11eba1a6c6758291149e4fb400980a10fc936c6148884b17ae027c3ea87d91a161f5c6868a4f0836105c20887011966046c9f883230df633d41788425014208fc13942918faa1f6c68387d91a16027c674867f0fae0a446864cfb81061f543ed8d070fb2342c04f8ce90cfe161c3eb8d0d0f964fbc9e1869b1626029c6754cf5a7da004a425c7d50fb6341c3eb8d0d0fb2342c04f8ce90cfe3d3c34d8ceb0d3a313437e8bd70b0e293c322841d082e15044258083014e02a40508b1317264f0c1b08cf490971f543ed8d070fb2342c04f8ce90cfe398c3eb8d0d1e9e1a6c675869d189a293c32486450c7e107420d8417082209dc139849f031602045c9884b19eb2d4c97d8158909706fc3ea87db1a0e1f64685809f19d219fc2c387cb06c204243aa8cb3123607343fa8bf910960af4023821497af027c2134291989a1a747a7409f9b9a00f4324864508c21f543ed8d070fae343404f8ceb0d3636c427285d51b9a00f43ec8d0b149e1f2c20d841700723d3c3408bf9045219cc0fd8291010601c42478cfb116e1fc440388e50c5e2f5c58982bf01b92f5e3ea8649083a106c07d80c1017a2f5a148c7d5013e33ac6e6803d0c92107420d80fd27d22c4a04fc4210faa1f6c68387d91a16027c5fc868106be373401e87d71a1a1f2c322841d082e33d437f85830ba21d5448a87f111a20a4434e8c4d1db22c4c0208b5302b2041429342918faa1f6468587db1a0e027c5fc86811e9d027e6e6803d0faa293c3ec87d70c92191431f841d0836105c208829127fa3d74230822b0452108401d8cf50e3e0c74732815916a6042c5c9809f03154ff63ea87d91a161f5c68686ff084233d267dc7d50fb2342c527857d19f610f400953c38fae1f5468683ad0bb206b43ec8d0b0f961d549ff891485231f5c3ea8d0d084233d43ec8d0b0dfe1f6c6838dcd007a1a746268a4f0c92191420d84170822118411582290076073433981fb0e3e3d5436b8f630522500c1394dcd8faa1f6468587db1a0e1f5c686841b082e4f0c3408bf927fa3734115869d0d36313467581cd084232cc38f87011ba54ff63ea87db1a0e1f6468593c30d022fe43eb8d0d27fa016c029805916a62c4c0d584ed280233ac2ea869b27d2020c070880728131fc445b848ea7d31f543ed8d070fae343434d8a4f083610446fd808f27d150063ea87db1a0e1f6468593c30d022fe402c8b1300b62d4c02993fd149e192431f9401280f127ca02c07f002550063ea87db1a0e13b40d58a4f0106038440387f110464fec5c9809f813e004a9fdc7d70faa34342ec83ad02f94f0e7a793c327f6)) (q (ReplayFast.packedGroup 6 0x1f5455a8cab80ee098245bc7d50fb60364324841d083603e4593808b1bb5221e11e87f1104632aa247c23d0fe2208c3eb87d50fb636b42ec81a901b21f646d58649083a106c07e8b2708e636246bf870119b6123c9f9808b18de073445b8d4f1b62046c44348b781b21f543ed86490836107407e8b270fae36b42ec81a9047a1fc44118d7f0fb236ac3808cdb091e4fcc046887108e610846c4448f8fb61f542398d890c92106c20e80d901fa2c9c45b88230fae36b42ec8645082e041467a815916ae1084438808d09ce34e42474d7f8fb61f5411e87f108e63624324841b083a036407e8b27125a208c3eb8dad075a17643e58645082e1e6c655810502b22d5c0848cdb19ea1084438808d1a73357c6da81cd0082309267ac7d50fb6107420b8645020a05645ab810919b6192420d80d901fa2c9c6a78db110c207340458c6e99571f543ed87d71b5a0eb42ec8bdb835205ea443c7d50fb6192420d841d01b203f45938645082e05646dd804316ad11ce3ea87db11a21f5c6d685d90fb236ac37f85830a4e1f6c3ea8645083a105c082810b08e521863ea87db0c92106c20e80d901fa2c9c3eb8dad075a17640d48645082e05fc6da8105008611ce0ac8b56847b1f5c3ea87db1b5a0eb40d480d90fb236ac324841d08362064a1b8cdb047a2d5c2c583610292051c01e810b01fa36245938041008630946a78473037e0734637808b056e108443884e710c111ce20d8417045508f648a80d90faa1f643ed8dab0f96192420e841b287636542be823d164e03f49ab8055184a0d7ca1a8752847b1f543ec87db1b5650ec6ca882f035208f41f88355013e04a45ed85ff032508f648a87d50fb650dc66d87d91b5650ec6ca857d105e06a43e5823d285a50cc3a8423d910e06a43eb87d50fb636b41d687cb047a0ffc4728cf527da107420b864502b2035c3ea87db156a018400987d50fb21f6c6d5857d0fae36b42ec81a90f96192431b8d3917b617fc1ea862f1956139c27188711afe0314239845709a134e63ed87d50252027c1e381671a7133d620e84170c8a05649f687d50fb21f6c6d5857d11ca1f5c6d685d903522ad43e5805b1a9e13ac31793c10bfe36845ed8169002508f606c87db0faa2ad415d82b7056230946378cab26b608f467a814d26b150ee3ea87db025604c45ed809f07a220bc0d4818ca86f20bc40c87d50fb606a43ec8dab277e2d5ca1b861f0afa3654095813117b6027c1e88192a87310846a7535780aa015c9ab54378faa1f6c3ec8dab10324efc5ab835b0fae36b438087cb122a1d4441781a9286a3654095813117b6027c1e8818ca86b20bc3ea87db03521f646d594338e4e027c0948bdb0bfe063aa15c5410e3d4efe1ad81a90b1604240a343418fb21f5433883410dea1cfa9c7d2af01f54e0604d80129d2715040904dcd8fb21f549c047f58fb21f5c74944a99232206a0f6c88907fd036606c942a83d31f6c3ea866b271d04be9df83fe81b307a406c812f0c92107420d802b01f507a601594330faa1f6c59386490836105c6e687f51a9e13aca1a822903d207b43a284a8a86b00343ed87d5156a00cc13047f580a650ca254d4330faa1f6c59387d91b5603645ab858b0356020c3eb8dad0f9635fca1a8cab0da20ac47208e2501ba12a4253880b1c521fd424b88e910e2175431754358fb61f5420d840903d20a7c153868b0d95373620d84171b9950ce3ea87db164e03645ab81ab0106309402082bb28661fcc40480daa86701043ea87d90fb636ac1b0858b0356206c0a454318356052c070942f90362464404412f806a00a4019812ea66f362408e8cda825f1924322841b082e08a42308db0824f060409040d981061f5c3ea87db1b5a1f646d587cb0c92107420d942b27da049c015812d025e00c498d810517b6027c3a08d9501f62ec40d3835507a215f42ff8727164e17641d69337277a03646ea542d8fae1f543ed8dad0fb236ac37f87011b12046c66d542b8fb61f5455a8b9290ef24ec43b531b8fae1f543ed8dad0fb236ac9f681192636362437f87d50fb21f6c6d5812d025e027c3a08d950e4e3da29b9d37302f950a61b087510296509e48e942591da207aa11c07b05214a6e341929aa8431f6c3ea866d05361b32a0fc1b7002550767878f27094e3d42a0dc3490e7d4fce1d6817ea6c71c049f953578fb61f549ab867f26c54d5e3ed87d526ae353a9acc41b082e4d62685c6811a15506640d891911cd505e3fa880a8fef1e6c49a87f7105205eaa0ac4a71b01504e0a68460a82323f4a07c93b105902e605c80128ff718bc47187fb105a0642a06c51f0851502e492890aa807056c09c540182b604ea9ffc1030fb21f5c3ea86e90e7a1cfc38c854506560bcc9fec50b25c20b829fcc7d90faa4fe25a9c41b08222d4c13793fb8376004a9fcc5730e794fde42092d305c14fc620d841104ee2d4c05653e9829a04fa9e1c7d90fae196438c4e659e263cec2a68f5e9abf1f6c3eb87d51abe39946d653b1810209ca683cef31ebe105c2048d06a6c71a1461241d3836e074a9abc68118114c6e3ec87d70232045c38f529b808a372a733c11d0e2d399634f8c709abf1f6c3ea8d5e9b631f6c3ec87d51b562d5c6128d4f0d0a011c6e54d61872e05b26afc69b0d4e31ba69fc54108512fe61a4874090e31f643ea8d610fb6) (q (ReplayFast.packedGroup 6 0x2ca46858c288e9f1f5c3ea87d91b5e33d40c893ed16b20d845d986fd01b21f2c01e874f114635423a6c7d50fae33d40c893ed16b200345d9841d0c92191420d854b1aa2118448b803501f602b22a5c7d50fae33d49f68b590fb236bc1b086fd01b21f2c20e86490836228c0218ce9165106463ea87d7176606a467a86fd0fb236bc06c87cb0fea2d546a884e90cfe161c79a8d89007a228c22883f106aa0d8444f88a51a1a2d6449d88ed105a247409881290e9a366c5ee854b0321362606c87d70faa1f646d7867f1576107432486450836105c0ac8dcb16b2010c594938f01f92d563ea87d71b1233745d98cf50fb236bc55d80d9083a191420b874f02b22d6411e891716aa4d646148d0b27022ca248bc7f519ea1f643eb87d50c7e18dc21084971b161c5c08586eb1cba39b472c85c30b4e369a3a7c7d70faa1f646d7874f06be0d84614805b16b11d3e22b803d0fea33d437e87d70faa1f646d780d90f961d3c5ac858b1b561a04614805916520afc27689170ea236b46b184211b16042c72e8d951cad36b60d4808d101703844058905103a052248bc0d909da0afc3eb87d50fb236bc2c581a9122e247448c88ed1012207c070814b011a042c6b184211b1536ae3eb87d50fb236bc3a78b590b1600f40d486fd0f961d5448e88ed103e05223a7c457007a1fd40d486fd0fae1f543ec8daf01b21f2c02b805b165230a415f84ed0d023cd47878d951eae1d3c37489170e2e246421088091ac602340704d958fae1f5432286370e4215342ba8d9a9b131f5c3ea8bb319ea1bf43ec8daf01b21f2c20e8645082e0bcc1ad8d8916b2056401e88a31b2a3542451c4e90cfe161c4514d9599ea107420b864502b21f5c3ec871f0faa2ecc210805700b6358c59481d3011a4fc405987f29b131f643eb8cf50faa36bc06c81090cee398a67acd9519ea36543eb87d515764c9c20e8649083600c4015803901f636226cac7d90fae36546d585410e3e0c7401c87d70faa1074324841b006200ac07c8d899b122ca26d5c5411b2a1f643eb841b08221c7c18e826d00fa36863eb87d51576004a6cac7d50fae34fc0538b2901422aec6ca8013007200ac6c44d958fb21f5c18e942a9b1303643eb87d50c92191420d8417045611846bfcc292536354267ac23d0dfa33d26afc2571d0d353e2ec93f3164e1e6a67ac10501b21f5c3ea87cb00e206040098abb136228240d4869d0fed08f63ec87d7047a33d42a087171a7319640094cf5847a004c637c1bd18dd336e2b4813a8fe71fcc4384c6f882e10440db831f2785309622b842497631ba49ff851f0e2d2d5e0d583610b16051ca1387548fef17641d687f6964f24d4414c8ed10512b8e374865a906f065415347f98ff220da443c8711abe221a496c68106be4cc436f48d188ae0182411c0d90fb21f5469e8681180508f6324863f083a106c20888b700fe01dc03e80f9047a062c4118871110f1f5420d84111bf609cc430c86115c602445834861811a023c5c148238c7e01fc324849e8fe33ac47ab83311ddd08f6324863f093e34fa06cc41101b218fc20e87d50fb608f45d8818b104634fc55a8649280e00ac41180d90faa1f6c11e8bb1082218fc20e818b0fae1f64a1587d50fb6036431f87f1156a19244308039280d21863ed87d50822036431f841d047a2ec40c5811d0c92191498e4823904621823f8c7d50fb6192420d841d01b203f459388230c7e104411e8bb103162ad469f8dd31c8e1fc403b8c2500822d5c98d80129047104406c863f083a1f543ed823d1762062c3eb8dad0fb236ac37f8701266d1fc63ea87db0c92106c20e80d901fa2c9c41184110c7e08f45d8818b1a7e1f5c6d687d91b561fc466d870110c3391c3ea87db00ee2ad495a482390e203643ed87d518de357c97847f39abe37ea3f8c41b0822073413b448f80524f22239c7f311a6149a11fc3ad0bb21e5c9f58750847b123c11f823d0fe2208c06c87db0faa2ad4324863f0836105c208840904ee127c637888711a2378412b8de701024bec239886128723622468c8870faa1f6c06c8411083608fc13b8c6f0c7e1924247849f156a1074045825b04ba2c9c73b80fd01024bea443c7d50fb60364208841b047e09dc637863f0c92123c24f8ab5083a37ec369808b01022c9c97d80fc891f08fc06c87db0faa106c208887104ee31bc6af80911bf5090e01493e482f706a4082817a847f221c247823d0fe223443eb87d50fb636b42ec80d9156a1f646d586490c7e106c208823f093e10846c486ff0b06149c0858b5700b64bec9d881d0847f123c443842910e203643ed87d5156a1f5c6d687d91b56191431f841b082e104449686fd0e02336c69c81050a860c8c37d8cf51bf600ac3c98d5f0026380c1398243047e1e1a67ac0d90fb61f5455a8649083a106c2088cf49a731f543ed87d71b5a123c443823d0fe221c441185d90352036455a8649083a106c20893f319eb02340488b2718de03e402793e504e524b63eb87d50fb636b443883ad047a1fc449685d90f961a843cd48b78c9218fc20d841100fa01fc139849f1abe21c2443c7d50fb6036455a841b0822221c0828d3919ea336c0848b5727da004c03b807d116e09cc6374d39891e03643ed87d5156a192420e841b005601849e480f899eb123c3ea87db039a086c63788b70fb6) (ReplayFast.packedGroup 6 0x1f6c3ea8c7b192935263ec87d501b2366433f8d489cdb33b43928d6c9b0b148c3a58d849cc7197c75c4c8d8d021a0c6464e5d8b7a147272cc409082e0d2c7208e151c96388467dc7ab19f5348e0ca8140983b1f643ea80d91b321a0460e4ce79aaa1f6c3ea8d1f0d5e348a672c00b112a24943ef4bf5924a4e725f9c7db0fb22fcc6818ce50d02339a5f9c7db0fb22fd45fb867f17e5391e324864525f9389697d822898ef1f643ea8c76994319747af4c7b9ae21abc6b54c7798f63284392872318ed32863ea87d918f6027c3938ca09c1700c40ca80d491eb249447a47f1882e10241a587f1013d380e98881e49bfb0cc47744dfb9ed21fd47a24d8f9b1e1db46c84dd58a8a10d26e9c661258a3a326ddc7f10cba36d67598f5f06623bca66fc7d7013e337c3b58ce09b631dc43b780529b5f06540ba4d0d9a1a194c95a4dad8cbe19743fa8f5c9b573d3c77786631eaa19949628e869b4f34746bc876d1aed36867ad84a71e25366e7ac8d958cba3d8268ec7d70faa3474691876b1a41362e33b8f4e9a271f5c4388d170ed6344a6c4c06d2585360e7ad8d7f8cba3d4261bcc370d5a30c26a8d2ff1ec5343603b8d0d00fe38a2686c0771a19350e6fe825b1eb534366bf846300fa354420d84091a1a0a9472080711c72118c324863f1a86127c6ed827f04b6122c6174d7f80e201f420d841104e5358e99482369aab1acc35880d89a87192431f849f0c6e376c7148e151c7219b4339848b09aa390471284a71a85354e32e8f2a9aa3354476a4c599aba356c34e8c589aa319747674d4390e21f6c3eb8d530d5a315c34e8d549a831b5c7674d0d8c9e192431b8d0d0cd61342645cc8b1a861abc6a04d0d8fb61f5420d84090da21b2c336829e9a17010c15b808b286133d63e982bd0d061b7a47cc6b708d2309c47c4c9f8c2215d263dcc7b259a327a674d29f0465337628082d301f532be1e087a498e313bc9c84c2989ee177432646dd8fa61b725fcc4ff01f12f7615986da831706c40c5423b84764e7a5d9c2cb04e52d660a0813d00560db40ac4b55875a1e62594c6310c6a127a48bc58f0c1e13c432648b78062032a451c1a709ba1fea0bfc1a90752022c0bf489f8f9e1744384879a910f0bfc1819142905b1bb429a851a903f18bca0c8146901f01d423e480b8de21e1a3f9c27d2665107698781e280a7107402987d70faa2aec95a4567806a4f2221bc543084d107603b8052865319bc2b3405980e6004a029c81f0fae1f543ec8daf01b2014c3408c2900b2106c20b87f30455014e0298f5500b2199c74340598fae1f543ec8daf01b2228c02c87d70faa106c40587d91b5e036420b822918521a0471a405986521f5c3ea805900a61f646d7880f086e20b40948741083920b644f87d70faa014c3ec8daf02820d2420e480f80b219cc3ea87d7113e014c3ec8daf089215cc20ece471c6a1d2c7254329913e1f5c3ea8abb0652004c40786490836107440580fb165201645ac80430082354461488b7122e10dc41681e72806221a48bc6490836107407d9401110f01c4090811f00fa10849ac8886916f1f543eb86490836107440580fb1652203c0208c29082e08a2407c80b00b2014c6e987d70faa1f646d780d90836105c6e586810e9630a46ea82290ae62fe2405c7f3103d1f2e1af82148653016444f87d70faa2aec20e864908360ca459480fb01f2115c212809d00250ca602c832908ae1f5c3ea8329101600f406c84ed00b210ac44f87d91b5e2aec3e58d510cfe161c22788a5002623b445b890727e9202e01e80d909da0afc0d6805908561f5c3ea87d91b5e020c070880f1122229c3f98d510cfe161c22747f388ae0162194c3290fe5159e37985668fe71f543eb841d082e19140ac8b59037e036431f84110316382c5d9810b0212362c66e87f3011602346388d63039a10846bf47f38fae1f543ec8daf01b2105c2048db5101601046a88c2908424d743f940598c9201643228461103f1f543eb87d91b5e228c06c481b892e01d4056480b8b1613b415f81ad0cfe010c07084510a97203c44888a68653227c2a540598fae1f543ec8daf01b200f471a867f0d0235446148b5500b601645ac8b2903560d842c584ed10161f543eb80d90fb236bc71a867f1aa21a0461480591652016c5ac8b55007a227c20e863f0822020c194821b122e1aac40d810503162ecc045810918e2073466e481b8106036427687d70faa1f646d78b590b160d840d58abb0f96052c40f88ed120e1b6c45b80128653020c06c87d50fae1f646d78e350cfe35443408c2900b22ca4276805b16b2162c1b081ab16aa00f4194814b1036246440480de8653014c3eb87d5083a18fc20b8411020a062c1948bb3021233725aac0d90fae1f5415e82bf1852016459449178c9218dc20d840909ae0a9c416489f81b21f5c3ea87d91b5e227c451cd510cfe38d2416c7d70faa360c06c8caf0d6220b244fc6490c8a00ac01c8460905b1f543ed86d11c812036483874f91da20323a6c2bf09da0372246c6e90e7906462e4848c80a7014c2088cf50c7e10740c8818b0a9701c46d0405380561f543eb8cf527da2d643ec8daf01b2107432486450836152c6a8805308c230a401a8d0b01f62ca20c8ccf50fae1f543ec8daf01b21074324841b03224fb45ac874f0a961d346a880fd00a6)))) (q (q (ReplayFast.packedGroup 6 0x1da42e1864905d2133c0dd87d90fae33e47778f271e6a507408185a71aee35d432d92f70dd23d52099c63f0c6e1da42e1864905d2133c09984a719e238a2099cd1d1b6204ca67ccc951b7533be1748cef1ea133c603c8dae99df0ba494d4ced992a027c66fc6f519431f643ea93f08fe31e4c7aa41338fae1f546d3409f83ae0ba43ed87d90c9218dc20b8409013e1a3c34892f1099e04cc1a587f11e623d9c7808f6d27ba1d141988cef27211fc609982e903ae360c3a287ab19423d5a3a2c0d90fe21b5c68341338c920ba431b809f0d22133c34792f10caa1d140eb87db0fb21f5c1c7813319da3cc47b38f6d1eb23d849ee8cdf0dae35ec391874b1ad63dac288871699db19241748637099e1f6c3eb8d8319da3d5c7978f5f094e1b5c06c8d1f0eda35f2676c2d70c9218dc26781d70f5636ac66fc0d90fb21f5420d84170dae3cac2538d810e961a047ae8c19258a088a04fc74500fa0ba40dd86490c6e027c9ce92b509ad027e0eb8409082e1d1464a81bb0cb61bec1a586ed279e0ba43ec86490c6e133c04f8f311e023db47ac8f6b27ba0cc43a58cf0813f19241748637099e075c3a293cf192a06ec32d86fb19f61bb466f8e2503ae102420b834b0fb21f543d587f1013e0cc477c8ee50e96505266fc2e90dda354264bc07901a91d160eb82e90c92191431f86370aea1d1432a868f0d22170c26792f1026633e467f8ced192e4cdc79893dd18f5325e0eb8409082e0d2c6938c971bfa337a676c1d70812105c1a5864905d218dc34884cf0d1e19142ba83790482343499b8f3127ba33b2099c07d03760e3c09982f09a571eac06c4cff83ae102420b834b0c8a18dc2ba841b19fd1d163a281d705d206ec20d840900fa093495a82a68e8b191431b857503ae0ba420d841708120e3c1a5874519ff348c153474585d20e5403e81d70e8a382c67f474583ae102420b834b0c8a18dc2ba8c950fb6192469187449a1b18fc31b85c303ae33e420484170696325c6cf8c77013e35546fe8d0c85d3325476c8d2b05d23ac26b4cc951ad134ae6958f0f05d30ba464a868b1b7706ec6b4c65b0dd22fda695c7d5192a1f6c34586cb09421b3413c82e927ea34163748cfda61a2fde32f865d1eb90ba664a87d50fb61a2c36682971db20ba470a48958cc63ae2416cebb1d4a1f5c3ea86450c6e15d47568ec3020610d444a892510ce231c287850b0b4620b417183791b621e2c75e482d8a3e1f643eb82f30e3e3ae43a587091b2d0ba634586490faa32543ed86cb0c6e1b3414b84d126ba3b64204841705d20d2c96b827917ee3c6c7878f1d1dc20cc40f2883d124a219c67e85bd19be0de496d80ff1cae20b46b44cfd8662027c3ed87d90fae3c2c08193050eda341433b8d0897ef19243ea8c950fb61a2c36586370d9a0a5c268808126ba391c2de81bb0cb61bb476c8409082e0ba41a58279094233f47808f6d1eb23dac198874b1a56340c5fb4cfd992a3b646dd8cfd1c4b4c747ab4cfd8812105c1a587d90fae4d5c04f872319fa1dac6844bf78fb2106c20b8e2517ed4d5e6da83310e524d5c77c535d8fae1f541ca85c10f1537f62a68dfc9c8f0ba49ae8dbb992a1f543ed868b0d9a09e436584a11db236ec70142e98d1606ec9f986ef05d235a478742e98376325434587d50fb61b2c25086cd04f24fcc37d82e906564d7470142e98c6e06ec64a868b0faa1f6c36586cd0c920a5c2688081071e4fcc37d86ef05d2391c31b86450c7e109c212854318e204740b953f5992a1f643ea873f0e7a0cac2a28e02a7e7325432d53f186861cfa1c8c7d70faa1be41c852b1a5623b5a964c7d90faa4fc4964809ea7e31c8c3948cf08fc71f8c00553ed892e11fa78acf150dae3c4a9c8d3911c054f963fa8f54a787197478953c18e961caa46cc8c1120a23629d8c20b03c54e762de8482a7231c8c678538f8b761e12494c8f712514d6622b84429cdb00bc0094d719cda35c2994c037002535be9948f6499db1f643ea8d711ada33b49ac87251ebd34363ec87d70faa35c46b68d6f18f63d9477a8f3d1ece1c946864e539ca63b6a9c0c5c10f094cde78e93371ed93b0e7618ebaa6bb3b249adc65d1cc94d663ed87d71ad635bc34e8c5e9d933c3c7ab854d1e693b0e752854d1d59394e764854d1d853616322863f0a861f6420d8417082210247588ead1d72361472953578f26014a1c8c3910f0d04ce0ba813300254cde2a68f46a6533c542a68f3c9b3f1eac75a8ef51e7a3cb41988d9ea63b197c7b4531ba58a19847474e598fb21f5406c8da50d02308267fce591c99337e66f8db10fae027c66f876d19fd367e04f87d90fae169c67f8cfd0eda1c8c9ed4d2f8fb61f5c06c8d9f0eda34ba988c5a30a1d4c3e2428424a61b216c7a752ff8dae3aca6b4c65f1e3134b63eb87d51ade35c43b58d689a57009c98692989a4f1f5c3ea8d271b6234b43b58d2a992f1f6c3ea8f651e5e3d1425385a7192d4bc678a8f1d1e363c4c966c7ab254b014c6c7c69501b1325e9528c969a4f1f5c3ea8d8f1a4d4b0e1c7824ca53f198c7a0529b8cba3d6a774c6771a611fae00587eb1085380e0138e029a4700c46914cf98812105c1a587d71ece3ad47b28ef51e7a0cc42a6809f19f21db4686c76b27b533ee204841706963c5478e8f1b1d4a33ec7704c959a1a38d432e8e3898f7) (ReplayFast.packedGroup 6 0x40c3309105066201b445888cb05ca21b443588e111ee1fa44668857026608dc28f81c70016009c011842724a2115c7f748cb8cc244144588f491e9a09f413d833100da0de41bd8c7b0206143c46388cb119a249447b88e1121622bc436872d0e5611b417086010f6e0d6c9b4490f87fe224444748b18a8a153460e92508cfb0cc403691c1237246c4081890f19de0de485688b10cf933be172823919bf4d34435467d82060cc433e850f18f7168c42249138cbe470a33ec8c7124a20f448581df0cfa1caa487c1030d0e0cc413c90ad1162243c2d1884506f20b94433892512161cb439587a90cf619f4130919d0cd6132c36a490f820601b428788cb11ee22bc23684a1101522c62a2854d183a46720edc65d03b522260ca80cc90ab00d42244845832a4f620edc3310cca46ec8d781030cc646f437581db121e1a9412d903d108a2384421886d18f608bc982484583b6040c343833100da22c444484690b46128442a823906f21e3c3d48c7b108a220c489872d0a8a15348cd866b279531ee0f2929903be0084011919b03fa42ac7d780e311a121562508279101642aa0edc1030662214c42c8855124a2384486883d0fd22334434930505c20de41bd837d03b6079494c80210046466c8558faf18ef19ac26592e4921f46f437581031d0246ec742833100da08dc11a837906f60df413d90ab18ee243c470886d12220b84395872d06b60ffc442888f1276224449c891f0f6e187c3aa490f82061a1c19887e9119a143c2d1878f0f521cb4487890b11ee2494420886703b60b8263bc5450a9a466c60ec66b0072132c2244889919a22c4965850d090a50320edc06d04f209ec855807703b6078c013919b0996202a0edc2f31d023a140ed835700160ffc44489191092085400a8017207a44b40c0812502e6147c2d1850c97ef198432e91b0901701dc70544d98cc219748d344d3a68e143a20ed0cd04fe42e2154c4d90c6a134a151c2a3080a0aa2121c1bb04850ba660e8d5518ed09de24b827684c3009c20e41338206142a04fc09f27863c3a04fcc950fb21f54099809f0de64b7204fc133013e32543ec87d70faa20b4130868f0de2202c3c2873f0e7a0de42d1832b0a8a0d2475093db1d590986099809f192a1f643ea82e90caa1a4439f834904c23852174c133192a31ec17483491b9a2fdc71a4c978dd2354263dc133192a0ba41a48c9685d304cc04f81bb1ad23ac2130c63f0c6e170c32482e9099e01e404f81bb0fb61f6475a8eb11d7a3ab475485a7094e35cc6ba868104c2305a416cc9519bd04ce3eb87d518f61a4441681330dee4e3a099c82d18f604cc04f8cfb1d7920b663d8691010204cc416848319de17047264cef98f602044168133013e33bc67c8c7b0d22027c0dd8c951d62196c3758e6299df33fc75e482d8c6e31ec04082e90c92128426b8cff0c8a18dc2ba8cef18f61a44099809f0376325420b84091d623aec75e834b1d423b0c4168021004a370c9f493a11b0933be04f813307223af463d8e4d0d2202040dd828f258531ee09981bb192a31ec6cd868f19dd31ee693809f0266343432482e90c6e133c0dd86450aea347c68e8c7b0d1e01f41ca824d1a5230747254d2983de004a63dc6450c6e15d43ed87d91eda3d6499b8c1d1ada31ec6b5868103ce30521c8c68f0721349e04f81331a1a0ba47208d1f8c920ba431b84cf19f1343632482e90c6e133c0dd8c950c8a105c2048eb51d763aa475e84a70d1e0e441a58c1d0aea33be37b865a983b4b243ec87d51ae104ce0998cef183a33ec04f8eb11d761eac97f80d8983b0ba4677809f0266192431b84cf183a343268ec4a71c5134363ec87d51d623aec75487ab094e36043a587f51d7133ee348808105d2192431b939d19fe135a676cee91a5d091633c8d7a826704cc1228cfb006e33b4682c08127f533fe0dd829099f7027c75d87ab0e8933b612286450c6e15d43b4809f05d2192431f84cf0b8633b467d8ec919f2392c3d5854d01b21b5c79d4cfb8c920ba431b84cf1a5a129c7148cf980fa0a3c7054ced8c7e18dc3b485c30c8a15d47618ea9094e34b2122c1330c8a18dc2ba809f05d23ad477a8f651ade33b412247e78fce002a678c0370281325e0dd8c96848b3cf408187690fb21f5431f86370b863cb469385a706f236346c8872525c504ce1228c1d026533b604081bb2651325e147803303f530760dd803727cd04ce32286370aea027c20d84171d623aec76187ab026630743a58223258a3ae2122c6450c6e15d41748f511eca35bc099874b26363d8a099c7d90fae1f546cb8d990eda0e3c694409f813e04cc34881bb192a341432d4133813e325417487d90faa192431b84cf0266091432a868f0e7e1cf47988f1d0656151409b813527ba380c13c8c971c9920de1ca880a848b0ba431b809f192a075c96f863f048a202c2e181bb0836102403e8175106e0932405c7d70faa202a122c133072a366a099c09f192a33b496f82e90fb21f5431f86370ed2170c0998f0f1e163b8478385a7048a195439f873d1e2a0cac2a28d2f06f24f6a122c133013e32540dd8f130cc62b8c78c41338c920ba431b84cf013e325467692df0fb21f54677813306f201f467882450caa382c39f873d065615147148e2d1c42169c9ed4cf199da027c64a92df19de04cc1bc863f0c6e)) (q (ReplayFast.packedGroup 6 0x1a9434b823510a6216447a92f31d6a1ada3c4c78b0caa1e22796c84521551ad632e854504fe01b401c86b51e56216478e8c27004611a47d784a126b13cae01c865d00da08d412d8699207a23e425084490ca62e4a78ec853253a0794195833127c2464a35ac65d04fe12143528697184a08d47d7885300464a7447a81e50e521ad278dc077101621140ca85b9116e13d426745af8aba21142d7864c9e334bbc2854f0f8cca19748b9442f894e10ba785c83507fd3c1e3aa9375127d3c06852918d108a040c9884ef9906a21fa774c02708653b96080901e9dc323044724ec3884e10942c685e30c993af62c887629d0b0de40b64d29829a018a1c9c34b03b70d9c09d403f96aa197474280210d56118c282876903b61be40de86871d863af43328663233646f49f08d2907260cac188912d020200fc44d92f30866142c76cc44b0a3e109a01fc02100da210c48881e30f52231c46790ab25521fb40148433007e3eba761c54d268a3b0a742c65d1d093b26395868503c53a1675e86ab08c614143b481db037a01b43328663233646f40138d2917263a14188903d225a040400d93169d0b244442c88430d0e1aac23185050ed2076c75e8ec90cca198c8de8ed92336009c7428e810df206f403693e117260cac81e872d0e5607940f1848b04fa09ec1af825908d53b6637c88ab115e502c97793e11a520e4c19583110f5204048964ec98a9a3b0e332919a9d7b1aac23185050ed2076c37c81bd0d0e4d1275cc4851d6b1194214851f0a113ab622684329d5307f40e84e2d8cba38b2752c21b039d3a8635292ca82671094214844b0a3e10cc98381329c5b38b40dc8e9d9a1a441a731d31710da0b82729c0170fd933e63368cf89c5b394c7164e57972641f2729c66d0d0e06e49d04e0b870e382a726c6eb0d0e1e3c3c687c10f3e107a723c3130432074a716c1b90cc638a668691089c4b0b8408681329c4313ec07d4e0b871a107a6fec5a302e137362cf81229b770c5c0ea4daf8bda0f040c54dab922a4f8c3cb4da7893a10a26cbcd971b3f197433291ba9b2f19746cb4d9985a21b9a6cbc6870cda06e43328d918cc6196c37591bc851301dc0ca880b019a0a2407e4d8da68e4b2a6c2c3bf0f4d36062c684269afb040c291830127f935ee375879d0f1935de5ab907c9aeb464c19f93e09ad72d5c81e4b5596aa35ac8ba81b71a1a42ea6b9c6870cd633e26b8d40d026535be32f91e89ad7197468e48a387aa228a6b4c14d024135461878d289a9f00e4696c1b7172534a637c839305dd349e11b82e31a3f093c17981d49a3b2d548b981b72172343603b92b49a1710bc2348cff88964c3a5facbf50fbd33ee33191e699f306dc9d04cf580e206040b94cef88ae00bc02f4cdd891611a25eec86f11652d5e01c8b9296ab199433091e28f531cb428787a90b461e3a496c2bd12592c4e0d493bc927706a474e492f89d6342a11fc7cf047d24660d48d4e921b0e9458949058f9e4fba477c7d12851189e0d486268fef06a43fb48ed813e394a474c7d317b9239e3e88b5691c306f497d48a58f9e2d52448c7d126c51d563e887548ea71f443a9417d835205f20bcc1a902f11ed63e687b48f6f1f343db47b18f9a1ec23d9c7cd0f65036e0d680da8ea31f443a847958f9e1e52070c1ad01c103760d680dc8db31f4c36c46df8fa61b7a0a5c1ab0295051e0d58146828b06ac0a24149835605223cbc7cf0f2d1e6e3e7879a8f331f3c3cc46db8fa61b6a440c89111012196448886490572244415488391da229241ac8ed10691fb644187ec90df220c43748179106205a40ac8e11029200e4708802918324144604863920a218a42fc90510bd235e48c88d691a7246446948a19232228243cc91910f1237649788dc90fb24bc43e48db9276236a400c90d100118be477862e91cb23a431748e391ce18ba446c8e50c5d222e471862e87ff22341ff47dd91160ffa005c7dd00151fb63f6800a8fbf1f7c0054caf8fb632543ea86ca831f069c0c7418d834e063206fc1ad01bd064e0d38192906f1a3c41b4c7789d233d2638c60918e130763ec936097f31f5c6574939836a2fe211dc3b10475227e1d3889e8e9b06b43a6492580724f32485cc9527f123de1b59350919b355499140fd836a03f207bc1b501ed03d60da80f481f706d407d40f9836a03e2123c1bb048d1b963ed86e48dc71f6c37148cb8fa64a4a0acc1b302b107ce0dc81f283ef06e40fb47a78fae1e9a3b3c7d90ecd0bc60de82f083f306e40fc41fb837207ea0fac1b903e91f263ea87c88ecb1f643b247638fb21d8a3b0c7d90ec11d7e3ec875e83a306dc0e841cf836e073a0eac1b703a90bb60de82ec85d706f417542ef837a0bba125c1bb049509360dd824c849306ec12447c78faa1f1a3e2c7d50f891e963eb87a48f471f5c3d147a18fae1e82458c1b519b907a60f4809e911f020499f484992322122442c2e519be08da435c3ff0c5e4ddc44741db83b620f626c85a58cc2199493344d989b246920edc1db0b4a48cc33091948fd3197491745a58cca19748c942598f5201b42d185a50f1e1edc1bc8939046e24ec12c867d910a0ffa0edc1db0cfa1fa45fb92728fd30cc403681030fd2198494088b1124a20f443591049163214c4338235038a0b82435c1e525320084011925118ee3fba3f4c6612502) (q (ReplayFast.packedGroup 6 0x2f7411a8239049e0de40e8878f03fa168c23588ab253a33e40ef4bdd8dee216461392cb0b46146a47dc65d000e06dc34386f70cb619b40db93c921711b4600381b700da1c8413c86630cba2f746f988fb049e096c11786a503a207f47988e5705e606dc34386f70cb619ac39084a5061e1b4467c84a108d222ac457929d25a6078c16f8027243d23ee00381b70cc6197447d8d89a792442247dc007036e1a1c37b865b0cd61c846f9827908c614c42528313084e10a460e88fb090a13dc38b86d10f3a128424f8d8906f21e3c9578c709be7197433186f7036e08b439081d303aa0b246bb91091be64abc1394df383aa0ef41d885bf00ee05ca6bbc5311be6109a5eec279036e1a1c37b865b0cda01b48f38531084e10a447d84851be60bcc252830f063a35dc36891d5227208bc25080ff08d22f741714df383a61c6c1b98c1c9aef14c421484850d0e1bdc25286d1094236241bc85bf0f1d33e619890dd255e417a252c6f70a620c4c213851b183a1ddc38b40a1814212947954911876e0b0420f483f8cd61112252c9110142129400381b700da33e40fe865d1e3635cc925802703c220fc42092a725a608d412781d5264e0bcc187915b245e03fc7164cf9800e244405084a500da07440e9824f046a214c32e8f1b253a35cc187924b245e0cc494c49118142001c32e86871e3633e48ef43339bea37cc20f40a1894a0284003891100da198c32e9287066607f47b38d5124690cce0e9830f1c5e48d2050c4a51aee244432e8663004e15343438007036e01b405081fd03c2210c41f889b184e4bcc9538f2d086a08d411c844b1d72093c12d8379084e4b2c0ea85a31cae096637587150f1902866bb80071222129432e866308561a1c0db806d045a07440e9824f076e08d442992a9253a3cb494c844b0666109400980a104e60aac12c4f6d9ece31ee0fe8c7a9ed70cc40ef4e2d86620b826bbc911094a35dc3358f4d0cd6001c0368e2d03fa3d9c32e8d51243d3d9e081833103be20fc42092a725a608d468f82e09c5b01b40e9830f063a19748a6921f020238b26bbc00712221a1c25281b7274235dc7a6c6630cba49527a4c65d243d3cc647d82d1084a38ce27c86e69c5f040c716c33118f535de00381b70d0e196c37c93a100da35dc331865d246e41f4081833104b631ec11a81fd10a64a740ef4e298cc6197483e4d77800e06dc34393a10106198c32e8d7699bf15d409d4c7b83a60744179824f05c2337c11a49119c5a2d52478c2cd0dc91cae17981d2894b23c42528007036e197468690f8894b38a47168b5504f609f434386630cba096612c8007036e343212cd0eb22121534252885904b1129644d92f31dd2112c213851f0a82142c080909284b33cbc25291090dd6009c2a68e331c5e001c0db8769108624445c981e30e5a1cac806835f0916096496544a5804e15343b488ab25524a74a058ee9086a129463d8f2f86560cc49f090dc9e5b15347744e538202008c7294f2b8cba49d278ed3690f6d3c6e331865d24ed3c661b582289c5338a40034f0f861e0bb274ec6630cba442247dd35f05a20b340e848f1800e06dc47888fa9c5306dc47dc65d1d3923c600381b71ae6198c32e8e288d6f1b3c16980ce8b630c4c0e9409584b60252003c0070cca19747418e8711e216c201fc06d007e1a5c35286b7046a1fbc47d47e7a5a61f9a783c4b511e93c063c787851b3f0ed43d34d9787761e9a6c8c3690ec522a645480ac9b1b08dc66f82e28b631bdc2d84d75a59635ae242842898f7009c94c81e304fa1cb439585870f6e0d7c78348f98a2a1514213844b1dd116c621384290a3614642c785b091e3197433185312379001e32e8665000e46ba454c3bd04dd16c62d88c288f1714c42134749840a3de235ac53108511a6637b851c8b5f3634287428989e61b92003c665000e0a24019865d21550a26332869905121ad43558007037201b4231865d2336129c234803f215622cc13c87ef0b5e096c11b83791e351ad6332869905121ad424286630cba46f48cd84250852112c28f8541085e44b444c81011e3116be5c9903c8513199400381b90512096c3c5428998f623e400386730d3219940dc86630cba36448de86550512040c6ba4289807619cc0dc806d1ad6020c2d7846909421114855845708a60a222d7c8ab115222bc459940b11e24bbc3f7850b046a147c13c81fb06561cac39687490d5e16bc38b4c7b800e00ec33986990cca01b439085450892111c25084f108aa23e423488af25a6198c32e803f1d0e3a0c8de827903ee07ec855836506560cfc26487652326193408182e10f3a14ec179871e91f3001c332848b03721e2e32e8d6a8d33365c00345af8f221aa20c4c16f03620624326438da7a6142a01fc06d0b5d001e01f806d045a3c3c3328d9f000e3c743c5869910b2309c234846b0942129c852807718f606544058031071a033416282a08d3309fc036823504720de434c88f9094e42947808c7b08d53c0645792ef214a3c040de8d0c8f1709fc3c54f1d800e1ad62a6865d233516be23488f911661a643f78234800f09fc35a865d0b5e216478e92f3000e008c2858faf0a3e3ad622b84268b5f1ad413f878b0cba01b411a869911f242ac01a84a104720de412d8e831d0e3cb46b585b91e56194c2d788f588a611123c5c06d090a) (ReplayFast.packedGroup 6 0x351c3eb876d1b2b2ab45c948fb9e9e351c3ea86490c7e2abc63f88fb10e1364e7a78d6d8cc64f92689c43119fe469a1c8c3911a2635b49568f4e9adb01dc0db8d5f9a8e004a6a9c687195d35265c982729a8f00e40188d129a8b14cc21448958e322252689c3911c69222603b88889a131a3c7a34d039aa63c9a651c7db0fae0364654876b194533de2b9834a99cf0de46d887d710e235743b68d1298b31f6c3eb8c5899630cfc09c4cab80e602ba61bc6490c6e106c20484d5054a30da2a5c54b089d329e01d81f899434bbc2864c9b9abe3d3a64cc0530fb61f5c8d88c9a991b06040924c7f81b21a6c02947f181b2014c36b87f098c700dc0fb4bf3992a3282476c07f0b7a120241bc081049520b6040824c8cf7339c63f467980ea4fb233bc69f0d3a345a322c043286112363328e8e872319749638d53013e19747898ed50fea0e4424686451ba63bca322c645004e3acc6d18e38891b32543ec87d50a8a123473246458fea3cec08187d90fae04cc24284210b5e1c5c2d386eb1ec10e4632e87f51e7609143ed87d90c8a18dc3308e8d258a3bcc41b85751cca351433b8d46848b32543ed87d50c9218dc33d83910cf220b412286870d9a1b2c13c84a109a250846a987d90c8a18dc20b8409278623b437b86f10cba15d4732834b1b6a33da476c09f192a1f643eb87d50c8a18dc20d8417082210243c292971d3616fc9fa857511da2a8c32d4245872219ec3248637099e354c122865d1b4109163ed87d9048920b66d686370722191441685750cf21be40de867b089632543ed87d90c9218fc32d8687099e4c2c24f935b1a9235b46c98f15089a1ab46e746798cf236521c8c679072236525f5c03b088d23de13381d089973254961868723be132a1c8c65d08960e4401d81b90c9218fc5c9849f084920de64a865f1eba326421343918cf6112c64a87d90fae1f5420b84091d662fac961868f072220dc1ca807d0dd61bdc7a38ef31ebe36d41a5878904963d7479d82790206340c6848bf30b463dac47b884319624bcc384850c97d71f6420d840909960a847ad93df194e323450f8beb1956318a265cc950fb61f5434384cb0d95329e3ed87d90836102415093df194d132e64a87db0faa106c20484cb0d0e0a7c36646d38da64b7473b825b1bc54b7612b825d1bcd4b5e04693729b9f39049598dcea5933d743a58f5ea58706ec9a94da98f563d8a6cec1a9075202449b946798cf21f6c3ec87d71b3a19ec6d44d9d8cf203643b4876b0fb61f6431f86371b5a19ec2e18d9ca56b4b141cb48d1805e234294bc7d70faa4a5a94dc1bb1a194a5e3c287870b460de476e529384360742943c24f1b8549de0de932a9dbb01b498f4e598942380a6d1c03300ee4e1260fc63f0c6e14442e14bff82064bd2395c1fd0e552f5e1528bd70541208e5ff8822980332543ed87d50836102432b81b9252e0a8426586ca9047208c6d88e5897ff1f6c3ec87d717fe36c43b58d371a761a046004bff8fae34bc6988681183e1db45ff4d318fb21f5c6d1876d1a61353676e8ed69a971f6c3ec8d4d0cee352a93acc950fb61f5420d840905420a7c26286caa4ab32543ed87d5097a1b2a925c02f088d48d64f389ed0d5e274a8f3ca230d5a28728efc1b90cb532963eb8d2f0d5e32946404e15a7c62232652c6af1949326628f93fe98c7318c3ec86490c6e135470a8c98a3631ab46544da58cee36928d3c06d08d13d1e03e8395049932963b68ca49907343426a4c7f98fe1f6c3ea8c8319113d167a287ab1e8d385620d8417082210249908e151d353b7676e87ab1db546961c7824c99071ab46414f579eb21eac7ab4eb180d22212743d3672671385613f8e14986f1f6c3ea8c369ce70b9c0ea4dcb920625026aac461084932b610d8dca98c735543ed87d90faa329c3568cac986f318c61b8c3898c735543ed87d518c61abc6324dcb805a07da6e1c069046936fe0128ce48177325407180bb03ee370c6df8e7304163a1a6e1ceb11b9608146e14eb18406083c75851738d921f2283ec3690ec93db600680f901ee0b3c0314f6780f6004a798c3bd04e53cbe16386e49e5700ec0fd4eb985460a9401d82c303f13aa602d837102b1395e22a84269c5f1bdc2df851a99cb33942184e2d87c637f61b3834a9beb03540668df3858a03f26a8c4a708d1342e13f803f894e00fa5eec615099d200e13f8f66883b001c0db801301421974331806d00e201dc5ee90f92212096c6a890dd020610747238d0b0436085c401441d820608b485c841d1e5e3db2401c007036e004c03b807100da08b43908bdd1c6a38c48848f870916382c00a8df503aa37cc18c886d083e200c613809708d6065c0bb8dfc9beb1bac0e682730f3e1c7438c85370ec937ce7188e35036e075499382f306320b8420f832b032e050409c8d898b260562685c10300da08b40e881d305e60edc9cf81f703e619cc19582e110ce21b487592a9184e15342538d0a9aef040c7164cf9a7c64e325eec0772019077e98c82368143077c05080070e42197437b81b708c6198c94385311aee0c4c2138429183a13dc38b879d11f72e4c24f46d18b7e1a62252c24f1d51077e050865d11f61b4434381df000e06dc3318d8883bf001c0db86f700da118c39085311aee12941878313084e10a460e84f7090a1c5c3ce849f0106))))) (q (q (q (ReplayFast.packedGroup 6 0x508a148cd8b1a7909161158d9b1daa016464a841108120914779839706fe0ba40dc865b08f20a4471c42e99eb6016464a87d70faa106c20482a127be32245078c870ed6196c23b8ca4848b08ac4578871045708ac02c8c95048a06f432d8689091a08ac02c8c95048a06f432d8689258a4af2122c22b1b3632543eb87d5083610442048397048a0ba432d81b704de27d4504876d140d0ba611580590d1235fa122c0590fb61f5c12286891dea3b5c1bf8d4305d234dc24b867685d301643ed869d0d4e036468a876b08ea34ba122c059192a1f6c3ea865b036e06e493a86cd256108ae6cd8c950fb61f5c20d8411081208ac6d882450cb606dc0de826f072e27d452e869d14c109166cd822b048a1dac6c742459b3608ac6d886ab192a1f6c3ec87d70faa10442048053048a353439f82e90d5e34dc1cb82e70e324b02174c6ab048a1f6c3eb841b08120ba41508d4119510ba63558053048a0d046a642458d5601643ed87d70836102412284cb05420ba465484710d2e32421a0c0531b3608ac6d880590fb61f5c208840906820e5c69b86ad1a4211c434b8d168997091411585a30d5632543ec87d50c6e506c26546378cae366c20d840917ae328a265c05307231b5c7ab42459b36014c3d5822b1b6232543ed87d70822102413c827f0d5e34dc1cb82450682392c019833f03f5091664a87d90fae1f5475d873f05ce2252115c22b17e60912174c8cd193109166cd822b192a06f432d82450f560ba43328e9885d3366c12287ab258a4aea122c0590faa106c20880d900a6216c34e847518da09bc96287f08457198c2088409072e366c64a87d90fae1f54115873d07221c5c38c851f05e609141748efd06fe2ffc6fd42e9992a1f543ec873d0d56016420d841708121fd43d5885b09960d2c15082e908e211bc557865a8997016464a87d50372196c23a8d3306fe3bba122cd9b1db61fd4767422b848a197411543919b364b347b44245a5d61f6464a87d50e7e104420483970fae1c5c38c8137026a016431f841100fe05b408e818b18de2e4a0f4c0590d12495202cc1e9048a0e44681841b082201642658637036e004432c8ce704de242c64d80b10b7e1b4c4fc848b180118de6a3801300ee351c1c8801300ce32543ed87d50c6e354c34386cd16ae2d4a600cd03048a351c6f3841d1c012d4e2508ced099609e41228d0308d222cc3f7865d048a37dc767864984b6370a31bc4cb07222d5c61b44cb9a8e02ee0dd93e680b3351c324863f093e01641c886490c7e127c12287db0fae106c20b84cb0c6e31645a9806f036e06e46008ce70446326c055880b0176356e4f589e70d3a274231bc3910c92340c1228d47192a18dc26a8449124a386c2b9841d1c95132e324863f093e0e4426586591ab5357e30283d9276535761ec87b69ab7351c5c9486b8c0a0f644354d4b865615146be4d31a6ce1eda695c5bf02dd30de20d841104e609146ed8e41186e096c70d4ced848a340c2458dda99cf1f5c3ea86570cb21e1264dc7d70faa195c32c8c8382ca1e1a60fc6570cb21e140b5878683d307a460f824498ff1a3c1ca824a98b3351c324863f255e127a60fc65d1eb12d4e6a392af036e2d4a5d8c17d0e9a23eea0b882686531b5c79e4245848a3cec6d68f4e848b21c445781b7048a3d7c0f48f610722351c64a87d90fae10247798103256e3d743758d730e2e1c64961851f05e60ca428588cf10de35dc1708eb3065607ec6868eb886530e446a38c950c9218dc2a28c83089109161c883291e7623ec7798245257123ee43888afa58a4ae2438ce8d0cc23d3a42dcc7f10e1208e36e823d9206246a0f4c1e91b5a08f23fac6d71a5508f67a7885b0fea07a2115cf57254907a611e822b1d9e06ec0f480731abd091664a87d90fae2ec211ec65d03d208ac6a38ed500b306ec02c41e98c7e1da431b85c30456208c12288af1daa3d3c0f48f5b0c9218fc24f8d47192a198432f8e8d1eba10a411e92c50a3e1eac77993ff1ebd07a60f482971c7122be324863f093e340c3ed87d70cba37dc2458d5b0d2a3572411cd030b4e09161228f34845722bc681822b0b4e091632e8dad1e7508ae45787690c7e18dc1158dad0b8508ae47d88af045a0e446a3841b0822307c12284570456208c62c8a7b1a91208e45782450842208a122c2451a95208e60f88af0722109c22b8822983f22bc3ec87d5183d23ee45787d90faa23ec60fcda501b123ee1c88485184a22bc411c65d045722bc20d841711f60de41bf88231a623bcc1158229258a0d0496448fb845a1da43ec84110812198432f8e8d1eba4b141cb8cec915f340c03687690722351c64a8f4f1b26128422485451b6a22bc2428c7f091637dc214851f183e23ec79a8da10a1223249538927193523ee1c88c95124922be7a787690c7e18dc4578d6d0b8522be6818db500da11ac45987ef115e24a46a387d70c9218fc64d88fb19ce1db46ca849e9b6b3d3c68185a71ada3cd26c9cf4f1a0601b411687691a8e1f5c20884091b26469c2368c7f091636c43b58df7172606f41cb8a609b273d3c681806d0ed2351c324863f0c6e22bc45989290fde364c2e18f350b4e326c1bc837f1a5e3bbc0de8b93093e1a5c6734c9b9e9e08b43b4841108121dcc11b879319361a747aa92b51a5d36866818f350b4e18fc3b486370b86) (ReplayFast.packedGroup 6 0x376e0d781b1081e101c03380311bce374c6f7806d1bb63b1a6f7c1af0362103c2038f211bb734ac0b68397037a2e4a6e9cddb1ba5379e018806727f5336e0d781b319b53796769865d1d99378e794865d1e49376e03680691bdd374e6f2806b1d89373e20a840f0832101c03485bd0666370e0da81b1103536d65ed8193281e20826d8c147095207b26d6c60507b2064a6d4c3ad0f2d2b5e0be88fb91f60372044c2e7063d021e0da81b1010e022456b4da586ce07e2690c4f51a41034e1b5836303f10346068800d01a5368603b8195108a05b413ac5e1031509c6138840d04e9366e031805d0b1e13fc06c4d95857e13b436e4d9386c2162c6c8c1491b1f50bc06f4d8b8b1e15d26c1c3d5032536061b087509aff00ac0a04d7d892e10926b6c5950b1a111a6a9c26904d6027a6a6c3e70c221ce43e44d4788aa111a6a1c07b097e11fa6a0d3e3108d34f664486e50a02018269dc037068a07ea69cc51f024134de16581d09a6b1e843d386310bbe1f243c74d338bbe1e92697c7a50e39324687090d7094e436220bc2670492092c20b8c9099db17a46764d21858a030407c4d178c161dfc3e24d158d220fac1f0882c9a0f166c681c597084d33f634883e307b620b2600c3eb1801328e0408691192a07540e8824b075e328a676c6370f4a0ed41254ce787ce1f12670c0810d22326c6374cbb8d961b5416386e69963181c06c8caf8b1e3602654c3270c1e109c2c680d8993710a424084250b2a18242ed84f101b12d4e3038b529923099c47b8c9103aa0ebc64d4ca58d160922651c691106e09241ee8c9b8586027a64cc5eb0315325e2f3818a992b07541b581d0843f087c0e94c9184ce23dc1b581d48fe300ec3f84c8989fa1b9214dc21b191100ce019866d053607ea644c1d1076e074a643c573027d321601d844898df020423f4c598b4e143a62ac4ef09a930de39f8747185316443b34c238c2a1f1a600c61522e52fce1b8813897b319cc7954bd7877e027a34cc5bb0d312d4e2c783288e5f41f4397865a922f125422a80d892230d9444a490b849a225412448cd8c2e186436a48378d2220da457c4a101ae033a44ac2c90762027a40bc817119d0a3e019828e90e306d40d9802d10e121ee0d781b319610e3e0d781b1071e05b2438c21b00b9216e0d881b326910a3e14780ca88eb19bc23a47f5835e06c40b647f18ce611123edc4fd0dc51f660158b928faf183c06c47d58cd21eec39e47af8d96030436647ad8e6a36423a5c69d0c991d162c887648da715ac37985188d470dcc3b34697878e0d3c9c646958bb20244353867b82fa2c9c3cc467786b61c043a8464d85721b6a31fc61107ce1ce43e24637877e1e92265c59f06ea0562246c2d301f911e62c7859d027d11d601c8573089111c62cf8766883f16ec37b851a88371bc499e441780e609241ee824a882317742f1851a80a7014c488440980a639321c8c0531d85062602981888683014c705432980a630a2193c053122d0c9602993948523014c9cd422b80a64eaa0f4c05326fd0366029864c813f014c20f4059864e102c192405380a601643758cfc80b30164029868d0fae1f549c04053813e0164115865500a632bc26292d8813f08ac32a805300b232bc2628e3880a71044204809f04560ca4377839703d2014c06c8d9b0fb21f5434a8ed51de60dfc14843398b461284241432983d2014c06c83290d2a3d72194cd9b03d2014c3c992b683d3366c04f822b0fb61f643eb841108120ca437a839706723b54779837f03d234dc6c58d3a83d3027c19c8ed51b3608ac19486f51de60dfc0f481030dd23d741a0841108120e5c02c87db0fb2106c20b876b25ee34d43578c850e0e01fc15082a5197600cca0f83208673027c11583290dea104420483971b360e4419c876d00b21f6c20d84110d461a8462a8d15092e09ca1c8c695067308ac19486f5013e0ce437486631bfd0ce66cd83410f5e1eb42088409013e08ac19486f5072e1f6c3eb841b1a6e1abc3568c871a420a8415281d701922f641a487d70fb234ec3908ce106aa0ce40c9883510f50d061158c970653360c6cd87ab0c6e3d7a0f4c22b1b3607a419486ed0de60e441a08f5b0f563d7a1c8cda91ed10d060f4809f04560ca43798d4d1b361bec1a0837f082210241cb87db0fb21f5c3c98d3b1a6e0e449818f64868311c477a432983d208ac79d8479068107a61158d9b00a607a437486f31e821e4c79d41e98456366c0f483291e9e3d4479a86ed0fe10ca62088409013e0e5c06c822b1b361f643ea83290dda11d476a8ef31eba3d7c1bf874b1a7911d602980d90dae1e4c7b1432986523cea0f4c22b1b361bec3778f3b0fe23cf204fc22b0caa016420d8409013e02040f48475091a132c15391a4899708ac02c8081013e1964611448d88ea366c04f81e9045612347ad84cb0dd24ae2265cf5f0f56341a246c4cb091a11d43a286378cba3d5a265c09f03d235fa246c22b0dd2198c97544798dd24a7a23ac09f007601640408d39045511c63d58efc86833d1479e422b80b23254115824583764d0a115c059192a1f6c3ea822b0d121b3432d81b924e908ae1a08245045611c402c81bd006e5012238c41b08120a844058e38846712941194341848a08ac7ad8ed51b36016420d841108123bcc1cb837f0cf60a8415282e98372)) (q (ReplayFast.packedGroup 6 0x4c82995c27f094b08d425281e0a653099c0ea53278d1e093277dc71b1df61c62656c29b195a086c94981f903a60b041f180d3013d4c8e0698052a6431a2c20b531f882e4c761338df6a6371c7438b836f0e89467e180919ea62b0fac3648c22a6230de4172530f86020b8242ec75310ba113a264c4c9096e0362986c56d09921122984c40504dd131e2b684c708914c0e2e084809e7730042e08f3aa5ff01a482d52f78a0a107297ac3e3053d3cd679a81e4a5e31d0c1f38c22a5df156c22352eb85a60b4403052e586d21d9a971c38b0499234e1bf82388a4b234c29252e1a62a11a296fc8b31aa14b7612d82369bab12846ea52db860648fa96cc05d1272018a966c2cd0dcd4b2617e902ca0f741ec262900ca58f232c10992c5909e2422960c2ff05fa450295ed3f703c54aee94e92e8a573170424152b785fa44fa95ac5a317fd4ac6984850aa55b168c9ed52a58662098294fd2a9252f15342195171a326082c8b84817902e045293ac2c5013d495637386cea4970b3416980ae9c4302ac71080b0876f0edc13751df86420ee409051b186de1d9a145c28b03e946961d78320a2e70edc1d78836a1170db4090486b834e21aa7b4c7930ee53d96970850a9ec70fac39f449987b6027a249c49309313d861ed83dd17b11f5e2418de50fad3d7e1f386d49ebb129c87a4f5983663d627add0e105fe445a7acc1b1023d3d5e16280fa9e9f3d3c84c82fd21c53d561d880b29ea3061c04f4f4f85fe0c0c8454f4b8f761cfa7a3c5db0bc612027a2c5970ebd15662ac8518867310d419c850e9e8315cc79ec039088d3cee1ca878e9e6b0de413c824c8933126406c4f2b858e0a7a435c7cd10d539de0d58e769abf069c6af4d9d8bae36720c4c071031124b63e8892c9da70f1c7694ebb835a3aea34bc39b0d2d245e22989169937326c23f409580d20252204ceb3081124be2c4892e92330eb448c48ef835623ba794c4ef1de5203615f880c9d9f0acc76742418762090258ec1b71639358e0368d6288371a1c20d469587561a523fbc7cf0fed064626e81909daf1c4476b4ec38b163b0a36dc4ed0db536a62ec8da8844f15042134225844e104c1124dfb8d0e37ea6c0c58b1b01090e03a8242851f01e41474f278de24cea3eac6f10fa93c9601381e0914b17644524e39877a38e271ac5971c69336e01c8cda990b19cc642491187da24425f5c67317d50e3e03e838e9e2b166c3514f1386ea11c23d6c5910f591236280848c98ff01f463f4d1787c2345a31bc5e90c6d20b6348882c9d5316747544bf98bda2fe2780c1b7264d3bf627a80f89df70efc2f287a49deb06e49a74ef389e21092406c4ed01ba203436d4eef8dea0d0c1764edb8b0e19fc3a94ed787760dbc3d1863b0ecd3b56160829e9da70e6c1a787dc9d9f1ac436e4ecd85860f8c0f3829e8113104c20680888f07193c248842509e211fa120c78304820e5a761c3610ea53aee1ce82b7121d3ae603a8480960b2c140468b809d6706bc0d881709103220449b4ae38cd22b8a757c4c500111b6e15f86da89a72c9c0be446b89a611aa751d3e30f313a6637e87669abb18146ae4e959b561d52747c7310ec921de04180e0866f19f443b83369d1b238c745c8d70aa13a0ea0b87dc9cef0d4c3f0cf0b032510be25384270852112c24287e1085d35ee2ee8d7a9ccb194c2474b61835206b40d38acf00ae2d82049c1a9035a01a4049411b86da046c6e4c59902b137067328dc9040a3702732c203041e3aba726c5e5078204640c54e4b9df60bfc74a4e4180c603ea637c69118dd38e60548c989c6b0dbc38987669c3714dc29d80d89c17040c9ea4e01804e1fb26ffc44709e211226f6c3b7063d379624084ef0905378e2ee849e9943115c9254b1d837609c44fc49118c321f1223ec5dd084e13dc658447785260a1404f4243892e11f2063c68d1e0102161ed81d51222074a004c689090500160338641036206bc31c80850a0a00142e180091ba60e540b64009836206d4004932d018e3a2c3308f4a818f19743328e828013378c0368de4800b031c04285a3163a1284121851f08de00240028425089610c4650889884874df458e40c7818e090c23b80671c46379e01d938488ef06d40d780671c020a3c6f34243963a11bc70540c7963a11bc033824308ee020c6f3838f018d11de0da81b1015a37b2063cb1d08ee11bc6ff82431dbe388c0da81af0362019c0b68379116e06bc0d98009000a09e406392db065604e2121cb1d08de11dc6a180671c16090c1c78cf7882a06bc20381b3007204e467b813a9c1706d40d88067015937fe7518d431c25376e0da8dda9bf71eec9e84de79d8201a46f64b1d963a06d40338ddb835e379a58ecb1d1c612e76195813c963b197471b424384863762199c139027a00e42ba424380d23862043c1af036600dc1a48138810b37ec6ed8647036a06bc3258067066637fc700824308c2021c58e808508de379a58ec5bd1b9d021e2de8f08810b06d40d88087163a02145ce4dcf9b8e113479942439b9e376c1218dfe9c0306d40d78035097e03326ffc5bd1c5537ee6e18dda9b9f376c6e78dfa866710542078419080e16f41994dfb9bb616f47634df7836a06c40554ddb9bb637dc713806d1c3137de6ed8e271bb601ac6ec81b503624cb46f7ce0f0cca38da6f3c0310199) (q (ReplayFast.packedGroup 6 0x4a540b1c973045e25d2027c97b00250136015804b07ca23a411681ab034a06b4775805d15863b34562822f02ba2b22025c8e9045a06ac0d281ad034e012c55f804f030e028c07180ef167e058c01692f5168208bc5a28499009a069c0d58b43167e2cf40e78e0c82c706ac02581a7009e01c44b78012809f06b40d381ab00962afc474822d009e2cfc1de8bb2809f06b40d381ab00962afc4b788e9045a013c02693bb168a058ca16404f849e07440d381ab009625bc474822d15d62bb459f8ddf009e0ecc1dc8b45168608bc5a0816315d22cf20b1cd0d1d99013e474804b034e06ac1168aeb15da2cfc6ef81ad157e25bc0d28163045612649dd83651686013c59e81c108462d1a0b1c8e90096069c0d5822d15d62bb459f8ddf035a2afc4b781a5168a08bc5a0827506c60d945a18b3d0382108c5a3804f1272058c9ec4423834e06ac59e81ad157e00f4225842300c62d2401493fe95db0ef41364aeb835a069c0d5804b157e23a416582c5167e2d041178b45034e06ac025896f00564eea573c90711061142025c14d0095108e1fe83fb0d0631dc962821484eb0f8c93a404ba86a36bc13a8057009650d42118ae70262069c2f3818b081a0ef4a178bc717962f0403b80f927fe3bf427d8bc9178a110c5e1869b085a3c42573c27500ae109a572c2cb04d9108e13a8057286a2b941dc842310bd2b96127827500ae01540259435026223a40d381cf15d60ecc5738bd117aa2f3c1178bcd1a422f4c2218ae495d709d402b94350316108e64c85e708452b9e1d9824f039e377c0d38ae715d22ee2573c24f039e377c1178ae715d307047444ae7834e2eec5db8bbf1a42110c5de8ae5885a37ac12a8e7a84eb50d4098836711d206b40d3803d005637c45748275081a0ef41d983c107722bb457c81a7035a2bac57383e3129608b431483fd07f60fe40b18d0d15ea3b3414f876f15ca073c0eb81c11bbe08446a0879882c7058c0094275834e06b457981a50316326413a93f90bce17b45778af515ee2bc428b8af90d363cda6f8c02b286a23a40d381ad02622bcc4a5862907f218949dd8aed045e50cc573807f02c60ef471c8af503162bbc2f385ed15e2145c57c85070ede37c478f85a90916236c4958798a86b00ac038943306ce50d4a1b8187034a03bc115809f07c6069c47480710fb226ec11789b6a86f069c4da87d8a86b06b40d380a312961f62a19c1ad034e252c0094ddf84ae096c6ef542f936a004a4ddc9bb00253cde2838f369c1b0704706542d845e2d02775c05d06ca385a740c02b00b9397e7408e5f05fa3baa9f5d3eb0ea950ae27d80a50bd6127a10fc363043d23a64749429805602ea9ffc50127fd508e2cf907ca7f70ee418f48e991d239d43308eca91d306dc01588e8861f1bbc18793fa9c2f0ef404f82c91c2d3cc61648f30a793179c2a14e1785960172474d3c91c2d217e1dc818a825b04b4009425f8572217c481825f04fe23a224cc363093150860e282e29d93502c94e92a9004e15341988ec91e5950761a4803703f1506e0ea81d105e607f495e52a58a9a4a9214ac6ef05dd0a1e14a8286a83300dc09c54158df6146a9facf4727e9503604086910491501e1b68138920b1c04482540187365002a01c5010dc950061ab867c90cb21944a253ff85a603e29fdc08505dd4fe61f182c7013d4fde328864f0902146c28e85e327eb16343eb4dbf889a36fa9f9c5db0b1a181c06c53f18e2e0eec18f53d5a7aa109a9f7ca81163a1a7453e53ed8eba167c09f813b27d30f941a553e78e321c5c3a183b906c6047418f51d18b3e0dd43b2516f837206dc8b7866123a14f961cb83df02dd4f7e008818102dd4f765a98495064e120a9edc6110f1d4f562148b530a354f3e30480d8a79b28a4516842d14614f0e0b6860d02e54e6e160939aa77b0bcc5ff53b38c2e135a79dcf3b25714c8618e81d2897f12fc95c41e5908621b499081e4a763227446783389cef0f4473b48a38c06228a79dc68f1e75357e3e68d5ea63f01cc98f534183764d02656c02d195911f623e842892331f3c48c530f81fe4c3a986c03526193b3e2708ecea60701fc98152b980fe4ae27a0c66f1e8121ee01b887aa75706cc0d881211ca14e7601a8f66a73705d41f482a6a72b06040b6539186da0c829c7c5b709050a1e143809ea70b0b241df8272a7031974842441780e6105a98ec0732639092e03c824aa6b706ec9ad4855897e215298fc68f263d4dfe189821ea6fb226444e92d3262635dc6749304a60f009c285930708654c0e3469302a5731a3495c53778a9a08cc28588c7119e4a744378ce91aed0c2e185814a9ecb009c13f81e099d30bcc16c81d303fa4ba2119c54d1eca4c120f0cce905e60b8c4338869253a4a9c11981e099d3074c0ea81fd049e33a40f0537383a6075410c8d52a6d30b4437253638d122b8a9b0d3e30f354d76a078192a6b71ba49a04f3b9e7634229acc36506954d5e1f687c8a5871bac961535580c6017c1678222a6a709fc866535180464ec29a7c069201123be2c588ee898f19bc263534d91aa154a9a4c06d08d94d1e16583b6825f04bc3a852f1a5e21cf29a2c72b1aed4d0e34684829b7709946dd4cad90e232b299fd339267b064c99dc7f91289129613f93171086216425253378d1a4d52990c2e504f20de4416531da63a) (ReplayFast.packedGroup 6 0x2af41cb807f02d9107633981b927424b0c3468f391d8e10747904af19e863cfc9878aef90ce502c9e08f3295db0b5c67b4ae9805606bc0d980b702760cac1a485450ae63aac7848acd836a06cc02e805f03fa112c13046c58c7206d40d7864b09a21b1406548a7835e06cc45347f5807606bc0d98573027510d603b816e848310d443d82408f03398432f8e6884831fd421a8acd035e06c4203816d02de09043c04ae78c8e192c2308f0d084e14c432f8f16958b113471848a7868604e221ac4350feb003445381b7081e10646a44435836a06bc3fa88b71bb6128413c8031086a2b1420a81b1081e106420381b3027204ec0b6816f065615141bc85a31dba3a6c7018ec0959b23a455e4acb84f2396221ac7f5158a3c147538ec5049e06d40d781b1116e376c13c84a1086a214c11a800502dd10d601381af03664aa494e8435253215145ce47f59c4e2b1432588a7036e191c5658e19049e2b342d18d6306f21fd2567c5a302dd2b2e2428aca959b06bc0d8816e95974bf42124ac98056017a563c40f083209ca0eec853253a0772562c8a7081e10646a7827295873cfc32f8f32958308a40e94abd8c72103c3208407072e170c75948e9835e06c420784071a56358245fc6470c961182453c419081e09ba450c639035e06c4320816f02da0e542e14277881e106413b488385e63d62427c6390c9610fc33484d6909b131415047818f02191c31c81af036206cc01b8ef51a56021c66f48478e8a369c72b80d88e8b14e429e80d88e6f00e4643472f8bda062a36fc3730d7b0b24114462d9a0e3c548d881d28c5700a47b346298dde3c3a313c5e30a85152e0e981d5042e2f5a256cd070ec911462cb8dcc843b0fec0fd83e9013d019610e8d3700c9113e5ac859902790ff60e9889503a90c16313830487f707e416181fa87eb164c2cc8518854b42dc85e84a7216908562c685e501b1084e30087cd057e1ab49b541a5806204fa0b3c7c7264a1f120b1c7791221038e2fe876d0f6a4eb43cb40b7805604e205ac587008a1a142a580de813711942e4888d009b23742d5404b813602d4014804b035206b40d38acf1322013405b8012817310b4227404d8352012c0d3804d035a2b3c02a8b5b016a03ac074899116c200a4474862d0c560ff41fd8625007a2d7c0d28b67042a22fc071816702c602e20b3c991089e229c427821304fe12b405c40e386ce038c0b386e516ca2d8c355821f885a12b205cc0b916c508560d381a9009600f4474804d016a2d840d68acf01d601545ad81a516ce03a4316862b07f64dd445082a516c6087c10a8b6b0e421ccc5b486850ea50a9645081a9034e18b4315845102cf26443428166843f22849ba804b0352069c5af804d035a2b3c02a8b5b16c20d9c316862b07f60fd4312803d0d660854390933912822304256842d16ca038c39a875316d108560b1844f0d0a508c5b441a58352069c5af862d0c560ff41fd8683042a084c13f81a4842b1a0c4c8884d1092220c480844f1d9e232c2158b630d561abc5b583e70c2a1f1c5ee87c90e6e4cda05ac04d009623a431683fd035206b40d3803d016a026c5678b6100aa4ffc5ad8b670d06087c5b18efd05962d7410a884912021b7c12d8dd6842b0ff41fd821504aa375a10fc683035a069c0d48acf045a18b4315821f16d60f9c3148ecf11962d7c35582c5054918a64838883089e058e2168162843f1a0c316862b07fa1ab40d2cae70db905a631683fd07ea189435686dd1b961eda0b3cb690dca1af42cf86bb0e5d058e0988b6481c71a145b487350e8902d604d804b034e06a44c887d8813704a4026c04b009a06a40d581a7165604d459c896d035a2af40158013016a2cb4165809b01f23bf449c84fb166e110c5998b35085a01fc0b48f0308ca2cea05ac02b035606a4025896d034e2cac474804d002606b455e80e309fe058c07c82c50169058e0d481ab009625b43ec40e3805606ac0d4804b12da069c59588e9009a004c11680631d9a02d6597822f02ce2cc2026c1a90356012c4b681ad157a069c5958029016a004a025c04b07ca01341dc81a506c6027c0b1815b04ea0b2c474815d01c606ac0158aea82c7038c02583b9035606b4474815d07ca06941b1809f02c60b0c740416395d22b12026c0e3009a012c474862907fa0fec1fc81ab035a00f410f8af103ae3a940b183b307822bcc5768ac715862b245608acd1bbe07040af82111596211c3b78ea295db2bbc0b183b315d92bce577816307662bc4015821f01c6012c47481ab035a079c5798ac495df058c1d9840d043e00ac071804b11d208b40d58af51d9a2bba57ac0e3009a4b62578c04b032a2bc2576c02b043e038c0258aed11d12bce05a8aea95e300ac10f80e3009623a411681ab02c610341d992f515df056c575416380962bbc015821f01c60f9447481ab034a057404f815b009e058c16282c300b92bbe015821f01c6013402588e908260d9496c815d00ba2bb605e80b503562bae027816382c6004a562cac5158608bc564421f81c6013402583e511d208b40d283bd043e2ba60158e16843f104c10f826c957f084c211c84f123d038e094804a8133377c74482551bf101360258129005606ac0d6804d01c601bc4a38012809b012c1f281a5009a03bc7a888e9009601340ae8099014600ac0d5804f0026)))) (q (q (ReplayFast.packedGroup 6 0x38641308e3d04fe4aaa130c6890cd249da09bc0c5036a06c440d8ac7048a21ec70981b30c8e18e40d78245066603140de94050832101c122887b053e00e401581371c3206d47118dd91b6e103c1308b03045e095458c8e731c1d09860d9843316a2010c0208260886706c411782550116383c7398b98881f06d40d88b871612022c61a40c5848a18e40d781b10c8203142e1892127c2003403b83431c4e392470c8e2b25ee38da062c24510f606bc0d98cdb018a3c1475384331c4e03160628e19080e1054207824510f6106474d8cdb1d8206bc0d98433806204ec09c8545065601dc01881b5035e22dc56580cc818b091443d8cdb086600c437d8419080e144c15080c500ee376a062c1bd018a1b14363865a8a2706bc01881b500ee032a219c24510f6336c0d785a3036206cc7118e13004e144c1bc816d001a04ec2a285110866225c4568d748a27091443d8cdb1c46384c01386a525521dec1958245048206bc43d8cdb1c46384c01392a90ef64a740d892e903fa1e040b682e70a251e060da81b3001a01746db93511c611dee66d8e23035e06cc09e85450a2210ce3f284328d4b00142d18853115608dc96586a51c6d144e66d8e2310f6384c94e92e903fa21ec70981cf11c2383c1018db6848b021c12281b70647343470e4245848a021c77182411d7e021c73c81b503624dec6f482550646122c7784323800a168c04381b5035e4b2c45987ef046a09e457b8e1c848b16f42e08abc810f144c015832310e209140438cdb1cfa19847864513848a021c66d8ae68647021c16b8415035e101c0d98323027509160438245005606cc0d780b702760b5c20a84070ad60d2c4388def010e091401581b3035e02dc09d82d7082a101c2b58da306950916043824519b622fa20ec1af036201f40b742778ef604f2122c087036a06bc0d98245001a019c09d805f0a8a107403b8e071b6e09dc07f80170fda22745628432883b06c40d9853302410c8e09c856b069509de0128db6848b0b5c04388e9035e06c40b785bd082a06ec00980370056336c31c864b1a1a134469584070366109c2898511027a0d2c9a087c7158a2b3a043c245158609dc0158037004200340438103048a10540d781b1083205b40b783790b4600141918f59083a36e43c08ac11c9d1e0696a80190fcd10761808af286470b5c20a81b1081e06cc17983231a722ffa13bc41d010e2bc413b81af036604e41a481af036604e4195813b0a8a1fd4033807100fe01f403b8781159a4eac4418e508f03384c1208103004e1e046db8415081e10642038019002a506c6f047818206382c98b85a310da4c447594087848a09dc0438eb7083a10ac32381af0c9606cc3c08461005602dc09d832b0a8a2b323c0c41d048a09dc043872105ae3adc32384150362103c20c81b30ece3d4c3c08dd1045211341058b6f169a301c2c583610ea22474a1293bf028e2fbc08283228f0306d40d98ac88e77129c9704277883a10ac16b86470c7206bc0d98780848b107421582d70c8e18e40d781b30f0210742158647035e06c43258245001a00ac0b6816f04ee0e542e0824108c237dc6f1842484ef06bc0d88245001a05bc2d1816d06f200ac0188087083a0b5c31c8641157a170c20a8419001e1a4411486470856192c230800d0dd218e4203865b15c6213c3e382a7159e11fc1248dcf04ee109c0e9851f2779091637482d7035e06cc09c813b0e762ba455e8aef048a2282574cae9036606c407f81031d26396a574c1af036604e409d873b0656021c20e81b115ea3aac57480271b8e4b0c57c841b036e004473f816f0032080c00292bb0fbd2be60d781b50832101c1508e2b15ef01dc45b4af5835e06cc09c813b0a8a0cac043864b0c821fd4038807f00fa090424f8425089610a428f854115ea4c1c72882f305fa07547384acf8c96106437284150452101c1538e131c7a36dc7188c8b041630143568c08958b2b146db47818f020cca473c68111cd1e063238639082a06bc20381b30aea1dee1a58037027510763bd8781065610723c0c1af03662b3c09c441d8ef61e0420e81af03661fd42a2813b159f00c471147818ef601dc711477b883a0b5c0d781b3007233dc09c813b065615143bd87808feb06bc0d887f48f0306e40d781b117261e043fac16d02de0de495647818c96190403f849f08511dee0d981af007204ec2a2813906560b5c67b87f50ce606e43c0841d0206191c20a81b10a3e2bd428582f3119e21bc17283791d6605b457786eb27421dec3b287189107147c4418af48f03107408181af036206cc3c081211eb2147c1798af5001a2bdc2a2813d06560b8443692f3159e143257bc103035e06c428588cf10de3a141714af5820606bc0d9813902760cac2a293fc8f031e0457a82fd06023a440db8d0d1c852bd620e8103035e06c40d98af31e2e00e409c813b06561514170886d25e6143c2d1816f00ee390a579c1af0362148c578800d02da05bc1bc92b495e306bc0d981391a9604ea576c7e705c510760d781b31e122bb420e832b28312bbe03e8abc883b06c40d9841d01fe396c09085411585107657687f51e8600e40d781b10366107472d8f590276048417985450a820b845778f3e883b06cc0da8aed0fea3d0c01c82d7035e04ec2a28af1083a2af41478e2a957b06bc0d8840f080e) (ReplayFast.packedGroup 6 0x5ec89d818588321c720bdc0e50c7a18c42a5812481cb2af40bd8ac304ae29840c288970cae238448b8d7b037a0ebc1ef865910a206dc38b836f063e048408286fd0372039482688ab158a22dc21348ab840a41e2072c8ab030a196444b865711c2245c6bd83af07be214438b836f0bba1e141f0809f157a2b0c0bd8257037a06dc18f81050dfa06e400880ab01ca0b3c0778ac52176080c7c44ac593d61fdc4c94ac394c221440dd8ac31b4e4152561c66515792b0608182e2957b2af44288a61036e369c81f4abd94c221440db865d1b4e40f2530c185112e17740bd8a6104b60954008816f036e06548564a61802205bc0db81bb14c206548504a61837600440b7825d032a433a48bc8970bba0614008892102e505ee44b85dd030a22ac0bd891692472c9c6d44921802206f40dd892082f722ac1ef8a07030a26541d688970cb22144470871706de1bf42e28657037a06dc3b48d7b1b520ebc49a831f105205ea48bc011037a06ec48b89f512430ebc9f2491780220de40b9490b82fa0e1412d8255238d23a6008816c830b19641ef885111c21c5c1b781bd036e0ee40c2831e91c306f40db8059030a06f40db885100b204841b68321075e22fe008939302e5220e5308a5f0dfe295a1efc851037a06dc1dd85ed07be0164845832087bf177c00885ed110605bc1ef81729107177c3ce83bb0bda220a45bc05b044922b6045808d13f122ae42881b70376229e6d38270914306dc0dd82cd076d225e4288428912b06dc0dd82708a4b17cc28385790a4a238a449c01102e5134e37e85c5075a134c3cd4883802206f40dd839702e521ee2fa84dd013521c60de81bb0ed21dbc1cb899c90b700440db81bb015a4d1c05848518c7a18c40de81b70832152c02c484f8ed20e5a426c6672105211e0de81b7081a104c18f4839935e1a9c4d047f5836e06e411289d112e628144fe8659037a27c438d81230e0a04341819133041e458a3f7cfc11fea0cc47e847eb837206dc0258dc11cde082c6de47e786be1a043a947e5857e037a3ebc5330c811e063398c851bfe1dee30480d8886718242ed85290866036413093b68e8b00c40ca813a8df705bc1d983968deb040443388c71c491b1e0a6813a86070c0c7d38fb506023e42181c6c71fae0c0c7ca46c785fe0bf47cf46c59fe63ebc17f8fd08d4b183c21284ef05e1192e37685310c81191e2c685748c83190428c430f89e213f46fd4005800a0c3a320c00527a918e6002932284eb001413a4287800a0a1a2a5c0050e89144e002854a842b001410a4509800a4fe2267c005108d132600293f4893300143eb4493800a4fda23ec00527e511de002849887fb00141fe444f800a113a21cc00527b90876002821c886b00149b94417800a105a219c0050991107600284928833001470d4415800a354a208c0051b35103e0028476880f00145a94391800a11f2042c00501090e3e002890a8687001444a4341800a32c2199c00519510ca60028ca2864f00146704325800a245a191c0051935014e002805285e300141c842e7800a0d0214bc00506510a3e002832684ef00145ac4261800a0c92122c005278907a600281e881b3001406c409f800a027a120c45309221092118c07b1d5d07763e683d303d906ce03b819d1be906c609d836702b1062600284570ad2110c22386510312109c950841109de14a49e741af8cde1cf20c4c4390849041e006805e818b1a2403f847e810f01ac66e4005800a0e3c0624005810e077476f81891b8a090404381891b8a077476f8025020e06c472a8017000a1f7c94e81af036609842a2813d04620cac1a482451d3d098604381891b8a077476f8025020e06c472a801717ea00160628005083909062268eec846310540d78407036609da0d8c0c503621072083c0c5083a041c04381b11caa040411841b1810e041c0d882318b7a3b9a0d8c5a3010e03140838081035e06c40d985c102da3bfc1bc82410a8a04f409d80371d3e021c0d981b10242150477b8261124608c2130c087065606246e2929d048b4d447764241835e06c406281070102021c0b683790366048428f85410a123bdc464892704633da477841dd818a041c01c8d04836b009c3f58f2483130314083802b1a09041e0628087036a06bc70e828f19ee031431c81b5035e192c03c8ddb116e0a5c26740c5818a191c31c81af0c96062408380c503ba3762083c0c5020e07760d781b1086904de0118255040607741184107826e020c6e98245048203147598379010e10540d781b10832101c0d982611c3a36dc7078e1910f6005412a829f0442384c11b8203004621644288be7176a2db45a58bdf262e20e42fc85cd04fa041c0e583a51b6909861228087082a06d420c81b300560174111887b1c39091609b824103aa07440db80c51d66021c0d781b3048a04e41738322848b105420c803725f104de06281af036201fc0b740c5836a06bc20c8407048a21ec0628137006201ec45b884d019904de06285bd036606bc12281370a8a04ec01c813d068638ac724854d1c4504de122887b018a06cc3238639035e04dc1958333016e04f42b9813900423bbc1798dc3000a38ac7098e191bb236dc7118015158a3ba45fa8893020220e4703885b1c1e095410181ca826f091443d80c5000a04dc1a188a70dea0bc401083791c26)) (q (ReplayFast.packedGroup 6 0x1714058817b036e14ec29e85ac8bbf463c89483012351171607285e70bc6225a16ec01101ca179c2ed817281cb177c0c2817b01ca19640db81bb0e3a4e9c09285c522660b74453825085bb171407286590e3a05ec0db91c3036e039432c871d02f6171416e825b1b4e410a2e2cda705ba03949d38125030a17143838a9a8bdb0c048ca45c5830a05ec0db81bb0e1226bc08782710d46281a2d6d043030a05ec0de81b720320c0481a42dd8cb2039438e818502f606f40db81bb22fa461c18082dd224506169d4867b0b8a06140728a3902f619640db81bb0b5a1c745178125230e448c3c98523231638bc8c045ad8cf6176c2d645c58b8a4e9c9c985c5117e17b43b480e5024a266451786590e3a28e40bd8011036e06ec519851b0bde1274213827113e21a8c085897702de05ec07281b9037a06dc094863d144a0d341ba8a370dfe160c11f91790662465a351d12f04b6406231ec17b01ca18ec0db81590256015c51889530a0e022c81d45ed81ca049451786590e3a28e40bd8011036e4e4c519851b14c205bc200840b0bda44dc8e78523236d17b60728125133228bc0bd8659036e1dac51d85ed12ee042c8998793225d17b631d8631025204ac3b381668b8b176c2f385ad9126039451c80e50bce26642f18a2b02f600440db889713e202c43538091207d13965938bda89a71afc61143df84ba122c58e425193fa043c4ca417b8cca18f431882510a9605ec1ef818484a305ec0c2825107bf06f40dd92b723f109460bd818501ca19640de81bb024a17b438e91f905fe48520c2c0e504a2061416ed3a70249061607282510cb20b740c285df0e390b76128865905ba16b428d42dd81ca094451781bb241a148c89f425181ca00440dd85e30bca179c2ed8a2b1332224c12889f10162097e0489054830b06ec90a417ba75206dc0dd825f114e03940c2817b04bf097c33d80e5030a28e400885e30bb6224c12889f101620954269884c84a30ec41ef417b945e196412f867b0e3a28e40bd863b13e20944351825512ee28dc08586ff12310946072818502f604947548a290c760dc40ac805512a613ac01e8a2f0cb2097c33d871d14720eb42e289f10d4609541288a3701c21bfc9b0880684fb06dc0dd83b104d9061633d80e50c7a18c432c81850cf6039431e8631037a0b742a5820084bf05ec12f827d0ede176c4d480e5133226bc1d384e505a217140dc81b704460894201834d06e60dc401e8871135a25b43cc858b126212a40a4476f935e0b4407289990c7619640dc81b70e3a2694351889f135a24c41ad85830952088c1128371007a25b4086814a89cb0b440dc81b709c91b661ad88910e024faa12fc0e5133209f40bd81b9036e0b742f1825f0a7f1034272c40b04450b7632c81bd0e3a0494100425f81ca266413e89af074e26ac0bd85c5037a0b7408f81250a7e0dc42ed89a904be29844ce876f24860bfc947425f934213944d786590372004432b87690f1a1e143cc83e104be24ca16ec9ab13421394072899904fa26bc1d3817b0b8a19640dc80110cae06f410086fd0e3a1c643cd85db06e624cc16e878d0f0a0f8412fc343013e02c44ca82c304aa265c12f904c85bb176c16e427d81ca09f44cc417b8cf605ea364c3bf036e06ec166826e8cf717942efc5e908510b760088a6102e509f62f281250bbe06f413e82dd076a298216ec5df112509f63ce820184020bf496d4201a2920bfc8b3417b81ca1714008865702f60b747a385e30bb6235433d8a39133227545158a33075a06a40ff820104060814364827d14c205bc1d880b113e20954837817d08ca209c516941701b6403c05f895284fb039451c87cf0b8a19640dc865703761da43c2879907c224cc49b8903121e09f450582a10d561b0436c8a348d9303944cc840d07bf0f7c530467b91aa0b742ed85e30cae00447a3817b0b8a19ec0ff8201040a070444b8a07132a27e450087cf074e06a43f986c9081a29843b48799126a24dc414890f02fa09f404689ef058a253a3f9ca01140e196432b81bd14121e143b5924305fa0bfc3fb46c9874e1f3c31e85c507c21fcc35586c914061b0435f89ef13f609f42fa84dd08ca243c46184aa8d931aac1d381bd09ca1b6499988ff04fa4f8c4f7879b0d920bfc4fd846524591fce0dc81bb0dca0a8450189ef09ca09fc3f94897802206dc0dd83b1112a02b4165826e8cf727ac4c983a7112e238448b83b114c21da433d4a61802206f40dd93e4922f00440de80b120c123860418255112a274246ac2dd0bb6224a44bc2fd05fe2b12428c4dd08ca12aa16ec66702f6039442882dd13aa264c08789e085bb03940ff8201040a225c16e8a39021e2a6a16ec1a901ca17140dc81bd0f9e0eb43cd892b126e235448783c504fa238417e80ff065e0df45178a2505ba042c4338977253a04c41b38129253228c41a589b90bfe15e4390855291c3196438e81bd246d22ae0dc81bb05820a8244bc20501ca196438e81bd13320bf491b485181ca04940bd8ac501ca196438e820522c505ee333817a87bf03945158a39075a17143b48695114a27c449a88951052020c0be417b82f618f431881b9037a0f7c42882fd0832475a428c0e50b8a28e44cc83ad0f3624d4414817d0106095444a89f087bf039432c81b90e3a47a20bdc66701ca18f431886590372) (q (ReplayFast.packedGroup 6 0x23543ac875d037206f40db81bb06e60dbc1b48375069a102c2098b031486275c4ea89df129a138c52d826d13a20e8c15b8b1913ba023c2c2870f13d61a9c8269061066242122c2c9d501ca048c4f0818b0b0a04342e789931bba2c4a58cc0e5001e194c27b80d908c2108422489e1080e184c308858513ca26cc4f685c710d5296e1b98a43133a0dbc4ea836913ae2c0c46a875d01ca003c0db81bb0ca6102c2098a5b13ba13dc06c846108924d7c137861313ce27444d987d305722c6252dc011036e06ec2058413090a2caa521ca431606267446a875d002206dc0dd836f06d2102c2098403008225544a98a5b164e2cae13780ae964f2554072800f036e06ec329840b082613dc06c846108924d7c137861312ca253c4a587d3057a2c661d18e7694b7254c07281b9037a06dc0dd826d129e07048b882d912ae0e5c95c8a5b12b613dc24f4a5b929e06e40db935f12ca1a7c8dc820b22e9290e581899d06de0dd49d287ee9403291c51982d914b521de1028faa8fdf23543ac875d037a0dcc1b78369069a102c20187ef0e1e21dc4eb89d513c22be40868f9490ef06dc573887715f22c64521810d1f3608147c8487795ce03940dc8953145a2c2451784e305763e4c2c2810b0292266440e818b282e21da3f7c6590e3a14c40de81b71402275c4ea87ef15f219847d34af9836e2c641988af91f6d2c660dc81b71f460bf47c94a01837206dc5738a0108c22c6431a8fc71f763e8c7c98fbf0aea0bf42a68a309403039432c800f0022195c0de81bb0ca6112447a847d14020362573c1bd036e2b9a581c99d11aa1d6400781bd036e194c1b9836f06d2111421385410f162c9c51e89db15e62c0c3f78b19040a3e9a593cb27008e010c4a64b278ca6003c22281bd16062c6457786611fa12c660db8b0916322be417e89d7040a3e6a58ccf910deb3ea47db8faf1f5a0cc42a68ec90de92c260db8a2513aa1fbc19882051f6d2c0e0dc81b71f4619847e04af985fa0cc47d047ef837206f43f74af7840a3e4a573cae71f4d2bd64ef89db085a278a579c041008e2562578c6110f0905e61d2817895cf06e40de8ae695df06f40db8fa7231a11348c94ae99f6e0cc47d14ae79f7208147e84acd93a607044f7499d91aa1d740728413133a13ec06c80fb033a2b32567c9d7008e28f2566c8d50eba267427d800f0806104c07e80fb014a039406c81b9002206ec06a82a1159a182c0b74acd89f6195c3298cba9597039406c800f0372004432b81bb0ca6184c30880d519760a82564c60702dd2b1e007813e933b26742124ac58c2615d2561c99f134e10b44d149a5821a04244d24abd873e36d24cec8d50eba039432c800f0022195c0de81bb0ca6102c20184ff01b2118422484290c0e184c308870f1339298607281b70376020c136818b12e602444b64a1b81824a52500c6130c2226763c293d691ab1d741ba837306d2235248cc97103b225d246ac0e5001e018c02e84ff11aa036248bc39f07520e9461d48d5801e235409f48e18382243246ac613016d20e60dc81bd06ca20e2466c1b9037a4d62461c19326761ed245fc7d3057a19f2453c5ff0c0a2a9a44fc70506b61d42449c1bd036e045c18f448d891a182430b860f001e050400781b9002206f409d836706960f6c0ba47bf87b637f2246c00f091a1efc008819d0f260352429c01102e9123600780110f7e184c06a8279019a0b143088607104e01b432c81b90cae06f40dd865311261e3c3c2837907ba0ed411c82a1272e214c42c88570d9605bc94e92f325a615bc2b2848d06564a64913924f02060b92246c6130a8a003c0de81b70ade159409c8153091a02944538d712332489c44f8fd8914f46d49278fed113f080c79248938c26181c008889182ea213600881bd03760f7437d47bf909a1efc2b790f0909b1efc0078653089243c23dfc7bf109a06ec0dc82a30022195c32986070c26184436582c7053e0f740ba484d837606e43df82a30cae194c426861903461fce79586ca8f7f209c32b86530f7e09fc88c86d5119a18443f947bf8cb2195c3298a15094e446436a87bf0c22182c88f851d1436169c880487181fe0bf495e484d801e06e432b81bd0ca604ec3c981410daa20fe1b3883987ce0d2a413c1bb036e46243309212900f0b0c14f47f781ca003c3298447107e183c25a80d88fe7003c0dc80110cae06f4329813b02821e4c1b380d506963d7c88c4793801e06e40de813b1c5a05023b7c6590a32181c28d476b8cb2003c32985610892182428e4707840600640da463d837206dc01e80410c7919ee27385d501ba1e649f188068c7b08944ea45ef821e04344b6425184a227c22f2cab715361c1451c45df8cb206f40db805906da4fc22e2c1b7037208922d6c9e713d219fc4ed453d85924e0a16ec00f00be19640dc81bd036e06ec1db826f023e102c1df822112d229c438c8a3913d601141814185951a10b4537417b876a0e5a072c0e50bc6179416e85c502f6177c5408a07012216b20bdc0e50bca178c16e85c50bce06140bd81bd036e265441c91950a7614f48e18301225d177e0c2817b036e06ec2f785df0e0e461a2efc5ef0b5a06140bd81b70bbe1c1c8e145df85ba171432b801101ca3d1c2f1818502f606f40db825b13f214f424585de8bdf14ec07245ad802203942f185e705ba) (ReplayFast.packedGroup 6 0x1abc548475d8cae004424181bd15122804648475b801e0044575463d801e04e4309813e8b0b24644bc45218ada112217dc943106a36b20eec6c1054103f6a088192809f03f41b7837503ba013c4bb863d008e254c27f8a2883bb0bec52d837506de0dcc10381dd12ee0bec514858909b603f41a689530576364217dc37506de0dcc10381dd06d2289432180fd0296003c0dc86570376194c209840309fe13f417d82a10d961d7c398813e85f7003c0dc80111416033c0ec8f82840f003c02e84ff00c5013e103852109fe0dd41b4837301fa0bec321814b001e06e400881bd036e06ec20584030ebe161418782d9072e255c020804e8a43081c1ba836906e603f417d8643029606e40de81b70816100c3af858505b206f40dd8521008e2bcc52885011bf60e5a290c00f002206f40dd897d009e01141cb89470a0237ea103c37506d20dcc07e82fb029606e40db81bb0826100c1508207066e148430f875b12ea25f43588045131214044a3475b808e2bcc50885010d6229b230fc981008e2992290c1b70372003c00884ff019e427c33390be866f4794107917685f725e4567804109fe2552103c91903b2011c0208a1109fe25420eec00f06d20dd409f814b0c860bec07e814b06d20dd40ee820685f71cc43af4207949e003c0dc81b715ce0cdc0ec8a23252a065409c41dd829606dc0de8303020a190c07e81b90cae06ec1b48375069a104c201875f0d8a2b9c19b8205040e36f47da8fa505f6077429088d527a107760dc81bb0d560a8413f8975141a07742548144866f3f1417f8fa281fb052c07e83370ebd14867d98a431fa90cde1b483750b222b1a07ec33706de0dcc4ea837512e2052c00781bd036e06ec1b4834d0816104c3ad80fd0a4213d427884f309de136c02e894d13b6279c30f83030b120afc1368105010650c207ec75b06e603940078011037a06ec1ba840b080624dc07e806309fe03643ae875b01ca24dc1ba800f06e603f403184ff01b20da432c86530ae21d1a07ec9370eb60cdc1b7837313aa052c07281bd036e0da41ba841306062b1c08f8a6b01b203f42b680a51aa929ae27d8a6189fe1092521c2ff1ff524de1b9875b06de27540a580e506d20dd42098403158e1cc449b876f0c26267606c88d589f21fbe27e84248edf003c09c433786e60dd44b881ab06de27541b489d702960d34205841308061dbc31289df0fde1c8446a84ff09ee13f44a689dd13ce0afc3e989370e62278c2bf899d13b20b641e3839b066d26760de81bb072e1dfc3b4887b13c924de4f389df001e06e40088657037a06dc0dd89ed27a21ab415080cf1eb642ba46ac97113b6010c52d894c8fdf341c0a5875e8edf341c0a5875f06ea0da41b98d070a42039406c85f1007a25c44eb800f037200440dd840b0826100c390876f0ada1cc4309846113da26cc4ed83d30086253407d80d503260a8441a86ab12864ce23b7c0e501b2196400881bd0376194c3a3875d8f7a182c30c93d68c4b13d4278894d0c47010c4ed461f93ba279c4a68011015e2744047869f1ef5083617e8fae8297052c3ae836906ea0834290c0e5001e036430b8138841b3ca40a5c7590eba039432c800f0ca60dcc1b784030a4217c406c814b13be18042fd85f513da278c4f287c50eee1c7428888f50ae9052e3ae80e50a4217c406c86250c4618743ac86fd0cb2003c329836f06d20d34201814b144a28b430085fb0bea28ec5188a330f8a345c3bb8769144e1c7451c83c7074214443cb8575126e111448784ff0576254a0a5c403069a0dd41b4836f06e61bf43ac88d50a4208343ae80e50be20364521861f0c02052a30fcae714820b643b78a55023e05940ae8a890bf227020a5c8d506d20dcc3ac85210eba03942f880d908060d341ba836f0dfa08345218ae70c42187c2fa8a6109fe26743f782bb020a363c0a54a618a4217d42fd836906e61d643ae80e50be20364201834d06ea0dbc37e88d5041a290c0078653088a29849d2876e94c319645238a4f148a1f142ba87770a221c7252dc4fb0849290e0dc81bd036e011c020858512de18042fa899d09fe2b3c5398a6b05b2345c528499d92aa25ac4b182d91a2e255a4b7ca6509fe25722c2d1710406083c8ea420d8c4a188c30e85f1001e06e400881bd036e25e44bb8971130218042fa898f130e1f1468b87770ed2013c4c682d9078e0e6c573879722e224dc106890e8a4306dc0dd83750816104c2c2852114b521ae022897c8a430dd42c2899d128e290c4bf837312e20dbc4bb836912f223543ac8659001e06e40db86530382148438e8421088a25f40228ae915dd14861b983750b0a25c41b789770382093c4ce8947148625fc1b4897911aa1d643ae8011069a102c20984030e1e048c4c18a6101562c64290876f95f22b9a290c9830746070415d898109c625e4072800f037200440de81b7037601148b8897d05b213dc02780d9158e0e5c0b2877902ba1dbc5658987131e25bc2e3886b0a4242a258cc1b9036e3e44581d121041644b2530c0e5036e062c4b685ef01164062521c37506e625c41b7897701ca00440db840b08261214521870f0246260c5308b0312e602bc0e0818b0bde4062581c1b7037609ba521c947036e06ec2058413131a290c52dc26f12e5290e2428011036e093c0e0808f0d4e02bc81f4585933a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c63081a9079a1804743940085071c842fb83f10e6a0cd46248be1185a0f4c0ec8282866b17dc1e68771267224f449f88dd10f216ac2328c3f17ca30c4625835703b20b6419a43f18bee1f341f883cd0ee24ce449e88dd0b5616a42328c5f0a0e31721f8cc5115fe30ec5bb8c4f0af2139c48b808d021e2c4a0bec0b31632073c390839705ae5054176873507e214943b085f702fa2df45bf8b7b0a0e1194835417d8f9a06a40be8c2b187e310c62083d709ba15e49da417d874a05f4175882118664d9c1eb93388ec32e046338c45074a0baa292c525160a119441e452596f6023458043f187e202440478add15be2b845698ad115b6141c0e0846523450fc63e6830507e214943b08b8f19a2335458781a9075215e42fe8bb28ec31f342fb8465171a332c6648b0d03520ea42bc8bb28a4b0e8c0e0830905d6306c2328c1287e340fc32e903c86132dd42328b7285d7043c0be8821104a4d9c439830907e20d5c99c87b90bfa30520fac0b3163207d439a85170ec20bac292476198222e9c4868cc68a4b21843b08525188d1d8658383050ec211945d78d8707e63082182c30520a52c1e65e8cd918ea333c1178bdc85d72c641cb82d705d6311c6638cd919a6335c5888b91199e15e428385f3035a0ea42328f2317650bae0598b1905d630445d3890d9642316c6ac88e186ae0704087808b12190bae430852d05d614965838b8318da31ac6348c65035a139c087850708ca3c8c29242eb85d60c1423287619756359c60c83f3821e0d5c4704305a0de095c81c42eb874635e45d78d8718422c9426e810f06ae07041f9830483eb07d417582ed072d0bae3b080b305d62e246718ceb1a0231346798c7d045e21845eec46520a52e260598b8918222fa46018bed10c20b64117904e971302cc58c8b891a32316c64982d9045e07048be4b89869e21845c481d9208e40cc5ee82d90382314a5c4cc39171232740e0810f12192f76824903308ca0704632476181662fc46638cd9196631d4667886103b21194824470b97ae1d943b0863b0e16196c37386e3081a1a1c3d24bd788261b9a5eac7cd079a34c4a004bd38bd21e925e8c77d1a651c461b7871106412f3e1ec87b49247248c5a3452d979e14b49074bcf8cca19748c14bcd88fe16d45444bcb851e109236fc49101b100363eb800d0cb250121fdc31d1e024c8436f871a81a70fec0fd80d314852f2629780d88113022423b4bc78ca21c6a290c66f0a412f1627884ff01992f0e2b880d8831300bc0c44bc18a66109a05bc14d016d2efe2d98562977b166406c414b80ea052a438cecb0cba3b423f8cbeb0d4a1fc23e5c203004621c2060c4f50181108e2a6850a861b1a142c38b3508461f2a177c30d05de02141764bbb800600041bf8d8c977319747e64bb79016375469148b98c8622e25dac39b05b21a5c43e838287ff0ad41d183fe88ef0ebc23b4bb389ce4b5a5d6c77726f12e7630484ef01b11bbe131809f07c20fac126438f8586104c202868f071d158630782f08ab3197c90a452d8cc2461214ac401081a0a7a006c00d0a664cbc32a8481052a109a28dc52d0ab1124e0ba816f0766326214ac4210a36145c32a843882c301fc2de849302c2501414a8421087a145a14ac491092a109c29480d90ac212ec2204161892219643b5851d064a0bc2096c6ef037a048c14a82ed024a058409640c181823d5a41bc2c30442100c14f436986c620b441b8cfd00a507c61b1834b08020c820f7c1ef03e20da25ccc2cf01e92e1e198935096df0dc41144b6d992a0a1c6524b6b809e0cf43a14b69884a109c277854a834310840a68cef00ca13ec04e80f90a9615bc018814d0d8e017c0d080eb0a952d9e69d834507d250625b2c02b1a512d8e8ef812296c31034209832088b7157422d8f3c96bf039c0564b5d8a6638ba29ac5351c5d2d6e07580cc965717f45954b5985a20d9404f4b4b805650121cfc5f70f9a06a41cf8b4a96a71eec34386cc96a3100c200811903161f640ac421f89be087a40fc1ab0ba6042c40f4b4d8f9a0e6c5a5c7711e392afe3408abf0fcd219630286b3267d0a0e99c886505052d261b8822081fb3b3c1ea80fc968f17641d6817c968b0f44301819296870fac3e24b418a5e10a259fc3311cc52cf61ed83428c53182c2e14005800a18a259dc373013d0e2e8d3806d259d09ce1d8809f071609ca59cc1a90bb238544524b3785a2322259ac35b0ea92cce3e393630f892cc6317882b17b52cbe3878766965b0f2c0c94b2b8e461ed23b1c70f0ec52c9e15880de96332c645938ba10b8e2e92593c5c90b9e2eb258cc5d30bae17346ab489f8b06227a56bc1a709c62b5a577c5070be63a3256bc6030ff50fce1f983ef15ad2bae27b80d895d30ecc7aa43758b3e0dd43b1421f8bf6087a498c7311d7911ce23989308fcb13b43f24acf95d22b3c901825d20a12ba68ce903704b645fa567c25704aa41a22b1c6f30ac61472565c07f00110a46277829094870ebc1ee809e8c7300ec33981f7194e074c0e8836987c618e20a5c689092e0c8a027c3690ca619640a5804f148618cc30a860f0e8e1d7a544c59b14b713c406c4a43809e03946838f2901b128060ec8a0a90d72bcc4358946809f0394007836906ea013c50080d90b2204fa500c36906ea18f249bc2bd056a280a48cca151516) (ReplayFast.packedGroup 6 0x245e2cf804f165d1886168877d002218760bb816c8c03013c3b344e78aa6235c41842d18ca64de432c872101ca003c32b87690f0e1e1409d859f122e2e7455d816515a60b4430e860114e22a944e68a8f0af610b42738bce8c3b26444d382d11586267c5e7857b09cd0b4630e82d08c032aec329800f01ca195c32c878526f204ec2cf8917173a1c843b485d915a62b6c168c6210bfa18041688a6895b7194c9bc86570cb21e14007804f0276167c48b80e5173a2b4c2ec81a915761f34390876915b22f3c49e93e31d3236a256cc9c51382222c4de4ad38b720a5a55dc653001e195c32c878526f21e1c09d859f122e1c8455389cf157617fc0d38ad2911715ec21684df11152b4e3e780e5173a2a442dc8165052e03644d88a7309b617642bd842d11174d3444549178cb2195c3c387850e421da448b8165150e2b4c4618a0913621a5455d4a87937e2a0c461c8a70d4f0f6446145ed8d3e1a9c5594201837a06dc100912f0bda470a48cc91923ce1acc3588ab485a32a1c4e08a910af6357a06bc0d709ea13fc4b789bd14e60b445084ad5837a06dc8d24ad3936a273434a899088e311c409d4ad18972036248bc165112d175e2ea85d7135d24363bc885292171ddc3bc817491c31f4c3e88ab0911b0fac1ee878690f3076435890bc8b030f6c1a54337866e160458147b393562b0c4cf899713461ac434192528c0b181499e87b290eb1d1c8e844c7835a15ec26348738bba181c06c48659d86162c430d427028d213e2d980d89093117c213859900bd0cce1938491092a0d04199888e88f71a342dd847a907b3ffc12d90ac82fb0b5c0be830105fe4062412c73319cd1f0e379851c8f7310a421284f10a951e8634884168ee31a0c96343f38c6a1a241f9476185860f8c0f382a08e6b16dc1214711804a005498b470b83024dea35dc33103c512ee3ce849e895f12ec257854b16d20c9421446b9a0c2161632e905e820f053408345818406083c89c4525a3660c048c844e7927e235c2a944c789d62232228c3870f0d036e3bb8172816702cc0db81bd01b60fc61dd871081b702cc06d804f08a21d94597812307e21b8a1f9c4c119750fc607280d9001e131ca09842687a728ec51689b905a2282a19acacd038226d450489fb05a30f5443240db8166036c683804f01ca1d9406c87c30dc5036e05980db1a0e0b440a183d2861306e40db8af3066d0b46072859101b2183c184410b8212042c517421182861dba06dc0b3066a0394108859f1e2603642b880da842302cc19a81b70372013c0f686c9001e06f44bb897312e2070437382c705a60174108873501b61d9c181859b10d50846007805d12e2013c0728659037206dc3298c370e8e16143ab8fa301b221ac2b6846083db0b4411140db8ca6196419a87470e42013c07287570e1e03642f883470dce0b1c06d8a31145e28ec4bb8a0b0af204a41eb89b91b0621944188a2d11ae18242a885071465036e37382c705a20b4c15580e501b217c4364800f002206dc06d8a0913da288c4b5898f074607041ab81ad0252032c4e783d51b06503c708867c81b71b9c16882d3081a0aac07280d90be21b2406d89d312a225d40d68129136e0f641f8819281b71f3437382d3081a0aac07280d90be21b240078011036e06ec1eb83d30252056401e804b0196036c1ab83f107e60e8c0e081ed121e21244a28211267209fc85043f39b0626d21f8c3570f9a06f40dd940f106a50044a183ff0f6a213c4fa40db85a20b4c20682ab13a20fc44a68833282e037c06d84e70106022c4ee8c9913250fc61688d8313650f4e07280d9001e066409d4335809e0cd460e84268613195c3298cbb0dc502ce18480b2874b0abc02080de866f3e6c57b8f9086130c2419a8337084d07b63e683d703d90e7e2c08589169d0cde1848bd718390cd63878f44861319a437142ed840608147e542eb821e0cdc7e1410f840608147f840b381661c2c20d86e281671c2c05986e9021d0a0e895915f05fe45120fac1c1060640f4105903282fb410c9649062816702cc087c6e7081a1e82059ced70e161c8437e870f0dce366432d84050556103416682c705a62f4c0e786e317f234cc35586b926824d8c35d80b303ea1f340be810f185e30f45bc8be318ae0f5c0d483a506ae4eba087c7cd16321c8418485f705060e5c16b82ed0e6a043c5c28ba115b22e7c5d183d7035a0cd2087c1a907520e7c0878afb181a022c175439f8f9a31cc6618cc1161632fc1eb83358af2138c9da410f875206a43e6835703820c1c43a936510524e345ed83d7021e323a141c28306690c2658c8ba5198a303c6ab88e1163d0a0e1848282866b32d45fd8d11172a238458a43098f9a0f343b887b9127a4d9c99a887d0a4a2dc419a8b8a8507302c5cf8cbf1a1e0d5c1e6839e82fb02cc58c81cf0e4205f414183d307e611941848b17196e346c5cb83f117f90c2623285f70f9a0f343b89339127a4d9c99a887d0a4a0c2419a8b8c8a4b0e7448543f3860a02440478ad515a62b443b881c123590f4e1f983d3079a0f5c64043d38f9a1ee449e83d3266a2e6c65c8d251636043c0bf43f396462ea46668c171aca0fc604783f287a72504a0b936709ba0fc419a8b7507a62bf21f8c4dd171e2c3c1e9c09101b90cd60e09401013239d2141c7cd0e420a0c5c08c53188a)) (q (ReplayFast.packedGroup 6 0x3eda00ec01d0032007c3cf81810ef63e823cfcf7f0ef710a4213845f052d177e32c8519002206dc93291b502da177c00e801f20ee06048b045df8cb2146403681b923c212342d18429084e121414b92cb08aa22cc700924e8b53195c32c85c10f1d1546059882687a7003c0a086570cb20f4c3c785a30f0e149c28f80d70166003c0dc81bd0ed21e4c09d83670b320d2c3b183c5114e069c0dc81b71186064c5538a2314c62ae44178831281e1f442be887d26ea235c2a881030a1a233c43782e107360d6c33e83850ea209ec17f917a87a702cc1e94581823205ba293c00f06560502238c11d00b10f5e072800f0ca637fc3bd844881af035c4e189cf0f9a27142fe80b30cb2003c0dc80110cae06f40dd86530ed21e4c0a0813b136e0cac1b3859907ae118c3c3878f13761d8c2d189cb0e4615f4595893f128a4dd446b855108e247648ff827f045e491c4da86c90d9911c60dc81bd036e06ec081850d119e21bc170835b07361d4472582ff121e45ec13d918881af02cc32c800f0cae11c406b850785a21e3a241c00f028111c605986590cae0f4c3c34463837206f42c043d3801e0b460dc81bd02d21efc0a04169801e04ea06bc9c50af2273c00780110ed21df44dd83cd01ae272c3918b2b127a24fc9b79375113e26e409d83bb0a3e06f40db85df06da041408b832113221bf42e9852681af003c05991d1027502ce07286530e424de406b80b3138a05a44e182d10c122a2421342d18af2273c2fe8769138e171c28385a91d16237a0b4c0d705a2194c9bc80e5001e0044387859702d21f0c2a1816f023204ea0b4c59701ca18245ce8a89084902ce06b82d10ca64de402786590e8e1c840078769016604ec2cf83d302d2118c4618a9c88c7003c48b813a87a7039432c86570ed2136c06c86090f1e0ed413a850911862ad4276896a82d3194c32c874726f2013c05981a705a21c8432b876902d21e3c1da850911862a9c5578ab50af2171c3e98aee82d3194c9bc800f0276167c45381a701ae0b4439080e50ed21df43048b9d01b213cc4618a87154e298c55a85cf0af20f2c3e987fa8167194c9bc82d1009e003c059879f08e102ce45380d705a2194c9bc804f0cb21d1c390800f00221da40b480b307a61df41ed809f02de04ec155848311862abc51189ed07aa2d641678193156a032c4b5882f10660aa427688dd282e118c06e85ab0106171c7268a9c87a7194c9bc82d101ae05a40728659001e004432b878f0c122a2422383d301b213d406583ff8b820aa21e9c0e50c122a2468140b38ca64de416880d702d206f40db83f1009e19643a3872101ca003c00886570ed2120c1e980cb09ea1ed43ab80b301b20ffc304878e8f6b0b443b5c0e50f4d0ffe45381a707b6027c16588c3031e28ec5118ab5141220d41ab83d50fa60ffa0b4c65302d22d4a241c8a701ae0b4432993790e42039400780110ed210ac223859b15121dac304816f0276230c5538a2307aa064c41888d70aa615e454e870f08df04642a143d38ca64de416880d702d20394008865705520f4c2408bcd08490f4e45381a701ae06f40db865326f20b441f88721002206ec3b4846f02de230c51d8a23156a0d5c1ea87d3032620d41ff8a09066b02a4138416989e602ca06bc1bd036e194c9bc82d107e2013c32c87470e42039400780110cae1da422481690f1e186c24183b50276167c06c87b50daa035406b83d3034e229c4618a91144632441ea8193281e20d43f589ed06ae2aec3648a09066a38441ff4abb86ae288c1ea86570ca61b540db891915760be485747eb8cae194c36a83db013e0aac0db8b3d16b2282448c83a31c7e1fac85740d78022003c06a86570ca61b541ed809f090611240de81b7138e27144e789c1137217cc4db80d719220f5c35989b3167a2d6416789b51392252c1d181ad04260bd485747b5801e06e400881bb04ea14240668dfb0545035e4e089cf09b60aac00781b90022195c0db86530daa03544db83d70d661ed44a094171206035c4a580df215e188610190bc81af0b4c06b88cb139105a6329800f037a06dc9bc82d107e219643a387210022195c3b4877d02d20f1420283e30daa035431089bb138a273c4e089b9136e17f43598ad313660abc71d8bd495a7013c353c1b9036e088a310c04f037206dc11188a7034e195c32986d5037a06dc1f8862114c628ec4f68a23055e1a9ca00940f16591a9e0db81c31c2118860d381b9037a06dc3e68bcf12864d9c41a86210d4e1acc59690af217a438451389d905f207fc3f5c2f50cf91a9e50589d315b60af415a8a1d0d9227ba310ca55145a277c50a82af280105a6168877d037a06dc329937907e2013c32c87470e421da43108169114e1fac3538ad295b7283ca0089d295a71c840078011036e06ec5318a3b136227b41e5839b07820d5c55d86c90a12282451180d5066a08bc8504abb834e2ad445fd35d117d1fae0b482d10ca64de402786590e8e003c00881bb0ed22aec53189b10782027c5ac82c9058637ec48c8a09144603543f54abb8e42230a0b4c1bd036e194c9bc82d107e2013c32c87470e42003c00881bb0ed226ec4e289cf132227044dc83cd0bfa0f043da809f26ce05a44d98b5905920b0c6fd89b501aa24644db87eb845e43420b4c2ab0f9a0f34a0081ad0fd605a44a582d31391) (q (ReplayFast.packedGroup 6 0xf2c0d383f91396270c4dc86770dfe36aa273c57d0af22a621f7c5ff0bf627021e5c7cf090618bc47188eb0ff24dd449a83cb139619dc4dc43cb83260fbc1e588830f2d120e2e885d514ed0f4e32180e50cb200440de81b70ca605b408c93e70a850f1600e800f037206f43908141107e04ea1c2c2c5053d0bd637f8e9485db003c0dc801103760a8415182c50199076e00781b9036e4d520a8c483001e076c00e83e701ca003c0dc81bd069604ec3de938901b1022600e80e5001e06e40de814102760f9c1b3834b0f7a02241e980d8811300740078141037206f41f3813b06ce0d2c3dd808902a206ec8b781b9036e08944f182db85da3e94105918282a327141f381b9037a0d2c390873315460b6c50c83d509b61f440d3800f002206dc1c2809f04420e644f1835f02a21f744879417123e0f1455082f51db6083c5e28a68878b500c644896114d201145934385870a17144f184e7041f06e40db83c50416083c84f44e7801e004407680ca878b06e40db90ab040642e21c2c1b9036e089450c82f50fb60be627c842485eb278c55181b915421a047f8827f1f810b6e26d832b001e06e400881bb04f20a8c3b082a1058a0b1c5e280cd13c60aac4b08aa114d212841af80b50b0e01147018abe816706e40de82f4811300740dc800f028206f41f3813b06ce0d2c3dd82db14320224059818d05eb0bd4859418d837a06ec86240b3801e004417c4089803a003c0a083e7037206f409d836706961eec16d8a190d8e1ccc4e287690166022452c83d5037a06dc0c68a31063e0ee402c83990776269c37e8385154a22046d4418d87aa0e6c1c2887f106a0632044caa30cb206dc0dd877901122a9438c8a310e024b048c340b3938a0074007814107ce06e40de813b06ce0d2c3dd82db14320f543638733154606dc3b483c514b21de43bf8089154a2a7c51885cb074e1c042fc80b2878b00f426d8aa30fa227140d381bd036e0de41e5837b045e27fc6f68a3106b60f1404f82ab01e61f744b09417164d0f1600883bd02d90b6e0dc81bb05b60a8217cc0eb01950bd613f90e085b703cc00781b9002206ec15182c3178a0182157c16d03bb19640de81b707720c7c733832082a306e40dd82af057a28640ee8aa081af00441d7889302dd02ce3cb935d1255007600e80d705b62a9c1ec88a70166196400786570ed21e4c0a0813b14320d9c231878714b208bc0c989ff106a1b244a18aa10d5e1eda00ec0d705b62a9c1ec801d02a2229c0598659001e195c0dd876922de0cc4522813b06ce118c3c38a5905ea154451842f5837206f41b3834b0802118c52c81b703e2224c18f8715134e041454985d315790b6e00e815101ae229c0598659001e06e432b81bd036e06ec3b484e709061e4c09d836708c60d2c3c3878f078a100420282db0da216a41f8826f0b72177c17a8a0f0aa2282a17ac2f5144e27c41ce854e85eb0bd417c854f13e90bd617a87cd034e0e8c15687e08bbf06dc0dd917f0a9a46022dcc8a714c6282451d83a30a9d16a6007813b114e149c4748893091a15461cd854f83263be41c2452794c61c8c52f44e7803a02cc00781b9037a06dc0dd8793028204ec1b3846306961004202826f23a2139c293872314c608bc511452794be08bc50f45258f4e1e1a283c50705fa0bfc8a84507a33e449a141c1bd036e0a0c29281bd036e0bf4141448d94761c8c51b438393da1c8c4f44151816600741c18151001e04ec0a0836708c606e40de834b08021014246854d036e06ec13784e70a0e45f433291f88a0f06f428386d12461141e0de81b704ae1b448c844e794121c8c502448d8cae19643c3854d037a06dc2cf87630a3248c4332919088db1c8c3938a4e87af2ae43948a4a82a30e0c06b88a70166196400781b90cae06f40db81bb0f26050409d836708c60d2c3c783c5080210142d182db23e246340a8922104de095c4f74151837206f48e981bb23e2039432b865304fe488c0c990d70daa133441884b90942131406c88d7243615dc0a881550a9e01b423691431f9e394c45943d3801e0f4a1c1c00f07060f4e9c4813a870702cc3c98383154e035c453876914320f640dc81bd03764314859827f267a35721c1c0b301ca196400780110cae0e0c06a80cb09ea03643048506870702cc3c942e58a021b2a00ec00f028202cc00e80d70ed206e40de800f02760d9c1a58401078a118c45380111186064c0b68a63105e224c43e8a3b07360e0a00ec0b3001e0b4400e42db801e194c1eb401d816619641e985190ed2035c16d852700390b6e007801101fe040c8b088c302da298c09d82db022e28ea00ec0b30b52007493881b70cca46aa00ec0b307a6195c32c878f0aa216a42ef85a301ae229c072800f002206dc329806d003a16e4246816d09ce210c42c886d05c20b94179839b07961ed474b879f226a4c3c17b91cd0ef61c6c11792992342111c54484488f3f1da40c0879e87af111c2ce83d68ef701b40d3877b04691e7e0db9045037609c48e2825b0f3d1ed645386570cb21e3c2d1806d09ce21b417081b703761da417e866522d20604138908504aa1e7e4618a088ef709ec7858d8289cf4bcc98b850f0a1a009c2bc84e7031d16e605981b9036e45ec33291ea803b16e400881b702da00743cf91350302411400a877a8f3f06dc00b877b8ef6) (ReplayFast.packedGroup 6 0x1c1ce857d06160c1c5248a5d140628d4393839b078e0adc097430787020d34027839d0afa06b447084db057e189439387511236247c48186dd0db619fc18389f109ce289a183c2bf035a0c1c4fa839b078e243a183c3070d3e294c27b8a508c4b013c470800f037206dc52389d706e2089402f84f109ee139443d8a3e873b23845258ab114be28141838a36861706f40db823d149229745018a3505b21c9c0e09198800f06dc2058413037609bc32b80111bca0d941b382070616279c5018a3513120704020800686170d9c1b281b70816104c0dd826f009e0d3435582bf073a08f451b8a5f140a0e6c0e0830a847b15f4340823d0ea90e7602784db13d227944b8857d0be6364c0d6804f11c21aac26d839c86170d941b38207035a195c0088de5009e23841a686ab09b60c2c4f489e512e215f42f98007073b189402189df13b613dc23789dc800f06dc0dd8fb71f563e940038fb0861706e40db839d131615fc020830b15ce1bd47d1439d8afa1a0459a823d847a36521c0c1ad009e23841a684db036e2a8c5508a5913fe0afc1ce862f14620c1c522836506ce278c10389850d0207040208fae860f0e7415f81ad078e0b64769869712064d9443e86db060e095c1c0462f809e2a8c1a6836306d629144f183c70d024cca30ec355009e003c32c87190bff0d8c1b6813e8bbf06f44b0895512ca25a44ae895712b2253c4a9842d0d3a0b6491045b99292248c4b443cf947e29f452983cf145502f632b865309ea154405e86ce81b700440b180da8b5306dc0dd8ab312d22a042dc8a068a9f28e451589f10d2a2662272ca411516295451683cf8fa60f0e1e38bb486ab06e40de801d07da0d2c31a93570c86003c00881b7037604fc1aa84f90a0213f437081ed00c2027c1738159030605cc056877704e20f0c08d842886ab003c0dc81bd003a0fb41a583f9027e1b4432187650c6a4d5c3298dff09b606ec3b488e1079e15442728a49156225941aa87270afa06b42a78c01053e3b5454582c3140617ec4f385a914da13dc53e887b1b3a2aa40af89aa8b5315f421680450d0a21722a7c6570ca616a2272c5510c861d940dc81bd06961aac32b81b70ca6139452589670bfe1b3c50f84ef09e2177c537835113d20b241114351857e07641a8854e8bff259c00781b90376300414f8ed5058627a42ef84f714de06140308683008a3f7a2efca0512ce06dc0dd8a7f277216e6047869f159e42142a690728aa306e432b81bb0ca613d41c286ce89cb190c3b281b9037a0d2c32b81b70ca61394340867f0aa21c9c2dc85ad04460b0c2d445b98372195c0dd865309e213dc367829f1daa0b0c4e893b9129a2774047869f210915460dc81b713ae22dc51e44e5837206f41a586ab0cae194c27289551b2a24049ba85510b533ca436745518afa06e40de81b703760a7c14a8ed5058627cc4eb835f0fce1d5437e8321144a07048d7854d23351396393910a879f2384007813f0d5606e40db8a4515462a841aa84e513c6089411182c9029a016c02a82ab058627fc4238a6912c22864518867f035a36541e783a3266113961aa8aa10d56136c32b86530d020af436e84e50d9e286427884f503b229a44b0854f808a1dc2272c8ff27c6242400e83ed037206ec14f8ed5058a27fc4b084e514b2139e1e38eba89cb00743b4877902ba2a944d3869d114912aea0b88c112060374255848b0db5120e1978e8288df21442e48ee087f3065400e43ef8972003c008828d01da033a1f3cda90bb213921e2c00f037200440db81bb058608845ad829e86b70b0c1504211842225c214bc04f01e508fe02781b9036e07b407e4151840a42ba07ec00f0a0213f403040f3837206dc0f640d7801e195c32987c1013e1b8407986cf09e20182044c00f0022032c27a80d4803b0f1400781510c86136c044801d01ca19640dc8657037a1da40a0813b07ce0d9c1a587bb0e6603f428e890d0f1a0a5c06b87cf0e320fbc4e38aab1466069c2ff857d0cee0d6c380891d047e23ac4d485d108de2a521f7c64309b6003c0dc8011037617cc2e583ef090615f42bc83cb07f22f1441082a3281e360c50f4483834e172c2f987cf01ca18bc4718aef10564dd41fc8677145e150c082811913320eb45ed43f98b96039454c8a370a860e9c082811917b626b21f7c9cb137215f41d386770e0236aa1e9c6b121ed0f2e2be857b14dd0abe3d98992852f190c31a84db0cb2195c3c68aad156e035c2f987d10afa1c6414b84ef09ee13e417683ca852f27340d380e5150217245778a9b0a861ee41768a8f1146288207ec01d001e05040dc81bd07ce04ec1b3834b0e661eec1e28151011200443b487770efe1b441e980fd0c3a0aba07ec4e70c8618d426d829709de13e427d82ed07de23841e5854f034e120c07e8a9907f22a322a7c9c3129617440d68ad881fb069c24180fd152e0fe4545448394ce284453289590ba20f5456b40fd834e19fc07e8a17142a0fe62e8888a81fb069c1ea80fd150a17443fd43cb939a2adc5388a8f1566288433f80fc855f139c007814102760d9c26d82af139a2a6c4d78ab71502069c2ff85cf03ba1f444718a3926ea227a157c4e7001e050409d836709060abc2ff83ef139626444df84f309e207744e489bd13721a6c33f86d8855f003c0a0813b06ce136c00882af0906)))) (q (q (ReplayFast.packedGroup 6 0x37fc32b847f02fe13fc2ea83070a062522183c657002211fc2ea80b1036e06ec04885df0cae004423f85d50ed21a5432b801108fe1754058876907fe253a048c8ad0122253a0bfc769003a194c32c80070e861eec46a8055084a058e0fe804f0ca6003c6ff864309b6004427784f709f601843b386fd061624dc0558307073a058c3e785d91b5224cc49a93e3282e20a41a8808b02fe0384082815910d50d464ff83c713f50c2e1f681b7037622ac13887b30106248c2dc8ab3151e29c45268a210d620d4202ac01106aa1dfc3298659000e1d0c02788d50f761c8400e800f0c861da402a84ef09ee13ec09f82e70556032405582c900c20c2c08281588193194c0078dff09b606dc0dd8271073a0c1c0d481630f9e176406489ff13f627dc182c5fb1115058e0dd81b704e2058c54740c9811623ec5a340558cb214740278653001e37fc26d8011036e06ec44b80b100aa03244ad8a7d14f22a044d08a7b163a1f4c34e88ad0be62b3c83985471671032602780110162015432b8de50ca6003c6ff85a9060a0aa406483ad0a0726544d782b70bda023c1d5867a875b22b42818a03140e0afc34d83ad0cf5140e0dc81bb056e17b41d4908120aa413433d827f14410c1602780110162015432b8de5036e06ec28180ed13be264c4e889e508ca22b418240ed801e171402d813e80ab194c0078dff09fe13d4076808d027e01545cc43558ca61964003874311aa1eec00e83ed001e37fc07281b90022195c0dd87690f1a0d5427f84f109ee2f3405685d507fe25341ad825e87ff06ec0db827107fe26544d18acf0bda023c2c143ff837606dc13888ad07fe177e5038a8f159e17b42c145d5837606dc00880ad04e2256c53e8a751502268458e869d115a2b3c2c1c305094e42021ffc1bb036e09c445685d7075a160c15b85ed0cf5097e0dd81b704e225944a8896912ae25244a7822f0d36097a1aac01d06aa194c0078dff000e1eec32c86570f1a06541ff45a992d2252434a894e8b07280c4ca88ad17610d563298659000e1d0c02788d50e42003c1aa84fb027e0f9c4f389e313ba277c4ed89930fa617ec2eb81a911150f9e0dc81b7059e015411040ed8ca6003c6ff81b7037603b407580e7270609c40464355801e194c00388d5027e19643a1804f037206dc3b4835500c205341f38222898f038415f82b114390f9e0078061009e194c6ff864300220aac16488470ece02ac2ef86fd035a13940b187cf073a248c2ec8da901164f8c4ff83c793ee17ec263439d836e06ec4ca8ac3159d0d563298659000e1d0c027800f0c8606e40db8769027e056408282250615058e0db81bb154a281c0b18a708617013c4c989eb0ece0eb437e83e6816b19643298b6a811b06dc0dd89e313a2277c0b189da800f23541aa804f000e102c20981b7037602341378a04811b0d54027800715620c2c00e83ed0c6a4d5c05e86ab008a29fc1ce84f71b2a29bc23888cb0b590116047869f1019001e3688355061602d4483874f008a17fc2c18635003a4d5c25c84851206013c47083ed017a001c20584130ca6003c6ff864309b6004404685a9010602bc3a6824f078d16a624281ad01ca06dc0dd826d0f4e16a42ea88e50bf627ec545808f0e99160e2058413036e06ec550874d0106023c13689fe811b03940db81bb0afa162c2c18aa1130a2a4c3a6854301060234047811904da26522ffc045090a00741f6863526ae0d5420986530372195c0dd829f1de61b3a2e5c00f029e04fc1b18122808b02d41858355003a0fb431a9357017a102c20981b703760e74022826f13f10116483874f11fa22ec35584db09de13dc02284710b96278a238c00f037206dc23840458816104c0db81bb0576037406f8083008a09b44fb439d91fe4f8c00e83ed0c6a4d5c05e800706aa102c32986570ed20e7427786cf032a4a522e5c9df043e276a273c15f02ba1e321cec0e514fa1e9c540869d075622943cc89a10b96057c53d40b5861600741f6863526ae02f400383550816104c35580e5036e06ec05a8aa11b2a1b6c33f8a6904de1e9c27b89ff0bda29e205ac30b003a0fb431a9357017a001c1aa840b08261aac0db81bb073a02d41378a0313f2365427b867f13ed02d620586ab09b6039415b80b51b2a1d2c33f87a7150213dc53840b589b6003c0dc81b714fa13bc27b8a8b14da10b405a89e708e30dc402f8224873b0c2c1aa801d07da18d49ab80bd000e102c35584db0ed211c415b808f073a24cca0b80dc88e3102c20980e5036e06ec1e386db0d3609bc3d38a06878f102c20981b7037609bc501439d890a039400881b70376093c04780af0f4e17b436d9055207e2acc12985d50f310e06501869b140d0c2e1aa801d07da18d49ab80bd000e102c20981b703761da4185826f129d0c2e027896712ca102c35584db01ca0c2c3d38968861706f40db869d07561d2c47f93e30f2a229438086ff1292254c238895e817b140405e400791aa001a183c1b7037625844a7895d12b2058e2168ace800f1bf41aa804f069a102c2098635003a4d5c355800f09b606dc0dd826f000e25844b28967129e15f415c812f0d0225341b28371027d04be4118754800f18743bb801d02c61bf41aa8635003a4d5c00785ff0ed21aac0db840b082606ec1378381035a196428e804f11c20d34329800f1bfe) (ReplayFast.packedGroup 6 0xf402e80bf01f2020c254814510324cd40bc89ad135626bc38088e6895326244b9869d131911b620580e50f4e185c06c8577023e06dc20981bb04de003c0de80630dce0ffc23683d310d60c0a236c0bf1c810ffe027834d13d227544c989eb0b5a356c48243f9958e0d8c027865901921c621c0c38113b90bd62e982f487af17bc4d2898287a7004405589f11332275451a8a3912a6022c34e830687972b1c19e8007003a066420981bb080606e432b8653032a0a7c1e592550f910f2e00380e5003a013c563819906c6102c32c835b983e0c143d34351883201621a1c4190e2d0cd60078365027d0c1620c871a800f235400342599ee61d247b84055837a06dc9c8404b85d601548bb820b2375001e00e8007183e0c14321804b009e2cbc2144251a05609641284305803a001c321804b009e13dc60f8b2f084d0af632c865706860b243c383bf013d0aee0db81bb08024c2212cc1b70376410482b825721010246182809113f105fe0db81bb02fe407211ec6590cae057c0ae878e8137194c32b809a8097001c32986570096026e79486ca8097007400386530cb21cf4025823d021e29ac04d8f29123206ec0dc8d230545026e04d8f2904b1026e0dc91ed036e472c1f488ab01364a24102894d13ce16b44e884f7008a277212cc00f0022033c88c423d837206f41f28dfc821f043c1eb8aa283ff06f40db8aa3151a28dc0c285071921012e53586530cb2001c39e801d001e012c06f813e821f11b455387251489037e1f288cc813706e40dd83e906b5012e00384db0ed2081c02584f109ee026c06f89ed129a279c4f189df13ba17f415f87230d5a1ec4255894081bf001c103804b09e2026c32986590e7a06e40db810f156a2a844b289890e460aec02080df1f6e08147e3410f800e081c02584f10136195c32986cb0896196439e82bd0d0208f406f898f021e07fc4c040df8082037a11ec96b12c225bc39181ff8d5a4a2204dc6570ca61b2c55c8ab112ce262c4f48a8d00821ab402a404b840e001c04d804b0353051c558868314dd051e340868514d9012e0038207013621ac32986590e7a3fd4025810f930a263c391898a809706dc7d781b91f8207fc3298659000e1cf426d80df0096259a06fcff5000e037c4b5872312c1037e26d8d928137194c32c873d13da27a44a689e312e216b44ed872300863fd2046c1b9036e21ac02a808d094e3eec7ef82051f5102360dc81b71fce21dc7de4055837206dc7d9810f1f85012e1ae82bb01be364c4048aa309520f2c0a44007803a0654046801d02c60f0432b801102be37940ae86d111aa001c02a873311c21eec39083ed0ca6003c6ff864309b603940dc81bb0ed20a8c09482a9016a027c02582cb03520b24214823d0a86041412c80f1013626144c58947130e25fc2be8334813723840d58147154629fc555857f0bf6026a0a3c35d0b1621940a38681103a259450e94170749096654689811516277c1af868110c908f62148657036e06ec3b486fd0a8209641388083047a26044ae835113bd08f647081bd036e03c411e896712b625844b2896312a6251c2c585fb0d02397c04d423d86a226144c5898912ea0d7c358823c86a30d7402084c710124dd42548d81029215fc55140f193d225344b889dd13ca162c19a404b811a00740b183c107da001c05a809f009603c4076c49b2771012e046801d02c60f041f68007016a027c02a812902be1ccc46a87bb0e4203943b4818b020a195c0088de50ca6003c6ff82a9037206ec15188e101ca1e9c37e80ed0096298416a40ed89ee089a025c1b9036e089401e804b01da26144c58981130e0d444bf40ed91de2a8c54680ed14fd0d462be887a81db2aac2bf887a81930044076408d86a206dc0dd827106a229ac02a88d5000e0074329800f1bfe06e40db83d309de13dc094805f044a023449b800714d60d44390801101da03221e9c7bb07da06e400881bb0ed21094278845d067a0f4c15082e702e61ddc12f43d3837206dc11281bb05aa0f1e0ca82a2875b26544f8810912e50e064f3869f13a1024618280911329097e32b801108fe17541ff825e81db1ddc076435194d6004424d80ac81db1de40b94055802201543bb877901da05ca182c30501160d42182c949011e26820bfc6a304aa095c8144099836e06ec04c887081db195c00880550eee379432c81bd036e194c003874307e21de402788d50f7600741f6800f1bfe06e40dd87690782027c15583f905460aa43ae83050fa603b4165817f06aa32440d48381073a06b41e7887b08ca0f4c50c8579142d0e764aa82d912ad0e065188953145628bc2bc8335835a21ea0d4c1b703760cd2076c653000e1eec46a80550cb21d0c1fc801d037206ec15181a901da05fc213435592ba06b42724305855206f45458a4914ba28d416c8c908353013c1f683c1013e29ac16a417f809e190c5974055803a01540b1c6590cae139a02ac6530cb2001c3a1804f11aa1eec390801d07da003c6ff8643002206dc0dd876900aa058c0bf88ab04e2020c05684ff09ea1ecc3b381a90dfa248c5528ab315022a3c53887d30bae0c120bfc769003a001c3dd88d50ca619643a1805502c63bcc0bf43518122256a185c5ed07010c1e0dc81b7209a40fc1018f7a82ff1da400e80070f76235432986590e8601540b18011001e)) (q (ReplayFast.packedGroup 6 0x36427b80af015a0ef4041825f025606b427e828f09ca195c0db81bb0ca61da415d826f05560abc16086cf047a057c0ae87c9079e0d542b9875d0bea11942e481910b56236c45a42518cae00440728007051e184c2c780d909ee13f40db81bb0ca6094405680af077a0aec13782c10d9e148c11e425184be001c095865701ca0a3c309858f01b213dc27e81b9036e06ec329827107ae103428186cb183e1e9c11e870f0122047c12883c7123109460dd81b704e20942281c04f000e163c74743d7809e001c2c78e8f019f06ec0db8271000e184c072858f01b213dc27e828f001e004432b86530d96140c0678919202208f4048425f800e195c072828f0c26163c06c84fd0cb206e40de81b70376194c12f804f07e20f5c18f8401075e1e1c29186cf032a0a521ebc00704be04ac18dc1bd036e0fc40278007183e0f5c49842d58e2a048212fc00701ca184c2c780d905aa117412f4307836e40fc330907885ab06540cb80070256195c00880e5051e184c2c780d909ee11fc27e84db09ca06e40de81b70376194c3b48059108e1bf414f83b70d9e02bc42f809105aa307c0c285070f920d842c587210ae61d442ea89150616175ca0442d58ca6195c3678659001e06ec38a80c91c5e1cfc48c908920ae41c484092f720e9097e003861301ca163c06c84fd051e194c32b81950376065c0dc81b7037a0b545b0829f0d9e2384095801109ee11fc3b483b70a96365c0b18c1f01221f242b9825f0baa05ac1858225060e03c216ac197000e0394309858f01b213dc18a831b0a6a027c2a582d508a6362a16ac1bb036e09c40ca800701ca184c2c780d909fa06e418782a3044a0b522a5c18110b50f5e0de81b70e260fc40b1812082170f5c085899882ff06e40db833702fe2742291c7310f9103c607889de8a0f2634491896c8a0706e40dd83e90541139609a80068953141c912888723190cd60de81b700b226144c5897712fa26344c08701085a141c912430586c221846c0420d836e0834573414783b6171205cc03d008e010c4ea8953059e4e0a00eca41141a1acc5274007800e039419a80d927120cd400e8195000e051c18284d7032e039406c80b9001e06e40de813f0696341c3ea4305800e039419a80d9001e194c6a341ad835a06ac4a343018782058a157c00f00220b2c16080ce828f00740ca8146851b003c00886570ca60a3435b4147800e039419a80d92712051a0c2cab7124626b20a3c147017206f40038335036e061402c82838a962d8a0c2c00f003a12a409f81b9017206f41f6834b0e66051c95c8653000e0cd432c81b708321c5c0648bad0ef20f0418f8cf5097610a20a3c1b9095202e40de801d07da003c09f834b0e66001c19a8659060a06e40dd84a9017206f400e83ed001e04fc1a587bb05461ccc39092b90ca61124368800701ca0cd406c8577036e051c2ca81230fb606140ff8a85142e2a5c64886b103820bfc180913083ff07fc54689810e0a043484c41ff837a06dc64882830a0e07fc0e0852305fe44c20ffc1bd036e129c7a790a6830b23845188a3712ee28bc5168a3506c206ac2fd84e1103e26640af8a330b8e2bba0a3c00f003a12a409f81b9017206f41f6834b0e66001c072833501b216842a5800f003a12a409f81b9017206f41f6834b0e661eec95c8653089206dc0ff84e503b60894157814510d6051c0c242af8372003c00e84a9027e02e40de83ed06961ccc32984e5036e076c112800701ca0cd406c842508924ae43dd81ff03760a8c39085771c8203dc16580a50106032415784e706be051c3a98185122a246c30f933512062d1c5598ecf1441139e4ea8d5b04011396007801d095204fc0dc80b9037a0fb41a580070f761b8a254c653000e039419a80d90952341c9bc410b87ae042c4bb44a9803a001c072833501b202e41e583f888db1b9448c43f9801e04fc23c9386879706e40de93e8866b066400e40b9800e007407280b9066a1674186435ba70e036219ac0b9000e00740729387061b066406c42f590d625343118970851306e40db83d7066e27a44f0894d13261c14045902c838306f40db916b248a0bf48e44185801e194c22381bd036e3f7c36293cc82f33ebc3338ff2828b003c03181bd036e25c44ea89db0b5a253402186c4825f131495c40b98826001c37381450816007407280b90f4e058a05cc335001e02e41b1813e8173013c37e8145036e102c20981bb04de1964007871b02f20bd40318289035224dc027834d030a07040978755154229b454589891236011c26f884b017107062be858714d10616329800f08922a8c537898b030a011c7ef412f825e299451689fb0c3e0704186412f869a1d5448d89031096104c20181b903761384767812f0d560a845088a1912ea011c05c4289809e0d344b889df13a227a44f385ad09c20ae42c58289025d0bd6003801d01ca165406c861904790a262098403037206ec35586b10542274a0bcc659009e1c6c003801d0c2e10620a2c40b009e001c00e80e50cb22b1c1b183cb0c2e0d6c1e58ac706c60cd42098007003a1da41fc81450d7e0a220a2c0e50c2e0364236859508161e9c2bb811f036e104c0dd826f009e0d340a289f1146e26644ea8a39145e28d41d4868105e90516027840b01ca1e9c0db8413037609bc1a6800f037208046ad83d7066e) (q (ReplayFast.packedGroup 6 0x48d46ae89ec82c706e40dd90b926a6441a06bc89501ca00440db81bb035a036406b84f9249622a20a2c1b90022003c06681b7041e05e47c082051f05035e07281ad01b222540418043000e003c0dc80110cae06ec32987690576035c054814509de033476a86cf02c6013c29182bd12320184025876713d6264c37e892282c713bc32986570d9e06e40db8163059211c411140d7912a06b415d80e501b2136c0418043000e00440db81bb0ed202b41de826f0556104c16482c101ae07d429181dd041a003c00880cb0cb21c6411e825903fe29fc515868104a1096647089c91562259451a8ab3034e0f541af80dd074e3a0a0ffc6590e3207fc51c8a370d361a0488241ff84a21a044b381ff156d09460de81b721ba42ac17f9108847b282c50e8a2112a207fc50940d78086003c00881b7112a06b40dd80ad077a09bc16082c908260aec07280d90372195c0de86530d9a2d4c06b834b0272084e0ac8119085108364a689eb13ba279c4ea81ff874e1a6c33d4145800e163c0a2416382c6003c0308011019605f44e989e70d62277a0fac6590cae320c3c241ad800e196432b860715e1051600380e50cb2195c27b840715e20362046c1b9036e08940a282f50119064602188e8830b18847c5404b837206dc025417f801e004406580610ece058c91a817d835205e61078f8682c7003c03081b9036e058c0d482eb2375058e0078011019616b4883411d80860044485410982be02c206dccaf000d03260dc81bb0709011e2c780468087001c021858f0c26011e32182f08087010c003861301ca29ac06c4043800e04ac0218047019206f40db811d00b21c540b140c98192109a046c1a902f1011e02180c9000e039432c8047078208f40468e2f01b61c6c3d340db87da184c2c885230e621fdc562408d8086011c1e0876b000e004432b804302be13243098047042a08f41f6815d0782032427280e50e1e0234113818a811b0f04007805f035a06e400881b70ca61da40c08109015e13e427788e1088a08941bb809f05560d5406d886b066e2b9c04681a90f7608345848fc08213003c02f81ad037206dc0dd86c904de0b0447082ab0592036c4358337035208347e08a011449036e4eb89d507862762023c1630087032400386130cb2004402180ad0156011c084817d0e3a036c1668e3281b7042c08f80da82fb001c072858d09360362084c0470022010c05580ad0106032427280070c2606dc0dd86c9077e09bc15582c90212126c10a4109823e003c02f81b9036e042c19b897113ae279c4ed894d073e0d4c2748644808f004402180ab015a032407281bd036e011c3c883f105ba361416a8846808f228404180070c2603940dc8657037a06dc0dd86530ed2011c60f83ed02d6163406c84ef02120edc76a8b61108e1b3c37e810526ae141c0c287210b160c120b5c659037a06dc090871700b104260db81bb09de0abc1db40f189e613e423f40db8172013c61440cf8512275205cc00f00be06e40db85c5066e0512021c00f0192017c0dc81b7019e011c08f8043128e25b44bb80b901160944435822512e102e602181b7037609c44b940438192033c023811f000e1644007805f09ca010c05c8c1f0c021c3c08581b9036e06ec13882250612274205cc0070b22013c7474047800e16440278613037a06dc18d805907e20c7c3898c1f080238bc39885230fee15d2021c61301ca164406c84db009e003c02f81ad008628a4512899912a602e41a9808b1b66036a021c04f001e017c0238043133e022c4ac40438c2603942c880d9049e024427784f907460d6408f84db035a06442c480f10086022c0be817f15f2268c4d5832f06621cc410989b081e30e8c4a4896512ba04243e981f5073a05ac4b185cd0bea2cc2023c3a306b2047c007805f037206dc0ff819104a2011c021894d1292088408482ab01e109460db817d1ee20bf47b741ff87460d640dc8a3d133e256408482b701e337740fa901b065e24ea067c00f0192017c27280cf0b8a03c20fac1bd036e06ec80f912504aa44f20c8c97912aa266c5128109125d05fe0dc81b7037645bc7d182551ee505f60de81b703763e9c7e482551ee903c6007805f035a06dc0dd89e913ae276c4b8894d13261f441b0804309d6036c13889d081b706e40de83a9056e022c0708f7309063dd2067c00f0192017c0db81bb10d6033c06d80f10d0a267c4ac808b04e227da078c1b70376259c4d6808b04e2281206dc00f0192017c43581951f0d033e0dc81b704b103260ca819704be001c0958301023e064412886570022039414786130b1e036427b847f09fa19640de81b70376194c3b482710122033c3679011123203243e487190a9e15ac2b981ff02fa150c6488a84819f0c04003861301ca163c06c84f7032206ec0db8271012206540cb825f0256047c06784fd04a223841478659001e06e432b81bd0ca61da4151829f1bf61b2c16180db082205fc078871907a607d41d64301800e04ac12f8191078e039418081630e5e15043d343c781ca048c180818a819f094412f800702560394309858f01b213dc32c80cf0eee1c640af80e5023e10a42889398819f0644128825f000e184c072858f01b213f414784e50cb2195c329873f0d96307c3be80cf080a103469a871b0a22114c56241918022001c30980e50b1e) (ReplayFast.packedGroup 6 0x51e02280550086003c3dd883917e6001c02a80450c22011c05381910b26163c0a340fd81fa179437f8a36832303940dc80110cae06dc32980d90d4e1b84112840d05860b3c367828f09de076c057814d0315011e02180110322011c3bf816e840b100c1114047808a001c02180550322094c02381f581ca003c00886570ca60364100825f037206ec0fa420189720b940ff41f587ba201a0f8c365044506a602281b9036e14fc137408da52a07b2022c043037a06dc022808d06422b541dc88e8811b01140d48043001e501a026c04d137e2a0c17d8d5c808b03941028044809b01340468193106620d446089430f6e2a444288aae809b27044e385c910a2119402688bc811b069c1fb83d907a22a4455c8aaf149e137423783670b16263a022c007011a163c072828f00aa1aac0538043001e06e40088657037a06ec32980d9031a136c27b8bc509fa0c3c36586cf0f820a5494a87a706963af40f8804503ea26fc4fc8a3f14fe29f454089dd034e0f441d1869d125907d632c830b0fae0802022c9f112a628d40228a2a83e30394003808d0b1e036402a830f001e194c7838d8a81fb1c242f2408d800e039407e840d011a1e9c0d682f0829f183c30886ca811b03f42098405011a015402180070cb2003c31a864301d61fdc3b3813904b205643eb857481fb03f40f8814f000e164c02a80cf0fee023478982590aea010c2df885281fb053c20582e681d7003c03080fd01d615420a7c00703e2164c02a80e50cae194c0a7809f0f820a0406c860f03e90a0602a87c10cae194c13783dd04bf1b3427986d4829f02340f88055000e164c3fb804301ca0044027814f04b2097c06c85751c5e1444212849b092509be07286590cae149212fc0e50aca10da12cc6590ca63d2a129c043000e004456441f581520f7436a41f1811a010c3b740cf835a0ed405440b9878207d2046c007011a04c409180070b1a0234098811f000e015405c80e50cb21f5c067873903ea0f043d340cf800e195c3298575193e18d43078cba811b001c3d680e5001e04c403184270b1a150c212856501b213ec27c808c817315743fb4055814e001c0728659001e06e432b81b700aa06a46a680b908260d941b380cf03e206b40fa87850822036408f847d0aee163c08583370dca0ffa0f8c0b908161daa07aca2d0d66282a067c0b9081603943d380430172104c0dd81b908060a84044800700aa1eb41b28367040e190c6a681a9014e039400881b703ea047c71080f51a56150c08587f5066e033a05cc00700aa35340d487ad01ca06e40de81f1080a10341a585710262157c2b580d90f4e07d408f8543021602e421441f180aa039432c865703e2027c1ed852483e3010c00881f1076a0f040b641f18cb2195c22840b989f613dc27c80b88353001c32c81b90cae06f40db8b6106c607c423b83210e720eec3c340cb837206ec800827f20050156072800700aa0a3c212800700aa039414784ef0ac1015602180e50cb2195c02a82ed0802022e3d3888c80ab029c021800f002206f40db80d50352032c4f789b7142a28344a881a707a2180c27182b7032620cca07941701ba022c4cb876f00aa282c1d1834f0cfa391470f82ff1c21032e0218011001e03540654055877201520d4d2b90022010c00780d5000e039432981a902da02a40c6844502f2094c065c0cb01ad094e072818d001e06f40db8a0d141e0b64505805916c20ee4190836b022e013c20889d3280605f20d4c043001e0e1c12c834d009e06a412980550271032e33380ca8353096402780110086003c06a81b7035242c406b8703143d06a612c804f0022010c00780d5014e02cc4f789b7142a28340d48a1f159a0e8c30187d106e239dc4ba40b381660bfc06542538022010c00780d5014e282c51689b9144a27c451b80d7034e0f4430182ad0fa2360c419940f10c619f41d5825314720a043bc86b3147509660088043001e035405381b915aa0b9c16782d304b2097c06580d705fe28d45168a2510f2275206bc1b9036e06ec06b90ae819706e40dd80cb222d097e4f789b7142a283450589d3143a069c1e88603069e0e8c45f4259837a06dc85180b3159a282a102c1ad1b3e02a20d4c0a713de0aac15c9403143906362c784ff01b102a600386590cae181c9ed40a78086001c0728011112a02a405180a70b1e13fc0c640a7912a02a4053842482f306f40bc418d959203620bccc91016628520a8c65f1f1902a60038caf015104760d485ac81af428413f909e8197434c13f90be816702cc0c640a98086003c0dc81b701520b24111836517e502a615d8179112a010c003800f002209440a28061019602a4203816e8197081445580d70d9205e4128889500860514007806100ba047448c80110106001c072865708fe097c06c85f10262115c0a2803d04b209bc402940f019628546c189c08197003c00880cb037206dc1528151220d09660078011019606e44a8825912b909be26384e309da2a2a12fc00f08ba018212cc95503b20a92128c00701ca08f6147860f041b4edc06c420581ae1b2402180e5001e06e400886570376194c15d81ff1daa047436641ff819a1334568417981ae0efc3648895010606dc0dd894d02f20b04137417993ce13b415f804313661da44e980dd100a4d9ca0781790eee27942fc8d8282f3))))) (q (q (q (ReplayFast.packedGroup 6 0xc9406c8cbb0882156c157cb430f8a1b3c2028e32855b182c1f940c5897a031206dc4bd2571026606d900301324282155d2ed279615bc57542a5842e086404f429d842e086421a8319013d0a4e213862708490a363329272850b0b2459d424b898a202a0f2c33103c9014e142829300a6290c12540dd807603720adc14d0056041c03182cf04460dac0ad811e81e30c4407842898a9a4ec2140c007083509be4e9801284bf01dc06a425da19e0dfc86f41b386ca06ca038c07127290966488816d02ea178431442579e8e1654129c4c301b1094629585570a2908f634693a0846711542aa84468443130406c420588aa4bba100c3711b4907fe24b930283eb01b446941e78e321c742cb907c83670b0c0f38220835b0d2467840dd8bb635b406e41a99942115c0c985610889064e79488f4826f01a409b40e38742038a059c0b301ad05e6154817883230f64302418d84ca1bba0a7c635036503f628f80fc825b138c1d240f18a8204b206ec03b0f0100362de800c819f009475640cb876a2f42054c66f2619029e0819376811b040c11940898e86184439f408384e20b2445440558b220362026c2fd215d0116245806b0b4e4b42021c3e907c604e2003c007195e001c072823d0196029c0218007001e0044026804500aa1844054808301aa0f741764083837206dc0dd82a313de2464857910f04ae434202ac0cb00aa029c02180e5001e06e400881bb01b2020c27b84fb00c203340a282a313a5020e007801101062f1421240838cae004423f800f037206ec32982a313de28545098a1d0d3e23d40d4404581ca267402680cb008a029c021800701ca003c0088657036e18d42f886070c2206b424c8f2f0dca27bc4db80d5142a288c15582d307b2254427181931066505c06e80830976036c046404d8086001c072800f0372004432b81bb0ca6013406784f901b221cc0548253011212641ee942b058e07fc14f40cf809a011400380e5001e195c329814f1bf6036427b84450f1615d2026c043000e039400780110cae194c07881ff009a053c0c68424809b0044021800f01e2035414e80e503fe0a3435580070ed2140436080d90be2181c067809f009e0132078c00701ca06e432b81bb0ca603c406c80a9029e02241ee8f2a81e3029c32b801108fe1aac02181b9037a06dc0dd865309b61fbc6fd86cb0d9e1f0494a80c9053e0d2c05782ab011a036c4da89fb129e280c4fc89f30c0612ac1e888330325036e41e825504ae403a065c00701ca195c329827904a2032c044899d0d9d032e128800701ca032c06c86110022010c13c800f01aa03c43718918819700440218279001e094406a80d700aa029c0dd86530c6a032c27c84f709f61114030814513a2277c4f3809903221ac420e90108197004432b847f0196298405740cb81ae06e40fa808d04fe058c05cc65d217502360db81bb2142432486783df2005022630786110da901560218007001e004404680b904f2015431a860f0c2203549b4891901e1015600380e50022195c02a85c10931015607280d9000e0154044409984aa0974867408981b6010c05c827901ca036404480a7011a001c00880990896063427b80af01ae07d406586b113f625bc0478a7483eb443c87b83df202107b613f910e8133023402180b901ca03640038045014e036c0f68653001e111415987d304f2039406c8089037206dc0dd84250936089c27d809901ae08942388191007a017c11189c112ba1f94098884707aa505c5208a2d069e0e8c3ee41ed84f202244fd86b101e3035c070c665221d036e02180b901ca0364053808d000e036c07080f1166e1092078c279011203945018bcb001e06e40db81bb0ca62a2c06b8191088a116411240e184f2022400781bb0ca6315427c84f71516280c222819101ad036e07280d9000e124407280110cae2f2c23f40b9814e010c00380e50022195c05c80db093216d406c80e101e22872070c0e501b2004432b849913de038450a8b9d09ea284c4a880af0d3e023c18340e181ca03644db800f0372004432b81b7094211fc27b84fb12a2089401e805f0fca04c44028a0d281e2d1206dc043017226dc05389ef011a001c3b480db0c6a17c43078611142a288c1ec9369143a246415c84e10f6e2504a0b890301c2193434f8a1281c306e40db8225007a06b431a80450976020c0708951014a094a06dc0a70172023402180e501b603620d4c1b70376064485640db811227bc00781b70376194c06d8c5509ee28542228191215e429c25390a483230644863825721d906460a3825721a2129c86441479eba443a06dc1b9036e109422e8224817302340dc81b703760b0c10282a0811b010c00380e5001e06e40088657036e194c05c808d0c1e036410084f30d9a0b0c94a8222811b02e402186570ca632ec32b86530d961b54072800f037200440db8201011902e6021800701ca003c30887c10f7620e406c80b918022fcc1e240b981ca001c30880d90372195c0db865301721b3c27e850108e207b205cc04301ca001c30880d90f7620e43e0800f002213d427784b5193e04e41b880b9013e34ac02283b30b7e102205cc0a7002202bc02280e5081a02e429a818a8173010c0088d2a80ab0a3c9db404793e225cc08689fc808b011c0a380b9008a015402180e501b606a40fa87a70359) (ReplayFast.packedGroup 6 0x3c329860705231cf41c9814082f7001c0de81bb02f50a3e0038011037a06ec0b7817507820e5a12ac3db0c79091602381bb003a27cc808825521a10836072800708021e920edc00f0022045c0b6816f08ee181c0a040a5814a070e07280070f490136026909682ff011c0088657271d0426023800f0022067406640a5821206f4072800f037200441e083b502da05cc30680a501b1042600380e500221e8c1e083b502da05cc07ec60d1a0e0362052c5910eae4fb204dd2cd0d99011e084809b01fa029402380e50741042605293b68137029435280a50212011c072800f0022195c09d819902be026c6f283a08137011c02780a50212003c09d813f07961ccc0cc87450ca6111c26882a909e6026a052c04701ca0a3c0528a8882131a94023859f01ca4edc06c80a5873e02941d980fc811f254c4f8808f145503f600881990c1205ba052c007001e06f40dd8199073e05041ed8396808f029402382d302fe190c37340c181fa070c51740bf8cb2194c09a873d01bd011e05f80a502fe18cc32180470cb2003c32984470182017c3a2813b027e168445c84d70a3e1afc39e80df05ea3974046c6530cb21cf40078447000e06e40de81bb02123f047fb8fd11fbe3fd47e58fe906fe0232084c1b70cc23e02060c17f008e4e1a052c17f008e4e1c05f80a5008e1d1412240bf808e1a92052c17f000e003c06080a50b26157c15d40a5818205fc3198007001e0294673891102810296329800f008e111c003820d02fe190c32c8011037a06ec3a192f1068e02fc45c938700c6390409d80f7081a0b2c1cb810918e202940b941098022195c0848480817f18cc00380e50cb200440de81bb017e1d1426283f50b861bec0ba40c182fe196432980c10abe1cf2060c04702fe03049c386a50e8903060bf86330c86011c00786570ca6076c2c98155088e030436684d683b7003c023817f041a055c32986330c8606e432b81bd03b6390406084050d9a0d2c26b855d027d055e321841302ae3902106c653008e05fc3198643000e003c0dc8657036e08940aa845b00be076c50d8365027204fc0ca855f09ae2444366417f808e03940bf819904190916007805f0b8a047417a8f8682ff011c008817f073a09120bfc047002205fc122c16d02ea0a44212417f808e001c072800f037206f40db81bb048a183c06c84f309de13d4159813902fe088c168c405081a0e5a0bfc653000e19640078657037a06ec08e806102b20b441d9811702ca04641cb884d0e360f84366817e85a3001c00881bd037602b416883b104fa10141cb42d1802202b40dc81b701223de4825903d20f2080c1c042b3800e003c0de81bb02620f6c02f83970b8a0ecc1d88ae9023a0bd40488f78848b011c0728659001e194c0a084630e7a4edc122404781ca19640078653051e13c4023824501b21cf40cc82d1073d011e023845f0b89011e072828f001e167409d819708f216540038659037206f40db8653008e0d8c1a5816b063e0c840908bf927cd043600381bd03760ebc1cb404781ca0a3c00784790b3a1d1409d8197021a16540038659037206f40db81bb0ca6048c38d8047073a05741cb846302160ec41da873d09a60e8c273410d800e19640dc81bd0ca64c5494a873d0695011e2ca86590e360394147800f0b3a04ec0cb84790e8a001c329804709a61cf41e5840b0f46038c0e182b3035604341c189e2838703f42f28701153106ae32c871b0246070c0d582b38ca6196439e871b02462964293897b06d645b20e1c1bd036e06ec8a091fd05fa461a0d5c1bd21c6001c0db837f0386473a086c007037a06ec924929106fe4862071ca31144e28bc505848d147628e407e83c90ba2038a023c5950b3a15dc470810d0b2a167409180e5051e1d140dc8011036e098422f842902e60cdc16d8e39008d04364ec89e113ce25c44e989d5056606ac1ac83c9073604346d842db836e06ec16d916e8747117c19b43a19a0603621cfc0110c12185c0ba430b86164fba023c0470eb6285c0868a0a873b001c0de81bb0806102c1cb416b87760ee40b540f581ea28ea10fc5fb085a087c46c85528727003c0dc81bd07250e1e007801101aa0f8c176435f86be1acc1aa4043801e06e432b81bb0ca60a8c02187f2870b18fc09c43778372195c0dd865305460a5494a85090d950dbe48c8f8a808f011c13c822f0eb60dae52b810d144d0d7e553842d14e50d5650a8a19085a28421a9c0e5084e10a42c78aea869f195c32986d502f10d3639e92e50e8d0ade01c8569124a110c15b865108a618345e48518865f15a401c81b0864b14dc980422189620882129c4b304a50c6e2de92a311d90c4631886330a850c061808d42836306c40a04307860e13dc2108455109e145a187c65105d61d94205836f1a5d0bae3288bc705d61c5a184c03111110c1e2ee85e30a2d0c1601784428603193c42a42ff8c6e1e941dd81d485f743ec36b90f885d70eec3d242e78376345459942e58c322cca16ec02b00c50b5603a82d5002610f46be42d5892e01d432b80e508fe0a3c6be42cd8dda4c6c2f486b4858f126c21242c188ba036215fc2bd0a5e11ec52d8424857b125436f42bb8c7e244409c42b988ba109215bd2a10ad219449e542af8f8a0a7c36a40db855e32ea062c4bd1596031406d84bd0cd61a242ee85b70482)) (q (ReplayFast.packedGroup 6 0x118c1c9807102f60964200840504da018c44986d516921c5c06080e3216202cc56640ab808e001c0dc86570376194c0cc8197055d028e02380070cae194c36786cb12221e4a031c043014a19642658375022e1c7202bc91901c1015607280430b2603640bf804f0c0e184c003801102ea213402386530cae184436a856f02f201541ce816f0766224c02e822b014a19640dc808d00ae05649ef811904fa091438e8375018242fc198911c80af013c07280430b2603642b780470ca6195c30886070c26001c0088175109a1b540bf808d0aca01541ce816f0766224c0528659029a015c9e491d10e31015e07280430b26036430980110c0e05d41ce816f0766224c02386530cae1844003884d0daa013c0528659037a1c741ba8f4f018203d488b405581ca010c2c98bc2809f010c023800701ca003c008804f0b26036430986071122097a027c043008e03940078011009e167406c819d0212097c02b82c5029e348c3c980b5036209d40ed8071030204941d880b0809f010c052804701ca003c0088055017e013c2cf80d90be205ec0ce810902ea097c1f3860b0f26003c023825f0146196432987210e8e0e1c13a86ab07320ee405587cf01d203ec03189bd14e629443b68190817f0154021804701ca1964008865301921d0c39e8367108a065440583090c1605b413a80d9030e055405f40c9808e003c00880c901e6066c06a40f381920f8c69140c98086348c1b383cb0725015602a80470ca6010c00380e50cb206544058793109a1cf4305835a80ab01741ce8043014a011c00380e5001e06f40dd859f01b217c4079819d052e097c1ee82ed0d82290c1cb86ab07320ec402a84630e4202ac3e780e901f6018c51489bd14e6276c06489f681f7011c54889c1145a277c06489fa81d327145538a3113fe278c064c1a7031e0f641ab82b51e1502ae0238a8f14e22a94031c57b043d015602186530cb221d2021c1b9036e010c02780c900aa088c02ec007037a06ec16840558086039402e83a10192010c023800701ca003c0cc806304be213402a813a80c706640bf800f00ba018c0648007002206f40dd80e9072e10341d983b101f602ac594842481d3003c02e80630192011c20283db01f60514108405d8086017407440f3808e001c00780110cae194c0ce80cd04be0f7442682ed0c161eba074c0e50b3603640278047001e1d94290846080bb0394021859b01b2032402780a5001e01743b380e904aa001c32c8011037a06ec1cb810d081a0ecc1d8871d127202c621080b081d3010c072859b01b206640648047000e003c0dc86570376194c12f80e907ba2134150860b1975032600880c902ea03941868d070085032602180e501fa05a202ac60700a9023602381b7215e035c85390a5094e2852021c20d065605ac04680a50cb20654021833d01921c5c0ab80c101e64264085815d0386047c00381b903ba47ba08fd099037a438c08f87cb1f19047e0db90b081e7032410680e502d6066406c813508be168206fc10301fe457a064c16b0332039406c808d037a06dc2ca8351041a010c19e872101ca05ac0cc80d90aee011c0078653026a11240ca83e5011a029432c81b9037a06dc0dd8719066a03cc14a80c90a123b3402f82f5023a0c0c06f40f3808e003c329820d02d604d4224808d014a196438c8335000e0f940cc80430e7a1f1c07280d90aee065432b81bd036e1b3c07982dd023e22c41ae886b02920c0c40e8a2d1416254ca0b812c81e70834021833d01e5037e02393cd145a28dc514836109be2172021c0e502d6066406c820d026a065404680a5008e001c32c86570ca6244406f83cb0086104c1ce83630daa1c640d5859505ba047c3728919009506ae32c8719008e194c32b86d5001e004407180c1035607044ef89ed0d6609ba106c16b01ca003c0cc813f01b216341a940a3836e06ec1de80a315c905ae003800f002206f40dd816902de05d41d9816a82d305a423e839083bb06e40de81bb22de0dfc8eb41c386d625ea08fc1b7037a0164023800f0ca611244ea8af5095102360528659001e06f40db811f011a057c0e1871702462d8c1b181388387047c046815f08fa05a207bc1b71f0219847c340bf808e003c07b8df304bd02360e1801102ea001c04689110c32039406c855f037a19640db8653014a047c9f380b5050502360e1801102ea077408f818101ca19640078199108a036428d820d056602fc09a84130b964b6407c851f0b2a0232106c0e501b2003c09f847905e1077608f80a501ca100c0cf81dd01b214e409141c3823e060c003800f037a06ec0ae816b872e0f6c09c411f800e039408f816b01b205ec0868921033e181c0b4417b80224f0a0b5c5390241055e0de81b702d60c7a052c20d02f606540e1840d000e011c32b820d014a055c3e381b90376194c14f925482f705ec003801117f205b20abc6190c160a3a052c29102ae02943098352814b029414880e503320fe406c4157814a0a44072800f042a06645de813e814b0a4410680a5000e039400782b308160d941b382a90f46147c10a8199032a03642ca852b05ba055c046c2f5011908563098214856719640dc81bd0ca60d2c09a873c8553001c072865908160d8c38d87a28523083405282a9052208541a982918cb2003c32982908553083414780a50cb2) (q (ReplayFast.packedGroup 6 0x1340dd81b906120a8c0218919003a007c003800f036e01042e2805f09ee4ee4808809117f20c2c8e0804f8cc24a02021c01f0c6a001c3e383ed008501060dd80470612007400f81b7009e0bd402084f727720262027c01d003e081c02681bb0372011c18482a3009e065c021836e809f06ec0dc82a3003e18d402380070f8e0dba026c01d003e011c00380e50372195c0de81bb0ca61b2c36783eb008601340ca80bd052a0a7c76a839705864ee410387a50616013c88a404192e6253c02089d0809f06f40db81bb01ee026412e820f17c101360238007003e18d432b86530d961b3c00e800f037206dc0dd84f709f60c2402f8837009e04fc412804c809f007c27d801d09ee06ec0238309036e194c32b86cf0372003c02f883705ea1b2c003863516861cc408e8f8680870074003800f070a04ea00ec00f003e013c27b804309f601840238011003a0334321865301ca0aac27c814d0c6a001c32b81bd036e06ec2138491093609c424985c30a221e2c0a080591d9a1b3c04680991e9e27c2027c0430572007a021c01d003e004402784f7084e124424d80430b02124a027c01d003e190c02380110cae11fc021817502de0e741094043803e010c31a800701ca19642e185110c81010e00e801f0c8618d4023800701ca196400781b90022195c0dd8653028206c40218bc509ee13f423f804f0d9e4bd402e81750fae170a027c01f09fa13dc27f8011001e2f142e28047037606e41518145008e007c26d800f002209bc4ee894d13ce277c4d989e305621ac42fd84ab1066360a021c01d001e050402386530892007c31a8007037200440db804f00861c841c987930146339c20280d512322d2485790ef030a2bd2027c2f9003d010e00e800f02820d9c195801f0c8606c402386530c6a001c0dc80110cae06dc0dd804301461b2c3678347104a06cc08e804f25ea01749d1816c809f194c02386570d9e09e400f81b9002206dc0dd83ef0612027c27d80e7030605b40b7823b01960de418591b91fde41e4907813723c5013608e8047001e194c224817d15ea43aa021c01d001e05041b3832b003e011c32984490c6a001c0dc81bd036e06ec1c382a300860d1c3e38919217a3e2c857911b21de43448708025030a0dfc0f18af510822d2429e92d300ba0b7c0e289f4808706ec0dc8047070e0a8c00f8635000e339c48c9118803b007c3218047000e06e40dd81950252065c0958043003a1034209805d11aa0564027891101460132027c01f0c6a011c00380e50cb206e432b81bd036e06ec32987470e861f1c05e86cf1daa1c2c02784f70f4a0c2c88a809904ba27d200ec043008e194c09581970252065400f8635000e19640dc865703760a7c00e87470e861f1c26586cf09fa013e1138f12803b06ec0cb819503720a7c02181b71692011c007865302561124094801f000e2444055801d218242f486190b50f56246454884fd06bd0076023800f0ca6112400f80110cae06ec0278919003a13f427c847f069e0cc487890d504fe0d52027c1bd036e3e2c88c90af21c2080c19889d6808704ac0cb8129032a010c32c86530e8e007c02381b90cae06ec46a86cb009b0a8c48c91d1021e4462021c0470ca6007c31a80070cb206e432b81bb02ce1f1c11f86cf053e0b0c22e80ea803f0394021805500c6007c6bf81550619007e02386530cae01c402783770daa0134202846d003d0136038865300aa018c0218155025205341b380a50cb206e400881bd069602c40b68057017e06f40db93fa803f013c023800f0ca60154224865700e20ddc36a80e500c6010c0aa80d902fe02341a7814d065606e40db81bb009a425c85e90ef21a243dc07f801f004e01b473140578086194c02a8071008e013c1bb800f08920394031815501b205fc32b86d500ae23c448c80e10119015e0728063008605340aa80d9008e01540388129002202c40b6804f06ee003c329844902fe195c36a808f081a062c07780af084202349758056811f194c02a865900e206f40dc804306ce0d2c39e80e500c6055406c80470252186c2d9814d06221c4c00880b102da013c1bb800f089205fc1a786570daa06dc04f82231a7a061c48c80f920222ca4026808e8163194c02a8071037a06e402183670696011c0278377001e1124072806302aa03640bf834f0252186c2d985a3029a195c36a81b706f2017423b80b10a3e088c69e8919009a2ffc87e40b18ca6015432c807100c6010c0aa80a5017d01c6021836700c60394008815502520364305817502de0174115406380c6194c02a8043014a039432c8011016a01c405880b301b205640cc817b02ea045c30580bf8e3a0d32059c0712716010a058c07100860394058938b01b102c602e807100aa018c05a8043001e18cc0cc81590282076c115812480e3015403180b5008e003c3298449009e010c00380e50372004432b81bd0376147c2cc811b1b92036408c817f03322efc0bd816f02820de402e85a30c160f6c97a86d5069e0e5c1d8808d08c206e402181b71692013c0388acd044e02ca038c047001e194c02a8449009e4f345ff90e880c7015402180e5001e018c2cc80d9033205040d8836708c604640bd406380aa196428c804f00860294023800701ca003c0dc80110cae06dc0dd8653084e167406c817f03321e4c0a081b106ce) (ReplayFast.packedGroup 6 0xaf20abc5630839035e2a680d682ab01b41c58cff19c9045e0348117002a4c620a9c5370a76106412985b5268504ae00a8058825300dc031411780d24b72023c54d008d0276034801b013902ce2618734813b4c643244083a37e19748e34059804a11345fa405786921cda017d3c70b4e147c9a58428803f055c915401d803e00740178e6521b900be00f8e650339007600e8059041a007402b802f003e02ec041809d1cca432400980670cd6015487b409d82c208cc9304083803a115c3f8820523b5015e00e84d9003a00bc0098077022d0076038801c80ab09fc0818128803b06dc0958103003a015c00f866b08ae109424284270a3e058402c819903ae00bc041808d013a01540aa81530166106462a84fb088623442a281fd0a1616bc46388c9119e4a74a0592a710de088c88c810306623dac9828d770e5a38ec84b827b05ee05e2111c06d10064b9c80a825b222506de038802f017604c60db90cc825701c40cc801d025608b402b801f0cd6115c212816100b2109c0eb802f0546020c04e805502aa054c059841918aa13e4221813121fa09fc88082fb066231e2095c07102c200bc05d90ca82530cc463d8802803b066411f810302520914041806700e202340eb8457003a00bc0b08427184a027428f848502aa054c14980b30832315427d844311a2151409582230a1611ac20688c90b46325c953817106f208e4077827f215d0916041807d0a5908fe0b0822e81673d04059419988ae1fc45aa40b38ade066422181410c1202ca092c31d0249059e2078166847b481c32e92088477197491542338cba498a117cbf701de46ba115c86f26264d1435d4225a70241fa103c1b1040e46e433191bc843f087c32e8cfa843f35bc8f14161817a05820b5c03502d508567e8865d1fa5068610a81a1241d085632e85588427442c0b7c65d222505860b0816e842341bc00d9156841f083c32f866324cd083e934865d24dd0836935865d24e1081e32e8912840b19748ee40a5807602920f2c1e5002e006c7be41f188a60b1a0f4c1e9002e006c7ba41e99f2a005480f41e5a05600547ce41e386fe07820eec1db1efe006c7d041db802a005c81741cba1320716331909483873a740e0d1110cbe44120dec84310b24caa0dbc65d219d06be86f865d21b9069e133941a8337074c35e81d4813b00bc22b8c2519de004c27d809d1ed906260cd81ae82df00e42b4818902de194428e81a70c8104960db812483772cfc39586ba8373452432e9146836f074c79881d4832b065432e8663246d06560ca923283671994330923281670d2c1ed80b302e106c633086650cce4a0a0d5c06b00da400a0d4c65f2025069e3eb84330a520adc0d841a18cc648420cec65d21bd066e30a86c309a9065e32f911c832b197c91f41918cc64a3205cc0b92171063e436885906fe349a0c5c655082d061e29482be82f30f340bc404d820601320c2c5310599060e248842881830fb406041818bd20bfa059c5e70165016e02d932081bb19cc06e417f8de609420bec66f040905860b0831a82f719c4a0e41798bee2d320b7c56927963cf401c8569031208cc1838d45065e185c5a081e882db00e405d416b896e23d20b4c7590e35059e03c932682c70a0483f41578cba48b200cc0190406040c0ab415b8206011a0abc707262e20ec421885910da4ba40ab81c505b208da0abc1cb045e2b020a7c0350025053687c8b5d212505262988e2e828b15ac8a941378202451a09ac07d072a34249cd8c7e825b441c140910a825319ac00f411f8cbe426208cd31310de046208ec28725c6027a08cc3311e6a4c12079c66701e5045e33090f2821f1984939410d8a9a4c1a085c10701df01c433080ee821300e405240fd81fa0792083d0ab0cba42b207ed2f31136153419c40fb804e4c2c67240f98cc20a32025c04b084503de30880c6819b19a406640918cde024207ac65d221d03ce330910881df199488240eb80463e12074c011084903960728d7d092e19e41308eb881c7198407140e580ea35f498086790f06095a071c66524a103862da888e81af129c958851f085d0356230859b0e2d033694e92a90f761a1c01392e91e4a0cac13c8f271baa1b52065c6e900ba4de43de87750685032603693d3278d030e70092de800f001c73540c1800e0b9205fc007047902f60038566816f001c24740b5800e2d2a059c00716a102c600393628157001c31540a5800e5012051c007273902660038ae28123001c99b408f800e4aca046c0070fb1020e00392fa80e3001c6864065800e2d5a031c00717250186003843a80bf001c9574013800e004a02ec0070cb5007e01781a8803b001c00e801f1cd9016e18e822700b64e9202cc66f08ae00bc22381930ada0bc202bc007184a3ad40d092fa80ab00ac22b8eb5184a0a4c2ae88490b320c1404e80650276030c77e404da6fa029c025ced91e59011e1c68ed917e9010e2a283470e8501061988e63262e0bcc42181d303fa1aea00fc10716ca0b3c0f8401d800e39b40ad80b68023117c160400f8a621ad4213848508961cea003c01f11aa007c535804d0086007402381b903760c241518919000e06e400781b70022017c11282f51f1500460dd81b90546003c00881b700820894025826f01ae19840b140418022007c27b81b70376020c1034007808e)))) (q (q (ReplayFast.packedGroup 6 0x21c04b84a326661aa43e78cf91b51025645780948093008c00587fd0e22210c917820b025611349a880490a8a062486d4197846604040dc4191a6a2151402481898656062202ac1e503b601548124189828606920c1c07100a505e6011800d02f2005c0bec0711ff905e698b818f00e2405a0a8c15115d905d6038911e82d701c4886416780e2440a0b2c0712215054668f81de829f01c487041358502426a093c56b0da638d43a0412382060102090c26303a20b0c123411980f2103c12682a10491043e2d3806d06fe040c11b8d8d1ac6216442b92f3125200fc62c87730b9e15e435083a708e61e6a083c31704d60752082c5a700da040c1bf82e31b1a21b44348c27254e249c15b934903ea1dcc26e827b26d903e603890ee81eb47fc14091fa81e3019c0a7805281df10540e8406584e6059a02ecbb72215014e14181aa807f040c28640198042008c7ed8fe125ee3f72008c103004e08ac144400d801a2d740778011020e02f40088019036d0046006801100a6075c01f819480a703d40b680f5017a03d40068053095e4ae2029c0f500ca014c08180f10019014e02980f901ea0b240068011003a075c01f805d02a2008c5c388430cbe4c5c00a901280bb3e1c8068023002a0102029c00d00ba075c01f805281f3075c006803f219a197c86940f583ae03d400640c7a4be198c92e405d8032075c006803f00ba024406340f5807e006406340f183ae00fc071cf1b0565017602e800d03ae00fc00c80bd018d017600686f103ae00fc00c80c70cde01747a084750ae618b42298188818f3d3415d40ab804e0462037c06f09362d7a00cc07103ae00340778107007e00640088194807f1bac0554019801a03bc083842b03ae00646dd8c7f04c600fc155809ba226013487d408b8cba3faa01fcd090d1e1bc41408135054e4e4c0454019801a03bc0838105007e026c00c804d032d00fe00682810856018c098820f007e02ee07a9106807f09fc01f81c080c74c0c248806309ae4ae2055c54100b60fea04dc0ef020e0534026910a80c71bc431885b50f7a031a029c19722150146198930519d20b8200cc65f21fd004637c82ee801b00446a2800d0a66109c27b853300c6049c0288018809f0644158400d802214cc2138d4509ee0584027800d08c218ec24f404f802214cc2138d4509ee014c299804e80a70034008404f893e17ac6b4401982c20a345e0401183ae00441548019253600440df82ad03810046117804f003202043488205040e15041138d3f01e2060c2258ced002202f405584610b3a166c38f82f3062a014c4168379017604840108165111e128407140118d22020469f8ced092a089c21c854103060a5400884610c6616742cd82e705d61c7c8b983150136135c447812102ca057c1b4813c81371a44143809b2819004614a8d3f092a089c225854101e2020422f8011017605e42db802100a2128430b812302ea0bcc1bc80e381f210c407140f991324b4c56081b281e718cc2618178809f013c10280f90031020e0298248809f03cc00c8205040e013c00c929b0cca43ea027d4291a7e1214113844b2536013c04185a702da03ac33090eb094e10c495f846681f3198494d90f281e7081400c816b01e603e4a14935b044e112c0788665021d03ce00c8205253603ca0b5c2050596038a087d29b21be3e241019112815302a401a866f02fa05ac06c4019803206fc15682b4803314b416381c7040a006405586612209006610281c9058e043c0e382cb036215049808661246649447f7907900d200620e3c52d059608140e480830366038c11785a5038e040c1bf802700da0a42166d10d06fe4372101c20325490b2e05e810a8593019c0a78282858f199410241c983920812162c06d0583009c0de84a71136309c68942bfa106197c83c42bba4b6197c92842b583ae0aa415a42b980d201b483741ed83da07820d5c1ab21910ade2d392ca856b01c40e042b3a4e6197c93e42b1a51e197c94242ad83ae081415482ac855f4044801837f1ec90aa602d82a881d7009c07542ad80e23a72155c65d0cc63c6c7a6804d25150aa67809321053e0b245b742a3850e1a2c03e8b6d049a0a861318389013d08e600a8044832319740c8415380f6054a0a2c1610289020e11c8082833318cc0cc429f863a4e9214bcda3021500660128018830b1a2c376809903090a562a08e57095e05e2017c7ed1166233c017411982320a5208ec633098205e206dc68f02390026344800908fe0ab424880da839303c40d841c78392071c5dd8238830f3b9482e40f78a5e16ec34c80f7030d0a5644e88cf252e3b6421140e58c9e0392149c0251f1d0a4698b81df10da5082147c53126010a362ce8460850701b49a7427d9f0e09d632e8f8884e343b4137c65d21d509b632e8fde84c343e432e90fa84bf480c32e9200801f003c91e41b781c608120c2c05d0dda14c428c8531030a06dc18742599e92488212bd20d0cba482a12ad2050cbe4802128c65d229109168ad823f8cba457211cc6650cc24a12119c7e9246108b632e9216809f19940274223a2b6040c8a3420d816a00720d6c3490359081603881068403109c27b8de2836f164417541ad8ce200dc0d6813f040208720ccc6e90eae0d0a07ec02701f9056e2a6815a81fb040c348808101f905e6637888f0b6e) (q (ReplayFast.packedGroup 6 0x17400d8055058a084432e915480bb003407c82c501ea084202ac00d22b201c404b405180a600240c1803f00a201740138063020602dc015c00d211e0b1402a802b2136028484a4063801a4c5c02081bd00e204d484b405d801a01ea028c0ff030600fc05480270fc64c5c0a892a7108606f467480511cc60cac03180710176380444e802700820a040b7805c815301c4138403f807e014e05a8008807f014c0068091007e01c480b801b213900fe0018001001a06fc0c78c2725e601c40548ffd1c0a423c7049093007e4244325811e807f000c01f40a98036402480680a92016192c0d440a9803602a201fc5a7056e143c01f865f090e12242a3854926e102a608285a7022200fa048c00d00e2401c00d908c80a7002402980b7001a03fc08182450c9602a203dd14d0cba453a029c009016a060c0388053004e09c2031c1fd03b24a1c0e8405d804e1f7c0da80cd04f20172004c00900e209f202cc02700a706ac0c44039802e0054812403580d601ea005c023262e210c00587fd249e440493c820b089a064402c402f802e00548184009805e00240ca402f805e042401a402f806a0584004800d017a0684011800d005e03c40388039018900be01180f102f2005401740358012065401a8009001a014c0488063017b040c07f80bd01bd018e004803500a601c404880630341024637b80f7083d018e031809100d20704803409180c6024400680c3018e013484840c7801a426a061c00d211902460318023002e4c5c42181bb018e008c98b884303764ae42508dbf2215018e140806280a7002401a807100a6040c07f80910cbe053202ac00d0e420a0404b914b028a1b42029c07100a6002401a8023001a01540db9317108606ec02990c921aa0a04868825500f7129c03d80c280ab01c400480350046003407d80550122014c98b88430376032a07dc07100a6002401a8023002e031698b8843037a06ec06280cba62e06f432f812c818b445c140911c80a3014414080f8817b198c8ae40a981fe072a01ac009032a00d400480ff00e2024400681c4812f003416090968123003484c4035801200d40ca407b890a03ea01ac0350012068201ac009006a01a4027ce29057d00d6004800d006a00e600b8015205a198c8144035804600be98b818f009d0026006800902c201ec01a8173006a00bc004803900da01a480284bf20b500e601a8009005e35cc011800d03d24c5c0de80bd21c100d6004802f007200d403380f1017e4ae421f8012806b00340db8023008200d404884bf21a900d6011800d036e010401a807121a900d6011800d036e04c433787ed11661bac01a80a90a764e4c3ce84290e3a1c5c24282f315da0de43c4873108921284234823c807300e403480f1097e021e806865d201d00e60068039097e025c00b8055802a3ff201ccd7302c2008c0068039010e005c00a8054810f4c5c02081bd00e2446201cc023001a058c00681d70cde35cc01c84750ae6064c065875903360bcc18c8e3515da10a41bc8b291b423152017c009005e00340b0807b832e00340b0804a805f002404381730012021c03d8009010e00340f48023262e06f401780c5029d00be0118009010e00340f4807102c2439c86d802f21b1021e0d88023010e031408b80a3202e404413f81e2822f008c00a80690365021e0d2808702f201b407ac65d20d9021e011811706fe05aa004c00d0012192c024804b820603fc1224049801a065a004c08702e6021c03d8087001a07a4004864b01ea008c12c804b00924172025c00d03d209643f688cf113a012c00681e9262e06f432581db039204bc92340f58046077c82791f123f247d48f9806b0916011c06180f483bf05f40119317037a076c03881c883b70a040a74009810e00240b9d1f90cba47da004c08702e6002403dc0690d71002600681e900464c5c0de814f0162192c0e4807b0011072686b90db008e43920bec06d25fd05ce32580870d72008c04380d500e2439c86d823921b1035603890de810f03540d8864b001a021c0b1c017002a05f2043c087012e01a404981478cba01c4806409780464c5c0de80412572051c32e907b2606121403f85c100161ffc12d8117012e0de40bb8172828f04ac140812f222504ae038910e810f1bf40118183262e01040de8087012619740b180f980e24042049c071201d021e0119317037a2164421800b0ffe1fb447988b3028e096c08b864901260df41bd827b0cba1da4043828102c9021e07c812b010e01c487b41478046051c140925d038f01c404d4147a4da49640aa8071028d06de00b80152039035606a81b180e204c2087c071219d035608786ed0a621ad4213818109ee0352087c023001a043c0d88017002a40c4810837f1eca07847fe81e504f2092a0d8c1b1004606cc0338069036e071c03882af202d071e058800903834054026900a80131a241918491092a08c426285b7057a106468382eb00110146421886d00a208920dbc0690cba419a0d9d3170082063c0de8175016201c488d41b1804606c400a8069031106c68399069210e01341bf90851eca02c4840410f8dfa008c00681a5030606ac00b801520624094811818f021e169c6138ea083574c5c0c7816b8cba05aa0d2c023001a0ae40c48017002a40a20c4d317031e01c488a412b865a082497440878916) (ReplayFast.packedGroup 6 0x143c8744027817600440118bb900aa075c0058009003e0c4c1798075001a125c6be832508c23ca427f8243015e206c2d1815f082a0d1c13b854500160024980851f092e03ac045813317fe0dfc7f240238012002c0ff800900aa02ec01180170016075c00f8313004e0c6404f82f300ea125c9808d7d064a147c08d84611e5213fc40780ad02be05dc1a3813d0a8a00a408088170a15009e004800b00ea1014134802701dd00ae369856b068e049c060844e80330c4c03a840504d203bc1678019015d0046004800b00ea075c0088c9503a208a4013c2cf092e02ba00cc5bd02fe055a008c009001607fc005800900aa075c00f8313082a1ba40728497260235f4192853b0e261184129801900de039c024880e801700440b6800a8023002402a800b0d220204015802700ba00343258245037200d432e914f002245a201ac009001a09148a680fd22c9009e0048109004e002402a81d70056002c325804100aa00241938181008a00d4138404580aa002419381810d22020407f8035008a02ac885865d038d011602a8009064e060401a809b0cba43e2020d2c30cea1bac194826504c60c9c24a84910102036c18985b106e61c6c29b841904420382013c02700ba002405181ae804f002c004832700aa009c02e81d7005619d405f8181035e00d61948265064e124434880f30232106415e83131a0e1c7a015c00b00120ca400683271c72124402a8027005600d41ca92b90b824ecc0b840358dd20c9c2488153008a0c4c0b4402b80160024194826504c600341938e39092201540eb818103320af4015937f013e16dc0cf838902e100ae193849103020664194826504c60ccc3488081003e11841898427031a027c3898cfd0e81009e005800900aa02c401386eb1e75009e02a8009064e06041948265064e1244151811d08060c4c2d88419050a1c7a00ec0b50011002e004805d00a50026004800b001a01c484a400b8012003432e8071212500260058d4f0016017400e816d0011008e02e821480330f8c7b1400b80e2002c00c401f8dd2075400f819a803343cc32e90f4801f01540eb86e900be0c4c18c8027082a03bc04f941b059e0cac05780ed030212740cc846101b2109c71a80888017002c007802b263e097c00c800f006a002c036808d01fe010432e925300463f7a020d2591fc2008e01180628033003c015800b263e097c007800b0032023c138401980da00ac01a800b00aa0164343809901fe00640208077002e09b2020d24d24ba3f8400b81228017003c005802b263e010403890cc80834c7c32e810e807f484c026920a8017019401582c500160a04095865d0105002e015803500b201b401380ff00d6005c020800b02ca197401f406b858a01ac32e8feb009a3fe2035c0a1009a3fa202cc14900a900d60388034805701c4138800f005601640388055004e03fc0eb81a70656023499482f311ee4c740c5807304ce03fc78c82cf02424cb4655837901da05dc5fc815d090a0b8c4368815184e01ac08981150286147c09e84272636157c230406b8002005c6a88f8a80b30164032c08d001d01660158071026209f400b80ff00da016201ac05d035d00ae02e81af000e003a014c05d0465007e3ac8efa801f003c014807121e9003e007802900e243b2007c01f001e0404014802b0126006c01a812b00aa4d6c01fc505038d00ae013810100aa0174830801b00d600d4023923d26b6490200fc029003e01740159220803f01740158027001e0404282802923f241840be82c50036011c91e92410502007a007c029007e003c03280550c964932032c02701fe0154032801b00d6010401a8e01113a01e493f935b24f501e602a86ed0d6a14c410088f880cb192c839400f807e00a402a805d012a017402a807900d6009c9188065001d00fe02e802b007d0256325921c807f00a402e90df00ba00fa03cc64b20b9011603c8044805300a4038826e80ef010404b40658a6238bc0c2404580ca0112014c0290cba01c4879406584c60e3c0e8404580f21a3c03b826500c900a60a38027008a03fc035801b00aa010401a80290cba05949ad808380e2441a03bc08303a90116022805d1e91011603b80bb00ba08ec00d802700ba01ac32e922f020201140238035012901de02e858480530174015805d1e92017405d8029020201dc013865d23ee48ac0be8d0b003e011c04ac1db247101de02e801b0b0900a602e802b0176017400691f5243a4174914817d004e006c24590db032e002404e87e300ee055401482791002025205dc64b00a902de1b881ce81433fd41408ff08033008c00c40978cba495a00cc02700323f8a031c017094900e601c80631f31017e0ea805f03a502466c58647084d01ee01380231f2d018e01c801b1eed017e77d837303350176002805580e2070a028c0171ef101260af80d08043008402f80ea803f00ac00f86b9001a006c0dc401f801202d4015800d02fa007c832905d030e416482d80271c020324459851f1ad60ada00fc0510056012400f802704660354022c0450cba48ea028c02b04b1013e09b922e805700ac0d8403f816e0022015c009041a002405a8009007e0144048800100aa141405b864b0056006c0274055801a0154026805d003602dc848405d80e2402a02ac00d00aa089400d807121350156000800d0502))) (q (ReplayFast.packedGroup 5 0x102006c00d052d010605d80410445007e2008b67003e06b2019c009036100a600580a8804f12b46838e470ebd0036021800c801718e43f8800b1d520864229803b0ce600cc5b384ad054a0c640ea851300521064013856f0275002e339800b001900fe31c8219042e00ec3398f61007e034c1fe4043853e34fc113805b0b3a126c2304007800e0032019cf4102f63aa402b402b853200ca006c00d00561504092400b820e00ec31c81f1054a133c005856f068a0502019c033021619b4152828b013d007e2c9801e8037006c02890268037006c00a8f9a801300ac004929b0215010607f804e807f11dc04240298e2e1c7c3288028806b1c5c0c0842880630cec1a2809e805700c4015807d006e507a018c297005701f400980310171002e201800a805307340fc81ef03ed009e30b86131909002e20083e50439001e0138297000e002c05c4027801200a4646831d004d00a60048541004f04a410f40238096065a00fc01f02b1008609c81411b120db405b401f86da0dc40e9401d9c8e0a740774019995a0a5a008c00f0cda3474336865d00e242ea007c0710017042c004c0550012002c3d0805d003200448fb800f051e00fc01a92008023002402a800b006a004405d801d0032002400587a12602147c12b80a704bd0076004800b0f420064007822c8033002c0048055006a002400581ff0176007c00c801d00e2017400682cd009643ac7b29106803b0104004800b03fe007403880eb00ba02ec00c800900161e84006801f0096197488a825d03d9007e004814b0015006600780090016015402e800d260235f4147851f0896004491c922f228e04040868035243d004601380090016125c00882d506010046005800900aa4c0429d832504a6090c2d1800d00ba0a3c0cb80111afa112c28f800f0052143432e88c70042490494f9220801f00740074011892e4c0429d80b301d1003e020800d0012002c3d080230022424c004800b03fe002400587a10046010c00c800d0012002c3d08023002201ec84690910096003a00cc05503ae002c004801f06260c6400680190056027a021c05d001a0942011c00900aa002c01a802280830154004800b006b01d49808d7d0482018439a8418804f01740ce40238012002c0ff801101d6008c07f800900aa02c405d8027006a482c900800f83ae01540058009003e1ba403a80e5092e4c0400781330e26010a01ac0ff00ba43ac88382cd1ec9009e01380bb001201540058011004603fc00681d7002e007c18982f300ea125c9808d7d064a147c2308f2909fe090c057881b0b46057c20a8177022a204c408834704ee4aa44628545019e) (q (ReplayFast.packedGroup 4 0x1421440098012029400e82970002075418c8e4700162f6401581d1054a0fac3f88453007e004429d870d1dea1a4c3c4834101b9004614b800b000200747238de703aa0c6401d8673043a00fc214800300fe0a5c3f8845300760016696849e800710a49c985eb02e1000600e829700520004094800b0006368c13e400380120a5c016821b05364e7c0f940018176001c14b801d000a008c6d18033000601a40128001002619c400d80470425000e0948da3010d000605d8025007a004c33880110252001c00080030072005400b81e503ba035c7fe82e92045004e6d180bb00660a5c0058129000e007400280230032093c01b801303f6019c13c823510b2021c388827c800f00740038296803b368c0e1400d9d523724213400b9b460a5c006800b0385003619f81af052e070c0068345003900360e18297008202a4195800d03a2074c12781ef05e60b84433886d28164bcc00d8c6300660a5c32786510ce2021c0138eb106f2084c211854d0a3e1ea401a401b81760982006c009052e01040e1803103aa4e1400680a900361bac1a481e6803700cc05d829703d6004c033832b03aa093c442837f04360a4c1a4801b02ea056c0b3401b803600bc13a4031852e085c0e183190061010602080bb0206038a020c0bb020603fc16b800d047e) (ReplayFast.packedGroup 2 0x3c5aa80050176000c14b800103a200740ea8319054a001c9498e47001a002c01b8021027e068c0484005852e00040e8801d03aa0c641529293000e19c400f400380760a5c3f88453007e0074723800b0002075418c8673043a002438a8003014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37560 : (runProg 6 (evenMask 217) (s37560,get4 s37560 0) p37560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h66 h75 h77 h98 h116 h118
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z6888 u7 7),(R u1 Z4 1)⟩,⟨Z991,Z4350,(R Z7654 u116 116),Z991⟩,⟨(R u96 Z1643 96),Z5371,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6096,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3596,(R Z7027 u118 118),(R u65 Z239 65)⟩,⟨(R Z1172 u7 7),Z4614,(R (R Z7833 u116 116) u118 118),(R Z1172 u7 7)⟩,⟨(R Z1922 u97 97),Z5537,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2646,(R Z6377 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R Z7156 u7 7),(R u1 Z415 1)⟩,⟨Z1317,Z4805,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z5701,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z6532,Z2959,Z2959⟩⟩,⟨⟨(R u77 Z702 77),Z4090,Z7505,(R u77 Z702 77)⟩,⟨Z1488,Z5097,Z1488,Z1488⟩,⟨(R u48 Z2253 48),Z5836,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,(R Z6734 u7 7),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z6908,Z88⟩,⟨Z1036,Z4414,(R Z7700 u118 118),Z1036⟩,⟨(R u98 Z1749 98),Z5411,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2458 48),(R Z6128 u7 7),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z283,Z3654,(R Z7083 u7 7),Z283⟩,⟨Z1196,Z4678,Z1196,Z1196⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u50 Z2751 50),Z6408,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3866,Z7202,(R (R Z507 u66 66) u73 73)⟩,⟨Z1355,Z4875,Z1355,Z1355⟩,⟨Z2140,Z5730,Z2140,Z2140⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z768 75),Z4154,Z7537,(R u75 Z768 75)⟩,⟨(R u32 Z1523 32),Z5158,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,Z5865,Z2292,Z2292⟩,⟨(R Z3206 u118 118),Z6762,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z158,Z3503,Z6955,Z158⟩,⟨Z1077,Z4482,(R Z7725 u118 118),Z1077⟩,⟨(R Z1812 u97 97),Z5436,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),(R Z6156 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z336,Z3684,(R Z7105 u7 7),Z336⟩,⟨(R u96 Z1229 96),Z4735,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z5618,Z2017,Z2017⟩,⟨Z2822,Z6458,Z2822,Z2822⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3884,Z7235,(R u75 (R Z564 u73 73) 75)⟩,⟨Z1401,Z4923,Z1401,Z1401⟩,⟨(R u98 Z2182 98),Z5764,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3048,Z6644,Z3048,Z3048⟩⟩,⟨⟨Z894,Z4222,(R Z7557 u118 118),Z894⟩,⟨(R u96 Z1561 96),Z5212,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2341 77),Z5977,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3252,(R Z6812 u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3533,(R Z6987 u118 118),(R Z190 u66 66)⟩,⟨Z1121,Z4546,(R Z7797 u116 116),Z1121⟩,⟨(R Z1869 u116 116),Z5483,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6210 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z379,Z3756,(R Z7124 u7 7),Z379⟩,⟨(R (R Z1278 u17 17) u57 57),Z4763,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5661,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2876,Z6500,Z2876,Z2876⟩⟩,⟨⟨(R u77 Z652 77),Z4026,Z7276,(R u77 Z652 77)⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z5815,Z2226,Z2226⟩,⟨(R Z3100 u116 116),(R Z6688 u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4286,Z7616,(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1602 96),Z5316,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6046,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R Z6851 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R Z6893 u7 7),(R u1 Z12 1)⟩,⟨Z997,Z4366,(R Z7662 u118 118),Z997⟩,⟨(R u96 Z1647 96),Z5381,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6103 u7 7),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z256,Z3616,Z7032,Z256⟩,⟨Z1180,Z4630,(R Z7838 u116 116),Z1180⟩,⟨Z1933,Z5541,Z1933,Z1933⟩,⟨(R u113 Z2719 113),(R Z6381 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z3832,(R (R Z7160 u7 7) u116 116),Z471⟩,⟨Z1330,Z4820,Z1330,Z1330⟩,⟨(R (R Z2104 u33 33) u57 57),Z5705,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2965,Z6574,Z2965,Z2965⟩⟩,⟨⟨(R u77 Z706 77),Z4106,Z7510,(R u77 Z706 77)⟩,⟨(R u77 Z1506 77),Z5114,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2260 48),Z5849,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3154,(R (R Z6743 u7 7) u118 118),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R Z6912 u118 118),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z4430,Z7705,(R Z1040 u116 116)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5417,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2464 48),(R Z6140 u7 7),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z293,Z3661,(R Z7088 u7 7),Z293⟩,⟨Z1200,Z4694,Z1200,Z1200⟩,⟨Z1994,Z5582,Z1994,Z1994⟩,⟨(R Z2758 u53 53),Z6420,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u75 Z544 75),Z3870,Z7207,(R u75 Z544 75)⟩,⟨Z1359,Z4903,Z1359,Z1359⟩,⟨(R u98 Z2164 98),Z5740,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3018,(R Z6610 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4170,Z7543,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1533 32),Z5167,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u13 13),Z5869,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3211,Z6797,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z165,Z3510,Z6963,Z165⟩,⟨Z1091,Z4498,Z7730,Z1091⟩,⟨(R Z1817 u97 97),Z5443,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2484 112),(R Z6162 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z346,Z3701,(R Z7110 u7 7),Z346⟩,⟨(R u96 Z1238 96),Z4740,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z5625,Z2021,Z2021⟩,⟨Z2833,Z6468,Z2833,Z2833⟩⟩,⟨⟨(R Z590 u11 11),Z3978,(R Z7243 u118 118),(R Z590 u11 11)⟩,⟨(R u75 Z1406 75),Z4933,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2200,Z5778,Z2200,Z2200⟩,⟨Z3052,(R (R Z6653 u116 116) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u50 Z903 50),Z4238,Z7561,(R u50 Z903 50)⟩,⟨(R u32 Z1574 32),Z5218,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z6005 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,Z6818,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3557,(R Z7004 u118 118),(R u1 Z200 1)⟩,⟨Z1133,Z4566,(R Z7805 u116 116),Z1133⟩,⟨(R (R Z1894 u33 33) u53 53),Z5493,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6222,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3761,(R Z7138 u7 7),Z385⟩,⟨(R Z1301 u73 73),Z4770,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2047 48),Z5671,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z6508,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u77 Z659 77),Z4042,(R Z7285 u118 118),(R u77 Z659 77)⟩,⟨(R u96 Z1446 96),Z5070,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2230 75),Z5823,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3105,Z6704,Z3105,Z3105⟩⟩,⟨⟨Z968,Z4302,(R Z7624 u118 118),Z968⟩,⟨(R u96 Z1606 96),Z5326,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6058,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z6863 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,(R Z6897 u7 7),(R u65 Z29 65)⟩,⟨Z1010,Z4382,(R Z7675 u116 116),Z1010⟩,⟨(R u96 Z1651 96),Z5389,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z6115 u7 7),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z267,Z3620,(R Z7046 u7 7),Z267⟩,⟨Z1187,Z4646,Z7852,Z1187⟩,⟨(R u98 Z1951 98),Z5557,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2726 113),Z6390,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z479,Z3856,(R (R Z7164 u7 7) u118 118),Z479⟩,⟨Z1343,Z4837,Z1343,Z1343⟩,⟨Z2110,Z5718,Z2110,Z2110⟩,⟨Z2985,(R Z6581 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4122,Z7515,(R (R Z747 u11 11) u13 13)⟩,⟨Z1510,Z5126,Z1510,Z1510⟩,⟨(R u112 Z2274 112),Z5856,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z6750,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3463,Z6916,(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1063 u17 17),Z4446,(R Z7713 u118 118),(R Z1063 u17 17)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5423,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6146 u7 7) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3668,(R Z7092 u7 7),(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4710,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,Z5595,Z2006,Z2006⟩,⟨Z2797,(R Z6428 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z548 75),Z3876,Z7211,(R u75 Z548 75)⟩,⟨Z1375,Z4910,Z1375,Z1375⟩,⟨(R u98 Z2170 98),Z5744,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3031,Z6628,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4186,(R Z7547 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1547 96),Z5189,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z5934 u118 118),Z2333,Z2333⟩,⟨Z3232,(R Z6801 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z176,Z3517,Z6973,Z176⟩,⟨Z1096,Z4514,(R (R Z7782 u116 116) u118 118),Z1096⟩,⟨(R Z1844 u34 34),Z5458,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2512 113),Z6182,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z350,Z3708,(R Z7114 u7 7),Z350⟩,⟨(R u96 Z1245 96),Z4752,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z5633,Z2025,Z2025⟩,⟨Z2837,(R Z6473 u118 118),Z2837,Z2837⟩⟩,⟨⟨(R u75 Z595 75),Z3994,Z7262,(R u75 Z595 75)⟩,⟨(R u32 Z1418 32),Z4960,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2212 u11 11),Z5788,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3075,(R Z6660 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4254,(R Z7572 u116 116),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1578 32),Z5237,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6018,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6833 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3564,Z7012,(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1144 u118 118),Z4582,(R Z7810 u118 118),(R Z1144 u118 118)⟩,⟨Z1900,Z5508,Z1900,Z1900⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z395,Z3810,(R Z7143 u7 7),Z395⟩,⟨(R Z1306 u73 73),Z4777,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2061 112),Z5684,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),(R Z6514 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4058,Z7490,(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1456 96),Z5079,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2234 75),Z5827,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3121,Z6717,Z3121,Z3121⟩⟩,⟨⟨Z980,Z4318,Z7634,Z980⟩,⟨(R u32 Z1628 32),Z5351,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z6073,Z2401,Z2401⟩,⟨Z3331,(R Z6870 u116 116),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3433,Z6903,(R u1 Z38 1)⟩,⟨Z1017,Z4398,Z7685,Z1017⟩,⟨(R u96 Z1655 96),Z5396,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R Z6122 u7 7),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z275,Z3647,(R Z7050 u7 7),Z275⟩,⟨Z1192,Z4662,Z1192,Z1192⟩,⟨Z1959,Z5563,Z1959,Z1959⟩,⟨(R u50 Z2747 50),Z6396,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z498,Z3861,(R Z7168 u7 7),Z498⟩,⟨Z1351,Z4853,Z1351,Z1351⟩,⟨(R (R Z2133 u73 73) u97 97),Z5724,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),Z6592,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4138,Z7520,(R u77 (R u75 Z763 75) 77)⟩,⟨Z1519,Z5142,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z5861,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z6757,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3488,Z6951,(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4462,(R Z7721 u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1797,Z5430,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R (R Z6152 u7 7) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z330,Z3677,(R (R Z7101 u7 7) u116 116),Z330⟩,⟨(R u32 Z1216 32),Z4726,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,Z5603,Z2013,Z2013⟩,⟨Z2815,Z6440,Z2815,Z2815⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3880,(R Z7221 u116 116),(R u75 (R Z559 u73 73) 75)⟩,⟨(R Z1385 u11 11),Z4915,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u98 Z2177 98),Z5749,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3044,(R Z6634 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4202,(R (R Z7552 u116 116) u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1557 96),Z5197,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2337 77),Z5962,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3236,Z6807,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z186,Z3524,Z6983,Z186⟩,⟨Z1104,Z4530,(R Z7787 u118 118),Z1104⟩,⟨Z1851,Z5476,Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z372,Z3721,(R Z7120 u7 7),Z372⟩,⟨Z1255,Z4759,Z1255,Z1255⟩,⟨Z2029,Z5646,Z2029,Z2029⟩,⟨Z2862,Z6484,Z2862,Z2862⟩⟩,⟨⟨Z617,Z4010,Z7268,Z617⟩,⟨(R u32 Z1425 32),Z5056,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2219 75),Z5801,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3082,(R Z6672 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z941,Z4270,Z7586,Z941⟩,⟨(R u32 Z1582 32),Z5266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6030 u7 7),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6837,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3575,(R (R Z7022 u116 116) u118 118),(R u65 Z232 65)⟩,⟨Z1148,Z4598,(R Z7821 u116 116),Z1148⟩,⟨Z1913,Z5528,Z1913,Z1913⟩,⟨(R u50 Z2640 50),Z6358,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z403,Z3824,(R (R Z7152 u7 7) u116 116),Z403⟩,⟨Z1312,Z4782,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z5696,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z6524,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z692 u13 13),Z4074,Z7498,(R Z692 u13 13)⟩,⟨Z1466,Z5093,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z5831,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3135,(R Z6725 u116 116),Z3135,Z3135⟩⟩,⟨⟨Z986,Z4334,(R Z7638 u118 118),Z986⟩,⟨(R u32 Z1634 32),Z5362,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2405 48),(R Z6081 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,(R Z6876 u118 118),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z6889 u7 7),(R u1 Z5 1)⟩,⟨Z992,Z4354,(R Z7655 u118 118),Z992⟩,⟨(R u96 Z1644 96),Z5372,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6100,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z247,Z3613,(R Z7028 u118 118),Z247⟩,⟨(R Z1173 u7 7),Z4618,(R (R Z7834 u116 116) u118 118),(R Z1173 u7 7)⟩,⟨(R Z1923 u97 97),Z5538,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2647,(R Z6378 u116 116),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R Z7157 u7 7),(R u1 Z426 1)⟩,⟨Z1327,Z4807,Z1327,Z1327⟩,⟨Z2079,Z5702,Z2079,Z2079⟩,⟨(R u50 Z2961 50),Z6569,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u77 Z703 77),Z4094,(R Z7506 u116 116),(R u77 Z703 77)⟩,⟨(R Z1489 u13 13),Z5101,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2254 48),Z5837,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,(R Z6735 u7 7),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z6909,(R u1 Z91 1)⟩,⟨(R Z1037 u116 116),Z4418,Z7701,(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5412,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2459 48),(R Z6134 u7 7),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z287,Z3656,(R Z7084 u7 7),Z287⟩,⟨Z1197,Z4682,Z1197,Z1197⟩,⟨Z1978,Z5577,Z1978,Z1978⟩,⟨(R u50 Z2752 50),Z6414,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3867,Z7203,(R (R Z509 u66 66) u73 73)⟩,⟨Z1356,Z4878,Z1356,Z1356⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨Z3005,Z6603,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z769 75),Z4158,Z7539,(R u75 Z769 75)⟩,⟨(R u32 Z1530 32),Z5159,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3207,Z6793,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z159,Z3505,Z6956,Z159⟩,⟨Z1078,Z4486,(R Z7726 u118 118),Z1078⟩,⟨(R Z1813 u97 97),Z5437,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2481 112),(R Z6158 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z341,Z3688,(R Z7106 u7 7),Z341⟩,⟨(R u96 Z1232 96),Z4736,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z5619,Z2018,Z2018⟩,⟨Z2827,Z6460,Z2827,Z2827⟩⟩,⟨⟨Z565,Z3885,Z7239,Z565⟩,⟨(R u75 Z1402 75),Z4924,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2185,Z5767,Z2185,Z2185⟩,⟨Z3049,Z6646,Z3049,Z3049⟩⟩,⟨⟨(R u50 Z898 50),Z4226,(R Z7558 u118 118),(R u50 Z898 50)⟩,⟨Z1570,Z5213,Z1570,Z1570⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨Z3254,Z6814,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3540,Z6989,(R Z191 u66 66)⟩,⟨Z1122,Z4550,(R Z7798 u118 118),Z1122⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6212 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z380,Z3758,(R Z7125 u7 7),Z380⟩,⟨(R (R Z1279 u17 17) u57 57),Z4767,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5662,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2887 u116 116) u118 118),Z6502,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R u77 Z653 77),Z4030,(R Z7280 u116 116),(R u77 Z653 77)⟩,⟨(R u96 Z1440 96),Z5065,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z5816,Z2227,Z2227⟩,⟨Z3101,Z6692,Z3101,Z3101⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4290,(R (R Z7618 u116 116) u118 118),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5318,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6048,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,Z6854,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3395,(R Z6894 u7 7),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z999,Z4370,(R Z7667 u116 116),Z999⟩,⟨(R u96 Z1648 96),Z5382,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6104 u7 7),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z261,Z3617,(R Z7042 u7 7),Z261⟩,⟨Z1181,Z4634,(R Z7840 u116 116),Z1181⟩,⟨Z1934,Z5543,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R Z6382 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z3852,(R (R Z7161 u7 7) u116 116),Z472⟩,⟨Z1333,Z4829,Z1333,Z1333⟩,⟨(R (R Z2107 u33 33) u57 57),Z5706,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2973,Z6576,Z2973,Z2973⟩⟩,⟨⟨Z723,Z4110,Z7511,Z723⟩,⟨Z1507,Z5118,Z1507,Z1507⟩,⟨(R u48 Z2261 48),Z5852,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3155,(R Z6744 u7 7),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3458,Z6913,(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1041 u116 116),Z4434,(R Z7706 u116 116),(R Z1041 u116 116)⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R Z6142 u7 7),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3663,(R (R Z7089 u7 7) u116 116),(R Z294 u66 66)⟩,⟨Z1201,Z4698,Z1201,Z1201⟩,⟨(R Z2001 u7 7),Z5583,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2787,Z6422,Z2787,Z2787⟩⟩,⟨⟨(R u75 Z545 75),Z3873,Z7208,(R u75 Z545 75)⟩,⟨Z1360,Z4904,Z1360,Z1360⟩,⟨Z2165,Z5741,Z2165,Z2165⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6612 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4174,Z7544,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1534 32),Z5171,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2319 u13 13),Z5870,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3222,Z6798,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z172,Z3512,(R Z6965 u116 116),Z172⟩,⟨Z1093,Z4502,(R Z7776 u116 116),Z1093⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z6164 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z347,Z3703,(R Z7111 u7 7),Z347⟩,⟨(R u96 Z1241 96),Z4746,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,Z5626,Z2022,Z2022⟩,⟨Z2834,(R Z6469 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z591,Z3982,Z7258,Z591⟩,⟨Z1408,Z4937,Z1408,Z1408⟩,⟨Z2201,Z5779,Z2201,Z2201⟩,⟨Z3054,(R (R Z6654 u116 116) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R Z904 u17 17),Z4242,Z7562,(R Z904 u17 17)⟩,⟨(R u32 Z1575 32),Z5220,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R Z6008 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R Z6823 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3559,Z7009,(R u1 Z201 1)⟩,⟨Z1138,Z4570,(R Z7806 u116 116),Z1138⟩,⟨(R (R Z1896 u33 33) u53 53),Z5498,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6224,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z386,Z3762,(R (R Z7139 u7 7) u116 116),Z386⟩,⟨Z1302,Z4771,Z1302,Z1302⟩,⟨(R u48 Z2048 48),Z5679,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),(R Z6509 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 Z660 77),Z4046,Z7287,(R u77 Z660 77)⟩,⟨(R u96 Z1450 96),Z5072,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2231 75),Z5824,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3108,Z6708,Z3108,Z3108⟩⟩,⟨⟨Z970,Z4306,(R Z7625 u118 118),Z970⟩,⟨(R u96 Z1607 96),Z5337,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6065,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z6864 u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3413,(R Z6898 u7 7),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1014,Z4386,(R Z7676 u116 116),Z1014⟩,⟨(R u96 Z1652 96),Z5390,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z6118 u7 7),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z268,Z3642,(R (R Z7047 u7 7) u116 116),Z268⟩,⟨Z1188,Z4650,Z1188,Z1188⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨(R Z2731 u118 118),Z6392,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z480,Z3857,(R (R Z7165 u7 7) u118 118),Z480⟩,⟨Z1348,Z4848,Z1348,Z1348⟩,⟨Z2115,Z5720,Z2115,Z2115⟩,⟨Z2988,(R Z6584 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z4126,(R Z7516 u116 116),(R (R Z749 u7 7) u11 11)⟩,⟨(R u77 Z1511 77),Z5137,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2275 112),Z5857,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,Z6751,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,Z6946,(R u65 Z126 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4450,(R (R Z7718 u116 116) u118 118),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5424,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z6147 u7 7) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3670,(R Z7096 u7 7),(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4714,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5597,Z2007,Z2007⟩,⟨Z2807,(R Z6432 u118 118),Z2807,Z2807⟩⟩,⟨⟨(R u75 Z555 75),Z3877,Z7212,(R u75 Z555 75)⟩,⟨Z1378,Z4911,Z1378,Z1378⟩,⟨(R u98 Z2171 98),Z5746,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3032,(R Z6630 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4190,Z7549,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1548 96),Z5192,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2334 77),Z5955,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3233,Z6802,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z177,Z3519,Z6974,Z177⟩,⟨Z1100,Z4518,(R Z7783 u116 116),Z1100⟩,⟨(R u98 Z1845 98),Z5459,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2514 113),Z6184,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z351,Z3710,(R Z7115 u7 7),Z351⟩,⟨(R u96 Z1247 96),Z4755,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2026,Z5637,Z2026,Z2026⟩,⟨Z2838,(R Z6474 u118 118),Z2838,Z2838⟩⟩,⟨⟨(R u75 Z599 75),Z3998,Z7263,(R u75 Z599 75)⟩,⟨(R u32 Z1419 32),Z5001,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2214 u11 11),Z5792,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3077,(R Z6662 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4258,Z7579,(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1579 32),Z5239,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z6020,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6834 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3566,(R Z7017 u118 118),(R u65 Z226 65)⟩,⟨(R Z1145 u118 118),Z4586,(R (R Z7818 u116 116) u118 118),(R Z1145 u118 118)⟩,⟨Z1901,Z5512,Z1901,Z1901⟩,⟨(R u113 Z2617 113),Z6352,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3817,(R (R Z7146 u7 7) u116 116),Z398⟩,⟨Z1307,Z4778,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5686,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),(R Z6516 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4062,(R Z7495 u116 116),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1457 96),Z5080,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2235 75),Z5828,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6718,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z983,Z4322,Z7635,Z983⟩,⟨(R u32 Z1629 32),Z5353,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z6074,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,(R Z6871 u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3434,Z6904,(R u1 Z40 1)⟩,⟨Z1018,Z4402,Z7697,Z1018⟩,⟨(R u96 Z1656 96),Z5398,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,(R Z6124 u7 7),Z2453,Z2453⟩⟩,⟨⟨Z276,Z3649,(R Z7051 u7 7),Z276⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨(R u98 Z1963 98),Z5564,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2748,Z6402,Z2748,Z2748⟩⟩,⟨⟨Z501,Z3862,(R Z7169 u7 7),Z501⟩,⟨Z1352,Z4854,Z1352,Z1352⟩,⟨(R (R Z2134 u73 73) u97 97),Z5725,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2996 u114 114),Z6596,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z764 77),Z4142,(R Z7533 u116 116),(R u77 Z764 77)⟩,⟨(R u32 Z1520 32),Z5143,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z5862,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R Z6758 u116 116),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z6952,(R u65 Z130 65)⟩,⟨Z1070,Z4466,(R Z7722 u116 116),Z1070⟩,⟨Z1798,Z5432,Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R Z6153 u7 7),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z333,Z3680,(R (R Z7102 u7 7) u118 118),Z333⟩,⟨(R u32 Z1218 32),Z4730,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z5605,Z2014,Z2014⟩,⟨Z2816,Z6444,Z2816,Z2816⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3881,Z7224,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z4916,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2179 98),Z5750,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3045,(R Z6636 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4210,(R Z7553 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1558 96),Z5198,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z5964,Z2338,Z2338⟩,⟨Z3248,Z6809,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z187,Z3525,Z6984,Z187⟩,⟨Z1105,Z4534,(R Z7788 u118 118),Z1105⟩,⟨Z1853,Z5480,Z1853,Z1853⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6206,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R Z374 u7 7),Z3733,(R Z7121 u7 7),(R Z374 u7 7)⟩,⟨Z1260,Z4760,Z1260,Z1260⟩,⟨Z2030,Z5649,Z2030,Z2030⟩,⟨Z2864,Z6488,Z2864,Z2864⟩⟩,⟨⟨(R u77 Z646 77),Z4014,(R Z7272 u116 116),(R u77 Z646 77)⟩,⟨(R u32 Z1426 32),Z5057,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z5807,Z2223,Z2223⟩,⟨Z3088,(R Z6676 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z942,Z4274,(R Z7606 u116 116),Z942⟩,⟨(R u96 Z1599 96),Z5309,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6032 u7 7),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6848,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3578,(R Z7023 u116 116),(R u65 Z233 65)⟩,⟨Z1149,Z4602,(R Z7823 u118 118),Z1149⟩,⟨(R Z1918 u97 97),Z5529,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2642 50),Z6365,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z404,Z3825,(R (R Z7153 u7 7) u118 118),Z404⟩,⟨Z1314,Z4790,Z1314,Z1314⟩,⟨(R u112 Z2071 112),Z5697,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),Z6525,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u13 13),Z4078,Z7499,(R Z694 u13 13)⟩,⟨Z1471,Z5094,Z1471,Z1471⟩,⟨(R u48 Z2247 48),Z5832,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,(R Z6726 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z988,Z4338,Z7639,Z988⟩,⟨(R u32 Z1637 32),Z5364,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2406 48),(R Z6084 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3341,Z6878,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,(R Z6890 u7 7),(R u1 Z8 1)⟩,⟨Z993,Z4358,Z7657,Z993⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R Z6101 u7 7),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z249,Z3614,(R Z7029 u118 118),Z249⟩,⟨Z1177,Z4622,(R (R Z7836 u116 116) u118 118),Z1177⟩,⟨Z1924,Z5539,Z1924,Z1924⟩,⟨Z2648,(R Z6379 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z459,Z3830,(R (R (R Z7158 u7 7) u116 116) u118 118),Z459⟩,⟨Z1328,Z4808,Z1328,Z1328⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨Z2962,Z6570,Z2962,Z2962⟩⟩,⟨⟨(R u77 Z704 77),Z4098,(R Z7507 u118 118),(R u77 Z704 77)⟩,⟨(R Z1490 u13 13),Z5106,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2255 48),Z5840,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,(R Z6739 u7 7),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,Z6910,(R u1 Z92 1)⟩,⟨(R Z1038 u116 116),Z4422,Z7702,(R Z1038 u116 116)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5414,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2460 48),(R Z6136 u7 7),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z288,Z3658,(R Z7086 u7 7),Z288⟩,⟨Z1198,Z4686,Z1198,Z1198⟩,⟨Z1988,Z5579,Z1988,Z1988⟩,⟨(R u50 Z2753 50),Z6416,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3868,Z7204,(R (R Z510 u66 66) u73 73)⟩,⟨Z1357,Z4897,Z1357,Z1357⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨Z3006,(R Z6606 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z777,Z4162,(R Z7540 u116 116),Z777⟩,⟨(R u32 Z1531 32),Z5160,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,Z5867,Z2306,Z2306⟩,⟨(R Z3208 u118 118),Z6794,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z160,Z3506,Z6957,Z160⟩,⟨Z1083,Z4490,Z7727,Z1083⟩,⟨(R Z1814 u97 97),Z5438,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2482 112),(R Z6159 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z342,Z3697,(R Z7107 u7 7),Z342⟩,⟨(R u96 Z1235 96),Z4737,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,Z5620,Z2019,Z2019⟩,⟨Z2829,Z6462,Z2829,Z2829⟩⟩,⟨⟨(R Z586 u11 11),Z3886,Z7241,(R Z586 u11 11)⟩,⟨(R u75 Z1403 75),Z4926,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3050,Z6648,Z3050,Z3050⟩⟩,⟨⟨(R u50 Z901 50),Z4230,(R Z7559 u118 118),(R u50 Z901 50)⟩,⟨Z1572,Z5214,Z1572,Z1572⟩,⟨Z2348,Z5986,Z2348,Z2348⟩,⟨Z3260,Z6815,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3543,Z6991,(R Z193 u66 66)⟩,⟨Z1126,Z4558,Z7801,Z1126⟩,⟨Z1873,Z5487,Z1873,Z1873⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6216 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z382,Z3759,(R Z7126 u7 7),Z382⟩,⟨(R (R Z1280 u17 17) u57 57),Z4768,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5668,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2890 u118 118),Z6504,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u77 Z654 77),Z4034,(R Z7281 u116 116),(R u77 Z654 77)⟩,⟨(R u96 Z1444 96),Z5067,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2228 75),Z5818,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3103 u116 116),Z6696,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4294,(R Z7619 u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5319,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6054,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6855,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R Z6895 u7 7) u116 116),(R u65 Z24 65)⟩,⟨Z1001,Z4374,(R Z7668 u118 118),Z1001⟩,⟨(R u96 Z1649 96),Z5383,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z6113 u7 7),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z262,Z3618,(R Z7044 u7 7),Z262⟩,⟨Z1184,Z4638,(R Z7841 u116 116),Z1184⟩,⟨(R Z1946 u34 34),Z5548,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2724 113),(R Z6384 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z475,Z3854,(R (R Z7162 u7 7) u116 116),Z475⟩,⟨Z1341,Z4830,Z1341,Z1341⟩,⟨(R (R Z2108 u33 33) u57 57),Z5707,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2982,(R Z6578 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z745 u7 7) u11 11) u13 13),Z4114,Z7513,(R (R (R Z745 u7 7) u11 11) u13 13)⟩,⟨(R u77 Z1508 77),Z5119,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2269 112),Z5854,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3156,(R Z6745 u7 7),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z6914,(R u65 Z117 65)⟩,⟨Z1042,Z4438,(R Z7707 u118 118),Z1042⟩,⟨Z1770,Z5420,Z1770,Z1770⟩,⟨(R u48 Z2469 48),(R Z6144 u7 7),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3665,(R (R Z7090 u7 7) u118 118),(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4702,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u7 7),Z5585,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2795,Z6424,Z2795,Z2795⟩⟩,⟨⟨(R u75 Z546 75),Z3874,(R Z7209 u116 116),(R u75 Z546 75)⟩,⟨Z1362,Z4906,Z1362,Z1362⟩,⟨Z2166,Z5742,Z2166,Z2166⟩,⟨(R (R Z3025 u51 51) u57 57),Z6616,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4178,Z7545,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1535 32),Z5173,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2328 77),Z5871,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3225,Z6799,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z173,Z3514,(R Z6966 u118 118),Z173⟩,⟨Z1094,Z4506,(R Z7777 u118 118),Z1094⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z6168 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z348,Z3704,(R (R Z7112 u7 7) u116 116),Z348⟩,⟨(R u96 Z1242 96),Z4749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,Z5627,Z2023,Z2023⟩,⟨Z2835,(R Z6470 u116 116),Z2835,Z2835⟩⟩,⟨⟨(R u75 Z593 75),Z3986,(R Z7259 u116 116),(R u75 Z593 75)⟩,⟨Z1413,Z4942,Z1413,Z1413⟩,⟨Z2203,Z5780,Z2203,Z2203⟩,⟨Z3073,(R (R Z6655 u116 116) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z920,Z4246,Z7564,Z920⟩,⟨(R u32 Z1576 32),Z5222,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R Z6012 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6824 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3560,(R Z7010 u116 116),(R u1 Z213 1)⟩,⟨Z1142,Z4574,(R Z7808 u118 118),Z1142⟩,⟨(R (R Z1897 u33 33) u53 53),Z5502,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z6232,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z389,Z3763,(R (R Z7140 u7 7) u118 118),Z389⟩,⟨(R Z1304 u73 73),Z4773,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2050 48),Z5681,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z6510 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4050,Z7290,(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1451 96),Z5073,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z5825,Z2232,Z2232⟩,⟨Z3109,Z6712,Z3109,Z3109⟩⟩,⟨⟨Z972,Z4310,Z7628,Z972⟩,⟨(R u96 Z1608 96),Z5339,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6066,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z6867,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3418,(R Z6899 u7 7),(R u1 Z36 1)⟩,⟨Z1015,Z4390,(R Z7679 u118 118),Z1015⟩,⟨(R u96 Z1653 96),Z5391,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z6120 u7 7),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z270,Z3644,(R (R Z7048 u7 7) u118 118),Z270⟩,⟨Z1189,Z4654,Z1189,Z1189⟩,⟨(R u98 Z1955 98),Z5560,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2745 50),Z6393,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z484,Z3859,(R (R Z7166 u7 7) u118 118),Z484⟩,⟨Z1349,Z4850,Z1349,Z1349⟩,⟨(R Z2130 u97 97),Z5721,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,Z6588,Z2991,Z2991⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4130,(R Z7517 u118 118),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u77 Z1512 77),Z5139,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2279 112),Z5859,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,Z6753,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6948,(R u65 Z127 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4454,(R Z7719 u116 116),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5425,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z6148 u7 7) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z328,Z3671,(R Z7098 u7 7),Z328⟩,⟨(R u32 Z1212 32),Z4718,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,Z5599,Z2009,Z2009⟩,⟨(R (R Z2809 u51 51) u53 53),Z6436,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z557 75),Z3878,Z7213,(R u75 Z557 75)⟩,⟨Z1382,Z4912,Z1382,Z1382⟩,⟨Z2172,Z5747,Z2172,Z2172⟩,⟨Z3035,(R Z6632 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4194,Z7550,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1549 96),Z5193,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z5956,Z2335,Z2335⟩,⟨Z3234,Z6803,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z184,Z3521,(R Z6977 u118 118),Z184⟩,⟨Z1101,Z4522,(R Z7784 u116 116),Z1101⟩,⟨(R u98 Z1846 98),Z5460,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2515 113),Z6190,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z352,Z3716,(R Z7116 u7 7),Z352⟩,⟨Z1250,Z4757,Z1250,Z1250⟩,⟨Z2027,Z5638,Z2027,Z2027⟩,⟨Z2839,(R Z6476 u118 118),Z2839,Z2839⟩⟩,⟨⟨(R u75 Z600 75),Z4002,(R Z7266 u116 116),(R u75 Z600 75)⟩,⟨(R u32 Z1420 32),Z5028,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨Z3078,(R Z6664 u116 116),Z3078,Z3078⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4262,(R Z7582 u116 116),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1580 32),Z5241,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6024,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6835,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3569,Z7018,(R u65 Z227 65)⟩,⟨(R Z1146 u118 118),Z4590,(R Z7819 u116 116),(R Z1146 u118 118)⟩,⟨Z1905,Z5520,Z1905,Z1905⟩,⟨(R Z2626 u116 116),Z6353,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z400,Z3820,(R (R Z7147 u7 7) u118 118),Z400⟩,⟨Z1309,Z4779,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z5692,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4066,(R Z7496 u118 118),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1458 96),Z5083,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5829,Z2236,Z2236⟩,⟨Z3133,Z6720,Z3133,Z3133⟩⟩,⟨⟨Z984,Z4326,Z7636,Z984⟩,⟨(R u32 Z1630 32),Z5359,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2403 48),Z6076,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R Z6872 u116 116),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3436,Z6905,(R u1 Z41 1)⟩,⟨Z1027,Z4406,Z7698,Z1027⟩,⟨(R u96 Z1657 96),Z5407,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R Z6126 u7 7),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z277,Z3651,(R Z7052 u7 7),Z277⟩,⟨Z1194,Z4670,Z1194,Z1194⟩,⟨(R u98 Z1968 98),Z5571,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2749,Z6404,Z2749,Z2749⟩⟩,⟨⟨Z504,Z3863,(R Z7170 u7 7),Z504⟩,⟨Z1353,Z4859,Z1353,Z1353⟩,⟨(R (R Z2135 u73 73) u97 97),Z5727,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2997 u114 114),Z6600,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z765 77),Z4146,(R Z7534 u118 118),(R u77 Z765 77)⟩,⟨(R u32 Z1521 32),Z5148,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z5863,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3190,Z6760,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R Z6953 u116 116),Z141⟩,⟨Z1071,Z4474,(R Z7723 u118 118),Z1071⟩,⟨Z1800,Z5434,Z1800,Z1800⟩,⟨(R u112 Z2478 112),(R Z6154 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z334,Z3682,(R Z7103 u7 7),Z334⟩,⟨(R u32 Z1219 32),Z4733,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z5607,Z2015,Z2015⟩,⟨Z2819,Z6448,Z2819,Z2819⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3882,Z7227,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u75 Z1396 75),Z4921,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 Z2180 98),Z5751,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3046,Z6640,Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4214,(R Z7554 u116 116),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1559 96),Z5200,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2339 77),Z5973,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3249,Z6810,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3528,Z6985,(R Z188 u66 66)⟩,⟨Z1114,Z4538,(R Z7789 u118 118),Z1114⟩,⟨(R u98 Z1857 98),Z5481,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z6208,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨(R Z377 u7 7),Z3735,(R (R Z7122 u7 7) u116 116),(R Z377 u7 7)⟩,⟨(R Z1275 u17 17),Z4761,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2032 48),Z5652,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6492,Z2865,Z2865⟩⟩,⟨⟨(R u77 Z647 77),Z4018,(R Z7273 u118 118),(R u77 Z647 77)⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2224 75),Z5809,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3094,(R Z6680 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z957 u17 17),Z4278,(R Z7607 u118 118),(R Z957 u17 17)⟩,⟨(R u96 Z1600 96),Z5312,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6035,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3591,(R Z7024 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1159,Z4606,(R Z7824 u118 118),Z1159⟩,⟨(R Z1919 u97 97),Z5531,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2643 50),Z6366,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z405,Z3826,(R Z7154 u7 7),Z405⟩,⟨Z1315,Z4794,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z5699,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,Z6528,Z2946,Z2946⟩⟩,⟨⟨(R Z695 u13 13),Z4082,Z7501,(R Z695 u13 13)⟩,⟨Z1477,Z5095,Z1477,Z1477⟩,⟨(R u48 Z2248 48),Z5833,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,Z6727,Z3141,Z3141⟩⟩,⟨⟨Z989,Z4342,Z7640,Z989⟩,⟨(R u32 Z1639 32),Z5365,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2407 48),Z6088,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R Z6884 u7 7),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R Z6892 u7 7),(R u1 Z9 1)⟩,⟨Z996,Z4362,(R Z7661 u116 116),Z996⟩,⟨(R u96 Z1646 96),Z5379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z6102 u7 7),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z251,Z3615,(R Z7030 u118 118),Z251⟩,⟨Z1178,Z4626,(R Z7837 u116 116),Z1178⟩,⟨Z1928,Z5540,Z1928,Z1928⟩,⟨(R u113 Z2718 113),(R Z6380 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z460,Z3831,(R (R Z7159 u7 7) u116 116),Z460⟩,⟨Z1329,Z4812,Z1329,Z1329⟩,⟨Z2084,Z5704,Z2084,Z2084⟩,⟨(R u50 Z2964 50),Z6572,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u77 Z705 77),Z4102,Z7509,(R u77 Z705 77)⟩,⟨(R u77 Z1502 77),Z5109,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2259 48),Z5846,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,(R (R Z6742 u7 7) u116 116),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R Z6911 u116 116),(R u1 Z104 1)⟩,⟨(R Z1039 u116 116),Z4426,Z7703,(R Z1039 u116 116)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5416,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2463 48),(R Z6138 u7 7),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z289,Z3660,(R Z7087 u7 7),Z289⟩,⟨Z1199,Z4690,Z1199,Z1199⟩,⟨Z1989,Z5581,Z1989,Z1989⟩,⟨Z2754,Z6418,Z2754,Z2754⟩⟩,⟨⟨(R u75 Z543 75),Z3869,Z7206,(R u75 Z543 75)⟩,⟨Z1358,Z4900,Z1358,Z1358⟩,⟨(R Z2162 u34 34),Z5738,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3009,(R Z6608 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4166,(R Z7541 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1532 32),Z5164,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z5868,Z2312,Z2312⟩,⟨(R Z3210 u118 118),Z6795,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z161,Z3509,Z6960,Z161⟩,⟨Z1089,Z4494,Z7728,Z1089⟩,⟨(R Z1815 u97 97),Z5442,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6160 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z345,Z3699,(R Z7109 u7 7),Z345⟩,⟨(R u96 Z1236 96),Z4738,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,Z5624,Z2020,Z2020⟩,⟨Z2832,Z6466,Z2832,Z2832⟩⟩,⟨⟨(R Z588 u11 11),Z3974,(R Z7242 u116 116),(R Z588 u11 11)⟩,⟨(R u75 Z1405 75),Z4927,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2191,Z5776,Z2191,Z2191⟩,⟨Z3051,Z6652,Z3051,Z3051⟩⟩,⟨⟨(R u50 Z902 50),Z4234,(R Z7560 u118 118),(R u50 Z902 50)⟩,⟨(R u32 Z1573 32),Z5216,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6002,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,Z6816,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z194,Z3555,(R Z7003 u116 116),Z194⟩,⟨Z1127,Z4562,(R (R Z7803 u116 116) u118 118),Z1127⟩,⟨(R (R Z1892 u33 33) u53 53),Z5489,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6220,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z383,Z3760,(R Z7127 u7 7),Z383⟩,⟨Z1281,Z4769,Z1281,Z1281⟩,⟨(R u48 Z2045 48),Z5669,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2892 u116 116) u118 118),Z6506,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R u77 Z658 77),Z4038,(R Z7284 u118 118),(R u77 Z658 77)⟩,⟨(R u96 Z1445 96),Z5069,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z5822,Z2229,Z2229⟩,⟨(R Z3104 u116 116),Z6700,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z967,Z4298,(R Z7620 u116 116),Z967⟩,⟨(R u96 Z1605 96),Z5322,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6056,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,(R Z6857 u116 116),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R (R Z6896 u7 7) u118 118),(R u65 Z26 65)⟩,⟨Z1005,Z4378,(R (R Z7673 u116 116) u118 118),Z1005⟩,⟨(R u96 Z1650 96),Z5385,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z6114 u7 7),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z263,Z3619,(R Z7045 u7 7),Z263⟩,⟨Z1186,Z4642,(R Z7847 u118 118),Z1186⟩,⟨(R Z1950 u34 34),Z5552,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2725 113),Z6388,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z478,Z3855,(R (R Z7163 u7 7) u118 118),Z478⟩,⟨Z1342,Z4833,Z1342,Z1342⟩,⟨(R (R Z2109 u33 33) u57 57),Z5717,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2984,(R Z6580 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z746 u7 7) u11 11) u13 13),Z4118,Z7514,(R (R (R Z746 u7 7) u11 11) u13 13)⟩,⟨(R u77 Z1509 77),Z5122,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2273 112),Z5855,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3157,(R Z6747 u7 7),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z6915,(R u65 Z118 65)⟩,⟨Z1044,Z4442,(R Z7712 u116 116),Z1044⟩,⟨(R (R Z1786 u33 33) u51 51),Z5422,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6145 u7 7) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3666,(R Z7091 u7 7),(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4706,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z5586,Z2004,Z2004⟩,⟨Z2796,(R Z6425 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z547 75),Z3875,(R Z7210 u118 118),(R u75 Z547 75)⟩,⟨Z1371,Z4907,Z1371,Z1371⟩,⟨(R u98 Z2167 98),Z5743,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3029,Z6624,Z3029,Z3029⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4182,(R Z7546 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1546 96),Z5186,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),Z5872,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3226,(R Z6800 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z174,Z3515,Z6971,Z174⟩,⟨Z1095,Z4510,Z7780,Z1095⟩,⟨Z1843,Z5457,Z1843,Z1843⟩,⟨(R u113 Z2511 113),Z6178,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z349,Z3706,(R (R Z7113 u7 7) u118 118),Z349⟩,⟨(R u96 Z1244 96),Z4751,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,Z5631,Z2024,Z2024⟩,⟨Z2836,(R Z6472 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u75 Z594 75),Z3990,(R Z7260 u118 118),(R u75 Z594 75)⟩,⟨(R u32 Z1414 32),Z4945,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2211 u11 11),Z5785,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3074,(R (R Z6656 u116 116) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R Z931 u114 114),Z4250,Z7565,(R Z931 u114 114)⟩,⟨(R u32 Z1577 32),Z5236,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6016,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6830,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3561,(R Z7011 u118 118),(R u65 Z221 65)⟩,⟨(R Z1143 u118 118),Z4578,(R Z7809 u118 118),(R Z1143 u118 118)⟩,⟨Z1899,Z5505,Z1899,Z1899⟩,⟨(R u113 Z2615 113),Z6349,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z391,Z3764,(R Z7141 u7 7),Z391⟩,⟨(R Z1305 u73 73),Z4775,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u112 Z2058 112),Z5683,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),(R Z6512 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4054,Z7489,(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1452 96),Z5078,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2233 75),Z5826,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3115,Z6714,Z3115,Z3115⟩⟩,⟨⟨Z979,Z4314,Z7631,Z979⟩,⟨(R u32 Z1627 32),Z5342,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2399,Z6070,Z2399,Z2399⟩,⟨Z3328,(R (R Z6869 u116 116) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3420,(R Z6900 u7 7),(R u1 Z37 1)⟩,⟨Z1016,Z4394,(R Z7680 u118 118),Z1016⟩,⟨(R u96 Z1654 96),Z5392,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z6121 u7 7),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z272,Z3645,(R Z7049 u7 7),Z272⟩,⟨Z1190,Z4658,Z1190,Z1190⟩,⟨(R u98 Z1957 98),Z5561,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u50 Z2746 50),Z6395,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z497,Z3860,(R Z7167 u7 7),Z497⟩,⟨Z1350,Z4851,Z1350,Z1350⟩,⟨(R (R Z2131 u73 73) u97 97),Z5723,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z6590,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4134,Z7519,(R u77 (R u75 Z762 75) 77)⟩,⟨Z1514,Z5140,Z1514,Z1514⟩,⟨(R u112 Z2280 112),Z5860,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z6755,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3467,Z6950,(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4458,(R Z7720 u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1796,Z5427,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R (R Z6150 u7 7) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z329,Z3672,(R Z7099 u7 7),Z329⟩,⟨(R u32 Z1215 32),Z4722,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5600,Z2010,Z2010⟩,⟨(R (R Z2810 u51 51) u53 53),Z6438,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z558 75),Z3879,Z7214,(R u75 Z558 75)⟩,⟨(R Z1383 u11 11),Z4913,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2176 98),Z5748,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3043,(R Z6633 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4198,Z7551,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1556 96),Z5194,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2336 77),(R Z5958 u7 7),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3235,Z6804,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z185,Z3522,Z6978,Z185⟩,⟨Z1102,Z4526,(R Z7785 u116 116),Z1102⟩,⟨(R u98 Z1848 98),Z5473,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3719,(R Z7119 u7 7),Z353⟩,⟨Z1254,Z4758,Z1254,Z1254⟩,⟨Z2028,Z5642,Z2028,Z2028⟩,⟨Z2841,Z6480,Z2841,Z2841⟩⟩,⟨⟨(R u75 Z601 75),Z4006,(R Z7267 u118 118),(R u75 Z601 75)⟩,⟨(R u32 Z1424 32),Z5053,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z5797,Z2218,Z2218⟩,⟨Z3081,(R Z6668 u116 116),Z3081,Z3081⟩⟩,⟨⟨Z936,Z4266,Z7585,Z936⟩,⟨(R u32 Z1581 32),Z5257,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R Z6029 u7 7),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6836,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3572,Z7020,(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1147 u118 118),Z4594,(R Z7820 u116 116),(R Z1147 u118 118)⟩,⟨Z1911,Z5526,Z1911,Z1911⟩,⟨(R u50 Z2639 50),Z6356,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z401,Z3823,(R Z7148 u7 7),Z401⟩,⟨Z1310,Z4780,Z1310,Z1310⟩,⟨(R u112 Z2067 112),Z5695,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z6522,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z671,Z4070,Z7497,Z671⟩,⟨Z1463,Z5091,Z1463,Z1463⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨Z3134,Z6724,Z3134,Z3134⟩⟩,⟨⟨Z985,Z4330,(R Z7637 u116 116),Z985⟩,⟨(R u32 Z1631 32),Z5360,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),(R Z6080 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,(R Z6873 u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3437,Z6906,(R u1 Z43 1)⟩,⟨Z1029,Z4410,(R Z7699 u116 116),Z1029⟩,⟨(R u96 Z1658 96),Z5410,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6127 u7 7),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z282,Z3652,(R Z7082 u7 7),Z282⟩,⟨Z1195,Z4674,Z1195,Z1195⟩,⟨(R Z1974 u118 118),Z5574,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,Z6406,Z2750,Z2750⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3864,(R Z7172 u7 7),(R (R Z506 u66 66) u73 73)⟩,⟨Z1354,Z4871,Z1354,Z1354⟩,⟨Z2136,Z5728,Z2136,Z2136⟩,⟨(R Z2998 u114 114),Z6601,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z766 77),Z4150,Z7536,(R u77 Z766 77)⟩,⟨(R u32 Z1522 32),Z5157,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z5864,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z6761,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z157,Z3501,(R Z6954 u118 118),Z157⟩,⟨Z1076,Z4478,(R Z7724 u118 118),Z1076⟩,⟨Z1810,Z5435,Z1810,Z1810⟩,⟨(R u112 Z2479 112),(R Z6155 u7 7),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z335,Z3683,(R Z7104 u7 7),Z335⟩,⟨(R u32 Z1221 32),Z4734,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z5617,Z2016,Z2016⟩,⟨Z2821,Z6450,Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3883,(R Z7233 u118 118),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u75 Z1400 75),Z4922,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2181,Z5760,Z2181,Z2181⟩,⟨Z3047,Z6642,Z3047,Z3047⟩⟩,⟨⟨Z883,Z4218,(R Z7556 u116 116),Z883⟩,⟨(R u96 Z1560 96),Z5202,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),Z5976,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3251,Z6811,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3531,(R Z6986 u116 116),(R Z189 u66 66)⟩,⟨Z1119,Z4542,Z7794,Z1119⟩,⟨(R u98 Z1859 98),Z5482,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6209 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨(R Z378 u7 7),Z3737,(R (R Z7123 u7 7) u118 118),(R Z378 u7 7)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4762,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5658,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z6498,Z2866,Z2866⟩⟩,⟨⟨(R u77 Z648 77),Z4022,Z7275,(R u77 Z648 77)⟩,⟨(R u32 Z1431 32),Z5059,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2225 75),Z5813,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3099 u116 116),(R Z6684 u118 118),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4282,(R Z7612 u116 116),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1601 96),Z5313,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6045,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,(R Z6850 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3595,(R Z7025 u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1161,Z4610,(R Z7825 u118 118),Z1161⟩,⟨(R Z1920 u97 97),Z5534,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2645,Z6374,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R Z7155 u7 7),(R u1 Z414 1)⟩,⟨Z1316,Z4802,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z5700,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z6530,Z2958,Z2958⟩⟩,⟨⟨Z697,Z4086,Z7503,Z697⟩,⟨Z1484,Z5096,Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z5834,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z6729,Z3147,Z3147⟩⟩,⟨⟨Z990,Z4346,Z7641,Z990⟩,⟨(R u32 Z1642 32),Z5368,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6092,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,(R Z6887 u7 7),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37560 ok37560)
