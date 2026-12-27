import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s37593 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 9002956972751445442630) (lf 1106053)) (node (lf 31338833174565) (lf 9298140892434703007788) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167328839) (lf 1157532867514368038) (lf 179226167328839) (lf 179226167328839)) (node (lf 15705358530) (lf 765702099425329172) (lf 15705358530) (lf 15705358530))) (node (node (lf 13624500363) (lf 927848737836482614) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 9371873833230728282170) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 141303216980076) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9372022478413690945710) (lf 7305649325995941199894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114908697059469) (lf 7896125277042280857616) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639143) (lf 1157532865501102088) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771155) (lf 9224317867551502254088) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067032763) (lf 8781415881189735350308) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119859250970780) (lf 7379454321087469649950) (lf 119859250970780) (lf 119859250970780)) (node (lf 12685058205) (lf 1157562552718147598) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 78072573493262) (lf 16846151899) (lf 16846151899)) (node (lf 3408145) (lf 1071947978162143270) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1098989367538319434) (lf 11208302727)) (node (lf 11879653541) (lf 7600977388355065577518) (lf 11879653541) (lf 11879653541)) (node (lf 12101460473106039078920) (lf 891806195512819754) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 1098969576328445972) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 7526956208386795044880) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 9372062994310682837068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 675614712372822024) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528305913909) (lf 7453250300183650320406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 6420223625954293252120) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 738678858970333196) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 76973061865484) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245757) (lf 9002902910864219226148) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613844549646) (lf 7600977379558972555294) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 17247862804) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 738668411462385678) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 891806191956049962) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989886728896521) (lf 3211639) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 129205167038635) (lf 9298140893534214635566) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 945863684692525124) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 1098986069003108372) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 43433863667727) (lf 7600770206279531741200) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 9298140915524447191126) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 675614718144200712) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 891795196839772182) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615985488007) (lf 9371864807339775852568) (lf 100615985488007) (lf 100615985488007)) (node (lf 1531963) (lf 1071945231396356108) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 747674511205515276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 1107975676206350372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 7379517376979811090472) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 1157540563022135318) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 7748515294555805351950) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 7748524331441874059332) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261243017) (lf 3309947) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 7896134305132256542774) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058123378647646346) (lf 945866983227408458) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1648379043718479918) (lf 115455969345556) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7600770206283894702214) (lf 7600842263873569800208) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363716799950966136868) (lf 141303216980001) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 9224137723566407106568) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 9003083047152732979222) (lf 16712130745) (lf 16712130745))) (node (node (lf 119309428007049) (lf 7379481341585722294300) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845856939) (lf 1157518572252381198) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 9076707888363561631756) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 9076680881059448520742) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 9371765739143089799212) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734412161093) (lf 891802896977936420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 1071934784022609934) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 9224317900536851087428) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1098987168515063878) (lf 1597575)) (node (lf 10920724719606218145800) (lf 7379508373079091216430) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118210990497927) (lf 1157536166049300518) (lf 118210990497927) (lf 118210990497927)) (node (lf 958533) (lf 945846087204503572) (lf 958533) (lf 958533))) (node (node (lf 42334217707533) (lf 954875284275494988) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 9298239979323086733370) (lf 97318524510351) (lf 97318524510351)) (node (lf 990906280989720716) (lf 1099009161767583854) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161132323012656) (lf 8781388851895389683734) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6493974569610265067656) (lf 9371873810140984098832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 945844441561317384) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 9224443968341068857352) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144052860663447770) (lf 7305793448880598712356) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 51129237020685) (lf 7895981169550786134046) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 141298250317844) (lf 16980091037) (lf 16980091037)) (node (lf 16846119115) (lf 6051207674188580175886) (lf 16846119115) (lf 16846119115)) (node (lf 3522833) (lf 9003083055948826001446) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 9076897073632771997770) (lf 13355835527)) (node (lf 11879653513) (lf 7822347324439237607470) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 945849391041364010) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711753897) (lf 891806189405683732) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552835717) (lf 5829873768000938803216) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 9150548944137946316878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 882780298318872584) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105268) (lf 9002776802378071228438) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 3691192343) (lf 7895981166252251250712) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 765700456734605324) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 6051207673089068548108) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 909817291930681380) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966579351) (lf 9371873817837565493278) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 738678859641421846) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9224110705267177717774) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 909820590465564714) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3342711) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053937981860438154) (lf 9372026949020989390894) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181425459019851) (lf 1157555959272161348) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930637) (lf 945864778902454292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387275) (lf 7527028265980833103888) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 9372026971011221946454) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 7305649318299359805448) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 9224263832052555104278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003801809030) (lf 9372026936926361485336) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685107371) (lf 1107974028415385612) (lf 12685107371) (lf 12685107371)) (node (lf 9076798002144061472918) (lf 7748398199865981878284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056895) (lf 9224471005331995918372) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447624741) (lf 9371909852132142661672) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 1157555956185153558) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 7748524301755060109326) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 9076689904751377694788) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7379454317793297612932) (lf 3473789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 8043744286519220420662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 1071967772794011722) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 1126015363751493652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574514024582) (lf 9371729694952907980816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443187381) (lf 1157503178686709768) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 9076680864566774104072) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2056315) (lf 7453232293481722200100) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 7379508363183486566428) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 909815644944941070) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 9076743917160580661260) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3514795) (lf 891803992932794406) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 8855355984270085161004) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 945846092506480676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 738672804676943892) (lf 1810641) (lf 1810641)) (node (lf 3522881) (lf 1126007667170312260) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 11074084997) (lf 3391821) (lf 9076870049835984470086) (lf 11074084997)) (node (lf 92919941079177) (lf 7896026214343152943150) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489772093634) (lf 1071947981584711718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023655) (lf 1107975676205760532) (lf 2023655) (lf 2023655))) (node (node (lf 95117487743115) (lf 1117009268907638868) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 9372026963314640552008) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 1157560360539963508) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174948529) (lf 6272640665065582018582) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 7379400274593406222360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282290327) (lf 1157555955245629448) (lf 12282290327) (lf 12282290327)) (node (lf 1098997070630109380) (lf 7748272099076415275020) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135045110511911098) (lf 8781532974780047196196) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12684861581) (lf 7895990176750040891422) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 141298653020180) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 675618016679084046) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 7453367404769078444074) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 1108000964973789266) (lf 7305658333200028598407)) (node (lf 1342104577880981547) (lf 9150512897748741242926) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399365) (lf 1157555957527330858) (lf 14027399365) (lf 14027399365)) (node (lf 136354878521512) (lf 1071950177184858132) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7527046280383705464964) (lf 7600761199080276983824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 9371927887421373104206) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 74774038609928) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 7748515298953851863062) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 7379508360984463310872) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 891801246301208588) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 9002686724887965515788) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243729007) (lf 9224281854147646013476) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843072142) (lf 7527046293573482151976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 765700457405693974) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 8781397854696597929998) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 945849387484594218) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 9371765743541136310324) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314784459) (lf 1157536168196784198) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315497005) (lf 1107994367903711252) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431687) (lf 7527046280379342618640) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9224110701968642834440) (lf 16174948559) (lf 16174948559)) (node (lf 1117028512710705334) (lf 9002920917566147346454) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870386419851398) (lf 7526983236581629083676) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16845873339) (lf 141296773791758) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 8781532961585907662860) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 765703203366191142) (lf 2105599) (lf 2105599))) (node (node (lf 99517413499013) (lf 7600842279266732589100) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105521) (lf 1125988427595989014) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 7748542316153569624078) (lf 778333) (lf 778333)) (node (lf 3506477) (lf 8781560013969997512772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 9371927874227233570870) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1157560357721391178) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411798191) (lf 137447141638164) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854089) (lf 9150404794865009737744) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 1157507576733286408) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9002902895471056437256) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 9002758795676143108132) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698127499) (lf 7527172387765978988572) (lf 14698127499) (lf 14698127499)) (node (lf 4094009373) (lf 88520216379406) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 9003083041655174840332) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211529) (lf 7748542329347709157414) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 9298086849239174463532) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 1157555957124677668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105561) (lf 891795194289242132) (lf 2105561) (lf 2105561)) (node (lf 3293509) (lf 9076897070334237114436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 13221798021) (lf 3391829) (lf 8781596046065551425610) (lf 13221798021)) (node (lf 101716168335497) (lf 8855274920576303972398) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466157489704943750) (lf 1157560355305472038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 891803990382395412) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 6198790635077291409424) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 9371909871923351961676) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 7231763262812585050120) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 9002758787979561713686) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 150638596112404) (lf 7526983234382605828120) (lf 150638596112404) (lf 150638596112404)) (node (lf 135802505322663) (lf 88520081440780) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 738667307118788620) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019261) (lf 7453376408669798318116) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696838159) (lf 7896026205547059920926) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 141300532297748) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7231862345302922264590) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 9002893906963499352106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 9224444009022999085138) (lf 40134926016521)) (node (lf 102816082665643) (lf 9150548926545760272430) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 1157562554597195818) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 909834881834975252) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 6346391609265000529936) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 9372062995410194464846) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 6124994647185017716744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826975031351) (lf 9076680872263355498518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985504407) (lf 9371765728147973521432) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 945844441829752844) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 9002749775282748817420) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578889967) (lf 9076743930354720194596) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270361) (lf 7822203205952626606120) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 1157533965952270358) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 765690009226657806) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 1107978974741233706) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 9372080995515052818484) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509461643) (lf 1157555959406379078) (lf 129206509461643) (lf 129206509461643)) (node (lf 69826572574767) (lf 1071967769371164692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124955783) (lf 6715398548333900709904) (lf 113810124955783) (lf 113810124955783)) (node (lf 1523892) (lf 9372081032898448162936) (lf 1523892) (lf 1523892)) (node (lf 14027432081) (lf 747672312182259720) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259286072) (lf 9002956946363166375958) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210772) (lf 7379454319987958022172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325099) (lf 1157515273717448718) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 891789699281633292) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 7748515307749944885286) (lf 3187075) (lf 3187075))) (node (node (lf 98967590576260) (lf 9297942734051098345516) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630403) (lf 765702107411333156) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 8781596013080202592270) (lf 729169) (lf 729169)) (node (lf 3506487) (lf 945863681135755332) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476787339) (lf 927848736225869854) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 9371864826031473524794) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 1071972170840522834) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 1126034055449444372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82209907429036952849072136) (lf 7600959357463881646096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 1157516372826439688) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045589) (lf 945830695786921992) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204713140459) (lf 7305676355290286866468) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14698373279) (lf 9371900838335818137628) (lf 14698373279) (lf 14698373279)) (node (lf 12685107373) (lf 1098966829294845966) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 738668406630416398) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 945847188461338662) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981128999046) (lf 9150548925446248644652) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762757857351) (lf 1157562554194542628) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 1098960780235292692) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260743) (lf 9002920943954426413126) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1138821) (lf 3490121) (lf 9076743949046417866822) (lf 1138821)) (node (lf 22542605918217) (lf 9371927868729675431980) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 891803996489564198) (lf 118211393167559) (lf 118211393167559)) (node (lf 958573) (lf 882795691481792532) (lf 958573) (lf 958573))) (node (node (lf 1155085) (lf 1144021519950659638) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 8043744288718243676218) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 141303619682412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7453223278585886048278) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 9371864802941729341456) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639127) (lf 891801246032773128) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785989) (lf 1071931485487726600) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204578791611) (lf 9002776810074652622884) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 119859250954378) (lf 6420241643651337650206) (lf 119859250954378) (lf 119859250954378)) (node (lf 16980091061) (lf 88520752545812) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 1071934784021889038) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 1098969576329019430) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1107996566927278154) (lf 13355786375)) (node (lf 101716168319113) (lf 7896125293534955274286) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 1157533967294447658) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503794345) (lf 1107976775717404692) (lf 15503794345) (lf 15503794345))) (node (node (lf 112711552868493) (lf 7600743184681767469072) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 9372081008709192351820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 738665108095533064) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905641074869) (lf 7748398205363540017174) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 7379454317788934766616) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 1157515273583230988) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1071933684510261260) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664395965) (lf 9076689887159191650340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614550765582) (lf 9371864810638310735902) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 141303619682324) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 8781388847497343172622) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 9002902914162754109482) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728962057) (lf 3252619) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 129204227498123) (lf 9371927869829187059758) (lf 129204227498123) (lf 129204227498123)) (node (lf 1486237360290627659) (lf 1157540566109143108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8389533805) (lf 1107993268392067092) (lf 8389533805) (lf 8389533805))) (node (node (lf 1215997190170869775) (lf 7895918111459421437968) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9371927891819419615318) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 9076473698983914684424) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 8781541974282720559126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118208171532423) (lf 7896134288639582126104) (lf 118208171532423) (lf 118208171532423)) (node (lf 67624059232299) (lf 1157555955514064908) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191327264458147414166) (lf 8781397853597086302220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099197104318) (lf 1125990074984267812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 9371765736944066543656) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 88520753250326) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 882783599538503694) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 891820485607211076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 6198790635083801870468) (lf 3342715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 9150512902146787754038) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 1157540566511796298) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1648386740299874350) (lf 1071972167417741332) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842263877932630150) (lf 7822203192758487072784) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136852) (lf 725156514947497992) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 7748515291257270468616) (lf 6107619411) (lf 6107619411)) (node (lf 16712114393) (lf 6272640672762163413028) (lf 16712114393) (lf 16712114393))) (node (node (lf 828750302635278472) (lf 7527055294175667142684) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2056379) (lf 882794047180668942) (lf 2056379) (lf 2056379)) (node (lf 16711885001) (lf 945832894810177548) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 9224254833649393369126) (lf 3416479) (lf 3416479))) (node (node (lf 161631296618535) (lf 7527172396562072010796) (lf 161631296618535) (lf 161631296618535)) (node (lf 5167980613) (lf 1157533966891794468) (lf 5167980613) (lf 5167980613)) (node (lf 2105567) (lf 1098956382189486094) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 1071964470836559940) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1107994367904022598) (lf 1597579)) (node (lf 10920724719606218129416) (lf 7600869301964008489006) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127008023109831) (lf 945847192018108454) (lf 127008023109831) (lf 127008023109831)) (node (lf 958501) (lf 90167201529876) (lf 958501) (lf 958501))) (node (node (lf 42334217805837) (lf 1144026468625399884) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9372026955618059157562) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1157559260625666158) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 9002749780780306956310) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674566190327676371080) (lf 9372026932528314974224) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 1157540562082611208) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206597) (lf 639588114242846732) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144052860663447738) (lf 7453367401470543560740) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10478164998020239958036) (lf 6715398556030482104350) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228341815) (lf 91270269943828) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 7231799294908138962958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391763) (lf 9076897053841562697766) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3260783) (lf 9224471026222716846154) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 7896134300734210031662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1157540564364312618) (lf 14027399367) (lf 14027399367)) (node (lf 136355549855944) (lf 909820588183601172) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 112711552966797) (lf 6198808649475800924176) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491847) (lf 891787497707831304) (lf 131406606491847) (lf 131406606491847)) (node (lf 136355885252788) (lf 9224137731262988501014) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 30238650343447) (lf 9297933715856727310360) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639513) (lf 1157518572118163468) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 7231799293808627335180) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606779068) (lf 8781559996377811468324) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12819095695) (lf 9372026940224896368670) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 1157515274254319638) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7231871352502177021966) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 9002920928561263624234) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578930204810) (lf 9298276001523035996206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 1157559257807093828) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 108858899480596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431691) (lf 8043537100045640073232) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686381) (lf 9372062999808240975958) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 7453223270889304653832) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723990) (lf 7748542320551616135190) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 963857191877664902) (lf 9372080980121890029592) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548475) (lf 1157560353560641548) (lf 1548475) (lf 1548475)) (node (lf 9076798001593970114710) (lf 765688909715030028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 9224480012531250675748) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 9372026945722454507560) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 1098966829831716886) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 891790798793261070) (lf 17114587343) (lf 17114587343)) (node (lf 3375405) (lf 9224263857341322543172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7379454317793767399558) (lf 3539325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 846773498580123812) (lf 8855401025763917086774) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 1157555959674814538) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191861423) (lf 130849266565140) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 7379508356586416799760) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 88519813005320) (lf 12685058213) (lf 12685058213)) (node (lf 117661972979906) (lf 7453376393276635529224) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827377979483) (lf 7748380198661611896868) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 7379517370382741323804) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 1157536164438687758) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9224317869750525509644) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196615) (lf 9371864818334892130348) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 1157540563961659428) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 747680004065902612) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 9003083072441500418116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221568645) (lf 3457357) (lf 9076897071433748742214) (lf 13221568645)) (node (lf 11342766245) (lf 9150404811357684154414) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1157555957258895398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892551) (lf 1125990074983677972) (lf 1892551) (lf 1892551))) (node (node (lf 112709673787531) (lf 1144046259834699888) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 9372081006510169096264) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 1157562559563251828) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731607728) (lf 7231871356900223533078) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 188437) (lf 7526974227183351070744) (lf 188437) (lf 188437)) (node (lf 16577388711) (lf 1157559253780561928) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653364932) (lf 639588120148426764) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144052309766652090) (lf 9002893903664964468772) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 14832345229) (lf 9371729702649489375262) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 107762944606228) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 9002686725987477143566) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 7748515309948968140842) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1126015363751706706) (lf 1122313)) (node (lf 163830319906859) (lf 9298086850338686091310) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455598217) (lf 1157559256062263338) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549610152) (lf 1098971775351734292) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7527046286980976582794) (lf 7895909104260166680592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 1071931485487005704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511255) (lf 882787997585014806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838725143) (lf 7379517368183718068248) (lf 5838725143) (lf 5838725143)) (node (lf 16711622839) (lf 1157533965281181708) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 7305649320498383061004) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243728991) (lf 945846088949710884) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1318945) (lf 8043555127638289121320) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 1157518572789252118) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 9002758783581515202574) (lf 6376087631) (lf 6376087631)) (node (lf 3375401) (lf 9002956957358282653738) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 7822320306140008218676) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 1157540566243360838) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 1126008766681628692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 7600833256674315042832) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856885) (lf 9372081016405773746266) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 7231871349203642138632) (lf 14027448465) (lf 14027448465)) (node (lf 1144050110474928310) (lf 9224281846451064619030) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1253401) (lf 7600770212876601507868) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 725162012908371982) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 9002893890470824935436) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 9002776811174164250662) (lf 2105597) (lf 2105597))) (node (node (lf 98967590600869) (lf 7822203208151649861676) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105505) (lf 1157562553255018518) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 909805197302775822) (lf 778329) (lf 778329)) (node (lf 3391797) (lf 9002920942854914785348) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476770955) (lf 927848735286345744) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580074636) (lf 9372026953419035902006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 1157562556744679498) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 1099009158747635732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361882121) (lf 9371765723749927010320) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 738678858701897736) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 7748542312855034740744) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936701104186) (lf 9076545771971115532324) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14698373277) (lf 7822320292945868685340) (lf 14698373277) (lf 14698373277)) (node (lf 8389107757) (lf 141296774512654) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 9076897039547911536652) (lf 14832853203) (lf 14832853203)) (node (lf 3293449) (lf 909818391442309158) (lf 3293449) (lf 3293449))) (node (node (lf 819750800968704134) (lf 9371873825534146887724) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954873085387358340) (lf 1157559255659610148) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1777825) (lf 909809593067159572) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 9224471022924181962820) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 882795696314450053) (lf 3318163) (lf 9002956974950468698186) (lf 882795696314450053)) (node (lf 12416524455) (lf 9297996778346138517550) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1157562554328760358) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 909818389160312852) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 6346364587667236257808) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 8855419052257054507084) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 7748272096877392019464) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 9224119716864478986262) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946361877) (lf 7600770210677578252312) (lf 1946361877) (lf 1946361877)) (node (lf 135802505322647) (lf 141296639574028) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 882782497342128140) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731888189) (lf 7748524313849688014884) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52228882882575) (lf 9150404802561591132190) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325111) (lf 111061479538708) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7305649321597894688782) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 9076680883258471776298) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 9224471030620763357266) (lf 40134926082057)) (node (lf 96218878664843) (lf 9298122879135705120814) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027399305) (lf 891820489163980868) (lf 14027399305) (lf 14027399305)) (node (lf 16846250187) (lf 945863679390810132) (lf 16846250187) (lf 16846250187))) (node (node (lf 25840603766799) (lf 6420178585559972954128) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 9372081009808703979598) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 6272568599774962565128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1684415537923154006) (lf 9224254824853300346902) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118208171548823) (lf 7600896311467144855576) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 1157540562351046668) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 9224110704167666089996) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578824383) (lf 9224317882944665042980) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270353) (lf 8855220874082240544808) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 909815645481811990) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 9002776797980024717326) (lf 8523603999) (lf 8523603999)) (node (lf 3506473) (lf 1125993373519151146) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 9371846809433940754486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058124478226456770) (lf 1157559257941311558) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856700463) (lf 1098989367538040852) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198697607) (lf 6862972500923845558288) (lf 113811198697607) (lf 113811198697607)) (node (lf 1523894) (lf 141296371245064) (lf 1523894) (lf 1523894)) (node (lf 16174948553) (lf 9002758780282980319240) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710125068344) (lf 9076743922658138800150) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252200188107210760) (lf 6420241642551826022428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610987) (lf 747686058359308302) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384921) (lf 9002902897670079692812) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 882796793678037030) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 9371729710346070769708) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1157518573728776228) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 9002956941965119864846) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 8781596042767016542276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624270987) (lf 927848736896958504) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 7896134307331279798330) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 1157555960211685458) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 6125057705276382412822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849055752) (lf 7822320286348798918672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437260579666835849238) (lf 765700456466169864) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327135043605) (lf 8781596009781667708936) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204713140443) (lf 7453250307880231714852) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14698373259) (lf 9372026939125384740892) (lf 14698373259) (lf 14698373259)) (node (lf 12685107357) (lf 1157559254183215118) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 747675606019375118) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211535) (lf 8781596026274342125606) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981531652230) (lf 9298122878036193493036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468220762757857351) (lf 765703206922960934) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925351) (lf 1107967979624251412) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 9076707920249398837318) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1597573) (lf 3539273) (lf 9224317901636362715206) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 9372026947921477763116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127007486189767) (lf 1157533967026012198) (lf 127007486189767) (lf 127007486189767)) (node (lf 892997) (lf 891802890870751252) (lf 892997) (lf 892997))) (node (node (lf 24740957921293) (lf 927851487487967304) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585039) (lf 9298122885732774887482) (lf 61027123585039) (lf 61027123585039)) (node (lf 936861435992506508) (lf 141303753916524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577380161132323242032) (lf 7748371183765775745046) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 97316510998665) (lf 7896134284241535614992) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577405111) (lf 1157533965012746248) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206611) (lf 1098953083654602760) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578660539) (lf 9076563786369625047076) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250970762) (lf 7527046288075924013086) (lf 119859250970762) (lf 119859250970762)) (node (lf 12684992669) (lf 141297310679060) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 1098956382188765198) (lf 14698569931) (lf 14698569931)) (node (lf 3457297) (lf 1107976775717978150) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 1126010965705195594) (lf 10134610055)) (node (lf 12416524453) (lf 9298077843139431333934) (lf 12416524453) (lf 12416524453)) (node (lf 119310502125765) (lf 909820594022334506) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712081577) (lf 1125991174495322132) (lf 16712081577) (lf 16712081577))) (node (node (lf 95118293049477) (lf 7895891089861657165840) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 8043744299713359953998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 747672307484491784) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 765694407273168918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 6420241640352802766872) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 747686058225090572) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 1098955282677137420) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975708) (lf 9224263839749136498724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671546511) (lf 7896134291938117009438) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 135250735710228) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9002749776382260445198) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 9076689890457726533674) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3277175) (lf 92918464454791) (lf 92918464454791)) (node (lf 837765199746654346) (lf 9150666020136072118318) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181424653697099) (lf 141300398391364) (lf 181424653697099) (lf 181424653697099)) (node (lf 7584194637) (lf 1126007667169984532) (lf 7584194637) (lf 7584194637))) (node (node (lf 1216014783430656015) (lf 6346436645261274316816) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686383) (lf 9150666042126304673878) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 9224047651573859532808) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 9002902903167637831702) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 9298086838244058185752) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450027) (lf 1098966829160628236) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798002144061571222) (lf 9002758782482003574796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881518900173848766) (lf 9003083054849314373668) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1351717) (lf 7822320299542938452008) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 141297311383574) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 8781532962685419290638) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 8781541999571487998020) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 9371873831031705026614) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 111061479817290) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 1098993765584617492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600842271574581174410) (lf 7895990169053459496976) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93091568025198314593222676) (lf 1157502079175065608) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157846528083) (lf 882780301003620360) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712114361) (lf 7231871364596804927524) (lf 16712114361) (lf 16712114361))) (node (node (lf 972865490711134344) (lf 7600842270470639566876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16845856939) (lf 891801246435426318) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 8781596011980690964492) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 7453376409769309945894) (lf 3449251) (lf 3449251))) (node (node (lf 161631833489447) (lf 7600977387255553949740) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463857270853) (lf 909817295487451172) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 1125977980356362254) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 1098986069003436100) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 106661890015364) (lf 3293515) (lf 1126008766681940038) (lf 106661890015364)) (node (lf 97318121824421) (lf 9297969756748374245422) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393151111) (lf 1157540564095877158) (lf 118211393151111) (lf 118211393151111)) (node (lf 565285) (lf 1071946878649925652) (lf 565285) (lf 565285))) (node (node (lf 1206988891270283277) (lf 954876383787122766) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 131403519221927) (lf 9372080998813587701818) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 1157560360137310318) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194321) (lf 9076536757075279380502) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674638256168252850316) (lf 9372080975723843518480) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292311) (lf 141296371859464) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573217476) (lf 6051171644292049518604) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144052860663316666) (lf 7748515306650433257508) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478164998020239958028) (lf 7379481342685233922078) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 141298384551956) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7305586271203111387150) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 9224471006431507546150) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 1071972167417954386) (lf 13355901063)) (node (lf 1400875) (lf 8043708253324154880046) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 141298653560874) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855912) (lf 945849385739436052) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 6346382602072256233604) (lf 6420169578360718196752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 9371909873022863589454) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 909801896485748744) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554908508340) (lf 7305793441184017317910) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 47830836387863) (lf 7379481339386699038744) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 882794047046451212) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 7748308127873434304524) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609204125884) (lf 9002920925262728740900) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14966579343) (lf 9372080983420424912926) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 747686058896179222) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 7748380186566983991310) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 9076707904856236048426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053944579064422538) (lf 9372062977818008420398) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129206509478091) (lf 1157560357318737988) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 1071965570347876372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 6420241635954756255760) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 7748371176069194350600) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 909809595349286934) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16845873339) (lf 1157562552583929868) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 7453367388276404027404) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 7231889380094826070054) (lf 1056889) (lf 1056889))) (node (node (lf 95119098552453) (lf 9372080988917983051816) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 1157559254720086038) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 8781541969884674048014) (lf 14966972575) (lf 14966972575)) (node (lf 3391789) (lf 7748542345840383574084) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7379454317793767399556) (lf 3359103) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 792728653582860428) (lf 9298122883533751631926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551710733) (lf 1098989370558283850) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485263) (lf 134148204101652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 7379517363785671557136) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 141296371138568) (lf 16443220149) (lf 16443220149)) (node (lf 119860996235458) (lf 7748524298456525225992) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827377979451) (lf 747687705345048612) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12550660253) (lf 9371765730346996776988) (lf 12550660253) (lf 12550660253)) (node (lf 4094074909) (lf 945844441963970574) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 1071933684510982156) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 9002902911963730853926) (lf 3383707) (lf 3383707))) (node (node (lf 100616656707719) (lf 7896134299634698403884) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 90170758889508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810593) (lf 765694402843820052) (lf 1810593) (lf 1810593)) (node (lf 3178821) (lf 9076870048736472842308) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11074117765) (lf 3490125) (lf 9224471024023693590598) (lf 11074117765)) (node (lf 97318121824393) (lf 9371765740242601426990) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 1157559255793827878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892519) (lf 765703198936973332) (lf 1892519) (lf 1892519))) (node (node (lf 112710479093899) (lf 1144052856904466556) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105904783) (lf 8855365009061525962828) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271330887) (lf 1157562559697469558) (lf 61029271330887) (lf 61029271330887)) (node (lf 2007157) (lf 7748380190965030502422) (lf 2007157) (lf 2007157))) (node (node (lf 679957) (lf 6420178589958019465240) (lf 679957) (lf 679957)) (node (lf 16577388695) (lf 725157614727577612) (lf 16577388695) (lf 16577388695)) (node (lf 1098999269854716100) (lf 9002650696090946486284) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224588) (lf 7379508364282998194206) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 141300398063636) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 6125057700878335901710) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 882798992701292586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 9003083080138081812562) (lf 22541666230281)) (node (lf 163831125213227) (lf 9371873826633658515502) (lf 163831125213227) (lf 163831125213227)) (node (lf 14564270277) (lf 1107978977626996778) (lf 14564270277) (lf 14564270277)) (node (lf 16846282987) (lf 1125993373518610452) (lf 16846282987) (lf 16846282987))) (node (node (lf 7527046286980775231620) (lf 9371648630159615164432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 9298239990318203011150) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 1125974681820758024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 8781532967083465801750) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 7527091320773662916632) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 909815644810723340) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 7453223273088327909388) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186634616894) (lf 8781596025174830497828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 7379481348182792060968) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 882794047717539862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 7231889366900686536718) (lf 6376087583) (lf 6376087583)) (node (lf 3408169) (lf 1071950177185398826) (lf 3408169) (lf 3408169)))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 9371864822732938641460) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 141300532609094) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 945866977925742612) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 7895981161854204739600) (lf 113811198697611) (lf 113811198697611)) (node (lf 12483739828) (lf 9372063014101892137072) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 7305658325498614562824) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 945838392368316438) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 6346436651858344083484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 1157507577135939598) (lf 1564859) (lf 1564859)) (node (lf 14564384981) (lf 7453376395475658784780) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 7305793449980110340134) (lf 2105593) (lf 2105593))) (node (node (lf 94569275629700) (lf 7895990184446622285868) (lf 94569275629700) (lf 94569275629700)) (node (lf 9445588753034933305504) (lf 747687708901818404) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 9002920913168100835342) (lf 778321) (lf 778321)) (node (lf 3424565) (lf 9076707919149887209540) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624254603) (lf 954870333587488792) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 9372062982216054931510) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 115459526328402) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143362735) (lf 1108016358136594452) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 82208726765350394861289480) (lf 7896044212248988041232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 1157515273314795528) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 909801898767892488) (lf 46734814781461) (lf 46734814781461)) (node (lf 1702428837122097210) (lf 9224119724561060380708) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12550660235) (lf 7600977378459460927516) (lf 12550660235) (lf 12550660235)) (node (lf 8389107741) (lf 1071945231530573838) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 9224470992137856385036) (lf 14832853195) (lf 14832853195)) (node (lf 3326217) (lf 8781559997477323096102) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981531660455) (lf 9371900847131911159852) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 954875284410613892) (lf 1157560355171254308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105553) (lf 82470620020756) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 7748542346939895201862) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9597689991) (lf 3408225) (lf 9224317903835385970762) (lf 9597689991)) (node (lf 11342766217) (lf 9371783754641110941742) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 882798996258062378) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 945847186716147732) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 6420151563962208682000) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 9298140910026889052236) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 639585921125171208) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131093) (lf 7231889371298733047830) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139004497941) (lf 7895918115857467949080) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 725162012774154252) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 909804095509004300) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 891802893421166628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10551960966121102950414) (lf 9371765731446508404766) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819325103) (lf 115459526115348) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 7453223274187839537166) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 9224254835848416624682) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972293469110281) (lf 3506545) (lf 1099009158747635820) (lf 1188972293469110281)) (node (lf 129204361732267) (lf 9371909855430677545006) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 1157533969039278148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 107759387836436) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 7379409277394614468624) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 9372026969911710318676) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 7231799291609604079624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1684415537923153974) (lf 7453376400973216923670) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879239) (lf 7822320290746845429784) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622825) (lf 88520082161676) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 7231871351402665394188) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310388927) (lf 1071946878650515492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319071) (lf 9371729708147047514152) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 1157536164975558678) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 7305793436785970806798) (lf 14967070935) (lf 14967070935)) (node (lf 3522857) (lf 9076897056040585953322) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187435657) (lf 3244411) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 7822338321638029361206) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 1157560357452955718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438094895) (lf 1107996566926999572) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198828687) (lf 7379481334988652527632) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 93469293944874) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 7748398197666958622728) (lf 14027399313) (lf 14027399313)) (node (lf 16712130805) (lf 9224317875248083648534) (lf 16712130805) (lf 16712130805))) (node (node (lf 84628054252200188107194376) (lf 7379472334386467536924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 1157516373229092878) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 7748542315054057996300) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 8781532975879558823974) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 7896017206044386557996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 882795697723179044) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 9076743918260092289038) (lf 1827037) (lf 1827037)) (node (lf 3473723) (lf 9002956971651933814852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1400971) (lf 954870334661230632) (lf 1400971) (lf 1400971)) (node (lf 61026049810471) (lf 8043708259921224646714) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1157560358258262098) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762365821102) (lf 6272631657866327261206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 79724190736521) (lf 7896107262643771342864) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544570728470) (lf 1157518571849728008) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 102762974726248130400518164) (lf 9002956938666584981512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067163867) (lf 7748398213060121411620) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 102265185861770) (lf 9372080982320913285148) (lf 102265185861770) (lf 102265185861770)) (node (lf 16980091067) (lf 1107974028549603342) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 882783596853755918) (lf 14967070931) (lf 14967070931)) (node (lf 3244303) (lf 9002956955159259398182) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 179225630408775) (lf 1157518573862993958) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892547) (lf 1125982378402168852) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 945864780647383110) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1138823) (lf 3162443) (lf 1071965570348187718) (lf 1138823)) (node (lf 10920688686960707141640) (lf 9372080991117006307372) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 113812943986823) (lf 909818394999078950) (lf 113812943986823) (lf 113812943986823)) (node (lf 892965) (lf 909817289648668692) (lf 892965) (lf 892965))) (node (node (lf 42333143965709) (lf 927853686511222860) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510375) (lf 9371909862027747311674) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989769868) (lf 141304022384748) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111225898279995991998988336) (lf 738672809508896790) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697043081) (lf 9150512881256066826256) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 909815644542287880) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 9003083039456151584776) (lf 134704470319301) (lf 134704470319301)) (node (lf 138004481663163) (lf 9224137738959569895460) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1286173) (lf 7600833264370896437278) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 90170758299668) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 1125977980355641358) (lf 16846119123) (lf 16846119123)) (node (lf 3490065) (lf 1125991174495895590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 9003083075740035301450) (lf 11208351879)) (node (lf 11342749833) (lf 9371864819434403758126) (lf 11342749833) (lf 11342749833)) (node (lf 13490512069) (lf 1157536166317735978) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 882798990016725012) (lf 16174882985) (lf 16174882985))) (node (node (lf 112710479093893) (lf 9371630615761105649680) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651726) (lf 8855401038958056620110) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 765686706262409224) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555110105300) (lf 8781415873493153955862) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 2080579607) (lf 7527046284777389129752) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1157516373094875148) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 1125976880844013580) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975676) (lf 7748542328248197529636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819095703) (lf 9150512888952648220702) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 141303753916436) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9076536752677232869390) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 7748542331546732412970) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3309943) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944579064430763) (lf 9298239972726016966702) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181425459003467) (lf 1071964474259128388) (lf 181425459003467) (lf 181425459003467)) (node (lf 7584194605) (lf 909835981346619412) (lf 7584194605) (lf 7584194605))) (node (node (lf 1216014783430770703) (lf 6420223621556246741008) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686313) (lf 9298239994716249522262) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 6125057697579801018376) (lf 7583965257) (lf 7583965257)) (node (lf 140204310323383) (lf 9076689879462610255894) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 9371873814539030609944) (lf 118209782145159) (lf 118209782145159)) (node (lf 1414197357364871227) (lf 1157559254048997388) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9076770979996205891734) (lf 7305676342096147333132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105473) (lf 9224443983734231646244) (lf 2105473) (lf 2105473))) (node (node (lf 3020234789) (lf 9371864816135868874792) (lf 3020234789) (lf 3020234789)) (node (lf 2105533) (lf 1071945232067444758) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 9002893891570336563214) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 9002902928456405270596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 9371900852629469298742) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162635) (lf 141300801044554) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090831) (lf 1108000964973576212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581174406) (lf 9297942718657935556624) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622757) (lf 725157614459142152) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 9002893888271801679880) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812229816) (lf 7305658340891777351716) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 7895990175650529263644) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 1157533965415399438) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9002956940865608237068) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 7748524314949199642662) (lf 3482023) (lf 3482023))) (node (node (lf 161631833538599) (lf 8043699245025388494892) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747322053) (lf 1157536165915082788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 9003083042754686468110) (lf 1810649) (lf 1810649)) (node (lf 3506497) (lf 1107993268392394820) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 9463472261) (lf 3342667) (lf 9003083073541012045894) (lf 9463472261)) (node (lf 101716168335525) (lf 7600878309163263246382) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007486173319) (lf 141298385125414) (lf 127007486173319) (lf 127007486173319)) (node (lf 1958119) (lf 1098968476816801812) (lf 1958119) (lf 1958119))) (node (node (lf 1207006484530069517) (lf 963883583041880142) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 105015105904807) (lf 9371864833728054919240) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556295) (lf 1157562559160598638) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194289) (lf 9224110709665224228886) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252850312) (lf 6346382606463792283672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 1071945231127920648) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 7231763265011608305676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034554964132026) (lf 882795694166409252) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85837127663781805736230924) (lf 7600842271570151194654) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 93469293232148) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 7748308128972945932302) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 7305793452179133595690) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3309935) (lf 1098993765584830546) (lf 13356032135)) (node (lf 32438747504683) (lf 8855364992568851546158) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512009) (lf 1071950180607967274) (lf 13490512009) (lf 13490512009)) (node (lf 131956832010408) (lf 93465736462356) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7526974222789667537028) (lf 7379400270195359711248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 9298140911126400680014) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 945830694041583624) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982617780) (lf 7453367393773962166294) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447000599) (lf 7600842268271616311320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 1157532865769537548) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 675616917167456268) (lf 135804653068499) (lf 135804653068499)) (node (lf 2089087) (lf 9076707901557701165092) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 6420241649148895789096) (lf 105014031999119) (lf 105014031999119)) (node (lf 9371806279240076607646) (lf 1157516373765963798) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 747675610717143054) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 9224281857446180896810) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84122371432581) (lf 3424633) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 909835987185123398) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389500973) (lf 1098987168514752532) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 7379472327789397770256) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686377) (lf 9298239996915272777818) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9076536749378697986056) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 8781559988681230073878) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 963870386017198214) (lf 7379409283991684235292) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107371) (lf 88520215658510) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 7748515293456293724172) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 7748398214159633039398) (lf 1056881) (lf 1056881))) (node (node (lf 99517145063557) (lf 7527055302971760164908) (lf 99517145063557) (lf 99517145063557)) (node (lf 1450145) (lf 1157560354231730198) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 9002902898769591320590) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 909834884116725828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580123788) (lf 9371909859828724056118) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928551661581) (lf 1157559258209747018) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 135247849947156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854093) (lf 7896026197850478526480) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443154597) (lf 725162012505718792) (lf 16443154597) (lf 16443154597)) (node (lf 119861130453186) (lf 891787500258377736) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727731871803) (lf 8781397866791225835556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698143901) (lf 7896044218846057807900) (lf 14698143901) (lf 14698143901)) (node (lf 8389107765) (lf 1157540562485264398) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 1098955282677858316) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 9224263840848648126502) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 8855364991469339918380) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965122) (lf 141298250907684) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777873) (lf 882787994900283412) (lf 1777873) (lf 1777873)) (node (lf 3195205) (lf 9224444001326417690692) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221601413) (lf 3293523) (lf 945866979670638666) (lf 13221601413)) (node (lf 11879653543) (lf 7600896323561772761134) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1107976778603741222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 882796790993436692) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 5756068777307456864272) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 9298086866831360507980) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 639585915219591176) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389599349) (lf 747680008763654166) (lf 8389599349) (lf 8389599349))) (node (node (lf 679959) (lf 7379409281792660979736) (lf 679959) (lf 679959)) (node (lf 105015642742935) (lf 1157503178955145228) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 675616911396077580) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 9224254832549881741348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 7527091324072197799966) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 108862456250388) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 6272631653468280750094) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 8781532978078582079530) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 9076870056433054236754) (lf 40133852274697)) (node (lf 163831125229611) (lf 8855401021365870575662) (lf 163831125229611) (lf 163831125229611)) (node (lf 119310502109321) (lf 1157560355573907498) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 891820483057057812) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582788) (lf 6198817656675055681552) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 9372026966613175435342) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 6051207670890045292552) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440148023) (lf 9002893895968383074326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421443301511) (lf 7896026202248525037592) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 1157536164304470028) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 7748371178268217606156) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186097745982) (lf 9002956954059747770404) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 7600842277067709333544) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 891801246972297238) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7748398200965493506062) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1098971775352274986) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 9372026952319524274228) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 1071965573770756166) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574799) (lf 111057922768916) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96217938911367) (lf 9371720687753653223440) (lf 96217938911367) (lf 96217938911367)) (node (lf 1491124) (lf 9372081028500401651824) (lf 1491124) (lf 1491124)) (node (lf 16174948557) (lf 7748380183268449107976) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 8781596017478249103382) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759285257) (lf 6420223628153316507676) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845889723) (lf 738678859104550926) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 7748524300655548481548) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 7453367402570055188518) (lf 2105585) (lf 2105585))) (node (node (lf 98967322140804) (lf 8855220876281263800364) (lf 98967322140804) (lf 98967322140804)) (node (lf 1614019) (lf 1157516374705487908) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 945833994321805326) (lf 761937) (lf 761937)) (node (lf 3359031) (lf 9224281871739832057924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171595) (lf 954870333855924252) (lf 1171595) (lf 1171595)) (node (lf 26941189349415) (lf 9372080996614564446262) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849541) (lf 141301337915474) (lf 121509793849541) (lf 121509793849541)) (node (lf 9372026984762366017742) (lf 1108019656671526932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82209907429036952849072140) (lf 7527172381168909221904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 747686057956655112) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9224281838754483224584) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702429936633724986) (lf 7231889378995314442276) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14698143883) (lf 9371864809538799108124) (lf 14698143883) (lf 14698143883)) (node (lf 12685107381) (lf 1157555955648282638) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 675618010907705358) (lf 16846135515) (lf 16846135515)) (node (lf 3178765) (lf 9002920926362240368678) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583082487942) (lf 8855401020266358947884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 1125990077601628196) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 1071939182068416532) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 909835983628353606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 10134560903) (lf 3440993) (lf 1071967769371443274) (lf 10134560903)) (node (lf 97318121808009) (lf 7600959373956556062766) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101460473106039095304) (lf 1157532867782803498) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781927) (lf 91266713174036) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 7379382255796850196496) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 9372026965513663807564) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 9002650693891923230728) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131061) (lf 7305676347593705472022) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190542357) (lf 6346436649659320827928) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1157507577001721868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 945832893064839180) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792886373586534460) (lf 8781541981979301953572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549654) (lf 7600959365160463040542) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325087) (lf 10805411860) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 7748371179367729233934) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 7748524317148222898218) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989885655154697) (lf 3539313) (lf 1108019656671527020) (lf 1188989885655154697)) (node (lf 102815948431499) (lf 9150566940944269787182) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 909834887673495620) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1071964470836232212) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 7526983229984559317008) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 9372081013107238862932) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 7748308125674411048968) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 7748524306153106620438) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782161559) (lf 7896107267041817853976) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 141296640294924) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 7748380185467472363532) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 1098968476817391652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319069) (lf 7379508369780556333096) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 945844442500841494) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 7453367389375915655182) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 7453376426261984362564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261177481) (lf 3277179) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 9371864823832450269238) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 1157562556476244038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1648386740367253582) (lf 1126010965704917012) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 6420178585566483398790) (lf 7527055287578597376016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 17247862817) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 765686710691774472) (lf 16174948497) (lf 16174948497)) (node (lf 16712130777) (lf 1098960780235997206) (lf 16712130777) (lf 16712130777))) (node (node (lf 119307280507017) (lf 9371720694350722990108) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532075) (lf 765700456868823054) (lf 1532075) (lf 1532075)) (node (lf 16711885013) (lf 909804097791148044) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 1324087980348211239) (lf 7896026213243641315372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 1157532867380150308) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 9224317870850037137422) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 9076743947946906239044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1663115) (lf 927848737299611694) (lf 1663115) (lf 1663115)) (node (lf 61026049810447) (lf 9298086856935755857978) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 1157562557281550418) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762097385646) (lf 7231862349700968775702) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 97316511015053) (lf 7600977371862391160848) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 882794046778015752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 9076743914961557405704) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067163835) (lf 765702103854563364) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 119857371906186) (lf 6346436652957855711262) (lf 119857371906186) (lf 119857371906186)) (node (lf 12685058221) (lf 1157560353694859278) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 945833992576466958) (lf 14967070923) (lf 14967070923)) (node (lf 3293455) (lf 9224317884044176670758) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663461) (lf 8855419034664868462636) (lf 26940786663461) (lf 26940786663461)) (node (lf 179226167279687) (lf 882796797234806822) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925315) (lf 747687700647411732) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 8781596043866528170054) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p37593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1e690a30022299c0b5811f127145ce6198b470ea20f441e3917517e528565a387510bea0f4c1e883c7142a01f403b8621021a45cc0fc88f30422021413489e0a2eb09a412989e0942b30543a883d1077e01f403b8c3316f60a8413d8a14a2e72dec3a885f507a60f44589810f01da23ca8b8c36305b545be6168c8104fa303a8b3cc5f091e323a8aec07703091d7e6338c8122ba1d7c8b3516d8c2e19da8b3d16718ed45a61b1817ca2cf04545d050c9834a05fa83dc7550ea2185c3654a5d80e200323afc7570ea21d7c000860f0cfe2974607829d16e6124462a9163178a044c5d04a5d80021d5c3aa87530bea17c41e883cd077e076c316862b00b208ac00c8015039e311421e8ba1167e1aa483d916308d6320c8518c85063e2f1427d82f914b921663d3876f90b21dba49bc0030bd60f4c1e3817f0ff702640ca475f87ba1d5c3a883d1077e1d7c2fd86170c36186433e8c850542457c62a8c0f07a20f341e383bf004a00740678bc5161a1f5449b475f87ba1d5c3aa875107a20f341e383bf0cfe459c5e2916922d631542488b73004e00740678c0f161a1f5449b8c850d961b3428b82f703ce1ebc3af87fb07fe106c20e83f1188924de2f885e3079a0efc358852105f2152418f893703ce23bc01b87b18f6243241ff516b87a20efc0178029054145a63ab87510cfe30b41ee83d1078e0efc8b48c55082a003403b82a100e22cfc137916b046e08cc1a0825317de0b6c0f481d4a2d7106c1ee87bf0f8e1d643af87ed101a109c622846b088e0f942b584f109d945a61ee849122be2dca8b3c3dd22ca00348b18c55092201dc5b9516587a20efc01580250541458e29a9156a2c300b48ab515f80ee00328aec7570ea2319c64086390cee19f430c829722b731542488b72a2b30b1c0e5822a8e9b1d342a685b10bb5455e1ec8418a29313548a451378bc61d4489b5155899e003489c83d70879454e03880b0a2a3213c36c514f837e0dec1cd83d4a29b02fc05e8914a2970afc137514987ce10f28a3c55d0a1d439e13d90e6933f0f5c26785bf2276267c2fc844b0aba0fd2597cb2d165e0f528a2c5e30bca0f528a1c3e70b4a120a89dc59d0b3e0fd25c4cb89170e0f5250fc44b0969246e48d80bb125d267e267913b0bf126364cf80bf017a26324cfc99f0176287a8a0c61503f544fe1eb83f2a21b4434366513d87ae0fd289dc425096944e61ec8407001944de25a84bb0c6e19e289ac217063d44ce03880aca263219c3e648238ed2208c2ed481586e61f462cb865304b611c43e88825102921b6437886ca25f0eec1db863d04dd44b61ab830b05b544ae163837f039644a65918b2107a9449e163837f039609a25fbcbf717f20f523eac1c1222617c41ea479b831e0b943cd88510fa9449631e8600a2471884300512186fe0b1c1ea41638382058a88fcb8b171a0f5288ecbfb17fa0f5288dc6150c01446671786031c65445e232844497232e3c5c883d4a11b11148468234a22b0c2c1ea5113838205a2888c4911f811dee3bd885b1011443e1eb8600a21b17f430f861d00620032430c81b10c1442e063877d0fed442630c8600a20f18fc30051058c721802881c63921fd440606387ab0efb210c3be50ff8c2e180287ec63d21f70d8412650f98c6a180287bc60f0e721b4a208c3d9082143d63a7868921e70ed441c883b0fc943c6433883490bb210c42e50ef87ae109c20850eda11a111a875c7c1046543a68378232a1cf41bc86c4ab58eae1d4c3a88abb0cb22ad2872c27d05062d82871c7570ea61d445278a490c92289a870c3d1077e18dc31f82a2a1bf17d42f5801f001a004c0078488a1bb0f441e38019002e09ca861d0c307f9436e40d87faa1b309ec11b50d780de42a286ac2370ec31d843e450d3889243468468236a19f41f41fe50cd8ec21ec2865c7b1080243263b087fca18f216c3bd50c58eae1d54315862d083607f41fe81e321871fec40d87aea183183c3155055a0aa0ff285fc1fd03c942f63078600a17718d485cc7570ea2183c33b480b9086202a85bc3db002e11e41fa50b597b6181c61650b39036205a858c4270c5542be13e8232a15b0a0c0f350ab991a123c62e50a9802e0032853c121174542963ab87550bea17c4309843d0c65428e2f885eb00321452850c61309651e9642c87a48eef21643bb509f808e043a84ec0fd003a01bc0715079a12241e284dc6b91499426635b8ab8a12f180c62d50958c0631ba849c06f211142463aa875305de1aa283ad08b089141ce3ab875320ea41ca847c3dd0c0142363e3908b90362032844c0290019421e16986cca10b180c6195083891e4206224907f880241f63fa8808a0f71d543a885330d9541e63018c8aa0ef1d5c3aa906103c541d63ab87530c9a194c523507393b219244eb4c918c063242838c27d208a41be3e0875b0f52078a836c025001941ae0379069803a0032833c06f001941962fd87570eaa0f441e686050c0e2f7c315862d087208aa831d04d046d41860fe862c8feb216c3fa47c390861f0a3aec1e70eba1eaa82fc7550ea6282c518869b1465417636583150a85416e2ff90598a6a13ba82bc64d0ca62b3a82ac41b0c55414e13e9051a08a413e0f3904d8f82412e42d87a8a093123c2005047979209f45d9504584fa08da821c61f0d99410663d827d1819) (ReplayFast.packedGroup 6 0x1d5c3aa87530ea21d1c2f885eb14ee29cc53a847114b6131c2a885930b1e1d644f082b70c961a2c41b87650ffe08fc3f68420847f20440418751047e24e42388a5b0bea0f4c1e88033006e044447948118ea21d5c539847114b6131c3aa8a750ea629dc3ac89e10c961d1c15b868b106a1d8c3e6858f19061a6c5288373079a0f1c12d81c505e91d663a8858f0eaa29d4238875314ee0f341e387590d36294417a87ef8eae1d540e586328fdb0f7c28a47598ea21d5453a823f12720cac2c7875714e611c452d8551098e1d4c53b87470bea17ac64186db0c92214c52f876710021fb4210875907be12223f6c751047e24e42388a5b006600dc8b988f2847f1fb42c7859308e21d4444185f10bd60f441e3851521ba1a1416d83f1012e08fc13747ed8b1e164c3a8875714e61d5453a875314ee17c42f583d3079a0f1c4f0864b19061a6c528851505ea05ac0098771844e07522c7c7510eae29cc3aa8a7508e2296c2a884c70ea629dc44187470be20f4c1e686950ee2278415b864b06e61a2c41a88370ec61d94432884f0e3e1b6c2cd858f0b2e0cac4b68a7114be24e40b5816702e2437a3b8c7550ea61d5c238862b0d52185431986950ea2220c1e883cd078e45640e5803304d609cc039800f0eb21a1449c475981061d443ab8a730eaa29d42388a5b0aa2131c3a3832b0db6213c3b2875903721e0c4b6809f11e60af407d475981061d443ab8a730eaa29d42388a5b0aa21d4c53b87472306461432488f30146297a342d17b0019164e3a8875514ea11c43a98a771106299c34c859307e6005c3ad8a148b271d4c3a88a770eaa29d453386990eae29cc2388a5b0bea17ac1e683c70b26297c24480830eb6320c32589e1014602ac479896d23260ca419287ed1385164e32483e1188911c63a8875514ea1d5c539875314ee164c52f86490eb21dc41ef87510eae29cc2c98a5f09861d4c53b86490b2e1d5453a8747079a0f1c342808308e2204440987630ece20d4434868b07660adc15d871f13c2270c34a869b0fdb29440e582f48d0b1d442c98a5f0d0a00cc2fa83d307a204448c788f28ee31a1401985f10bea10f43b887510eae29cc3a98a770b26297c32485eb07a60f345d0816b0a1a24e40aa8bc50a6a053a3b8c7510eae29cc3a98a770b26297c32486850066178c1e983d1079a0f1c1df8029005a10240d887d5178a29bc4ce812d1271164e34280330eae1d542c9877107ce45d23b8c7510eae29cc2c989c30d0a00cc3a98a770be20f4c1e687710c9646044f047718ea61d4453b875514ea1d6653386990eb6320a2c9c593232a320c3ac875b8eaa1d4c35347598b26188c0fe84650d0a00cc20d8751110617d42f885eb07a60f3427883e72292311424083e50fda1fbc3ac875b0f4e1dc45328ba102d6143449c81550c022f14226916294cb1a1420d8751005200bc203804116e6303c53280bf03bd46563a8875514ea1d4c53b85f10bd61a5434c8a6722ff0f9c28a45938d0a00cc3a8875714e61d4c53b85f50be217ac325919b13c245cc47985930912020c055896d2326299c8bf9195230945fe34280330ea21d5453a85f107a60f342a9917ea30b1d4c3a88a7706ea166c0dd875514ea1d1c8c251938ea61d4453b83750b3606ec3aa8a750e8e1a642a791858db6467442645938ea21d5c539875314ee192c4f0919b0d0a00cc3aa8a750e8e17c42f583d3079a0f1c1ef83e714ce1a642a785930db621343b1881909fa05ac49c811f2309463e3a8875714e61d4c53b8649167e021c8bc896ca31701fc00646858ea21d5c539875314ee17d42f586850c9619244f08a5f2336464c8c784890106028c05588f312da06ec15e859b06ea462c3c0919d8ec61e640c6519b8ea21d5453a85f107a60f34195919b22fd466604b800ca3271d443aa8a7514ce1d4c53b869923261a9c58951938ea21d5453a8a670a9e1d4c53b86990e8e1b6c42787650f061d5c53986850c92297c32589e10bea17ac8c9918b087212228c5c083014623cc0dd918a8d0b1d443aa8a750eae29cc3a98a770e8e2c34217843923261a1441b8765109e466c8cc8a670d32153c36d51998ea21d5453a8b0d233610bc21c875714e6464c34288370eca1edc62291990aa624e403089c30c1a082a8cdc3290656270c0308938a3332c3421784390ea21d5c53991930d0a20dc3b2884f0eaa29d43a385f10bd6465e36d91958d2a1452342c7510eae29cc3a385f50bd6178c3458685098612fc265865514be2994479848901fa12ea8c9c2bb057a270c02f88f2a32317c41e983cd02d5463e3a8875714e61d4c53b83e714be192421c8b0ca31b0af48c5c4cb01f5462615e84cb0d15461e1b7871ea30b25b40558194a3070dd42cd86db0e3e21344338864a30345cc479803522ff05ac49c51738bea0f4c1e89172a2eb42943165173814604423f8c81b0fe131be02c800c96f7166c1ba818c8cff30b459f825317dd19f633f85fb0cf928563a883c70bd60f4c0ca896d110617d42f18ba322fa45cc8ba917f142a003462d807700fe2dec25a8c6f092229928bfcba30ea20f1c2f583d3032a25b48bd811b127145f61af82daa2f717c41e983cd02ce007c0b551798bd60f4c1e38194942b1d4444185eb07a60f341e38ba3032a25b450a800d22ea0bd48b9917786be0b528bac7510be2)) (q (ReplayFast.packedGroup 6 0x21be43787d694cb17c41e983cd001e05aa52fc3d3079a17c40b34a5b8bea17ac03f848294ab14745644a2790aa20943c94a1585661a2a4f5cc05184609f462c49c79626107462549a380f625b24bbc7570ea2186c14e867892db009c006418f86ea063a4a0c69b230d24e6315804d0c5904de2f885e307a60f341df8137222600740d841a18eda1e740d049039066222e437879c8d3b1d4c3a88c830eaa2b6434e8abe90d30574479818e9083216c42047cf8f9e194a408c81118890246048800c8f6b315463b851b1909194e3ab87530ea2194c3da8ad690af020413748118c1a2fba3ffc11112151f3e408800c8f9b31342348c708f971d543a9875115b21adc56647b58c9a281a3cdca4f0cb62aea329c7570ea2194a3c0c3d1079a0f1c1df802100561f523b5c7570eaa18ca329c6490ca6281238ec7570eaa17d42f883d1079a08ac21e86150c55174634d90a685c31b6c3e98867109906763ab8751153e1d4c551864303390ade21c83f0847b1d5c3aa8615043a18b20cec19d048208f43a8888b14b90a160aa8ba0833b0adc0ce802b004e0b820cecb0d033a2fbc3a883d1079a0a12170c7570ea22a7c2fa83d107a6043c48182bd0e8e132c34588390ece20843f288370eca213c5b98adf0eaa2a843a98aa30bc60f341e383bf178a1f540d889411346154c195819b03321b6c2ed871d07690ade003823d033a1d4444587550ea617c42f183d3077e008c00f801d12da2f140d88c8313461aa43538685128204ac096823f15320b4c2a184e70309090611e819d0eae1d4454f875315460f1c1e8827313d6090448187ff22f225da142c22b181e080c4e34241833a1d5c3a88a9f0ea62a8c1e383d104e627ac325867f047a222c2fa83d30222043403c9068847b06743a8875315461d5c54f87550bd60f4c1e883c7047a090413989eb0c962cfc586819512ee0214481805100a618ca120c23d033a1d543a88aa10ea62a8c3ab8a9f0e8e17c41e983cd0106003c4b68b0d15b605ac325894113d6154c195809b0db6240c42b82bd099603ec3b58788847b06743aa875115421d4c5518757153e1d1c2f883d3079a0f1c01982e102d625042a9832b047a240c04d809913d625dc3258ba12306047434a8938847b1d543a88aa107a60f3401985f105c205ac4a0832b0aa606e400b808307a2067414289c7045618543a98aa30eae2a7c15e84cb056e27ac052897706ea08f452a858f0d3604745d1423d878e0f440ce826b0ea2222c3aa8aa10e8e0f3417a86950db61804427823d04821d945138a790fc60e341da42b78e8e192c15b860d18890b8601983cd07a206743a88285138e08ac00180010ea62a8c3ab8a9f0bea0f4c1e38273022227ac481864b0cfe2cfc04280ed12ee2dcc148824502da037a142c0330ea217d42f883d307a20f341428111142a240a142c75503fa00cc3ab801722e906761428015033a07543a8819d050a1d543a98aa30eae2a7c1e883bf04c6270c316860f0546289c321916e833b0a1404181c50ea21d54550875315461d5c54f8747033a2a3c2a884c7056e27ac0e58a550d360dbc19286db05c2213215bc2b70c960dcc12d868b21e21f320cec285010607143a8875315461d5c54f819d0066017c48181bb057a132c07d87810ec61f342e88a55039627ac325837304b517463a8819d00c225043aa8aa10ea62a8c34d8a5a833b0a1400a875111161d54550875315461d5c54f85f50be20f4c1e883cd033a1a6c52a81cb13d6192c586816b174225040388155016200345e28025021d06761428015010607143aa875115421d4c55185f50be20f4c1e883cd14be240c087806f033a25dc05a859b06ea072c52a83250ba204743da45d1836e1e6a0cec5f507a20f4c08780b9050a020c0e287510ea62a8c3ab8a9f0e8e17c41e6809f13d60adc325837315be2c3412d87cb0f9e1db43b3879d10d205ac5d0871f128205542e88bc5033a06944d14a5f850a00540758a5f0396454a52fc7510be20f4c1e68a550f6a296e3aa875115420c943a98aa306de07142a98a5b05c31d8c3e982e094b71d543a88aa1064a29463a389e1909a1b6a4cec5f507a60f4402f8110850b1d442f583d3078e0a144ce819512ed0a163a8875515421d4c55186970eae1d54316860f0ea22a844e383290c66270c0e287510ea62a8c1e385eb07a606544bb83750b3606dc2f883cd13c2240c1428033142b00d43dac16b12810a163ab8751153e132c15d875315461d1c1e883bf04161ed43db87630eca21943c187e3106e1c7c07c83b50d1202e414282a921c527863ab8751153e0aec3aa8aa10e8e17d41e983d1022200cc02e820b12821ee42a9876710a61b6a4cec751133a29543a98aa30eae2a7c2fa83d307a2072c0e7822713d604443ff890293871d5c3aa8615042618b24cec7550ea22a843a98aa30d3626748488c82933b1d443a98aa30eae190c54f496d8eaa1d44550875315460f341e386950d3624e617a8a5491e71e64433878c91071d9c41c4835879a0f1c34a82f490270f441e3881303a2003c13948138bea0f4c1e883c7001a20440e580670122043403c826e90230f441e3827300e609aa3ffc187049e192c04280b7167d1fb63ab875517e6089c31947598eaa1d4423845938db61084429883b1001163e3aa87530d5111c630886cc847f) (q (ReplayFast.packedGroup 6 0x25243ce85d30a9a15445648a9114be04ec09f89ab047e0e4c1da81a30172043448587b90eae1d442f883cd07620ae407789cb034601844d5813b22251ee63a887570eaa2b543ce85511522153456485d30f1a12544a483250fc21e7c3a98ad706ea06dc0668747163e04ec09f89ab047e0e4c1da81a3057203c44e5806115c91e763a887570eaa2b54192875315ae1a6c528476d8e8e1b6a24ac325036e154c08e815881eb1d543a8861f06261b32066c0f5019a29ba102c2050f2220ec3dc436b837221a217dc7550ea6141c35340f58ea21d543ab8ad514e2252400a801701ea1a5419585530e8e1e7436d884f0eca1f8c425876d0fae163c3f289ab092a076c1b5823f02560e4c17d40f58ea61d443ab8ad70eaa2b542f885eb079a0f1c07a47e580e203343a887571126003400b801514e225243a98ad70eaa2b542f885eb079a0f1c07a858f0d2a1d443aa875715aa29c44a4832b0aa61d1c3ce86db109a213c3b187650f321f8c1b582db0ea21d5c53889490372020c3a98ad702da2dec4bd436b892a1d443aa875715aa29c44a4832b03721d4c56b874705a607a45458a4906d60e341da82b1055a242c04d8a048f3b005c00787570eaa45d23c2c9c718b5125606687570ea2224c24a8a5c8ecf1d8c4f045d1879a0f1c17a44958eae1d542fa85f107a20f3400a800f002e08ac3b5843d06e7184c31640f58a2a0bd455e85d114ad03363a887571126001c07a836f0052009401380cf01a2292455b867d019a2ee45d78bc9208e123c5de863f0492028c22f40cd8ea21d5c07a8a7112920dbc06689ab01a22adc2dc80cf14920e5c0148027004a02e43aa8ad50656154c0dc8747151e1ac41b986d886df1d543ab85f507a60f440878047008a18ca07ac7510eae1d541e883bf12160dbc07a8033003a007c0118021009a2a4426484951492430415444958ea21d5c2f183bf07a606c44d5875515aa29c44a4832b0aa606e40418747056202ec07d8b550f062a3c3b286b122a10b863ab87510bea44dc33e40f58ea21d5c4858a7112921edc07a8a91006e0b8424a85978eae1d54860449595d22c143ab87510bea178c25d8b11092e2ada170c7570eaa00940138af1151e184431540f586de1d443ab890b0eaa2b5453889490656154c0dc875315ae1d1c1e684950172009401380f5156e13042cb8a4901ae26ac2dc82e107620ad4502915914ae1a6c36d83738342212a170c7510eaa1d5c56a8a7112920cac2a981b901061d1c1e683bf01ee1e0c1b9876507260b822cbc7510eaa1d5c56a8a7112920cac2a981b901061d1c1e683bf056203dc3c183730eca0e44170c84f047e1b64358831e81eb125401380b906de1d443ab8a711292242c3db82e10eaa2b5419585530372020c3a98ad70e8e17c406c80db135629241cb82b106e603dc07a85d5098a05540ce81a322921e7455e876d0d32212c36d43738ea21d543ab8ad50656154c0dc875315ae1d1c1e687830f0a1d943b3884f0fca1b6c1da869b06e6295c8ac8a04892b1d443ab8a711292242c1b787b70be217d421e8623000e00042f183d1079a0efc5398495096a44dc23c81eb054202c4131822a892b0dbc3a8875712161d5456a8a711292154c0dc80830ea62b5c3a38ab71532292433e80bf05622ddc5b380f7092a123c3c28b6b0ece11e4410819d0b2e176a54cc7570ea20f441df81eb05420aa453cc6390ced1ede00380010eae1d443aa85e307a60efc0168029036226ac3098a790c562b2489c812d156e02f45aa436f8ea21d5c4858007000229c44a481b90106272c01a82b906de1dac3db87650f0603ec07a84c101722adc89c8a728f6f0ae401a87510eaa1d5c56a832b0aa606e43a3878f0f6e213c0ad81250ed2082436c81db0d622a3a3b4c00700021d5c3a885e307a60efc89c8029156e2ba40d880bd13550dbe3a887571216272c15c8a71129200d43aa8ad50656154c0dc80830e8e007400f802300421da407d87830eca1e3c427836f02b51da63a887570eaa17d42f184c1156e12ec172c60f0c590b863a887571216001c000875515aa29c44a4832b0aa606e43a382e105ca131426084c9033a2adc54891391532272c01a815d15da1e4c00f80210ed12a6600087570ea2001c89c875315ae1d5456a85f1009a452455e86990d4e2e8a170c7510eaa1d5c56a8a7112920cac2a981b90e8e0ac415c82b51492272c50281eb05c205745768793003e008c3b4c769170a21541b7ca8f0d621b62172c7510eae242c00380010eaa2b5453889490656154c041875315ae17c42f583d1079a2a640198037006a2a444e58a9f04560b8405882e50d2a1a648bf8abc85cb42445d142e180660f341e887510eae00d44e58a9f045607143aa8ad50656154c3a98ad70e8e0dbc8ac8a570d360b841724a9f8eae1d442f183d3077e009c01581eb16a206c452480bb13550dbe3a987510eae2b5c1e6837506de0dac4bd8a57151645640b6802703d626ac5a880bb14912a660dc815d01f61e3c4288782951f1d5c3a885f10bc60f341df8549063e2b24097823e94f31d5c3a885f507a60f44206802308122adc0878a91121600dc05e8ae894eb10243154a738ea21d5c2fa83d107a6043c48585f10bc6130426484c5156e2a440ce84b508f210f2538d17b14ca29be3ab875111262972533c27f1825) (ReplayFast.packedGroup 6 0x224c2f885e307a60f341df8013001a007401181b10a8626ac564812d034504de3ab8751027a04dc55e413d8ea21d543ab8ad507a20efc1e383cd01de04943ea89490656154c3a98ad70e8e1a643b38176826f1d443ab83d1077e0f1c1e680ef024a1f544a485f507a60334088890b01e62b442c2807f112617c42f1813d001a0ac4171803513961edc3118543026e2b2409689aa85c71d443ab85f507a20f4c0668111121603bc09285f115ca1da4043914904810ac63a8875707a20efc1e383cd024a1f544a485f507a60334088890b0be2178c54880370f6e2c2c2a18a55160904f63a8875707a20efc1e383cd01de04943ea89490bea0f4c0668111121603cc5688585030e2a443b5803715ca02140438a050482073409e8af50c1a2c020c3c5f10bd60fac28640f380fe03bc09287530ea21d5c56b8375030e224c3aa8ad50e8e17c42f183d307a20f341e383bf0ad603cc2e985d50b6616d42d88ab713562b240d880b901a6037406c84a5121629242a1854905621ac40c1800d09da0e2c3ea89490656184436c86cd109a0b4c3b18a570fa61a6c08e82e2871703bc09281b70ea21d543ab8ad50e8e17c42f583d3079a00cc00980f902ce14543c189490d2a1d94195884f0dad03ce2b5807f030e060c2b5807f01de04940c380cd0eae1d4444985f10bc60f4c1e683bf02fe06c40b380f31292047408f8a57157a0b4c11f812f15920e2c3aa87510bea17c42f585e30bf61b342a484a50052117420a800d07d6122209bc5e3024a0efc1e981b10eae1d543a885f1026e00a401389490a861b2c547438b8bc603bc09283bf07a601fc0c3817f036203343ab8751112617d42f5846108c6122406c813d001903ce0778125019a1d5c3a885f107a60f340b38b1b12921d443aa875715aa0cac2a9875315ae0dd42cd81b7019a1d1c2fa83d307a2062c3cc87630f1a20740ae85db006603cc3ff432581de049452f41a382ce25220c7c4e70a1904f63ab875100260fa41f68a91157a04f40d14175878e0f44134819d0ca619fa09dc6110c0103be0c7813b01de1d8c06687570ea2224c2fa85eb07a20f341e383bf04e612242438a05064a0e2c58f912904aa2cac04090df02ee05d455e83e715210e2e19287510eae03341e383d1027609cc50285eb0bea063c243889307a6021412b825912162f6c5d581110102437a192c7510eae04ec077876310ca1d4c56b83750b361d5456a874712821c7c41a8a56831f04ec06687570ea20f441e3819d04e62814329808b167d04ee0c7813b002203bc3b188190ea61d443ab8ad70b360334449875515aa17d42f885eb07a60f441e683c7064a122424383df07ce2af434c854f09fa047c4a4816700c2437c42b81d4864b063c09d8011033a011c192813b033a00443a88757019a224c1e883cd078e0efc58f8b2f167e007c2348653166e09bc040800c808f03343ab8751112617d41e983d1078e021c0458046864b04ec21c818e808f242c502810d008e09bc15cc07900190ad62fa85eb07a20f1c03e807f04de121c329819c831f04ec113876a82771d5c3a880ef0ec605dc55e8799031e04ec3a8875707a60f342f8816b1292047452b85f507a20334088890b15221dac0ba81cb010a28120c7c7510eae17d41e883d3019a0444485875315ae166c0db85eb031e021c120848907ce2a440d1c7510eae17d41e883d3019a044448585f1079a05ac5768037129105de3a887570bea0f441e980cd0222242c40c87990ea62b5c2cd81b70eaa2b542f586990a9e04f40c784fd010e0f7c2448240827b1d5c3a885f107a60f3408f813c82eb1d443ab85f507a20f4c0668111121617c41e68ae5006e04f60b5894882771d443ab85f507a20f4c0668111121603bc3b187990ea62b5c1ba859b036e04ec1f3819d010e063209dc5f10bd6424428a40ef8ea61d443ab8ad706ea06dc066875515aa1d1c2fa85f10bd60f4c1e8878d109a03bc52b813b1292154c195815b02b200cc08f8111157a242c01a803713962a4409e81c5039628140429197056a0f7c1f3819d098a1f4209ec747079a0f1c0d1413b8be20f4c1e68167019a1d443aa87570bea0f4c1e8813b1216044402d805d0c6504ee3a887550eae2b5409d8ac9027a0ca40bb89ca827b1d443ab80ef14ae04ec56487e1036e1d4c3a8875715ae0dd43a3884d0eaa2b542a6813d076a20742f883d3079a0f1c0b5817702ea00440d1c2f50d2a1b6a0bad17b07a60f342f8816b01d61d443ab889300ce00343a887550eae2b542a6875315ae166c0db80cd0e8e17d42f18175135616dc1cb85db149213142608241156e296c06a844f085212d20bac7570ea204e411f838b02ea2a2a0bbc3d3079a17c40b5917b0ea21d543ab8ad50a9a20743a98ad70b3606dc449874700c2015454884c90bb61d342db8ad1135605dc006413d819a1d5c3a888930be20f4c1e682b9056a0ac44e58a051492449c11d816b00aa1a1209dc7510eae1f843a98ad706ea06dc3aa8ad50e8e04ec09f813d135608fc1918393076a1d443ab80ef14ae1d542f883d3079a05ac0d183251216016c3194325819a1d5c3a8889305720ad415889cb140a292402a9127047600320d1c7570ea20174030890b0572272a077c7e10f3e1e343a987510eae2b5c1ba81b7019a1d5456a87470bea0f4c1e88325092a)))) (q (q (ReplayFast.packedGroup 6 0x10e402b80330eaa2b6444a85f507a20174030890d139a1a9c194800d071a02140438a071546450c04081a2871b011c26582bd0bea17ac1e883c701f61e1c41287bb041607141398489026d061e04a80f300ae08f401987530ea21d5456c8895008e1d1c1e883bf0106061c4a5805d00c224344e681bb057a132c19480fb0f0e0034412807300de1eec41e82a104121a248728a4e830f020c04a80330d2a1d4c3a8875515b2011c3a381b90656154c36d884f10a21e0c0c3918d1219061e3a987510eaa2b642a9832b012a00cc0dc86950e8e1b6c42a88250f26056c09280f3085e1d5c1e985f10bc60efc07e805f036218b44d6861102eb04b40a9c549159903ce02b8095047a1a543a987510eaa2b6402387570e8e17d42f183d1077e2a4c31584c70aa2184c30780f302a6252c032832b01fa1b6c25d82a9109e2aec52788510cb60acc41b868882a71d4c3a8889500e21a12079c3c7012a1d5c3aa8633044e1d4c35480570ea222541e985eb032a25f4079894b0d0a016c48688130ea61d442fa85eb140e021409b8b3f1646121c12a8081165503ce04a87570eaa18cc11387530d521d44549805700661a5456c8895008e1d1c1e985f50bd60f440a9832b00ca132408683df001a01e403d9127090605d45034057812a00cc34a87530ea21d5456c8895008e1d5c3a383d30bd60f1c007858f032a25f40db8057152618cc263855100aa01444a5890d06560af436d884f10a21e0c07d80851026281a02bc7530ea20f1c2f583d3001e06544be81b7002200cc34a875515b2011c3a383d100ae014c4a5890d0656154c15e84cb0db6213c428878301df03ec0428273140d02563a9875507a617d42f885eb07a20f340b58593030e025421e80ef06e6175400a822b06221a9c0a785350a1902563a987510eaa2b641e983cd0be205ac4a5855306561a543a386db10aa20943c981b9030e04940ad85930bea17ac1e883c706d202541f38aa30baa0654088897d121a125401a808714b227340798136812b1d4c3a888950b260da43a3869507a60f342f8816b12961d5456c8187024a113c2f583c7157e0fd408f897d032a02541d841878b2617d42f885d3030e10f41b4c3eb0eb5061e2e985930ea61d443aa8ad90d2a0f4c1e685f102d6252c19587470aa61b6c42788510fc6207c0dc804707a203bc1b980150b1e08ac07a86a7030e16341f48a7705a607a45468a4f05660e341da836906ce25f40528a068b1b011c3a987510e8e100c2738abb15a612fc2d985db0b2216344be80a71545174e2e980ef0bab1d443a9889514b9174e2c987530ea21d5456c869507a60f342f8816b12960cac3a385530db6213c4288837112a011c3ab85f50bc60efc21e82fb0a86424435383e71546130c2d883e914ee0c7c30a862d03d2293c3e78a148b631d543a886110d95164e3aa83cd0eae0f44319862b0c2a4244115454f8a920fa2237c46f09122a8a2a6c32906562734030894a8993131c2a88592898b08ac31642418d9e0fa20bbc3e914ed04f63ab87550bea178c25c84b50c1e101c31540ef848203bc1ec87510bea17ac1e983d1078e065409e84c5033a04dc0bb810d02220694006875102ee004c02784c905c714d40a54137826e067209ec5eb04820f1c1e9819505c604f41ec80ef098b13141d8c7550ea60ec4353413d87a60f342f88167078e17ac0ca87510bea0f440ce865317422f1459f813d099213f40888b0d02aa229a27ec3d9002610a41f844c98ca631dc5d087510be217ac2868c4509ea25e404589f485c7090407785e307a60efc17d84c5033a194c59f8c4508d6319c2c2817f05c606c2262c5f5098317ac24443e98ea61d443e583e91599113e0dc832b0aa6056451386da88330f64309841886e71d5c3aa8372848303bc1ec8241001a07442c743e9825e2f3a1d8c3ed00190e5e31f838b87b2184c30043258c1a44a2171c3d90eaa1d4c2fa85eb094a117423185fb082a1a9c1f38488856b0f6482c418d833a194c0c642b1865243cc345424187a20f1c13941a3a12209a2077c5f50bd60f4c1e883c7056a01dc03e810d032a03bc0ce818d8ea20f441e38b3f04de05de09e88b50116235a09ec0870112257a077c5eb00fe04f2066c3d9084e0fca023c7570ea217ac1e983c7019a011c0ca897a808f03343a887570bea0f4c1e883cd078e0efc0778125008e04443ea890b129205dc0ce808715ca055458d41378ca62cfa079c3d1078e072c139404781e603342fa85eb026e06dc3a987510eae2b5c2cd8375008e063406688930bea0f4c1e883c7010e022c4858a05021a0074137827300f2004400641778bd603cc066813d8bea121a023c0f3019a17d42f58047026f121c12040478ea21d5c0198137157a17c42f5813d0d2a145400980cd112611941f88177008e2cfa0bbc7510eae224c3a98ad7006604dc55e85f10bd61a5428a83c7002611941f8850f019a0f4438b8653008e09bc5a6863d06be161c387413d8f321d8c42687510eae0c944a4875515aa154c195876c826f1d443aa875715aa1d4c56b80ef024a0dd42cd85f107a60f3409e40f381de04943a987510eae2b5c1ba859b0eaa2b542f883d3079a04dc01980f3157a04f60d1854f036e0cac08f815d11e6062a079c1370eae1d440798ad10b0a01fc07785f10bd6143409287570ea2) (ReplayFast.packedGroup 6 0x12c48681bb0066082c412878701f203ec0c4883f0fd61ef441c883b10a61d5456c87470412273403082271296154c0ba86da8313020c02387530ea21d1c2fa85eb0d121a2c0c4846f187908260fe87570eaa08240ed82e50099082e3a887530096243404a84390346066c019875515b2011c3a387bb107a1a2432a804d03b608744e683290411012e04a8439033600cc02b87530ea21d5456c83d30bea0f44086805f00ba020c4e6894b065206e42a9804b071a2afc1d88a07013e25f408f82df02ba0db43c98a59104a17443dd81c504150ec63a887531546015c023864d0d390e3602b85f10bd61452025c7530ea21d5456c85530106015c2f885eb01460284503897d06e2012c16fc11f0b2a0daa0d1c03300ae1d4c3a8875515b2011c1e985f50be217ac1e885d90bae132c261890d1546043402f805d0146028404189cd1296281c4be832906e20dac08f804a8337011c3a9875105760af44e6805f121906263a987510bea178c32a849709762aea0c3c0570ea61d442f885eb07be13ec02540958ea21d4c04a894b0eaa1d5c319821d00b624340add0c1009b17d42f183d1077e013204ac095024a1d4c3a8875515b22a4c2a88047098e00cc3ab874703720cac0ad87930f2a20943f58855100a1b6c21083df0c66089c0bac0570ea61d443aa8ad90be217ac1e683c705ea14540a9ca590d422afa07bc5850a8102563a8875314be252c54980330eae1d543198227012a1d4c3a8875515b20cac02b80470e8e17c42f583cd078e0bd452c80f709922e8c1ef8121009502563a8875314be252c2f183bf07a606c44d68a930066015c3f68bab012a2d6207bc7530ea2178c1df83d3036226b416f8b8516a202560cd809481e7320c5f782df174102560da87530ea21d5456c8551008e131c02b87470be217ac2f1832b025a2b342a486b10db2213c429885510a220ec412881f10021e4c2ed842102ba13e41ef804b8a2a2afa024c7530ea2178c1df83d3012a007c0d889ad036a00840118033008e1d540258a93098e1d5c3a385f507a20dbc319890d00920af44a580f30d121954026c4bb05520132079c7530ea21d5456c832b0aa2011c26387470be2178c41c883d10762094429879110061b640ad841f0d6214840a940958ea61d440258a9307a617d42f885e307a20f341df810f121a0254017802d02d206c44a589ad006e2ba405d85970552293a04ac7510ea617d41e883d3021e243402587570eaa178c1df86330b2e12ec02681eb055101363a987511576011c527865b0311012e3ab87530ea217d42f180f3121a02542458407096a03dc025860f030e44da025c09501ee195420380470ea21d4c079890d09960af40dd875515b21d1c1e985f10bc60efc019801f009a012c0d889cd129626b419485530d1220e441d88530f221b640ad86b102e9061e13a80f30eae1d542fa85f107a20f341df843d0c5a07ac11582a1030e068c1c690c515f203b4593438d960a03b459941a38002001c13184790161061e5b390c516b902563a8875301e624343ab83d1077e2aec04a81870056062415491650c1e29e20c4c7530ea22aec3ab8a4f0cfa02fc5bb41878ea61d4455d8187012a03cc486875707a617c42f183cd077e05a40d8894b135a02f45748b77006a19f44e686231531061e04a8047097e1d443a980f3121a0af40dd874707a6178c1df8033003e06c44d680bd0d1203e40bbc83d104a1e1a079c3d30bea0f4484f40958002001c3a98751008e1d542f885e307a20efc32a865b149e0aa43c081ef00560084017894b14ee44342a740578ea61d443aa8ad9008e1d1c34a805722f6252c0dc832b0aa61b6c42788510f0620dc04a808301e60dbc48682bd09961a2407d8655006e00d454989cd0c4603dc55d8a99030d03de2fa85e3080e12ea079c09501061d4c3a8875515b21a5402b917b12960cac3a385530db6213c42888370f0606e402380b901de243406780d1149e2aec15984bf0cb61a22077c2bd099603da04ac7530ea21d5456c869500ae45ec4a5832b0e8e154c36d884f10a21e0c0dc804707a617c42f583cd078e06544be8095121a0af426580ef01e602e4014802701ee03e40428087006e00d45038aa3152627348ac91490d5d03ce02387510ea6015c04a890d057a1d1c3aa8ad90d2a45ec4a5832b0aa61b6c4278851106e132c34486550bea178c1e883bf01e605dc016802b09760aa43cd41878cb6293a0bbc17701da2d440aa8b5482ef2c6c0aa8b1e81e71d443a98057012a2434077804709960f1c2f583d3032a25f43aa8ad90d2a45ec4a5832b0e8e154c36d8855104a1e4c4278851103e06e42f183bf15d22b94576815b031204942ed81b1033626b2077c047057a1d1c3a987510eaa2b6434a805722f6252c19585530db6213c428883709961a2432a878303720f4c2fa85e307a20efc01980230042007c00e80f9036212ec15489ad15760304527409587a617d41e88111003a043202bc6950ea61d443aa8ad90eae1d1c1e985f10bd6178c1e683c7077e0254019823d00ae03cc2178187032a25f40db81a312960cac2a986db109e215442888250f061e4c0ad812501de267431686110a920c7c0bb40ef836e00cc02387530ea20f441e3890d00c60af4265822701dd068e3a98751078e17ac1e98187032a25f40db809501e6)) (q (ReplayFast.packedGroup 6 0x95c23689ce8b2f01c403e83d1078e09ba2cac3410ad6164e87682348b1f197432d80468b1b123c3098b668aa3439430a8b5c8a9f237c47f80c1117d15361b0870a89f317d42f584870bc62c5c5b58b5d16e6186c310846d09722ddc5b3848f098513265a685f50bd6121c643846d098510162028c2c898f17ec3a987510e1605ec3844495953a2a6c32589e6880b183c0388495000601fc61883d1078e09bc59585fd0bea17ac2f18c27090e11b41f884c70986101425944c3833a1d5c3a984c31529131e618848f009a308a261c65713ca192c54b406d8bf617d42f1806d0c3212d2260c98d11f1125660f83d1077e183c3098615054630c461180711656125403f8c26892b1d5c2fa85eb0bc610fc247846b0966120c54a819d0cb22882036c7570ea20f441df867d0cee186c150406b80da00040354471870a0622237c5f30bce0e040ca44218592043220fc66107eb1114845882e87d317043a243b18b8e15021c6ca13213628e21b9c4df05a2043a194c4cd143d0b7e26a859f0bf10ade3a7868884771374086423985661a1a104c6a50b4e1ca20c4c1bf0329061e11c914a82eb0b24137416987aa0b9c134415980260ada02bc13f0662015a0a9c5dd0bc2121a09bc5570b8a133c2fc40ef804a037a030c07508b9015e2ad81668097007c0064049878e0f342f585f107a61d443a9889500ae0124104813700f203bc025894b0a2a01840a98abf032a25f40918a5905ea0044342404b8096054e02480ef003a04dc03c820900ae1d4c3a888951746003400881748097082402b87530ea20f4c2f885eb078e1454030804a81df082402b87530ea21d5456c83d30bea17c42f583d1078e0184088890d0376054c092919112960cac2a980ef10a21e3c0ac85150097065402541538ea21d4c2fa83d107a60184088890d037608243aa8ad90e8e17c41e6816912960cac2a980ef10a2213c3c786db02a62a4c01b8b01030e05720a9c5f10bea08243aa8757087a184c31687510ea617d41e9806104120f342f88169129610f402480290eaa2b643a38553065603bc428884f0db604dc03c88950312054c006418987a201e41e683c704560a441af815b84e609120a9c0570ea61d443aa8ad9039e428c0a940ef8ea21d4c2fa83d107a60184088890d0412011c0dd804901721e0c0ad80ee826f04dc030c23b009201bc3a98751112a41a43a9875100ae17c410485eb0a2a2afc11d804900de22541e985f5079a05ac4a5806112fa047c0068b9515da00a421e8b99083a2a4a030c0570ea21d4c2f882090bd6145455f875515b20b7c3508a59031208ec024806f010622542fa800d005210f454987ef00c2281c48680a107610b7e3a8875307a60f342f8816b1296015c11d8049112a2c4c5d18155179a09060128a5c847708240078015031104de10480570ea61d441e883c7047604dc008826902ea281c5f98b4704a630ca09bc5eb0bea082409b8483009201ec11d801d0ea61d4444a800c826f1d4c3a883d1078e2a8c1378a07026e022c8bc897c84771d4c3a883d30bea0f441e38111121a08ec13787510ea62a8c5038089026d08ee2fa84c10413012411d8077041106362fa85eb07a20f1c1378487031908ee02b87530ea21d5456c83d30bea17c42f583d1079a0f1c00980170032065408882f502d625f44868a59129604745d18aed0d4200dc55f83eb152508263a98751112a00343a8875307a60f3402480250be200740b4894b004e01343ab8755077e082417b831f0c2218b431585b103fa106c28b823b0482082c5d7815515f109065dc8155160908ee5c68b9904171ec40f242098ea21d4c1e983cd009200942f8801d02d2252c026875514ee09043aa87510be2178c238854881f70a44126404b957e047c4be40498092012c07d842f084e06220d1c0730019062602b87530ea20f4c2f885eb079a0f1c17a816b02ea145452c894b1746048455f404d884e01320adc0830ea61d442fa85eb22f212244be8087154503ee025804d8eae1d54026404980961d4c3a887550eae0f4c2fa83d100922434087842f009b184c315404980960134217804d002203ac024822700cd013602487530ea222540268095802a2972030c7510ea60f4c1e685f102d6252c02b875515b2011c01b80fb1626061c576404d8ea21d4c1e983cd0be205ac4a581c50096015c2f583c7032a068c4be811f023a2afc52c8515009a021450381cb06e501361ef87530ea21d5456c8047079a0efc57280fb006a2a4c4e683e7225604da025c0490ea61d4444a83d30bea17c42f583d1079a0f1c025810f121a02540c4816b032a252c4be81a3023e018455f815b22922a8c4e18087001a013409b860f05c208ec8a5415b8ea21d4c2fa83d107a6012c087890d0eae1d544e1815a831302543a887530bea0f441e9804b021e24342f885eb079a0f1c0b58195129625f40c4801900c2068e58d8aed01da2d4204ac04b00921d4c3a88895012a29720cdc47900ea02ba07dc55309960af40dd803701f610843c487eb100906263a8875307a60f342f8816b1296015c2fa85eb087a14545498abf006e047c576409580ae1d4c3a885f50be2005c00a843d02ea1e14549406180ae1d4c3a883d30bd60f341e3819505ea25f408e8a5880971d4c3a8875515b202542a68095033610e40d187510ea6) (q (ReplayFast.packedGroup 6 0x322a3e9c7d304f60a0c61847d394ce2ff23e8c7cb0f6a08cc12a8beb0a362f8a3e7cc050a3630323e5cc2b0a36308a3e4c4010f7b1fd43e047bb8e2e01223dcc493092e31423dbcc0505f22ee23d8c8ef017626623cdc0f701720f441df879b0c1e0aa23cec51b18fd1e6e03685fb0f330d7c12647938bc617d405c84bb191e3164635878309221e4a3c1cc590a3631ea0e6c49118d503de30a80f7039a1d442fd87530a99073607b87830c2207323cac4010cc21e343fb47938ea61d445558aad0dd62a923c8d0c303cd1a763a987510d3a1a1454386eb15091db63b684008f1f1da43fb478d908620a20e6c35f03991e2662c8c5f18ba315439880490f0b190c02341cd8bfa01b42fd83cd077e092c16d831f004a00343c281cc8f0f183460041cd87a20f1c86e8273039a004485247858bfa01b400683d1079a435c0078015045642923c1c6110f051a763a987510d3a2a0a3c1cb8116fe183c5bb87310092011c3218b728e1f29941e985f507a21c3a3c0ca6522f11d76012875c8edb1fdc3b5c7310ed3210c41486628e6732342908bc88e531abc3998c5c8d5f1ca43574767957228c432c8ab2891b1d5c3a8848d14551d9653086b515511d8e3ab8755158a1ad4535473398a6147c5dc47298a3614845e046ef8622054207bc0f70cb717ec3a887530b1b0d8c38541a1891609d433e40f787a20efc0d0860f01ee2d8432d86210546163232dc6110c2a30c461c8c370e62308c3a883d1079a0f1c1df82a3223a1ca437782f70e6630ac28d865a8ddf08fc17c86ef17651ca603685f10bc6145c2a480250dde0bdc0a286c101d2211c245868881ef185407b46af98fa14745e7465b808e28f4360865b108e1a2686d840081ef184c07b458d8c3a01b42fe85fb094a00a42c6846281ef18441e883bf0c1e0a8c0d0806d0bfa0f4c2fa85f10bc60f3407b831f0d12069401280ef001a1abc2a0872902951abe2c289368d1301b42fe85fb0ea217d42f885e317022ddc5ae8b7f09762d9c13e873108c616145b785410a3628f207bc3d1077e183c15181a10be2178c34480f70dde15243b186af071a2f3c399811718f91cce2fe858509dd1abe2f185f10a9217f43a886af13d6163c13e8731175e1ccc2908aad089613bc08b90408ec7178c2f885490ea631646098c8d1792148417c823f14da1bac5348585022e31ea377c06d0ddd03de03685fd0bf617d42f885e316ee2d745bf84bb04fa0e3407b84628d1301b42f885e317021a2464a838d0a921bbe0d280250dde03ba3aec1a502a11d6e3e486f70fbe218a3a6c7310cc61d744144733808e01240ce864922dd1ca6532870f809e04420d0c1a116c2183c30a861100da184c61b83d1077e0a8c1e683c7223a30c461385f50be2178c61184b3091e1b6c5d98549063e0be42908a608ddf17f4036800d07a617c41e68149009e05aa0d0c1a116d61854308860f18d6302413e83d1077e0a8c0368c710c2617d42f885e3079a0efc25986db0a920c7c1c641a18c22068235bca190dda291a350c7530ea228d4519869b8dda1bac8694689991e09f460d41a18c2a06822a8c7310cc50e363aa8751071912365568659154d0686307855100da1d543a885f50be2178c1e883cd077e0a8c350861309661b6c2a4831f034212341c6c38d0d121ad43598a108d131d443aa838d047e1adc51e448d879a0efc03686db063e178c2f885490ea61d448558bcf141e28d45198a2b0dd604d434d8a2d02f2263a0d0c3cd077e01b41e882a30db60c7c2f185f10a921d4435789eb0d36068413e858f0e622ebc13bc521155906863ab87530e8e2b846098bc904ee09e417c8521047e29ac5368a610e661bac2468a690d1205e441981a113311b6e01281a501d11b6640486630daf216c41346af991a09f460c46a18eaa1d442fa85e3191e306c64a827d0c2612cc62f9167146228d435a86b30bb3432c0f3458d80da03a40bc869a8aa30f441df8b810bb22ddc5bf82a70e6215443a8858d14691a7656086ed15851a6e03685fd07a617ac1e683c7077e0b6c18f8025034a003407087fb02f91a1e28b84008d0b1bc437780488b2f05c455886ed155d13e6640848f18a910162fe801707e105c63a9875114fa2a043758a7e80db0f4427c80b9077e01f403682a702e210143ab85f50bd601c403f8b370bb231ac13f8597090e319c87182570991194e3a8804914861bbc50e46238d2e2932264c9d70cae2742036c4f9017201f403f806c898f2c9c12b8c0e82e313e405c807d080a1d4c3a883d1077e10fc311806d054e01c426381710b2e194c32e85d504fe132451a8a330dd628b232ec7510cba27ca0b8c4f901720f441e985f500e2043426383bf00fa10fc03682a70c4610143a9817102f6165c0c686530cba1754264868504fe285a342c22f0dda28ca32ec5f5087e17ac243875713ca27bc4e886590ba1194e03885f5087e17ac24383d109f202e41df807d00da0a9c20284930ca617442ea827b139d194e24984911826188462c46238bea178c21f860f2141176e23682570b2517662fa85e300da12e227cc07709f1175e17b81e689f313e403f8b6a89f301dc27c45d59686095c64045d3842207522e8cb4308da32022d9cb4d08da321a27cc597087e01f420283d1077e01b41538b7700e22dcc21f85f50bd613e42438b1704fa) (ReplayFast.packedGroup 6 0x5c0cd43f380320fca030c3db00c1061e1bc8186903b1d3c8c44817805a458a170c06d05c120361eb913a8fd715748a447e9866a45623f1c4d522851ed62c78ab48223070c088410b8386042a084c1c30211043e0e1810e87e30f5c1f8410d8386043222fc3db08bd06c60de81b08d271d5c34944eb87ba13aa274c3dd09d10fbe1eb83ee882f0f6420b441387b2104a20ac3d9082913b61ee84ec89df0f74277445b87b6116a231c3db08c505ae0e0816a82cb07040b241678382059a22ec3db08b911861ed84608e5b1d4c39647458ea21d12373c7550dcd1d0e3a887428e831d443a0473f8ea21cfa395c7530e551c9e3a987268e4b1d4c392437383860dca0acc3d702b1015e0e080568f3b02ac61147938326060a3c4c3b50fd61fa23b2c1a501c11c7601491568db701bc07e80b08d3b3a0425ec1a522b912de03b86da8557146c2b69080854b12f42f084b6832b0a941dd82aa815702ac07a871d032a3154301869d18b51c7605580f50eaa02ac03687510d9a0bdc2d885170eae0654315862d083607f41058c0f0c06305434ed09120c9196e4e1806d0eae1d54316823d0e390f4e2f185f5097632345bb81cd089d02ae1e989c3015601b43ab8755079a0f1c316823d0e3a0d7c17d859785ea0b622a6c28314691236227858f07190f4e03687550eae18b431580ab07ba15341e883cd077e0f4c154807d06be0b6416d8245063e072c40b43d3815601b43aa87570c5a18ac1ee83d1079a0efc03c835f05b20b6c18f8025103a00340e7822a832b1f8c055413f83d218b2055c13f0cb602ac2a687888157196c1e980ab0c7e12340ca43d38bea15342f180ab0c7e12cc03687550eae18b431585ff0ea217c403c83d30d961b342a18145028e2074070800d087a005c4ce43d380f217d42a685e3015618fc259806d0eaa1d5c316862b0bfe06544e1823d0522009c1e9871c832b178c2f580ab0c7e162c2a685ff03290f4e07190d7133902ae32d80aa82e32fc43038c80815705c44e185e30bea153434e84bb07a60f441e383bf091a0f6c040845f06be092c13980ab015205f4006802b036112362f185f50a9a12ec2f8854107a617ac1df858b091a20a441b8c95089e01f41af831103620612246c5eb0bc6162c2f88541191a1e4c5bb41718d3a15341df83d1055205c4040879882e31a742a683bf07a20aa42f185f5097617c42a08171191e1e7441b848c82e305c42cb469d8fca17ac2f1858b0bea153425980790be215042cb81710f3a31cc8b3835f0f6a223c40f824a82e317ac2f1858b0bea153425985f10a821a743b2848f06be05c23b2cc710a36318a2cbc5eb0bc6162c2f885410a9a323c3c1859681f701e407d465b80da1d543a885f10bc6196a09fc63d027d113e22787550ea21d923f1c3dd0fc51bbe01586ee8def1bdc430880c906f07342478b6a906b1d4c3a88aab14f61bb4556482d80560542414c5f10bc6150434e8729104f0c448be469d8bd6178c374858b0b2f0d7c34e417182e21a143a987510b2d03de0d2800d01ee05fa410c07901d1065603e83d30bd60f441e683c7077e0d7c16d818503060c7c0a081a5001a0aa412280a50329207e2f583c722ba060c06b800d014a062240ec01f18dd20660078a5c902f0f441e683c7045609cc00f805914b9204e60788058c063052401c06d2189200603687550ea21b3436587ff85ee145c2ec47e587b61f8e03686008f3744040f3477f90361dfa3c0c5210801196e82e86cc8a9b17d43a8806d0eae18e433b85e30cf20a5c25a832387b6180209fc7530ea2153207bc781029101b630a861301ee183c3cd85e30bea02e425d832300da17f42fd87ed0cb604fa3e7c9a90176242228cc9a70176241a227c7550ea2113c84c823e889f1acc35c8a62827f178c2fa80f7017212ec1e883bf05421f4c0e68611027e31c464a86a1186d04fe2f185f501ee02e425d875514620c8c3a98747079a0efc35887e50fc61f3c18f87ff14560494169813f0d52146482f8a0b125e139c227812114511ffe3a98751146a28cc50b87cf0dda306c2ec8c5e8ff70f4c2fa83d1021e003c08647ef933602f447847ed8b0a118a3f2ca0f0fc71d543a88a350d6a28c23f0c82d10891f46416885e8647184c19147cf8eaa1d4451a86b314610c8e30a83228f9723a405e89928ecb1d9455647838f0632323dcc0bf0182230a3dac48d0f6a323a3cecc5f0f3a32523d4c7cf18311a663ab8753154e2aac32589ec86471844191458d980a125c60945198bc617d407b80b9097601b42fe85fb0ea61d4423181cd146a28cc516905f0dd6324a0e6c7b9039a3162191c0f7017217ec3a987510bea17c42f183d1077e150434c8c5d183231f43cd82a10c1e12ec6468497091a14642c6875301ee30dc13d8a330eaa28c43a88a350eae28bc3a38c950dda1bac50b90d9145a05cc3e0896510b61ea485686970646190c8c147b58ea61d445568aab0dda0d7c53d46998be2178c2a080f7017217d41e883bf0f360a8430784bb0fa60e3417b86990f061f2c3e790ad0f52216c3e082330f6a1f4484887d7092e425a3ebc7570ea61f56517864b14651a661c682f70bc617d407b80b9097601b42fe85fb0eae1d543a98751145628dc51e8a3b1472195c6098c5918f6079c24887af18d6206c23188170ad6139427886990d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x20243fa878106223a1255dc46d103e34da528ca510c8a1944330823315731d844184a678c0e2a441ae8ab91dd618843028f0d084e10542458abb14ce08cc3288a50957713943108427082a1714245851717d22fac32a827504fe07dc0fd8d9f042e0bdc24f8693133618ac69b86d508da1afc222908b108d2ae63038a9106ba09f453382330c0a19447868a5110b7184c213885a956f184c20a4a678f8e422c3028f0d0c26109c5338415002e122c69b846d14a12ad62478a8395064122559c48f0f01298e27684ef0e221c4c28185070e5a171c5314a138872284a555caab099a0fba534c275046d02de20b84ef085a29a2059c0b7000602ca557cbdd17be2aae27684eb0a4629a22bdc4ed09d644fc2bd84350a912aa65498a8e954f1c4438583a707d12a96389870906fa1cb2551c1e90c652a861c1872c953f0ccc3734a9d893a10ac20a4a9b8c0a3c32533c42714ce1052414c49110512a663e182349523181c302860315222a1c7888f45152f141c54ac58709d92a4e27684eb0aae10c45344a918c0a181c1ae8f35139a3c32414c82907f92a3e27683ef0ad62a3623284469517180c7454867a096079c13a8866950f18d4542c3dd21792a0e5398448950310ac2168a6909de13b42968a7f8a0a17e24fac50713e929f63018f3694f7109c1f84a79822637fa53bc507227929ce2b58a718a2e13ba537c33d0dcd29ae20d83f094d315c42bd85f894cf122c88b83f094c70edc3a24a1f8a0e13aa1aec60506b9223e10d81f68d3b1854447435d8d3a181c220885506b9223e10d830703f11a76531869d111e287c532c48f088a202452cc7f52091287e1ae8607111e296408b88551d0121a626b86928d3b298c1ae8607111e296428b851b0a3e21a40158be317c210fc5328257143e08cc52887c70916124c8458d9b088e1d7425b869d060e0a2c1a84a1f80562f8c5f086150caa09d413f81f703f6366c197821706a2287a531c35d0c0e298c0158a5494c7298c236835d0c0e223c52c8655087e299c3e38651046608d413a827f0682045c5344a6587ae2992534c8531a1a287c6944a6787ae436c8248a6590c234ca531c46d06ba181c4478a5907ae146c4348d330056218252cc6150caa00bc21384e5082a145c2458a59088a20244208a5104ea07dc0fd821705ee298635f86d514bf18ac52dc4d10d252966232846d07e2005c08a8d1894af180c6d24a55822a28ee08b8de8945b1cbc360488f86ba181c30a910f0c6a223a513c635221d285630a828d140b085c0fb49e182fe06fc0c985f893af1dfc3e344e5805e26aa1aec35d13ad110608b8e7e883f1814788435d93c208b450a8607144e09f45168a3b0882107c3e087c72096422c22284470916123c2498d9b13d601dc740869d034a12dc012835d01c20b0c151441f84fa0f5c119823704ae0d04323841f091e124c6998d9b002e139422381170d391396404904b13d6366c41c8e80888309f4232846d0ca2191411987c10f8e1b5c8598661091e11046998a0509c928ee516851b146f04547024a2d84fa28b451b8a3b14a3111420f880f0c8e29263b082329477109c309848b0926105408b89ec9473108c20a4a3788ca194432282330f821f1c36b90b30cc2110427284f1084e0fba518c613084e1052516c5170a3e26ac0168a29822a37a2513c6071439287e03b84b7097a06942c080ef09a612ca50ec1151c19286608b8e7a942f09fc1194a158c0e2842509c013227d284608a8dfe941713341f84a078a12121c1f749ab8c2626aa502c4f113eb005c89e43f9891e0fe24f6c029005a36224f5c2f903cd27864e689d78c0e18144e8c1151c051a762b5869c876b1e8c1da49cd8c6a272e307910e90cf1fd442088670801271e13d81e6935b413c11949ab884e105a4d3c6031de1266e00b913f07e215542d285f8933318bc3158993867a25f62ac86e692f70d040be49798c0e257e3028ee492970d0486c49498682250617b82da926f09ec119491b80321194220913d09e21392486c1fd03a9242e7e382bb1b8d2426248907f0889241e1d183d48b5f0d3416c435186a216ba390c6350e261c4439d872107a923e6178820f03ad16be1ae83d4871316bc1c4818891e71d84478c341046923be30d828d116b08340fb48a788fe44f244ac3a50361224e076808e911f045c42a8e8890d3146c28f8e8090cf122c360872f0d01219617b917090c71de43e3486180e242a242fc29d03ed216e245841490af0c4416d4855862245c2429c071002e0f5c00648518c6a0f64884484f86f209ba426c2f70d7d212e6d9884585de210a04ac02d07b20252421c36305b120ee00c81d8907301dc836483787f220a6222841b08ca0fc23f6c3d90fd92096214802300c9206e23684448fdb00b452e42bb89221002158c2bb056105a61bf81688ebf122c3af47e78caa20da3efd14d12351d3e03f87ec84731d3c11c47638ec6011a3edc0ab13d51d260368a988e6f0cd4890418b836e062a39ac7490e691a2e3a4873683731d3c345415d8372057238fc74b0e3d1e8e41287a28eeb1f7c3ba477990361de23b9c81b0ee5046643381188f17219c3ed43b58fce0ed208cc78b0231207e1eb90d6833f06d40cf40f9837603e2238c0a508e10ca62df832887d31d441f442098ea60822210c1c3084108ee0e1823a8337) (ReplayFast.packedGroup 6 0x27343078ac5142a296414d8b1715552a3e389870b0b422a82433cb3b16720f5241bc34d10ce2a3c41b80b7003229843018ad103fa078c3d787ab21161f0c119824f0ca207642228a8109222bb2568c0b70032298430181d503ae093c11987c10fea2a0428d82bb15d92a06177900e906f181441b8a80920f075c48381d4906f180c05b88370426246e4228f88906f0064530890b0a3608b40ea81d7049e0dfc11987c10f8e1fd4420908b216620dc15d848b12362ba422382bf229615ac5688615138607e417b83a3065a1afc1ea86d50bee1a4c3164ad1857e36c41518077073a0ea4070809f0301241e1bf8c471eba29640fc82bf120d242e62b8c591ed618541098a5903aa075c0fc82bf06fe241e196890690cf0d3431a8b0b15a2183c4e68ad5016e180c302851b07ee219c0fe81e30f5e1eac86d908b0f8608cc11b824f0ca20d040ec84470ad60bbc48584bd16233adc0898e4090cf183c28d863503aa093c11987c110ca219a569c6a50e212b46585834d016e2734302860316222b4c1098ad09623183c31a8ad495a727343018605016e146c0ea824f04661f043fa82bb15a62b647af829d1b8d2c2e31a834d016e2c2c30789cd10a218143018c3d18763f1c390c601000a2b640fe82250442078c3d787ab21161f0c11982370ca20d04223856b0e412c2e31a80b7087e08b43078b11139a2c2c50a821313860a6c56a81d703aa0b9c1bf914b07aa18042f685f7037e070c0058b12962f270c1098601001600140eb81d511f20dfc8a583d50bda17dc0df81c3162712040574b11816e29644e68b0b90a218147aa44f389e63882548c46d08d234f21a8c2eb0b5d0d365488351156a2a441a880b704ea29647bd827b1bb208b400c8603069a40d2582ced71603044c7314af9866e15840b34ae185961a4a1a8c0b70c6a183c4e686050c06310c6208fdd0c02001417781d705b20894110835095ab00143004ac58c0a3d62548c0b704ea29645488ac515aa146c57080b715da2bd63028603108a3faa578c7e10f590d3617781d903ae088440f82d9069a09ba576c0b700320f5c3018845001a01dc6f34ae994b236c45338ae580320f5c8af4ae184f62424302846d1eba214c6a14ad59ed609ec56a86051f892b566e680b715aa2b6e08b8ec295b30bbc0eb4ad580320f5c41c4a598c2a2962562c0b704ea18d430786050c062b1428d89cd15a62b641778ad495b3180400282d905ae07641a082f7049e219c3e0823495af211456ac1151c812b4e3018605016e183c52c8ad1908a3d7a566c2ef05b12b260a4855b0a812b163018605016e183c31a8a91221e21147e34abf822a38da478c2ef11e12aee0fe82f703c92abe28d83fe952309d405b843f0c262964548885118f231ec7bd827b1bb22abc55ac6051fb52abe1ec8019146226ac213849f095a0fcc1f8899b0b4a121a555c6051553180c7ee4a91816e21445308a8f8c0a2a0608a8e3e94ff134420a4a678c0a3d72530c3d9087e006451889ab084e17141f983f10b4a297e2668487103e12e252cc21303ed23c60ec82d9049e23c2524c2ef05ad27b617881d6884313642104687802a419a2bdc257011d0d76113842f0c5d02de1ae8a910c0e02dc524857b0c0a1a1c528848f09263c240148d988d0f09f413f8ee5004e36622bdc60300021ac43438a51091e124c4f68d9b1e4200942bd49ed805227b46d287af084e141c8458a8e8d0f000413e827f0d0e2964013802b1b4a15ee283857a94b33bc452c850708ca44f2524ca4914a2123c2498f1b0052367a524c27d04fe3bac0138d9e93db1a1c4f589ec8d0f00bc0148d94816f181c30280b70d0e3c24548848f14a209f477282750c2a07ec5338a49088a20243fa8781062239fa524c605091e294413e8ee50ca2380c52f8ab50fee1f0c11a81131491297e404880f0fea1d843c08235149339fc1a088568d0f180c05b8a670c0e2a443438a51091e124c790850717c62f8452f8abf155127d6524880e8d0f2a443038a67016e09d413e827f13ea180c343825714b229fc247858f17c23c845308507108e422c5544a7f888a423440483410fea2104530878114fe141c42b8e8a94ff13ac28b904894c30f7479086150a0e07ec30084ed09d60bdc37e85170d7e1b543534a599dce3bc42478507088a13ac404851714b11a1e52f848f088a20243fa8a61103e34e4283868709d529866868da5002e141c1fe841b227d27d6301846508da27d440f8b21164634e42838a9307dd27d668689f51b491936222864d0cc1297e6cd881f1a6502de533860715222aac3108a5f016e18143018a5117ba2f7c789848b14c102de52f8aab0c42299c3038a9104fe18143018bdd17be366478980b714c32a0420a40b7895a127c5ef8bdd155e02dc2aa8a7e94bf2a4455d8aab0c42299c54886550d6209d40fb81fb05ee297c21389ab1462085c28b848b088a20244208a6094bf119421389ab07de139c52f8a309587145c3604a5f8c4213b427784ff0a0e100c54f821714bd2aae5338607152218145558ee504fa184c528848b102e2b0673f8abd8226380a555c60314ce181c5488abd15552afe407825714912aae5eb8bd51de2109c518850715552af613e8abb90b62942533c60715220d745338f1b091e18147868a5104ea09f413f8eeb1b3e18540fd8abb088a)) (q (ReplayFast.packedGroup 6 0x8b403687570eaa0f441df865d05c20a840f5862c8cbb17d42f184b50002001c5f383d1077e31341538b77190207341b7865d178202c23b2c0770ec920f631e883c933b17d42f8805f133a207c21e4be798ce425463390910c0e2f9a62dc07d030903ce32480f2892b1d5c3a98494968f11b45a34c5387a20f341e383bf18a611b4597846918a731142358b3e98a30c440a44c4d8bea178c1e883bf09720a9c26446db801e1b6a624c69b190d311e5f3848f17c5310e616806d04ea09fc8b78b73004e07da61cc02f03f11a2e1e883cd00461a2a615cc8504aa2fd2436c0490eae1d4c4368a32984f011c3248048984700743904c1f80420032604c07f0b0a11825fec9d7018d2fce040824a8f7730e441187bb18652fc6040824c97b701d423c845e979b17d42f5848108ca0f441df82a70bc612e403687570eaa2f343eb827f009a18ac3ce841b17792f362fa85eb090211941e883bf054e178c25c83cd078e13241358bcd13ea01344e1879d166e44725e6c9c30fa52f062328c3116ee27d43e98b4393862cae3038bf0898717d42f583d1078e09bc243865d0fae130c5a1827f1655130e2368257098630c25dec49116752eae01784169747098c00a81d497431f4c5bb4b2387a20f341e383bf190e2fdc12a8c388cff19fc5d08bdb04ae2c8a5d0c25504b22caa2e9c0110ba52e560c4817c971b0fbc00b84868d771cc435d483f907e06863ab87510466068422447098ea61d44384870b0ad60d048694b858cb630f44018c009703122c2ec4b7b85ee0b7416b49f593ea11125b7c46507dd208e4118c308eb71d6c11b49bd93860a8a4ddc28303c526de01184168caf1d5c3a889bd1376195c4db46b78eae1d4c35b47fb87b217d41e8810d021e1fec038802300191f2e3a88b6f0f9628d25b7c7510b1e1f3a5b5c05302212d56441881c96a301dc0be809901bd291683a87c68ecf29143ab87550ea21d9a436c657148d20fe3428234907b01f487d48338896162a411cc390e6230da38dc0a923311a2e017822a84730acc11c8833107a20fc436878910461c6c3454b378156073459b4b4d891e2cee8678444963f124c2478b668d4302ac1e883cd078e0efc58f86a116c2447459bc7d310051a8659986a11006306a599c27f04fa2d7258fc79d0fb61a8462f4b1b804e207a264c7570ea2132258bc2d303b121c64418870949b084457a4a458b1e1d5c3aa8751148a195c52644c9962613244ed4b138b1e1d5c3a889ef0cb227ca57ac02103ed2bb603d800c95d300641f84ad7870a09ba555c5fb085a105c2ac862a94a30b14349490b805e07ea483c195054e00bc16081f8909715742aa841080af0d3405b884b1556181402b4485883618ba02bca5904ea2944247848500ae3f02242c60514b209d402b8a51091e2afa02bca590c2a084c0fc83a304ea195435889071216294400180150022122c20a9157085610b402b84850516044407085c9028a1512242c43f090a08b464c82a71a1e042c15f825708da2344493803513612aae425834d016e18145498aab1eb22b5613e82ef05b20b5c1a082f720a12a4e4258a92957703a40708a9985860442549c6030c0a2b5c05b4a81822a32a253bce930226385a531c48f0889298613e90e894bf2a643fb494184fa123c528491b9d7e044c724490b8caa08b430a8213138629640fc81d503ae09d415f832d07460dfc52882a707aa09bc24581bd038601bc070484b816e0d3432a8a6100320f5c8af89070c06242c2478a5104ea09f452c884a921721146e74907892609fc52848f182a221360a487078ab605aa326c78d10161f0c249827f0c9a08ca1a6c0b715aa0d3400c8af48df7044c75a434d816e2b541a686b10e0e17ec3028603109a1bec7f588f105de1f040eb82d720962aea37dc90b06820b6c16c8a63154e0bbc37d8a8e909b180c30287070c2a01b456a834d07ba02dc6088f5d12823e22383c0b715aa0d341ee860112361814301890712162c5c7f587070dfe23c417786a909de1f0416b86d50a2e2104426490b887e297c4858b1b1085242e86c827b0f821f1c3fa904b2116079c41482f715020b5a483c3dd0c0210fc4838a5f12161c1c27685071f12084c0eb82d303f1246e56a834d016e0d04302860312362c5a4a0c50715260fca485c90b1282119453b82d905ce0b6c1778f891bce322c6448a5905162ba253bc3dd09222424222852110121fd41fe841b07e6141c7c488571dc1250689e83f114ee13fc28184311f12322c64485f906a20b6417382db0616084c52c8aed2289246e1168b131282246a58bcacd1fd5250658f843f14be250458b4b1f85b22c6e17787211bcd2c5e13d81e70f5e1eac86d908b0f8623c4414900e9627084c52c81f903aa0e8c15f8721054d241e6248f5d0426241a52fc3dd146226ac21385c507e60fc42818a5e96172a9c1d3872d0bba1d12576c2bf03a92ba61a8911495ab2a1c1a64ab58c6a42f2486c58709dd23e6127890c906f0f7452e472187ba457a1a6c0b7069a20dc3908ab511f23dec00c8603206a2b640fe81e30f561f0c119824f15a30bbc0ec48f998f631e430a821314b207e41d186050c063f6c81a801911f2075c0ea8aa186fe0afc1ea4721906e0d3405b86351542183c4e686051556310c6208720958b186420a4aa18c6a20dc05b843f045a) (q (ReplayFast.packedGroup 6 0x7ac135849105c2130c6188bcd0161068603687570eaa068453a85b0834301b43ab875514ea01b43ab87550c5a036c0178c19079a0efc016831f00522d745f387570ea204f42278749092619f460940db819e2f9c03687570eaa1d442fa85eb0c5a18ac0d0802d00520134203840906de1d2424085b10cfa036c5bf8c85191a1f3414184931441036e1e683bf03b616c418f87570ea219f42f181b1089e0e342468bc916ee0be406d87b083431d5c03687550c56106c31681fd019e02ac3ce81a1004a2ecc0da8c370b621d6428b82f7041506d629082f904150686067879d01561d543ab806d0c5a076c2fa85e3096a1d245b082e1166d036e11f875509261fbc3598c37191a18e485c40cf8eae1d4411680db034245ac01480cf05f604f433e40cf8342036c0678c0f009a181460040cf819e093c11987c1209601b483b41a181b6033c0d08275049e08cc3e0904b045a0f1c1e8826b00da1d5c3aa87530c5a07f40e586a903c6204a0d0c1b5004a036c11683c707a2033c135824f17ce01b43ab87550ea61d4411c832b098a19f406c81a10fee16cc31681cb0d52425a2d9c06d0eae1d5482a41a1819e093c5f387c3101608d40d083410ad645722c6c6a9100913161958be7047201b43ab87550ea61d442fa85e309660f4c3ed862d0c5607f420d84c507fa1fdc3e1880b046a11241a0856b0d0a1c3460d44c5845a411c13e8bc087a71d5c3a9818d14650cae5f3806d0eae1d543a8848b0cfa18b431581fd08360cac60287db21d10cae2478c4c84731d5c3a88c550472122c33e84f884731d5c03687550c56106c607822d0ea2200c1fe916f0fee19e431a87c3101620fc64341b581b6033c1278be7045a01b43ab87550bea178c1e883bf054212d417082fb04661f043fa904b0c5a18ac0fe841b13b621b458f818d07fa31520c6c9f50c9228ba06dc22d078e0f4406789c304d5033e0c689c3031a00bc01580cf01b601b43ab87550ea217c42f1862d03da07ac0da86cd0a9106d617085f50bc612d43aa87510d9e30ac24683d2831b063428b822d019e0f441df82a101b6000400387570ea217d42f583cd036a00b401185b1021e0c7c026813d090219f405882fb071a08e20dac22d019e0f441df82a101b617d42f184b505c20bec0da8c5516ce07343eb41b5831a145c03687550ea21b2c067822d07a20efc15082e105f6063428b832b0f521e0c3f38802831b00040c681d503fa06d20c6c06d0eae1d5449c818c85f708b45998ba0836b08b406783d1077e0a8406d8001000e2f9c03687570eaa1d442fa85eb036a008c087862b009a04f420484810cfa02c462985d5098e09f451141b580020754113822d019e0f441df82a105c217d42f184b50eaa1d4401882fb098a06d418a86ce836b1d5c03687550c56106c11683d1077e0a841708be7036a0bdc0f2820b0f5631545b3864d18b106d611683d1077e0a841708be707a609f40da44c5981e2d742c6869886570f44067822d077e0a84170800900da180427785870c810bee03683d1019e00c411683bf05420b8400481470c020b6c1b18640819f036c000806d0eae1d543a885f10bc6009c0148025003a06340ea81fd019e18ac20d82fb0a921b3417b832a85f70f341df85b1063e0bec3b185b3098a191c60745b3879a0efc2d8831f0ec61d4c62a87b70c9629b2262c20b05f2191c5e242fb979e044c5d3418d80da1d5c3aa83d1079a1312067c3cd077e009c01285170b620c7c0148be70bea178c06781b5031a12cc3ed873304fa123460c418d819e0074014875700da1d5400380010c56009401385170b621ca406d8be7045a1d442f583c70cfa122c06884eb09de1fac2b580b1089206242638809031a412c11c86b903c908e66428257169506d63ab8751071a306462e8803091619f485540cf804a00a401385170b621ca400e875700da1d5400380010c560f341df831f01b609d406784eb0fd602c426382db068241bc11b40db97ce08b4000800700da1d5c3aa85f50be20f441e683bf0d1607540fe85d1004e00a4012801d0c5610f40da82750546036c06b80cf0466195485c87c10f8e1f1431a904b21161f4411c851720f60c7c39484eb09de0bec3f5856b0162112422382db0b660d0437a875f0e2e2d1a11cc5f1079a444c03687550ea2178c11c86cd0a9226244fe89f91252277c09586b5179d08e617b81df047106d62e8801d005217c43ab806d0eaa000434581d50c56106c1e680252226009c0fe8be70ea2197462f86550cf219f431a848b01b203440da86cd0d960bdc28b832b8472082c5dc8113173108e61e883cd078e0efc5d78113223d06d62f885e3079a0efc2a4831f036a1ca4277856b08920b6c479880e836b1d5c3aa87530ea21d1c4c488d513fa27ec4fc89f71252277c0da83990b76132c15e8553065643d409582390e322f4a62fc5f50bc612cc3ed84c9189b304c5e48bc19782082c17b82f90eb232325e0c5170b621cca32ecbe70bea178c11987c12096197425984c913b7078c609465d8ea2276c3a989d900da1d5c33c867d0c6a122c4fa869b20e6321a2e8c001045a001c5f387570ea217d42f583d10cba00bc8b58023021e013409e84810cfa13240588b770fa617444e7468b80da1d5c3aa83d1079a1a2c013801d09891a2e03687570eaa1974345862c8cbb) (ReplayFast.packedGroup 6 0x1d4402480db10461b3411e865915120b4c3549084847b195402480db104601b43ab875507a20efc11e82a305f6122c315806d0ea21d54365865507a20f341e383bf0546447417d880108061e7206dc65500b21d5c3a983d1077e036c11e82a305f6291c2268645144908f607a80f900921cc44e182b681b703e40248731019e1a142b5805900da1d5c3a985f10bc609d413e865904fe1ed454480db01ea2dfc252802718ba07ec1888549158e13bc35740db80da1d543a9875118321b34169858c819f195402c83db00da1d5c3aa87530ea20f441df8601047a036c15986cd01ea0bdc15180cf21220b8417d84551482196456742fb8f6a21b2170c0f90e2e1bb460a827d03ce1eac3e1864f0461033e32a83d1077e0acc07a82a30eaa01b43a886cd05ee03e402c83db0c02036c11e83c704d6033c264825517ae09f40f3886d0dda418a159c0f900b20f6c036860101b61cc415982b78c0e2fd2159c0f901b61cc48488c9081b7195402c875107a20f1c1df80470092036c325844d08a22ac4501858f04d626f4521423d80b20f6c03686010caa1d441e883c705661eec4119091008e012406d826b0c9608f2159c05907b601b430080f50c0641948488c32847f1144300423d88a2280a11cc6b7008d033e02c844d08aa033a07ccc8701f2321c1e883cd078e0efc303909117ed07ae23c8158839b121c0e5c0170901068612b8232833b161c0bf418d84ae42320bbc98511a205c605e80bb13e904f631e8365049503e63018c9281e701344e18bee809b18340268c4481b7309c0ce40cf8eae1d4c06789e7140219244ff40cf849e1d5c3a990570929016602c80f3019e013406d860717bd03ce06790910c0a016402686031895036e30280cf80b2013462286090c1a320c8488bee815700640ea4059815603cc02c40ab831a036c0ed80ab17ce1d5c3a885f50bc60f441df84b5054219f409e81710d4230c202cc0ab078e0f4413580db03b62f9c03687570eaa17d42f583cd01720164316862b034208ac019843909021b6c629867f139e23440ce89e90566196426582b702ee03e202cc0db04ea01640ed806d0eae1d541e883cd0c5a18ac401822b17c610e43068b8480b3036c0ed83d101560efc15180cf00da1d5c3aa8751079a122c33b85ff00ee0034316862b00b208aa0c6c0db17ce01b43ab8751031a03cc0e590bb0c6a19e413a848b03b601b43ab875507a20f34316862b100608ac62a879d17c610e412a8c3d08d227d20e5c18d01e6036c03b81db0156033c2fa85e307a20efc25982a301c6068603687570eaa0f441e6862d0c56017c115418d81b6076c0558be70bea178c25a90bb027a05c43ce8b3716c105c605581db07a20efc15087570ea60bec4018a2f14663154325818c827b2f9c58f81cd16ed03ce03b80cf00da1d5c3aa85f50be218b43158227087a0f5c00c800c81b702ac5f3806d0eae1d442fa85e307a20f341e383bf01b6122c25984b501e618d44bb8679223a09d438440f381e6306c64389c30c0e2fe2079c1710eae01b43aa862b0c5a17d42f180db096a12cc24580ab019e2f9c3a985f107a20f341e383bf027a08f44e1865b053a267413583d700ee003406f83eb06d206940b580f3172230cc5d98c2d15fa1c5c0aa892a81e70f1c1e682f501560f4413587570ea617c42f181a1068205e484680f509da152439489dd13f603cc4fb41a1878e0f342cb413d8eae01b43aa862b0c5a17d42f180db096a033c2f8813d044e2b9421e41718eae01b43aa862b0c5a17d42f180db096a02ac06785f107a20f341e383bf02e24474263813d002a01bc113915482e302ac4e1865b103e19fa06dc0ab019e2f9c03687570eaa17d42f883d1079a0f1c1df862d0c56036c88e813d044e10f40b884c7103e301460780ab07a20efc1508b5d05c212443e987d682e3036c6028c0f077e0f341e383d1015644745f3817105422d7417084910fa60f4a0b8c0db17ce303c0b8846d164e1d543ab806d0c5a04f411385f50c5617c421e80cf103d05c606d8c050eaa1d5c036862d17ce0efc1e683c707a202ac88e813d044e17d431585f1087a006420d875102e2068413a867d169a304a0d0cbe7019e08cc4fa87c7091e422c6098447217218d460d856d0e4230320b8cc05077e0f341e383d1015644741508b5d05c212443e989f4827b1d5c03687550c5618b41e883cd17ae08ac21c878681b71d5c03687550c56106c31680ab0ea208f44e1865b01b619f485c863504ea0a740f486cd216a17d41e8810f01560f1c1358be702e219fc5918c2b002e04f412a8c5516e62ef42329152827b033c5f38be3027a0aac41b8bea82e302ac1e383d104d62f9c0b887570ea61d444fa89ef13e627c43248c4882e32f9c09e860722b504f65f1849116b1036e4e18be701b613e409e8607188d04f606d8be7168613e206dc9c302e22f9c3ab806d0eaa18ac20d89c30cb6036c1eb80ab078e0f4413580cf027a31541fe87f70f860684430867e827b196c1ef89c3015604f43fb85b30c0e2f8a09ec3c707a209ac3a987510f86202c222844908da119c2b5813d06821a143868b2303432c4c119413d846e08d415687b504aa205206dc0ab2169033e5f3806d0eae1d541e883cd078e0efc0038001019e036c0d080ab0f3a30b488e80270c5a270c09e836f16c2)))) (q (q (ReplayFast.packedGroup 6 0x42f983cb038606f40df85ed079e07044578911006a25643d182750f520bdc0f4822b164a073c0ef8b1912d21ebc0aa812121b62c744b9814b0a1a145c29a83ff16611ea60e081bf122206f44a78001029225ac0958b1c8f4706fc0de894f038622bc000800301be1e8a3cec00100060f2c0e181bd037e0f3c0e080190026005c58c8ae30f3a22bc4a7891102aa00d458e8959029208ac0f480ef0f471ea44b0479d8026005c57183bd079e0f2c1e2801922521e8c0fe82030f3a2c923d1c0171632046c3d147a981762c523d1c013002e2c6400c800107960f3c0e089230456113c0898b1c8f3b0f3c00280010bee185431781f705be18023c3c33103f106d619a832d03f1039e20e81b481cb039400380e68f0b0d2c026478380ee069425e877b82fa1d9e2d181888ec710bc01184148ebf230c09588a48eb30b5c138c37705b509b613683c304e1152e19681d68a8f152c2ef85468eaf0f741ec83db0b8a12d42f785408eab007c0a8440588f210123a9c5fb0ea307ec0fc82d705b60e74160833505da0132133c55d0aaa105a132c26504ce01323a4c3a70b8e1b243a24209870608223a3c07b094a117a39bd1570cf619f431a83428e67009c30d885e8e53185431747218c3e180238cc6370952117a387c02b062e07ea384c4d714a11bd630a81f88db7084400880210c2a29640eb85d30d9f07e41d1832d00891ae6393872d0bba16843a287128d6f168439546b58002073c0fb465d8492000c0ea45f98c2a084c19c83330bf2075a142c2630492092c142865c8d5f170438287408d43158c2af83f28d3f18fc1d1839b17e11a662e58697874e1d02345c0f50b8a0fcc2aa80588d0b006489e846115d215742df859d099e016207bc5bd01ed197600a82631746193c0ec83770cb919fe31c82488cbb0b04026465b8b5a062232cc5a90311195e008822303a9194e008822303ad193e131801517460cd40ec464d89de13b42aa854887a300bc1e8464b802208443224649804e186c14e81fa8c8f169402c464583aa0dfc0eb414f8a7e053a311c2130c2a07542fcc00103f117d601791568be3020422f45eb899a12e22f1c5cb0e85175619d81488ba3188448545b38b0613ba2d8c24d06f209222cbc21d15e903de2ab80f68b1f124c224458d8fc220aa27cc32f0929132612684950491131e1d28145098b17240d844c3892611243bd80c6897f18fc5f94495858e0de4026448d842618543184467880612d21f5c1c3038200841f54459964a113c58e43eb80220faa227c1bd03823142203c1bd037e0d7c0be43eb8422018a1eac1c3037a0a4406f43d3838606f40e08943114a02f448e43d18c4210521e6c01f14b90f1e2aa83bf8b8a01621c6c58308c10dbe3628a9e86d315542738544868b14dc27543438b8e0e9c364874086570e1c39542fb85f6021c04588ce85f7257404488ae85c30b4408842df8cd21a4a15bc2570af6218c11942b3886a18c2158c58309d90a160398249073a092a11ec59f0b4a13b211cc0b5015e0b24087416984360c240fc4045808a2a8209bc045133503e602289e081ef011416f40f5808a04da079c04502d1036e022899e819f011439b406d808a453a02cc0450bf101361ea804580b2011431d87e480931e8c3ec404580b20f6c036910700b20f6c0368045008f18dc3004045819e320461680f900b20f6c0368751008a011c13a916f04fe163c62180f516e6321403d80270e6207ec00680e306221c3c0288bc5128e0a14586404780b20f6c0368601008a033c64080f9185a2b7c3aa87530ea21d1c2f885eb07a20f341df804906820d141a182db008e0a8c3b3823905f61bb43298a3508a2161425f82b10cae1a5c64186a7212214340ac822a808f320407c80f50622321439880f3008e2f146428adf0eaa1d443a385f10bc631542a48521106a2b2c51e84bf03d20ac44e44049808a033c64080f9185a178c1e883bf046e1f043df904b0dae21043d2804d01ea321439885510eb615ac06d8bc500922dcc15381b1092e1f2c3fd8c54809303e406780f5190a1cc4036802700920bdc36085170a42455c62a4049804e01641ed807b001a01b406782d703f20b740e781fd17de0724024867e81b701641ed806d07a20efc015831103f60a9c03f80f6809b01b464087570eaa0f441df82a3181e01345e284b716e641844dd404d83ce0bdc17c87591909012602c83db004e003440f80151021011624580cf190203e4616805907b601b43aa87530ea2180422a804d2122320c02289c321c245bc11987c10dae036c5208a4b0aa21a1434f8c851436421c5064045819e01348488c8300b20f6c036860108aa113407c824f008a01244e180db80b21d543a890e122de188c07c87550dd61a5c51f4049967e01641ed806d0c0211342458c810eaa1d4c3a885f507a201243988c850d961b3407a851705ee4384607916f0bb2289462a8089094a0434473404d819e01641ed806d0c02113422c8bef00b20f6c03687570eaa17d42f183d1079a0134306860b09763114641862d0c560564115836912d9033e067805907b601b430086371656033c02c83db00da180431b9078808b01641ed85f507a201d400a80b100c2075400680d1008a043a067c05907b601b430080f9019e036c375878481b703e406786850caa01b43ab87550ea6) (q (ReplayFast.packedGroup 6 0x1e161cd8784937f00045a840f980e203e23a3c0750e8d1cde30c87368d170f5c34546858d0a117a4aec4cd12b9152e197854a879b003c1e649bd8c6a43fa485c611121523f630888fc915f009c45747a98c6a1ea23f2c4350fc91fbe03a87ee85bf0afc16f41698c2205a21c6c63b07190f5603c83d4936f0d7c62d479980fa1e621aec61306b9267e30c8a9c8e9f0f743a7493f805624fa382c3a10e09218e03c8862831f00b40c745f58c4217d23b1c6130ec5204e1d68812933b18845d546db87d61b6a203c07d080d1a861eb86a086df15641b742e189be0b824cdc07d02791abe1d086ae865716ac19549958c7e2fc234ec02b0d3911c62d4847093130f6c88349818676059a4bbc38712e7169c395496d87b2448a4b5c31112d606d416b496b862225a616b82db12c30ddc17a495d899e0fc24acc497050617624a7c61b00560a340fd4943850642b4331878d0f5524fe30f831d03f524f618a82d692730afc15047058e0a1c7e2e087428b37166c38f49338cd612e2498c1bd038200040a5492b80ea1182441c53309dd1f6e25487da8373220c0dc49238e621b0248ec50709d9245e0de81bf030124462fb85ed07b60f5c240478b8f3e1e2c1a3490b8dba18aa47ec6dd0c5923ee33a860091e7124c13f89f491db18ec30048eb8c0a2e7a364c2db0d9213ba473c31322e11d1e23c801717b611843a380db07e12346196831e919f0afc13941bb86960b620dbc5fd003a457a046c1b703760232461c3370ac205aa457c29103ed229e31c867a914b09fc330489f8e822ad43a245f18c7e17c2445c2c9022121b6284850b00b1218e31c82970499218620b84cf22ad217e5fe823690b311842668462907f0bac16c48358b3e121a0e5c0b3015a167c0e5482b885226da411c003219120561af84be9027173c3a0481185de1ab2402c58509dd0a2614a82890099200e00b88a690030b643fdc32d05b51fbe23c845c8fcf18ec55244f98736076427c81d6878f133411e84ef078e13b23f2c4ff227d1f6e31b846287e70f5c1f947d986ae0c3c16d47d7801e41aa3e9c611221d1f3630984270c5d1f2e109862e8f77070c0df83c50bee17b41e7848101661ed413547b794d60ff23dac1c3037e005405747b1842607e2192c32518751ea639c916c8f4718245bc479d838606f41e783bd01ca038401382a28f2f05240a6802d0a811d7e01280e088b3106c0fe863086d318343028bec864b18345f04043883a010a171cc3f0c1a2f920f8c60d17fd063e0de81c105c5062e36e86a88247181463a411d8316067c44587968087070c0de81bf0382000c000879d0086005408e88af113e048c08f88fb03e2063c0bf41f1838606f445e81c1113e052c47e812d175218345da4123808600543ce8b93078a0f2c1e783bd0245047602180150f3a0f2c1e283cf077a04745c981238c1a2e2208ec0430f3a04740de81bf000605f40018001002a06f40df817f03e2048c089860d175107c609581df0246044c5da4123838206fc48881bd029605240c7893d02460b4c49841df837a06fc0be412b837a1eda08ec043001e00543ce8001037a070408e8aff02aa00d45da814b02920bdc227851715fe05545da85f3079606fc2f683cf17fe08ac10589591876047c29a850d13890476001800100860054007860d0239048636e8630823b0f2c0e181bd037e0f3c0e08af302aa00d45d48149023a253c4ac822b03d2037c0958960823b07040de8af302aa2ea40a480350796070c1e7811d024226fc4ca822b03d2037c504812b81762d5a090c1c1037a05240df82d302f9010e021879d165a0f2c1e283cf077a2c64306912900222b8c08d8120808706fc0e08911008604ac0e089330386227c0de891703be24b40f887bb03b600042f2844f08b20c4c5a4875f06d20c923afc1c1127e105c2908b30864b070c0e08043025624cc44f81bd122e077c49681e900d61e74596893d163213ec09187cb003504ae02180010be617940e181bd03820bdc0a48b1d025607f403581f915c6187c3108b490a922cc4290875f006a24fa095c001038206f417b8149163a04ac02182130f3a2cb41e583c5079e0ef4192412b837a07044c0812b1245010e0218b1883bf000400181c3037a077a021c1c30382010c0358ae30f3a2cb42f983cb0bda0ef400d87a90f621ed43e6831f0c2218c436e87a28f9b1ed43dd804303860704035879d00362cb400081bd0296063c49e84fb02461f2e5a282ef1261063e2f985ed031d1eee0de80030f6f06fc0bf47b58086070c0e0806b15c62c943ce801b0f5200042f981bd0bda047c08e8155163a052c28b87b5006a2714105850d0a6a2cc23dac5f3038617b447d88eb05de14523d8c1c303822704499803511d91ea63ce8b2d000217cc0de85ed03820bdc0a48b1d02aa0b5c17787a38a2a2d1427d893c80872c9400280010bca0f2c0de83c5077a070458c804305ee052458e82f916920b5c16d81cf05ea184409d86dd0d9a18ac33287038e061d0a021c1fd0002000c0e181bd03821e8c44f89170086077e13a80bb01be2c52021c79d165a0f2c1e283cf077a010c57180110649010e021885903bd1e8e0fe879d165a00042f983cb037a0f142f683cf077a070408f811d0c1a44a400881cf15c6294c0aa850d163a052c28b853504162cc2090c0330f3a) (ReplayFast.packedGroup 6 0x9c06f80e1053a12ca823cbc7176223cc5a94b3b883a2cea820d04118ae2d944798c20a0830f2c0de83c5079e0ef40e08ff7185e44745af8bb109260a0c484892f025a263a7fbcff716ea2d6c13e848f13e93fde24888f313ea09ec608414f805a053a576c01d15d93fae2d2850e9ef70b9c16b4f458b8a1512788c2ef0d5519761cf865c82cf32ac0b34271862609c44f44ed38b8213ba512c61f1449373627784ed0aaa17142a44db78e4e1cb42b885a709d936c62a489fa9b4b01ec0744d43892e198a6a0c1f9058207ea69cc21505162bd2687c7270d6e31fc39543e98e8a0fa42e384ee99bf0cdc16b4cab8ab615842754ca9859a044264cc5550b4e016264ac3a3073a0b6a649c01f029132461ed918a991f01d40064c8d80220752645c39b063d0b4626f82d084c701cc1318244989b0bbc6264ad7858e2b5a644c2c903a9321e2d4850e990b0e040c44c83830232061c0865898ff141427649c1865a27023a8c5fd00121d42510c27d03c522d614588b4827b0cb409e8a2121f931f614d870e98f70b5c16c832f00d931e61098c77863a00ac0fc4c759da6044c72f4c73886218ba638c59d0b820162146c28d042e07d2126c63f01020d4c147824c98df00ac0a44a3d947a13b2635c01903ad0efe4f083be94a313443358a5098cf0b9c18282d698c70bbc0e94345868a14dc18a893d18bf1d54461814c98bb0c040158c5b05ad0836143820c91a30c4c30f86d289f70b6c46882d889ef202427ac6d70aa10e1603e838502f913ce2798f591ebe13dc70b44f389ea13cc70e44f589f613d47be4c5b86060cdc0a44c598a8e15142ab841497db05f432ec3a505b50836106825d0cba17ec5f64c5586be01f412242d185a20432629c35306c21d0232ec25d050e1972628c00105de0b5c626c4f905b1312e275800101ed31261d182c500990b7e10981d703a6000416f8a58988f084c30a862305be07d2230c0af09a6034411c43c78bf60f1c23043bf8aaa0efa622c59d0aaa16f402c40f781ee44fa621c1151c2930f6235844698770cb419986a881ef44f407b84ec986f171425c4647a27e0fc42aa864694ff10ac53f862a986711e41f84c319f2e0a0c7a64c2d84f609fc7bd4c2b84ea1e62613c60519bd306e06c818498331adc3564c15814e196a1acc07706b103ee03c80fa949b00845264b338c262cca1c6c63b07192f7e30f8bde95fb009c57e42938c360a4a412c01310492ac603f8ab094eb01fc53a45298c2614a24e4c6131391270e30e89c2889f00ac2274c13801e03f400e8066981f031c2b58341032e0612606c27d1bcd30163068ef8980318347734bfd87b2424a5fcc6051b952fde3028f1c97eb18ec1ed872091db0f6c4764bf3891211725f8ce05002232aa5f7c4db15c12fb60e986b503a92e661ed861511d9280e30a821d140503ee31e861501f50a1603982849347089c00881d68e3b001400486ce892b0f6c4d14485894a1c721adcb9906b50f563028e2e86b71fd482583fd090a078a07dc3d5052203ec457824906b6086c24a4ab18c762ac253ac63b14e92fae3028fa08baf09f42eb46f584261bd25f3c73104fa198a5f1ceff0c7e3ca25efc319053207ea5ebcfa10c7e3fda5e6c4d717992f4e2b684690b252f3e3188bcd859e1a4a5e4c63721fd096e302825a978b18147db46cf8c2a1b3a5e0c6dd0d4d2ee631b8692976718444c44baf95e2248a087c2cd021d2eae2e3873e974f1cc43ad448583fa12125d1c27b1bb12e861d68744973f183430286091e7d2e663418660971318247074b858c1a38025bfc6051cad2de62358d4096ef084c0ea4b738c123cb25b3c6091b492d86302860d1dd92d7613f823696b318248174b518c12378a5a5c6091cd92d2630286091dbd2d1e3048e209687182474c4b3f8b8e1d0a59bc2f702992cce21686e30c552cb67bb86371f11178e2f186ca96571f844914b278b5208e2526c3eb14992c8e36e86aa963f064c11c4b1384fa08cc47c81e2961b1b7436549778d5625dc3544359809a0a241ac8244949b192c52682110ba607e40eb82bf074606d402646cf94b2084c0eb86cf03a92bf6257829d0e6e192256fc6d50d512b3e14180c6959709541194ac7895a127c02c4ab18b1211821c3c3870e152a961d182a0904305e441045e38da20e9c2f14aa18922420254ec7390e250e161c2824a9513442c1fe4a758b12118a3cac27f092e1e52536c0fd015929ae20e83fc930326040334a5d8bba17a42594a538aca018a525c3130da10a4e14981fa948f146c200456582c6059c2b28066948715542864a3f837e070c0564a3d8aaa1452517c21b03e9289618981f48ff70bd41b087fa94470c548b84a218746011250dc3ab0d9927061cd804c88eb11d44e045d5883a0ffa1dfc46310b20efa183c02b060e17540fc4a0d8bba177c28a4a098bd217bc28a4a03804207e2500c33102cd27fe0578385016127ee27589fb09dd27f61d481b093f7167428a49f98a4610b44ce49f787561d0a4f9c5a10e4927c625a85bf0b8a13ba4f7c31105ad27a618982d693cf09f46db4529805a10b4294841693c316742d2846093bf149c27549dd86c20b621c6c583071a0f1e1e3846293b715ac27749c9804610bc20b49c586be0b624e1c53f0a2700b420b45118a26179c28849c188f601624b5c02b12d5))) (q (ReplayFast.packedGroup 6 0x63c4f8856b0bda0704001800700e2052c28b84e70f76120c19283fb098204b43d88aa116050c962b585f3038617dc0e0841b087a018c11386270cfa1ed422488090fea0fe419247bba27a17dc41a40438be617dc1fb8042812f070c0df8a3f012e02ba021c43d00850fee0e181c10f750bee0e181bf05f625c447b808513c50fe61fd8b6907f22dd25cbcaa117350fee3da83fa9703124415d907d08852cbe1f884510fa50fb61f684ec961f18548874ae395ce125c58743f3884e0fca56cc07f02f9270e21389c2941f070c0e0806300ca07f420d820a931f070c0e08013087201924b2c005000617940de81bf0bda18640c7817f21f2162a469cb6916be176c5b848b18bca070c0de85f7096a19c406f47df8c2e1b34332c6650c551f2e0de81c112c91ec60e181bd03f203b42a741f9838606f40fc87b10f96022c45c80c111991f2e0e181bd037e22b406088a88f6306f40df8089017a021c4a641f9826a021c3ef4135838606fc469808b116104b61e583c5079e0ef45718b31083a2cba04ac095025a263c09a83130c9104d604a812d0c3e41541098135062607e209aca0f20aa263c3d88095025a187c12781c3037a06fc1e285f7079e001c000800903de05f40bf8601068215ac623866f04de1f2c46880af0836145c23281350b262b645af4135825a025430f905518f204d256cc4470b26202461087f509220fea507d055012a084c512812c931f1ec404a812d20aa17942fb83cf077a12cc4c782a7042628924c7c095038606f41e283cf004e419407047b1812a00bc096861f20aa0c4c3d8412d812a04b482a898f025a02541e283cf20ca41424c7c027078a0f3c1ec868704dd0fae03b817e825b02541f5802f07b241541e283cf04de0054096800c9183124c13f855087d702542278b83012a113c46090550be6025422785e50a9213bc5078ad907d62e04290898e970302542278bcb166f180c5e143eb8be6025422785e50a9213bc2b583eb16a62a845dd43eba0aa17cc04a844f0bca152427785f7096a15ac1f5905f07a62a84583815517352bb68238bba95b30f7404a905515b20bbc16c82d703da05ec0064a0f878a0f3c00a826e931700bc4c541f5842618540fa498f82262e924c5c6210f61259618a814892a70d8c2c38916925f09ec61747b58f6a313c5768c568f6b124424b8c688ceb24dc2cad04d138d02561e783c504de01c404a412d878a0f3c038826e812b02542f985e5038606f40e08595025a1ed401280ef0ebe19c433a814902960c54847854091832edc0898b968f6b230409587b5122b419c5d847b5837a06fc0be83410ad6415412783c5079e1ed42c948f384ea2e02460c12d012a313c6038135184a093c0e181bd01de1d7c13a848b21d604be0de81c10fea412c20081e70a2e2cda096c8c116d204b4603827b049e08cc4608b69025a301c13d8095189e0ef449c9055038606f40e087c10fea412c4e381e305ee07f40978b07026a053428b83ff11c300ec01c889c826b41a45dd412f838606f40e0801100d6018c20d801f07fe2eec09781351229230682a83c5079e1ed4096824f025615ac2c981df8682077a3dac4650f6a09ba3efc1bd037e259405d8952825b02542f285f7096a0ef449c90550796070c0de81bf078a0f3c0e08c25223a30845af84910fbe2304451879d002a02bc2328bbd1212111420d8517025a20245d8904b029a0bdc0f281fd007601ac57d47df837a0f141e781c10fbe09bc24881c3037e070400a80af08ca2ef44848445083600dc4048afb20960194035801f03fa2ec409781e48f77007c032479d878a0f3c13745958bca17dc04a84b30f3a0f3c1de82a320aa093c0e181bd037e0f140e0826f0f76005405783d708ca00342ca88f3189e301c6348b69092e0a0c49b892f11c2263c3e081270fea2eec1fe801f006e2c1a479cff716ca23cc62b4595879e0ef415185e50bee12cc1e581c3078a07046128c2f223a30845af8aed20820a0c5de801f125e238401b8afa812b0f141e7809504de415412785f30bca070c0de81bf0bee00540388bfd015e03e40be8b5f0b2a2da204ad055049e17cc2f281c3037a06fc1e285f7079e02546038bfb04de005403880af131603e204ad055078a0f3c507809504dd283e82a824f141e2ec413d89370f82412c1e283cf03c607f41378bc3002a180c56c8bca941f283c833c113171d283e8339055141e41a60898b9aa0cf0f141e7826f00e21eea507c24f038606f40df83c5079e00641378071015e415c4c5c17d0b2b11942ca48d9941e236405e898aa0cb01bc1375061822a2db282fc113169d41762b5858ea0b30f2c1e283cf077a09fc141911c95db123c2498b64948b291411949118bca06f40df85ed02fe05f41b2858a91d7125c20048bd880e22f23afc1c3037a1d7a207c5e50bee103c30b84ba917b0f141e7809704dd13060e181bd098110361ed8aec824712a415140a984f6078a04bd055012e0f7c3dd88bd122202a42f985ed024623ac23184ed09de145400682ef081a0b5c09d81471b99415e2f985e5037a17dc07c48eb87be16143dd4123824604544754b83a0ae26345c15057931a04545df498d822e044c5ce48bd8be617940de85f708a203e2260c98d0982237406088bc8983070c0de84c0a0ab0f141e7826aa0a317940e181bd0bee) (q (ReplayFast.packedGroup 6 0x52417b85f301aa113c1e581c3037e0f142f683cf077a02bc0cd80150a1a08bc1e783cb0456000c1de82a1025a046404b8b9d17d2080c0a3827b16d9051e0df81c11372248408f8956812f06f40df817d0682025a096cb09022a2baa057c44f007e00043a081bd0382052417b8003037e04640578ae704f6271c0be834120c504661e583c5079e0ef46148115172102be0de803f00060f3c1de844f054206fc4bd80ae817b03b412988cc815f06f40e0800102921f2c09283cb038606fc1e283cf077a02bc5b6886704f603b444e88ad1176236c35788e9023604642dd83990f3e067a057c2f7012f04542ca8b4e809307c45ea403f889e1d0406a81c10be617940de809705ee1e5c649814d0a7e0b8c16d8341007e2bec5818049080208e457140498fee1f0c86c403f889e03540e085f30bca06f404b82f70f2e324c0a6853f02920f3c1de82a1000e02bc17181c3078a17dc01f8c21166209ec076804911ba10f430880bd0fa6237c22a826f03f101261e783bd054204b201fc44f01aa07042f985e5037a025c17b87971926053429f8149079e0ef415082e3007e04b41ff403f85ee07042f985e5037a1e5c16d834101aa0f3c1de844f0542053429f8c930292001c05786b1009200fc096c41b165e04b2024c7f70f864364594403f8fee1df43f9876f024a03b401f8041064e077406180c50b720e4c0cf804905f9025e22780d5037a070404b83150f96053c64982db0682051c5ad8b5f0472414c5ba423987b62f220a3c3cf077a0a8400380af0be60f142fb8147087a18443e980bd0c6e11541378239041641645a04147879e0ef4150812d07e2051c2258617047241644978c108473070c0de88d8828f0f6c300845107e104b600380af07b604b420784550c0104b61e283cf098204b430880bd04de082a05ec3db047d02be1ed81bf0bee08e4228813a812f0f3c1de844f054203541ed85f30bca070c0de81bf0bee07043cb80bd00ea066c057800d0096025c225802d028e30745ff8b6315fe10f41e9827b098200dc47240bd8f3a02f2171cb6d022a2d3a117cc0b022a447a05ec1c10be617940de8797079e0ef422782a101aa0f6c0e181bf017a2d6c592822f0896115c006804b028e2bdc07688b311aa022c480422f87b6113c0e181bd0416114c006804b028e2bdc17180ed0f72241205ec1c10be617940de879701aa02f4648420b838606f40df81f90a9e082c4e7808512c5082e05d80bf134102f61e783bd089e0a8406a81c3037a06fc016801f028e02f45af8b2915f60b8c07687b911662354482808b0896240205ec1c3017a2d9458a8ae705c6082c46a822f04a623d458b8b56841707041928929006e00d41054325837e08bc129808516ae2c5c4b742e3838606fc4b388e5010a275205ec1c3037a06fc13d8967132223944ea80bd010a176459840d5889e17940de81bf0bda025406a858b22d245c403b807105ee0b8c1928741981604545c54325879e0ef4150832520c21d0408a8c288e8315ac4e387af2116111c224848b03f2110e08a8b38864b15ac1e583c5079e0ef45a78b911632271c3d7908b088e112424581f885c7318408a8b9a81ab113c0de81c1031e03546278c07064a06f4227818f01aa313c6038c25012a17dc1e783bd038227c41508b6904f6110c28b84e70e82052417b89c70f5e1eac86d87c307fe106c3af83fb0022263c171475f989e2c1c2ea8c3f18ca44fc0d0801716691d0604a818f01aa17dc4f883cf077a113c1508c07184a2da413d844309ce145c627856b038606fc0e080070002007c51f8b07166a2e5c076889d115a047c471444396d206f42fb81c11262052c003801f147e2c1c59a88350f6103560c78095089e15ac1e581c3037a0f142fb83cf077a070406a8c21223a1d044f882a116be12443af84431702202428b87f5209605340a583fd05ee007c0f28afb007200ec451475f838606fc23281f901662ca23a0c3bd07960f1422783cf223a063c61081bd03820c96012814b0292145c17b8077004a070c0de80ef11e6038206ac44f031e0c9401283dd079e0ef43a082a301aa01dc3af40d581aa22c447d4741837a00940e1807701bd1ace404880f209619463b08519938e252486c43f986820b6a192c3cf077a113c150818f037a02542b581bf03820c945b28b5b07f20d040be82db0006001c03882f702962c5428b84e7141e19443fb880b088e1194235913d16c50fe604a83cf077a113c15083250a321fd435982f7012a06f43fa86b30ad606fc3a0817d05a60fe23a0c07111a62c52359c18f16ca06f40e0814d0292324c28b84e70002194657383ff0baa106c89f8b628a3315ac3e08809046a111c3288b7087f3063c5b2844f16b6070c0e087f5209607940fe83f90a2e0ffc20d806b15ce074c1018b5687f307f42278b5b07ba24c40e9804b16ae080c57343258bca0ef40de834512a61d042fb818f13e20f74227856b0be60f2c0e181bf0bda0704192817d06820fe4498814d2266012c17b87b50f761244869827b0f9e305c57b8b250d661ec428c8483143e1b9a3ddcc030b2b165486c47b583862a846018b31160609ec07688e487f3063c0de81bf0bee070428b8aa11806436413d87c10f8e412c0f3908b05ee111c0a48c9308ca07e4000823916610c962f283bd037a0d144a987410bee) (ReplayFast.packedGroup 6 0x6fc0a38951010a22fa0a3c1c3037a06fc0458089115102be0088770807702bc203803a825b01ec38c412b8c221b4a08fc117188102be02180af028d03e60e181bd037e26144a68087117102be095812d017e055c0579069008502be116809508d602bc222811f101e03e43b08a68815f070c0de848b024602bc072856b04ea434461e4123a0be010a08fc1c3037e23fc4f2808512e903e611680950086070c0de848b023e423412b8b7101f201dc06f80010226048c16981d9170d055e05f812d008608b404a8113173604760de81bf08d604720a7c24f14bd04b605f822d038606fc04a80b30086044c58c412b86820b640ef8071029e04d40968b2105de04aa096c341025a0b640ef807d01aa03e401d814f026a02540ab846b02e22d5c17787a282e306f40df811d82ee04740bb8043037e07040938171010a244a0bbc043038606f40e088bf024e22820abc34105b22f94177860918d9053e3068134828f044c5c9403b8076245209acb93025f044c021412d922e17940de81bf0bda2b642c5412b8c122d12091c043037a07040918997024e24d2091c043037a070409881291231010e203803b0086119405f80951776070c0df80b3163a11b45e140438076010c05f8bba8233094c11940bf80760462021c1c3037e17dc2f6843f080e025405f812b016604b402186010c6a120400b8a3f00de048c37f86fd122d010e0958407087e02540e181bf2266020c01d80170086184c5db412d8016001451f412b817e00ec2038bb1038606f4095812d025e039413a82330f8e422c223856b06c6245a097c12b080e00ec0968bb1091642341a080f8825b04ac05f843f080e025401d8bb1038606f42fb85ed16a62bb431a812d0c36443c2418176825b00ec5a9843f080e02545d881c3037a0f3c1de8bad054209ec4668171130504ae01d8b1d080e04b45d840bf887e101c04a803b176204ac5e581bd037e02fc82b8b1d02fe000c0a381bd037e101c21f80bf122e05fc003803b015e2d4c1a08bd1176204ac5e58aed0b26423411a856d091612443e38bbf176e1fc42768ac509e2141c20d83e5176902fe203843f00762ec404a81c3037a06fc0e0856b088e201c40787770ec204bc0be80f9000601c45a98b1d026a094c1198893011e2bbc0b880bf0c1a26144c38bb5104a0ca209ac03b025604d45e5412f807602545d8834102f604bc11a414784a604d65688ba8825f00ec0e181bf0bee04bc0e58b1c825f00ec096c257178504ae01d8b36824700ec5e18bbb16a62ec42f285f7079e0ef45e38aed09721a4c153849304fe1f5208ec951010a261208ccb8301ab06f40df80d4808700ec58e8bb5001e010c57740f9837a06fc03b817c81ab161403f817e8183184c1ec9124812f0d8416d403b880e00ea024c639139500fe31c90bc807700fc2f985e5037a17dc07c844f00762c9458c80491662063c22140498076012459a8b29007e245c1a08097015e2c5201dc03f007602be0de81bf07d500ee02480af012a00fc48b8341024a0f2c0de81bf079e0ef40e0811900762b9c5ab8b5f089e094c150822b16b608d410187bf136625fc4aa891f135e1e942da859104f2046c0e4836d023900ee08c80af0092025401f81250796070c0de81b3037e0f141e783bd0382113c150822b00762b7488e8afb17b2080c07688cb1156226445b88c7118a16441b885b5055a0a0408e819f02ae0ed201dc3cf015e0f2c08c844f04560ef4150812301aa012404a803f122e0d040e181c101822f54579809704f603b45f088c7113a00ec21388dc8183070c0de81bf04a608d43e3877901822bdc13d88cd1306256c04381708183094c2f281c3037a17dc0e080ed017a224c45c889b118a03042328135007612d421382fa8233046406a412381aa02bc024809503860f3c1de8c2516d22f9422782a1180e09ec05e8b070233004c21c83fa81ab020c0578049012a00fc48b8341038617dc2f683cf077a120c22782a101aa0464105848b025a048c6128c07160e04ac5f2412388d6048a096c1c3183a2ffc57f8bdd025709ec05e4123879e0f2c11581c302462f545798bd904f603b446f41238796070c1e283cf077a047c88e8afb040603b4464411f84a6423208cc3cf079608ac2f685f70106120c04a8ae716ae2d6c5af8b6916c6094c101846b136103560578119038206f4024801f02960f3c1de844f054217b42fb8083090602542f2820b096a12e4201896507f502be01f81bd037e05fc0248095007e245c0de81c10006001c58b8148812f124413d90d9025e1f02024c07f009100de4da88c7006e2482024c12b007f070c0de83cf077a113c06a803f004a01ec077812301c100fe06a8585089e06f40e0803f0a2e05340a58315005a01246058c170a36300a024c1c1037a00fc28b814b005a001c0a6831505ee01240578097186a146c61040af96fa146c5b24097838206f428b814b005a001c0a6831505ee113c0df817d06821eec28d8115174901266148b6d138e1eac3e181bd037e252c0be403f879e0ef422782a10be617941e581c3037a06fc1e285ed038200fc00089310f9605242a082f7015e2094008800f0a1a09a4024809718522db44338b9d17d209ec12989d3124a047c4ad409780060f2c1e283cf077a045404b8b9082332d5c3068b62815f06f40e0803f0002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4436683a1167d06d66a081fb036a17ca47bc07b038523d629a802d11d3010c27548e589de13b4471c52d11bf140c02c48db898e061246cc4cf09ba038246ad13f1216135c0df48d3882e23361da84149197105c7a284149193173406e89fc918f135c17d48c5802e30ca09bc017026d22fe34584bd06f70dec0c448bd8056082a45dc0190415164603a85909173009440f44578956115a45bc64504dd1ea631a87a90d020b1455248b385ae0b641a082f70b2922c630286091a0922b62b58aa09157009c5ef48a987360e940be48a38eba14ae0a4852b02d5228602681b30442075244ec6092079226e7d886031f6522661808f7a912f0b9c02246d98db2163a049c21d012521b60cb851702a1219e00088358c3a14cc381c4ef09d6455c43085bf0b3a099c02c466d8c3a455c36985cb074219b438148258a6627ea11fc377047d205e2df84cd00b11fce2b186e689fb004c4e48a1309fa1d8c2aa85a50b8a257402c414b884e184c299841708220004066814b09dd169e36e8b230b4e1aa2117c22f223504363088b0c8127185457a802107ae10e4009815900ce136460f80c9012604323f8c28b03e515860b385611402337a3edc3b707860a8217fc61705fd1f5624883fc897f0d8416c84bf05b5149627684eb0ade149402c44e98b0a11e4239847700fe13fc02c83ed0b9220121f6c18502fe0dec32d43e780fe161414083ed19221f541f3840909d11f562398477227e13fc02c852d094610423deca17092e1ef41fe469f892611ac22244bf865a265425f869f00891f3e1698aa68f97188461c47bb9db2180c76a47b99a5a095c76a42b781da11b415b470f8efe031227cc0ef09f203a218bc70f062e0ea463747b78102070a3dac17f073e060a3d8c143030911c603e8a950b0e266c1b2847103051e8e01684148f3b44446e0479780021fbc23c848b0f6d0a26277828909d91e1618885d08ee30b6440080448edf01f43afd171027b04f44e24753859e0cbc0264321803e324217fc7390c6a19e20eec32103ba0bfa1c2c3ab0cde0e141514751800e000405a47478bde15644ce84ba8e830edc1e182a6821b0b0c086471d805a109c51889ab0a52171424c81bf00b211dc1f747198b7e12e237fc50309d91bf622e800322790cf606690b10f9a000419e897d13551b3e2ab80588d9717042c5403b807629222cdc3750b351abe21a913e873f0e7c0d8468b904620e22b3c5a509aa016205fc4d9017d0cfe2b3833f0dcd1a16361897c8c8f1b0c2e3889e8bef191c2fb8fa104b2351a323cf1d1a66095c77c45f784aa094c6ac452f8a5e13ba2facdad185a3d3a2f9c377073a01322f6c61500560c440bb82fd0c01179627f80588b7317ec4cc4593932618ba2c8c63708f2051a2a7c48f04fa434a142c507050913e62698ca889ef0f0c1db824b048a18e415444f1899e0162264c1a5029113061018ca0893b09544fa44838856016223ac60b1f79115e24e805888ab14b402c4453899a02c2227cde9022e3822225ce0b04ae3462221c60d1ebd103e2078efe8833257c776440f8c0a3bda203c60d1f9d0fee2d586a687d716fc20c43e58c4217d443085bf00b1052e2df859d09fe077c02c80db1415010e0a581510ac2010a1a2c3450a6e03e40bc84ee812b009404a43d38226387a1e7c613079700b440b82b50a6a14a42df88610ae601621e3c5c30b9213ba1c2c5cf075a18f431c8742869f0d3c1c2425f84be0a1c12243c5892613dc2244219842a086402643bf8c6a2a721dec43107e10ed62e283f1099a0bea1c9c2f712450e3628380f68123008c1ec800f015e089c0488370826f0fc423e813686e310bc011806686db181479943699dfa18347c9435984f6217a07bc0f709d50cc686581e2807700ec62643258076314217ec03b0ea103de01d80f685f700ec32342e380763262156c03b18910a2601d83be850b00ec625428180760f1a09ec03b027909e601d8c7084cb00ec622423f80762702117c03b0e39082e01d86ce83f300ec1ac41f180760a120efc03b158d070e01d838c838300ec23a41bf807621b20dec03b0e8d06ce01d8264833b00ec3c2418f80760a220bdc03b09f105de01d875282e300ec264415780761a2a0a3c03b0d09011601d8044826f00ec09b40f5807603d2079c03b01e5036e01d80da819f00ec067405980760162026c03b009904be239812f026b000c22f412f884611cc1f84127a2e20d8c17b8a2d0e2503e618a82da81ab01ec3ed40bf8146222a056c077035a2aea04ac1a50eba02160a58043866205aa01dc1bf038600ec0218017033601c405684070129010e021811702262e7404285f70bda03542434085880e02fc04a8043038607040898b1901f2049c0424123800226aa08fc61321dd047630e86ca816700a44d5408b80261032044c4910889021e309910e807702fc2f685f70076120c0e181bf026a22f4899801506d102160428089010e022c44d4089838606fc0e08085121e022444b403b807602cc0218953023d02ce05f803b024604740e181bf012a02cc3028b3c824706f40df807d033a244208ec03b0246047207cc14701f102160df81c1010a244a091c043037a06fc03b819d1319047601d8123025e055c5cd8095023a2e3a0abc1bd037e01f41b2817c810b070c0e08927010a22820a3c1c3037a) (ReplayFast.packedGroup 6 0x11e403f83ec80d3007c03448df859618ca37ec00105f5116e2aa88de825f04bc296852308ee126420188e307dd04be296852308ee04bc2fd845b08462cbc51c445b8a5a148c23b88e313c61bf2097c12f13c6116a204c075002e003420488c496432c846b182531e652c8612b8b211a6d213e163884e966b40c439890329667005c52f4b31802a297a469c4a511a52cbe00083f096530164401c50310052c962f485ef0a1e2c8e211913f07de00042668a3892c7184c2138036886710cc02c44f188ee140c4b184f107e1244613e89ea88ef11dc4884afb84ea165a09ac3ef227a133c09a47fb907201dc25b80e105862daa3e7c53109dd1e2e3fd809707061f3a2dac1a500ee12f40be82d507021d9a2cac27b135a271c2ca879b06ce1ebc1c7908b089216d43c5819e87cb188427583e509dd2186309886115f6105a328c61f110614cc1f284ea8aeb4334328428180fe1614140446380fe15d423143238c6e0c8a3adc3410eb52c8612c82551a912c763028b58963318147bc4b178c0a375a4f1c57913c52bc631b83db221127ae17c89eb15e21b0258acfd9022a38f2586c1151c4d2c2630286030c0e3c4a583cf93160718147d84aff8c0a3bfa57dc42d00b12bde13e904f215d056e1d1839b07760edc0ad4af5884e205a579c31102ed2bbe1778f1114920b6459186e5191528560178177142a0c04185804d0d4a0b641be86ac920b001c4824aed88fa005c8a94aeba27e3fac1f84ae78a360aea143c287069201322afc55f09d52b8e2e280e087cb00bc1f24ab18a7616fc8b0491985b20b6c27d832d076e0bd23a4c1e7091609d425b47118a5a141402c423b8d4a28fa064c007000601a403180c9058608ea386c2db0e221c3431a87488b5f36dc1c185ae8d33000c1b188431562162448c81828527145c3ae425f8626440c0048292842b085412f434386861a648ab4add89da0b6464081828f93125c3e48b5c95b3124415548ad943e247428b88ac95a70b6c16c84c7190500e601c80c495a3003c52f41b5804e06d2563c3350be5016e02d8c928843028c2104abb866e05aa074c07701d12a9e6f2900d09224092552c32f066a0b5a466c32f11992a762fd869d04361b8436882790c62150e2ab8542817f020406a812d0952218c14b81790cfe02fc0724a5f87b6323a526c49304fe434a525c4970f0128fe2d782d706020132365c81302fa06142d186ca945b146c70849e193c21574507c4a700b1282e3028e8693fb181470549f19e2a18147a04425884a148c20b47878f0e058a4f2c4790259275e4eb80c48f0f0cec3c3492d84fa1b5c33048e18326120246ec631179a18aa01bcbcf0c5500d601b88e111ba00d4496498793ca261c6d549e5986209ec13f8f5c93c715bc02c471f8dba043436883a70e3d2416189890493ab1a3c17244678b8a119a4e9cd1104a6367a466c2c103d208aa416c31d10590f962ce826707c905ee16c817b05ad20ae41584291199273e4ae8a3889f3009427c40d78b0e035a3a3c5630e8d1b6624986d8815b178405642b980520ae2230c00708c10f9601783e49393187c525492186aa2fb2419c8330b3d1fc62e689208e6b16ec39a425f804e1fc2039c07304bd22d601388b4851b185414649c1869220fa07dc02701f524d60088a4c902f12bc49a470186fa1c022cfc59f102d159e2ae85668b2f18542cb49b98c3631f22e7c5cf174126d636e86a707062c8a13cc6d10b8e1b32087c55d0a6610ac086827909dd017e26e805f021d26ce02681b3044202aa41ec613107923561f8861111aa242c36e85e1179d26c66e186071b31099648a8264935f156402c49a18c0e370a4cec6031e59144e30c851293370ea41d1814881430284244495f92be094c12a8d12933317142e38680932f181c6dc49938c0e36ba4c8c4970922407a4c7c4d10971261e4c38dc4931b15642ad86cd029231624c3c27d1b69170607084b10b811b0e3618548930b045c6fb45698dc615a220fc41f1e79260e160862e92ff080c4bac25314c1112e225825304aa34824b8c4cf0c5d21be30590288b83128402c44c19bd613046f443918e2217043854045873a01120eec86f072207724b7c61d0a6610424b3c8e50afa01624b2c31501f214dc382812a8d9327a4189861f1209092e03e835f0f321dc4125466d805a0f6418a80f90c3a19b4300431986320c2402646a585d20bb402643e98b0e2a54421836322e21a94569870d074e18d436483e892c718ec2c1845a92bf343412b8da08df31be488749578946126402c855f0a4925565ae827f12a713d43e0481b90363a4c4a8c159142610e405789a3044e028c4a6caf900d5206e3028e968af7206c23680ed100e1ddc2bd494b8abe1aba49ac029158924c613d906f126d24be017862103ed24962bf87ee91a7161403f845d0946126427684ef0f6a15542d48058867b184c213862b16661b7c2af833c907b109c46944c580060e3206bc3dd00fa11c41b2883d001a061406b83a9098920ce2ef85e7106524861ec83db01a612d248fc3a500991c0638086b68e6b0e6439a49198702305248bc02b0622243a48ac5e10bde150a489c0f507e124462398058859f1b742fd890b0c620b3c115490f85ae24160da82da920301fc2bc85e10bba2fca47fc5790bc2177427785c517e504be24c812e91f7)) (q (ReplayFast.packedGroup 6 0x1ebc3d587ad21b61f0c3f0892b0ea61afc07c8ecc8ea70c3476646bf8c6a272c617860f05ee076c28d8a47155e1b0435f848b08361cbc36a86770d0218c43ed87528e6b18d44e58c168a3b1ba417b851d022a396228ec497050642b44ac87af0f56147428d877f0f861e3460a892b114a03143cd8663103a21c439a4c159d4203e47d64c0b828230440a08c0b1fea1dbc8b888511f4e0bdc80b9019215a41344954c0b8282312c60586351396214460a4c4b82820a0c3b7917105ee42b43d587c3022a38ac5658e569893181c7354c458c1618347e9445788ae25ba620c6051f690b464dd82d10f5e145c845905d09dd1c662998883104a13ac2f78719109530fe3058eb69873145c50f478b8c7a1f4c3c54c358c163b6250ac6790d02266450a47ff8dba04343ff86cc8e5b1ce431a83bf0e171c2c2d0872c986718147c941218c220482618c60d1f9930be3068fd486b7125c141835a9853181c6144c2d8c0e3b52614c60b205d309673086051c753086303860b1bc5307e30689a0983b18346df4c1b8c0e182c8104c178c1a3e4260ac60d1f7d30463038dd29817181c80f4c09951e0b62603c60b1fc923b621a88c48b13184c47641418b1205025e8c1171d392d9e41c80a70d1529d63068bd094af282c73f469996ce3662344c6071d8116262c48a7500f60f6c34c83631836457a2e5c4970d1214620a0c07f0b1229d431d85cb00fe05022e5c36314ae172c3894a57a2e20d8c44a8184828316241ed869922e20d8c0068141030921b652b8da086b3125c3e4886d06b1012e009804a9807001c41e4bff8c0a368228cc7af0f8e14625fec60d17f7181c7ec4bf98c1a2fce3038eb297db181c8184be18c1a2f825f5c60d0c0e3f9a5f4c60720592f963e387af04fa41144a481e697c3182c7ee4bdf8c163fc25eec6071f612f6e3058fb297b3181c7dc4bd584062d4a5e8c6071f2927863038e608fcf171c3f3495d8c1a182c6e3492b84f62b2a202c60b0c0e402206dc95d080a005c23c8bdb01b624aa4aec075080a42dc5ed895d13c12f3e3068bca979b181c6e54bcb8c0e3f0a5e4c6071bad2f1e3038ffc97872fac7c74bbf97f236f25ddc60d0c163f1a5dbc60b20692ed6305900095a3007c568467f80f20a5c33f4bb185060f125d6c56b068229325d4c01307192e9635282d697030a0c2a84915943e245448e478b8ebe2774262878a94e315d45c087fd0ad629c48244ba188d614845324b9d87ae2e6e1898721153a14e44b44b97802600325c9c27507892e463738a9f06720b5a5c7d08b105114e636e8538971700bc3364a05804e0a2c5024afd902e2bf43138732842f0c4c138825f05b623ec1a986e1009a0a1c10b8a24942b1a3425a4711805e267c1c589f907ca1c4450a46f78dee11220efc0590856077a5c3c3d721fd2e0e62d82f4970312445bec6b308912dd623e83f096e329cc15d4b6d805220f2034c43900d12bce27e8427059d23ee47d82da94df03e418a88fa94a314cc38f8882943709f4247835a827b04f404b435b8dae0d6a4fbc46502b1273e3e690b1067a29ba415c48f0555008e00980231055272627684eb122b15ac28b9082922309f437e848f05ee15441fc90d510611f7e39889108ed71a8c316474388d2022237ec27d03ce123c20bc76b0f5504f609e800b2249077e01481df082d1be6277851714c91b460158af28a87187c63b893f127a03e410b8ac684f31b7430f83130bda272413c89150a861f7c01b45398c3e1b34368827913ee24fc0fd89150a861bf20dfc6dd0c3e00bc272874314fe05a429c82170df206fc4da492f96561fe23a1c02f146224bc52887cc847744b411d46f98c3e0c640268a1b0ba119b6189890e88531a9416c42fb80261874214802305f501a6009806902be2baa17dc417139e14e417d42cf8c220f5c36e813b059e18c41dc832f066a09e436687df03161be43a140cb8dba032a29fc53f0cd90dc6016883c86bb006401d42d1892e0a0c19840cb8dc20bd2048c3d90022008c0068011044e1d8c048835d06e2032c1684b6b802200ea57cc9a314262be41138159087225440a985a509b201aa5b4c21305de00ec1928c6305b200540c38a588f1f226431145d3842200842e9804503e5188e0fa80450c45077e0ef84148ae34124247878e886f15c463f4433886e10ca5b2c35f01f126064c0806496c744d40264a4389ce290a4d7c5bd135d1b3e2de86ce96bf06b40704b5b834a037a419c77b03090ca619485231065077e29181de96b3094c57b4b5785ee16525a9c25312612d3e1ce82a293e7122c2a849e799560592392c20319d51bfe39289f30dfd048e0918a7a92e7142485b4423884612644f383f08a4b14942bc84ec86fb0df44b940b5802e02d2489c5030b0a13bc48987ee941f10c41f7449b8936283a2fac6550be9279e000800308be17ec20a45f58bea0a0c4f348d380fe1614604845d20b6234a5a2c55d0aae13aa287c5dd0bbe143a2f2c56f0dfd05462818966810b02140a845138a261c6415a45a58b4a179259cc6ab16721a9a3b2c0250ec90e0e27784eb0afa1792088c0131845027616684d9013a0144088432b86561cac1c1883a968337646ef87311bb92cf67258e530e2e393a59cc3830e552cde1bf826e92af004c60f45e38c3a255c2f1494b9356258c000894a965f) (q (ReplayFast.packedGroup 6 0x44c759462787b2189a34cc699023e27e234cc0cd13f11696302903e819b0a3c0668087084e00043338ab6884b0a1421285a48b5716ac3068c3e8b573a2c3048e7e825f257434c411f825e0a3c361811f09a236da255c5e70bbe148c43040cd851e0334255868d0b5512ae147868d095527e658489f9180e3c3a4fcc6090c1a3cfa477c1131c89083610689c100991dee1af807d136e27043bd483f86020c2c477819d107e01324edc27f0985262e31c824a8a97152c18f415b86be45f40ad84fa90cf36d478b442d802a20da09fc43f027e199409f86130796086c4338a7702a300641f98af3050a1f940a8842d0d1a0a3a433c613027e0f2c10d88258c0a0f4a38cc1131d2d16362c6827f0a2e276c1e2421b8c260f6410989f9005e262c0fb820b10ce2da444c8601043629fc31682df05d60ab222ac613064a2bbc28285010e06267c22a442d8c2610b2332c14b023910b6213801915d22bcc14287e51722237208ec3d90276219c29986130076209438c86df085a199408e4b21802a00ea579c019107904fe1f4813e953b3d443028f4c94a318146d5498f8c0a3d7a278c4ff09e11fee01287fa8a2714d428945e395e2178a38fc6110e3d1ea639c87a8825f04bc4c744af8bba12ba4e7c61114a1252e3108b8a842f185410b4913865e2d8a471c01712251bfe1168b208d8717bc4a5430986122a72171c5dd05c506fe0df8af286530ca42cf45af8b5e1bfa239c5590d850a3e30989ce826b11cc09a4287851e0a1a2d5c4ff11c50cae2d5832a958f161459746658c1e199251fd12d147d24ce2688932814316b405047478bbe1d1a1f5c5bd07d51186000846081b7005c06d4a438b3a290a204c3d90811241630f890484cb139c1324467899e119a1f3c3e711a5108e23984228fe30b0456344d389a61fc263bc61f18ed26362ef898c8f53185c3d44db991161c0c0efc52303bd014e31c8052931f052c3098249139e14b446342498c260a1412448c7918e00044c78a30918f109c4638a7a9b6f184c4e7896314b60f2437345a18b423a6a2d2c99f11c912ae4d5811f0246000425585a5019936d63058ff29ab3181c7f44d498036003253fc61314fd2a8e7cc86518c063e52313c619220913de17a837f09ed092e8be824b07461e6209fc6510c4e04fc0a583cf15460d7c03e89c522fa13ec40083b702b60bd46a3c28510a52a8e1e787379d22044c70a4651827e194420c4729912a05f2328c13f071516860898e24871718341a1c6071eb504fe309802f0ca2243c1a1813f0715120e394888b090504fe309802f121e27e4328813f07c90e2e309802f121e0f942968651087e0f3c2d0872907151686309802f121e0f94263852d13f210fc21580590ae626dc2d0472987a212e426887290b71189e3138737079e29e653c8e7a8b1b124c2c6894912a91cde1e786270c0e0f4e1e98e968e230d5435244118c2613ac27784110aba15f42b984828b4319041c542e38b420b8c2764627805e1944310890f06860f942918d47027f1c445c8813f0806189c3358aa28c4f100c31086270cce25b2313c5b90cf104fe0178621082a04fc313896d0cd207da09fc02f0c4204fc39b4d47887e188411683dd1a0b19043004ceb822635f237dc6fb1c7d1636491858d11811ca618583010e51337e74681131c21259e13f83c491cb259c2b988e48e531ca45b18c9985da06ea55ccf17153f18147a14a398c0e387a453c6051dd9086e3738a9f04361f2a445c57318fd12be2b987b50b5213b215cc8c11572285a124c9ab1462141c2968b230971026e03885dd032615cc3da40538c320f6415c84af102e01e414b8029114e038c12484db00a6026c445449f893e28e201ec1550079323e2c38c4d1529320e3fd8c5898fb01dc4ac4c798ad60d8c25e4c698c0e3a9247ec60b1c8104860908bef11f9101e303840683bf184c29681de8a3b0fa428e433184fa123c1984c4d8d1616a445f451d8a3a3134634860718c231c676a81131cc131be0898ed698db32bc0898cbe98d3181c28e8c6118cb045408b8df498c322e45cb4c57822a395a4c2c1151309314608a8c4f822e32823fdc1a50ff531365fe860d18970454617c6071c79305e1ec90888bb3123c13e85d8982b045408b8dec9817045c7564be582263ac25cbc363108601dc0d28783070245a2557c60b1ce52a0e2478be521b6422c54142738d1e09ca4e3c605201125661eb801d172d24ae303860d1fc50bfe34782fe91ab181c7f148718872004c46a47ff8c0a3ea23afc0790ebd1cb63038df48b2b376c3018dd688e30fdc32a8497032a0a9443f40d786ca01f41ee8587121a11c406b43878c6a1ce41c3872c80970f5c025451d8a3a16541f48bc90b2a181c39ac1151b0116568b882f707d21ba439a85950ede2f743b7870c8b2b124413d85950bb204cc3cd47358e6a18d44e5860710a218347e147358ede45c417b83e90dd21cd45ee86071cc240b424981130b291cd68b882f70ede1ba439a47b18c0e182c81e47538c0e182c7db47358e1a1cd430381151cd51cd624981170b291c3630381151c5d14761f4851c81af035c3d8800c87d324342c383e906c616bc386451d8282147460846bf8c221ffa28ecc0b02821dbc8b882f70a3a3e9c4e387ab0f8624ac80b451d828245c417b81170ede0d8c28e8735138e) (ReplayFast.packedGroup 6 0x17bc21a86e3006d249628d89228ed301fc025472f8e5e1da2438c5851239213613e81e69093190c77f484795163a1a321c6031e05113e2278a5907ae0fdc0a08b9b14b22ac40a08a590c862a8a34ec1151c25190e574844f07ae01fc4ab82d514b21a744768017118a125421886431e72045c746469d94b2113c1eb807f12ae0b545748847147629642278ae9022a211a16ac6150d3a00ac18885ed0cbe07ec6a08741054e0bd41aa82d4908f0f5c03f89571c123ce44238d9f0f2e197e013869d06220694426875c889f29640a0865f0e0e2124227485d8c22004c21c815910e2237436f8aea90931c1c08a879782263a12383c61114de24f407c86e10dba258232fc14114b22a4438381eb11da23142188ae915462ac432188b91091190e3988b3300fe11fc02c857f124a17343cb818509161fdc1a0878d10ba2554379865f0c863682574ca59134d1c1e52c87071563383408a8f348e0f29640a08a91134e1c1c551ce13022a3cea383c707109321246ff87df1bd1212642487df022a3a123efc5210fbd1c1e03f804b108e1cc43838dff1c1235e428d86c10cc91c1e3838849822a3baa383c07f0096211c42481151e661bfc57b860305ee1c1c79b4849822a367a423c49704fe1db42a8851b0a4220bc69b8e850efe012c06280ed19991b0638382f70d82211c42490db219a1d242004707804a069416b875d02920ba43834a99892e0a0c3b64a919e7229f608a8e1094b30fdc2dc4a479c26044c74749f38aea20c44f5c497170116e64b2807f0512161447784ed09de247456e850309d20d2c0c4845d02fe171425d80f5073e134446985b8939f125c52348a5892e22924d3cefd12df045470048a3927a0c5401281a518b6228a4b6ca990ec923be2c284ed09de155403f850309d223ba4b2c47911c642da292c507026a14922b7c3050add23be24d845c91cb269c77648d38a6e2594277447f802e01c423f8b1e906b12f40d28ab1106922d60018c02910729f479948598aa23ce241ac58b0b4605f23a7c01b10711c0e3038f788957163c249827f181e2d7212ac2550dfe207c6eb4499935a19d413e8dd887cf15b41e243cf80ee03343b2915701c206b462c40cd879e03320efca9116f103360668029106a126425581db07ce03340148ae90c261c0c0ef8859180d12ae1f380cd00520f64574861309561c0c30081df0bd21d3c42c8b4302262d1a42cc50515dd0f9e30983e71b691d3e44c821314b222d45b486e70c5a0a6402682eb05bd178e44c830b041916262fd824a8adf0ba416b45678c7e092a299ce01022639f2296cca3022632da291c60d1de1128e4778eba893f141417686ac8933033401484ab0c26052c47244838c0a3362209c21f19190f9e06680291b71052e014849e821f29d420740cd879e03341f3814b019a161408784ee87972a8c10dc6091789052e06680810c7e052c2c288d30e9e21640f884a30f6a16b4244410f819a01fc14088d30b0a052c291852d03821ed42d680590932135420a84ed0002320434c40cd819a043a08ec6031f9d043e1f4814b0436184c08784830796047475784131691120e1f4814b0436043c092811d08260f961f284258c12181481043e59f9e180c7e9414b87ca0f9c1f280cd82960332124ce83023f044c70340cd823e1094066411f8492047a226c1131cb910ae5ff8d9887cb0f94215861307962bc42c288d300fe113427684ef0a4614b43da8567038223746408add17221b9464582d6885716243098533110613ac2b785e312de212c67343d1893210ac1e8441197563b4c39f42898b0a01fc14443e5821e30fc6f183cf021e0fa44f58f2b1b3a3a0c78583e51dd2104479789cf16e5104614183e908223cc21f2c10f0c4200bc36483e5121e148c296860912da120c79649eb93d60fa4087860d1faa273c62249eb9bca043c1f48c1d021e18347e88eaf1eae3f5c141841185f21cc40f389eb0f56145c3c689f3082137960178621121e0f9429685230d92043c1ec8c45090618026f1c10f15e2101a226c8d30b0a0f944b684ed0a5a11342b383d099cf10ac4f14ce58fe618b261fcf0b16eb18147944b5185b6131c0c04b1396ea0162567c6031eb5250e672860319cd23d639889428ccb383c3018e0a8827292417782d90736104a2aecd850a6b180c6c045138f5e1f1c58942b5856a370c3018dc6856b18145a8410f87d2043a0a8cdf50c0a37ba09fcb49159d043e087843f0cca043c09f815100760bbc00882d90a260ad40bc88f48a27292417782d90736076c209c31f0782343c61d415182a2047c20944559cd6180c7394413887e104c6038db4882714d401684eb13f628242ae851308250546087843f0cca18641e5810f027e076c22a810f187e18641e581511b6936fe73786031ced36f675286031d5136d65678113169536ae0898e2e987f18641e58c078c1218145a48b8b822639b25a5ce3d0c06390256bc60516952b3e75b86031d652276302889c8d33075c56b81d8821f0fa4087445789262b3a087c699110614cc275814b13f21674299871f021e140422b4af39b12044c6bc46998d3210fc579824915d12d8e75c81131c8527c65f589f095d30f3c5744b2f9c1a2c260898e8895e70f3c2128ae994fe2adc0898a56956f27f47014a7f8c1a218630386c2884b184c21246c39c7a)))) (q (q (ReplayFast.packedGroup 6 0x175c77281411e2e27cc2a78d988baf0a0448b4471807204444698f1515ee3b9413e81411e2e27cc2388d988a9f0f742c284a7989a13b2238c11107ba01ec836803902823c5c4698f150036161407f84ef0916145c3b6445b95ee3b921accb670326201403085270935044655881111702044452a402180421b22149cb731de904461ac8efd00723c3408884a7087e116c775827d0526367c23883cd1a6e1acc34f4293891e153c3fb87ab20920a4c42644a786b23bf40888f2702823cec22d8eeb04fa1c1c79c84a713e6367a2dac5751061129e03f801f19222b441fb844f0b3e122c17b874c86b325bc08884a7003e116c1ac848f0a9e2d0c3fb8115145a4122253c96112de129c0a08706894f044408a845b15a205047088e13094e37fc28d844f04fa122c3b6459f834a0c5a22dc31114050c5e00f8c930eaa057c0278ae30a81015600f831d127e31dc30f845b1a82015418b81a5054d116e18e8c7706b7015464941119562269c22d811106b6167c2da85d7168e33322ebc59f0b6a123c20e8a6b169a1fdc235877d0f86202c5a38d371692367a2dac43f00561b2442a85b5199a255c66845b5891e29ac3fb880b0f1a11242da8f3b1b3e230479c45b58c1215b42f68f488b3f123c32f854f0fee1eac8248a6b0a2e331c2eb875c8a9f1f0c40584490ad612f41a08363046e09f4775856d1de9044601c835b0b6a3b942cf8d991e1a153c77281110b9516d601c835b0b3e366413f848f00561b2442a82091e2d167e32f8ee51e1a167c2a7ca2301f23c5c1a0856d0a9d167e247859f022231e4841435b95d20d6c22dca551701032e47d875901950d6e01c814108b60d6c37582d50b6a33342fa8f3b14d61fdc383878d10b116d608a84a78e0e37fc6bc8e131c22146c54c435b9e2e366424b827f0412150c07c8ee5068218445ae835b0f81116e0a0803907ee197c22d80ff0e0e122c253859f0b6a0bdc3fd8a6b199a045465147fb8ff21ff43f090cd109a3bac77a89251de51bae24b8bfe8b6b00940d28ac90eb9167e7728f1704fa082222dc3db107200e400d444f804a06946d2876505860a8c1aa83a30b690a4e17b829281ff00941ed8839034a01fc6d28765013203fc5a7817c841304443b68f1482233c3428d8f148073116c01c8f01089e3cac10480130222368c0498a191ddd082601c8b2f0072116c1f48f471e02113c79583f7068a104457b8eef0b3e0a946d18195092209ec5be88b3146a15ac375820909d9167e1fb81a500ee00945e284eb09da14c429385730a9b016446c83ef0a6713642cf876488b700e479a8a1d007300e422d8efd0a662ea44244533807214cc01c845b1dfa0fa4783844f1df6123c1fb83451e0a10444e4873105aa3b8c5e282a51b2e06542a6445b92de00e622d8039089e2ea43fd8093123213bc2b58a3311c9246628b8a3a8ff72ea479686031e5114de29b84ee88b700e43fd8b9b1392245422d834517ce15ac27785171232299403b807106822b4a5f3ca791467123c22488092096153c4a4884c923327241fb851704ca29941a082d910022b740c1819105e9116e3fd80391736245422d89190682299428b84ef0ad6153c5198ef294cb41243fb87c3046e09f453c4a33a106153c2908e7a8b9309942a485c902fd116e01c83e908221fec5cd89c9091e113c1fb845b1e963bcc13e8bc5054a06546d38a350d3722cc34d8209841228ca22dc3e91392123c1fb8bc517ce11242b584ef0a2e41243fb877d0f861e345328b4908b52f9e40486d714ca1acc2c68ef494cb36545f38da888b7272428b853109ce4124532845b0fee11943be87c31016300c00183bc98072b742558341208a36525e2c4ff11720fb42738094973700e41f4844f0c822c3a3fdc039089e1fec7748e0717363cbc1a28bab82263a0a5cdc27d07d23cc41fb87df13e63a0c6ce88b9034a01dc1f6856b0ae62e9c1a082d9190a05f23fdc03907d21fec5abc6c913d209c430f8313050a23ec551c33905e91fee227803907d23cc41fb8f2f08221cc43fd8d9d054a125c13f89550eda28d41a085170e820b644008a1f05e91fee32f824889c718544874039954600e4271801318fa367c3fd8eeb143315d4432c7fd101e20a23fdcc7d1b3e09fc00980210d923ce45c0848f10aa1fec79d80c70eda1bbe0cb85170ddd138e049848f10ca31f450c81171b12172c2718b7c963f1f0c40584aa90cb004c1eb801f10720d661ac8864947727dc5324359862a03e45118341163e153c1ac856d1b51219608a8dff10ca384237ec82b1b5100e651d8b9b00722e022ecc52105f2176201ccaa3199a3bac24786fd0dd200e43838f388dfb049479d8c6122e22d5c6cf403984fa123c37e85510eda0bdc41788310a2e436c3bf90cd0eba0ff451080391b3d2e6e57b8b819d0a2de60898e0895ef185448b4a3b95462bdc5a3811714752d1e08a8b4696e7172c6d44b1f9b2a2c7c77a4b4980e212aa5a3cdff10ca2d0c70848658a3620ac2ec88651c252d0e511870695ef2a8c57b8a54963f15b45264af7822a2bbe2a18e11105621547094aa3889e2a8c7934ae992c23c9a551c44f12c12a4624b827f0ed929be05b8e0a947739ec4a08e868ff71df486387f7101220a21f6c3d7189a069403b83ed117e0fbc2f48a5d0ff5258608a8e0692af332c4158cce8dc7) (ReplayFast.packedGroup 6 0x45f4187835f10020ee44e2415b80720294094824b0bf60d7c400807907ba0fdc27d815b076e0eec32e829512421f5c11581f9136e027c2be80e50966296c4b8445b80720294220c07907ba41b41af89c5034a200425e817d0ae632141c0818f137d0fb608f85b1187d0ee6176818f18aa033c090429187721102094c291049645f44e28c550bf60c2c06788ae823f029401c878b023e029401c83ed0252245410bc07d06be271440084f682530fdc08f83ed087e0a9424780a50072209c10b8411139224542b086eb1c2637a470887310a42251c094834e87db02941fb83ed0b72381a1f6c6fd023e16ac01c83ed17662eaa1f6c3ed1e623ba422d8f2f05f23a0a37ec7110dfa381a388c5ab17561bf601c86f98c7e2c3a2d5c0a511a6047c01c822d104e0fb47988ee91b3a3cbc54c8517143e16ac12543ed94b2029208fc11f014a2454332811f014a24541f686eb8226211a35bc507123a26d435b8bc0823f0fb4375811f007202941f686eb04121b02375c0a511de3a0a1f6c0a500720fdc47783ec8d83044c33246bb8c7a2c3a1f1c3e314c51a6e20e852588d62d3225fc1131d0d11f614183588413082431f8524841318fc10484be877b11f41de454d8a4e15322bcc4310d9d068e00b81a2897f0fdc283891d143e17942bc85490ab22ce2104c507123a287c2f281350af2149c02c40a595620294104836c88830f241818ba48413029401c85b114aa0d7c3b780f904110fe608a8d7886b3079c35f872f0f550d3e497904884132a7c1ef860513e220ac79440a5956200e41ac8f0d014a045c7858e7f0ede3c5c4158b651e2902961ac8f0d08820d6401c84bf1e2e02946cc8497069e3b941418bb304110d3e25f8f170c7e00ac3648c2b0411029601c83db010241b431f835f102a06940be834f014a1e0a1acc3590ede00e21acc3590b620fe45c042f98a420be4497878087f33c9c79d803907f2367c4138eeb0d362d9479c469b93d62ec422bc82f0ad61dfc4db819708ad0fe601c83f707db01e41f643938c2a26221acc11714aa1c1c34d85b100720e4c03e8a7d00720fdc08a83ed06b2384c28d882b07f10fb61af88b9034a0fb40be85a3190a0b6234dc5b107ee1a6c2a183130a72211a34dc393022a2bbc70345b18ace00e22d5c99d17c515a6308862e8a9f162c45f452d8c7e02041db83c3055216c222dc48f092e36721fcca991dd10e4e7428e8d1d1e20ac74143598dfa3672149c57516fa1ff45b842498ffa29aa021caf7165d00e601c841f008600e40874111968a14040af85270ad1029e1ee81c106b2153a04cc50113bd010e08883e9008602640538111007209245798a7114f109264e4848f15e609fc12489e90626187c16d88fb06821a8c3e4885f026616aa124cac10492163466f42499d1e3d2c52585210fee24243be87c3101611ac5a48d3a813304441f483f7014e10fc02182a5091e044457b8195068a27242088249013209fc2c68a350d363bca124cef5052603c65398a328133369c4888d948087029c0888039008602641f483dd0fae03c45608393022629e41248d18872739ec6948249946611ac2b586f881e30f743eb8ac1042a03c40898e1117423462078c48f1d1e34a4746846b14c6202436b824881330fa404c80f1091e2f9c53c852d0ad609f420e84ef0f22145c17b83f914c903c678b8ee504fa28cc488856b1e2a18442778a1b0a2e1f042b886f1046d0266013821515820264089848f1c22384c559852108e21fe413a87e10726450204cc48f196e3a3c7468a6b0e621fdc3fc880b0fc21854224890f0ad60bdc56184ee8087029c08880f100862bdc1f483dd0fae0d1424783670ad628cc77a8ef30e621bdc30483411de20b641768782808704440538039139200941ee81a5107201dc22d80430a2e139c82484bd0d161fdc1a080990f8629a4077445b87ba1d3a124cafb0aa103c6053811100722a0c22d40a781e2029c12444718a421db2053c0a708e2044403f858509de145c5ff87c90682236c16d40a78072044423880f1014d085601386c8814f161427784ed0aaa23dc54f8a0b042a161427784ed0aaa01ec1fb86b10fbe373412d85c908ba029c24a88a684b7161427684ef0aaa15242e28900842b27c429789f90b0a0a0403d888b0dba126c02c845d09aa23720e0c07b20d903c608881c101e2367410a83e91e6108561a28f2f0bea27cc1a088571dd103c60e080f102220d1479783dd0fae069403b825b1e620854774827d06ce15ac34fcba70682129e3c182d9071f0e040be436787ba129a10ac1a5062231744f782db0eb2085438882f484b70f7464741c181e211c408881c115a21baa0e0c0f115a2153c08840f1824a11c40e08ccb083a1a7c6ce849704fe1ef45448a6b0fee1df43e1878d018a08dc33180ed01e20d9c1c785bb033e1e7c898825a8d3f11c40e0811115ee3ba41a28f2f004a0fa40d28f310e62182479686c10a2e23a20e0c471022200e434f85d70eba234c0a083f70502161427785170a62149c14981c100c2122c25d84cf09a21004315862f0ff21ff436a81fd0fc2433435d8a211de51d7608880390d3e1bae03f858509de2b7428b83410f922ffa34fc3dd00f641b41ac802507ba01ec6a445f5892e25521acc3dd0b0a0d64411447180723c2c560803908e22b4408888d31e2a)) (q (ReplayFast.packedGroup 6 0xc1c18e8c7700aa20b410c805b0a7a03842598a5d099a162c4ff80c085fb045408b8dfc836f01dc013865f0622167c8af81b705fa25aa207c165004e1b242078115022e26146fd8dfd105637ca22cc17708b20bf2231c0fd001e294a22fc0fd001e018a18bc0a50c920c5c70483110f2d0c5e05286490622295212ac6072065059624a809d02ca0fb401383db08ae09545dd81778c2a180422c817684ab125404e816507da2f1c01386c902ca185418b8c7d0f0e2c6c24a809d07da151c13685f70d12181c8058cef1c96147c12a445986160c042144317804e1b2403d84950622069418b865e86f730d4305837a88af18545024429833a10a20b2c0270d92103c2a38165092a027453f8042889f3394317425582aa24a20b2cb1b04da31f42078615092a027401386c90172113c021860718523b547d88e61206233e4371852104aa05540b28928889f103c24a809d008610ee3038c64886b045c17d440f8622280c32f409d8c36027202ac055060d027603d84a9053a0274096440388c6122422f43f58bde10ec0818a0100d50e5e28483ee86f7044c73242fb8c16181c76f42f38bde1b7c154c435006d07de5dc862e81af0bcc356409d804e038c04e81f680db0614036817e8183069403b84bd06f605fa04ac5dd0bce1504042404f812a0fa404a80cd0caa035c0278d9b01823b9c14182fb055245f478c82f7092642b43cd87af032e422c82e89b681830bec04a80cd0caa035c7028589122e030217dc095019a195406b804f1b363be47928e0502263a041a28f230b1a3c642dc81bd97ee3c22027c04f012a033432a80d71c0a1104060404f8caa035c04a80cd1df23c9470283dd05f63b9c13e81bd072e3c240898e81034a0d140128f23080620640278d33091611ac1fa4403812a23a428b852708060bdc16b8abb0291100e5d781e6872f09f403b865501ae02540668e0502263a0445c8367034a0d142b5869f1e4506f604a80cd0caa035c70281bd1e310bee04a80cd0caa035c7028af7018106f605380c182263a0204ac65507da025406081bd05f63c9c79d83971dd6382404a865507da100c6cf82830926044c742853f1e722ec422b85508807195404a858900fa0d7c1f681bd1c120bec41a8796872f06f404a8e09104e1e5a0dec65507da0254060865503790bee32a83ed072e025604a8f3305f62a6a04ac65507da12dc17d840f0caa025420182fb187e04545378e1085f719541f682fb0a7e2e0432a83ed096e0bee17d8b8114aa0bee32a83ed005a0bec2018095084e26ac51886130b8a231c25c862b051e2c8c351884285f719541f6844f05f619541f6844f08b218740a5842701660b3c4b186e10d8a25a2227c65507da184c32a83ed0052113c32a8c6101291166201865507da188448b894b08b2116e0178621084e2c3c4d58a31119617144638aaa88b319541f68621122e00bc227c14b084e02cc01b85591195102e7418e8d1cfa2a4c74344038caa050404a43eb87b21c820dec09507da0fac0ed81bd08060aa461f84b70d3a15b420542a986be20541548994880706f404a858900fa0d7c1f68567106a045c52b41bd812a0fac1f684030d3a06f452a856d0a7e102e08a8d79176238420dec3ed07d6025420181db037a2582201c029103e295403e835f034a129a1f5c3eb142106f61af852d0c7e20544ca81bd119d0fae04a882714a902561f5809501fd0fd61fa855081ff0db4786409587d63bf479d8e0907da02546cf80ff1dd6100c79381131d0a14fc79c85b51181100e1f58e0907da044c1158e8481ff0fac04a8e0907da11643cb409587d63bf479d8e0907da0f64014881f00ee31f42278eeb04fa03fc0898e85034a14fc27b8f39012a14ec22d84030ad6162c2d1897b174d100e7758efd0052207c63e83d9097a22fc1a083550bd241c4151811f03fa0b1420584030c5d116e01484f901be0b843e640ff81fe1e5a227c35b0f2d0fae1f5845b089e25bc34e856d142204546bc849316f9113e2278529822a2ada227c96107da08ac52a43eb92de0fb425b869d14aa113c2b6843f07da116c508827d022a38445d38341034a01dc01484bd02fa0fac0fc44f78bce177c2a744b78a7e2952227ca5507da116c4b080ff894a03fc227445b87da12dc22d43e784fe0f9a25bc3ed08fb29541adc02f07b2457c32f8311034a0d6c3e5445b94aa116631083110f0a3254483441f8c762c3a154c2bf192a0aa21f6c043146e3c6a1dcd14722790c1e30f8027034a0c7441683070a550b463018f1c85873bec69a82571e5108ae016815a83f3168c2c5415b884628c438e89c30a5236da027c839096e1d94161804f13360a8a08fc96d096d010e06b841f01ae0294021811f02b6368c45682170071056e06b8e0d08b62c2208fc0d70072159c79540438086035e052803901ae00e41f6815b03f2047c8be831305ee085c2478a7908fa2bca08fc0a5023e0fb40ad81f90072291c560835f05a213ec32e89b70ad6181411542d193f245f418589c506be01f417686a500e62b743b382958afa1ca20fcc3ed02b6047c052803911a607e2115cf411b422ec477641f9891e45f417b8311157207e48be8311042e45f418889c905ee092c4e286a30bf6123c5ff88a705060b4422c879083f3366478a88f51dc9056e1f6845b023e10fc0ad89f90072) (q (ReplayFast.packedGroup 6 0x37bc18889b9129e2e9447e41ef8bda2f7a0bbc109025e2e6408a8e3f1c8a390c24b851b0eda2a4413a8e2706be2652097c093025e05dc30d81ef07ae30a430086d1185907be097821882ef04bc08483f704d209dc15281ef02ee374416a85431b1e0c260898d7e85ab377c6ec8b411bba0c24153c48f07ee04942908547069e2ab409885cf134905de0f783f702ee0c4c15382d50a722eda16ac3130a860a3c76586c905b6001c00083410b062d743fb8b8f0f8d0a3e13f849705b60d0414742a786260fdc30585391f6505de0f782a702ee2c0416a417782ee0c7467f8edb0056214c6b4839381da187218ec17704fe182c18e85ed1d963b7429582b9105e094c86d908b1a5a005c414431da0763b6480d82b90056094c4298d6682ef09fc0bb81131ccd05de24b847102ed0a9e18e82a686f709fc24b88570682217c37787c883df2f2457b8c2d11ce0fdc152831d03de406481680b7206d07be1fb81250a8e125c13f8bed0f0214843fb917114561df43e181ef018a2b2c42985b8863b044c7164277825e09dc5e443099b1e182c2f68dda85ab3b5c30585ed20690a9e75185ed17b509de084812f04d2107c13b82d5185909de13b831305b60d045f4849717ba09fc147c7c90266217a13bcbe9092e2f7413f825508e22fb2134c12f02121be45e483f7054a1aec5ce8269104e30b2134c07d06be1b2c1fb81250a8e181c8169031166a264413b426786261f4c184828d04d2000416b82db0eb217cc0268a250742234482186290c4a0ed433e415b84fe1e5406280c70cc620742dd83991206067a097c117022a181c09785ed1be904be303860b1cd90426084812f1b92045c6c6860b0bda373a097c10902b6099c6e081171b1617b40974267929607ea0adc10902b637044ae85ed022e362a0adc94b02b61392084c26702122f1a13cc5c3036109a630d866c8213099c084861b122e181c08b8ec084cf0424017826707d60c4c2e887cb0cde19c482186291589099e084826703f62ff2133c10907a207ee017861b084e28c40fd88cb0f0a17b4335828e83f720f4213899f15e2179c1338b8c8213116c2a2810903f609a48028fc11ffe3fd47cf827920060c4c29c8bb484f30ae44608253105e20c42c98d5684d3151422d81fb021209e42a183130bd62b6c16d834104d215b408b8a4d1d3d09e62a2845b03f604241bd860b04f2403c2f68ada84f309e42b681170b1e202436b82a70bda3e8c4609012854f3b1c4b38e9e84f33fe42f68269822e3af20fdc545178e151422d81fb062645f20fdc60b0c0e401c80681fb0bfe092a0fdc22d0c2a18842b681171d8200ac18885ed03f62e4c80941098a8a0f6c084840504f21c82084c545178e151422d83930c16181c18e8bcf200e185431d8093022e3b0401583110bda2ccc0fd8d41202633c46ad8741054e0424134873104a603b41d588d68c7710fc1ed862197ae18022f5c1171d9115164a585448b271dfc84587611691151631084e507a22ff2272c02f1462109c27285930b8a17ac1cb85ed0a8918860ad8bfd02b60f4608b8bf90bda27e20adc3d1005e188451884271296056c4658747006d116e22d861b122e21444e6865e88b72e6422d863a8cbf302c7e0463b8c2a2fec48b852d822e2fca22dc615122e2c3c31e845b0c762f1c48b811711ce14b231dcf9f022e3a7a22dc615122e252c22d418d88da06322bdc4910af5160e3be8b1e89e3140c2c185b30fce13c2025c07d0095187612985b086330c64517804c8bef0a044c48f948bbf1b7435389b51a1d0d361a68e6a8b73358c0768cf88b6b125c24890268b63125c13f89d7142d08263db82088b570f6c30d80468b47125c53540db8bf6036a2cfc6071cd9068e1eb81a28b2700bc31080cd09ca28c45928c368ac3013c706453d9c6a044c755453b891e254a295c48f0aa1102e0d2817c82970f7488d40fb8fca2ca2059c0a704b502762288a0f13c5015604e80550a5627e204ec09d1296015404e8afd0c42052c0138457084e02cc518896314b608ec2c9409d80aa03ec20580550a7602747d889cd1865027629d840b00aa027429e8bfd00aa153e30d8a268a7b239c7938f33016e3ce229dc40b014a015422b823b185114b675e8ec7016e3b02205c40b0a5a185448b84348a5b14ac02a440b80aa102c77c852d004e1b247918f19016e3c72296c09d0a3d102e02a80430c36027448b88e7004e045c205452b88ae08ea28fc04f1e3d1426259811e89f3013c79a44f7809e3d1a04ec09d0929138e7578eb510563ae2052c0a51e350d6e3068042862f16fc05641699156009c22b8169136a013202ac129062e015470480270c160594732405580aa2bf418b84e306b631ba271c055062e013c305835b004e115c22c81131db10c5e02a8317022a045c1ad80270c1605946fc44b7822e37ca253c6071ce111f63068d58862f11f402a41b7809e287202ac0270d9201540db8f1b094e0c2c180860b062e4002253c02709c5122608a8e28836f01540db840f822a045c6f8437b8c160c7680a81170bda3b2218bc4570851030671681131d45015602a829d0b2e0c5c060865f060f30b410cc11313c105de0898e6881830c5c08b865f022a1cb202ac055081e0c5c060802717c2059622b845881830f5c013845702ee0dea02ac165036e22ac03b8027034a) (ReplayFast.packedGroup 6 0x8416d85ab000e000465b83411d06107424882490eea1d8411b823504ea093c51281fd008203ac0768d29016211945de41ef80e62af4039811313f906e6146804c82631384098807313a229544dc83110c3600ac6a08ba5022a2e220ccc0730332367c03983f8833304c430d8073033206e448b8e84837301cc5bc419980e629f40cc813100e6153c0f781b912c22b6434e41ef8b5604c20dcc073146d06660fd813180e613e403981b68213010c28f407380e6307c08481310d9201cc1428c20826304c403981990c1a25742f68d8a833301cc098860d19d504c608481310c36245c2d5817700e63082098c13100e604240cc8c110c0e30840cfc9151bc106660668bcc826301cc0848c210c2a2c3c371891d0a0e0272039c0730262066418982db06aa0a345d289f883330424098831300e6031616d8355018904c6039819902620664303860d022638f20ccc10900e616ac30d891702ee0bec08480730c36245c2d5813302ef03344458d47123a287c2be81718a92056e2f78b45140d04ce3058607171504c630d891717f1032e51e84ee818b1b24142831304e227a430d87d3051a0bd418c8aa50dc219a4316407395ee01cc08483e9026205dc06581710266125c13f815b0a2e13ac277856b0c16181c30681990892130c36c88090b6e0e640cf90c70dae1e840628b551149066676885071d5d056e13f849711d61fdc3be87c30f1a2b2c0ad4171819a161403f84ed1b9a11742748bf880e72bdc0848177026205c40cc8ea71d9e01cc28b8268833318340cc407389de15f4275859d06be45f44e2807d03720c2c44a86a500e605f20ccc13102ee04240b881990a2e182c5fc84ef0afa287c75481b986be45f44e2807d100222541c782f48333182c30381991d423a7448a8ea8833309a4766417185120a0431f891718d104ce767860b0c0e3b8430688ad1d6504c60bb8109026204cc4f482710d92187c189827705b6145c1a087c907d223ec0f7860d049904ce3068171026205dc08481990a2e1484277856b04a214840dc81331fa906e628b8a1f0a4221bc099c13313b506660988171021205dc0cc81b884a3044c73a41b9837209360898e3e837306e40898e58837322b40898aae8333125c13f88eb0f2a1f243fb877d0f861e3406380c5142e2b2c331819904a2094c0dc834715221bc4841860b1ac23f546a390288373132c15e81b90fb905c63068131024a05dc08480cd00fe161427784ed0c9a373422e8517078e13a40c283410f922352098c60d026205c4126427786260b6c277870511a1093608489e90c3e0c4c1f488fb067245f4364827102ee0a3c13b824d1f2d09de4f4861f06260fa447d833904e209dc4e4428f9f22093614282f482e3042409889e90c3e0c4c48281c311f605c436e8752826305dc0848131049a18341478fad1f3622b423a428f824a0d7c8be89c500fa200418584af051e145c277857d112a0c740be428f84d21132126c13102120a2431f8bd8826305dc08480cd0a42093421f82a507d209a406681250a422a842b5864d078e104429e81131c6214841a78131051d09a68be82691541093630682a70c0e09340bb85211322407c8128fa90f0245f43fc82f716550a3e24b8731135109360928109019a01fc2c285f7049a13b20bbc10902ee186c48b80cd0d12042430380cd0226392a143c30b060207b44ea804c84d315ac2778219898e26da0bbc60d02120a9c10c817704d22d5c0668af71d8d09a6066826882ef086408480cd02ee2bdc761417784320a9c0bb8109050e2bdc0668ec90b1a3a7a143c109104e0a5210cc2a70212033414782191f8a2d5c808421982ee0424153828f06f6049410c82d5019a3f244f4861f0626241416d8bad050d0b560848b57019a0b521bdc0cd22fa0c4c16ac1131ca10a3e09282a702ee042414a828f019a0b52147c0cd051e16340898e52851f0334147429580fa0d7c8be89c5095e2004185831d052a060a18ec381009a01ce0398c8485ab044c72642a787d20422147c1131c5105de3068176850f13bc2768555095e27a418988fb0d461452134cfc9068a3ab20bbc177021203341348af71d7909a608480cd0bae1a220bbc109019a0fa40bb82691f7e2d5c7fd4269824a0424140858509da09a44f48271062623ec19c82778d460bd2134c58509da01fc0668fc9049b3734274845c843303347c78b571f4907be1428aa282ef04240bb80cd0226391a0bbc6b1024a03342c2807f0c9a373422e83c7158e2f2a084c60d021104be3029016821304bc0f7810904323ac418889b9129e2e945f04109821204bc0f78dc102ee0fdc7ed82a5049a150c1898eb1051e45f47c9424d9f9a3f6c7ef824d1fc21cc413482a71d6109a62f68be0849b3f6c10c8eb106220dec04b8f928433044c71d41ef825e07bc08a8d7c83df04bc0f785430a5907be0848177025e08640f78117049a3ae418889b9129e182c5d28ff0849b093418889b9129e2e944338ad91889093675d8ad91d5d07be084812f02ee086408b824d03de09a47e88ad91fdd09a6188802b092e273c3fb85ed22821e3413a855110cd09362718eba8433045408b88551bdd05de0978bfd025e26840bb823902ee2fd4065c3130c3e032c4f441718626187c040824d0c7e23ec16b82db06720a1c0b88a2482ef04bc0bb8115022e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce1a58173009a0414899403d802a05ec17582e7114200f41cbc30f09c100f600a80cd026e00ec01e8397056a01cc1f2403d802a04dc01d803d099b03341cb43b59faa3f443ef8fd681cf13b45068292807b01bc00a83dd20da19740bd81370076076c49083550a420b6c0c2851505ee0e8c2b58b45027e0f94519852b0c1e180401e87e9013e18bc33380e4807b01bc00a83dd20da00ec09f81d5099a07f407581e50f5e1dcc01e83b501ce22c201ec943007a2d2a295c89d049914560668db0899b064c03780b10a2a120427684cd02de039228aca09226623848a9413787ba145409b4529819a20dc5768031165214c41c144e3819a20dc1aa84e3006104de00a817b05ce0bac07b80cd03b626cc09b83bd01f620dc01885218cba0d542be915c826f197427f830d18be14c45948431026d147e6c880731d99146e02681b308251456057815915f213c600f871a89cb0d54271c30d05b513861aa82da89b3004411388b7015d11360088227015e268c322844d02ea0cdc2b24421844e02bc4d1843902b2284c210894c8997007403b80df034a294a261c011044e02bc21c864502ea019a257c513092e1c3a158c38d09e20ac224fc6031cc111d623a8e4e88ff02a429a44758c06392a15bc6031be904b672d8d850152393a08fc4a9025a035415b811e88e700b464844718fd2275459b43899a5e20e468940d78002000c1b381a50ad623a42ed8a430682102c3c1838901ad11a600c838c8387000c0e144638e3e13ba22fc7f520961d24535423f809a000400181a7106608fc478445b8c0a352a226c1d50c8a05d4031442b81da16c220fc3dd0275106624884931f89091612e81d5058209121fcc27b18190fb639d83ce87d706cc0ea43e3834a00940a443d18e2a2b7a1e7c70b0e250a7e14f81af01bd0efe7f68fd512823f9a1dac6090b490e1e39c8635151e0e1c0ec43af891e144c86d908b07c60ff21d5caa91fb10e663049034872f0dec1c7c9c71f8d0dee30486031f85086e10d8f9886cb086c328411d884a04721a3c27d17450b4680086031ff902a643290cd0ec20b44054433fa036180c80b432383ca078c17b8275075d0c767d586031f510c66318833f00d50bce3b0886485c70b5c64582d885ab1b8434287d30cfa1902034c22700d10b4647c8936849318f412442c3803a118a15ec61105e503ee00b80fa83bf0f7c0ef42bb80520f3a15bc5ef0a650a9e610886c852b17a423f4293819a1932147c723093d083644c820c851b11e44714277819a3732134c01d08bd07061ed81c084a317a417141998b8e11ca050c4d9014103fe0218f1e818b3bac02ac0550041030e1a085da808301040618d9f019a366c02180c50262365a062c0410186367c0668d9b00860f7406281271b3903160208da10082030c6cf80c50c0a3664262850709da13ac6a3856b1a1a176c1a082d905b60bb4263888b17290316020886c81870fe4020c199018603140208efd1e36189c27c40418186066406280211dd603fc27c8f1b15e218647998f2704f638240118ccd056e34dc00b81130fda01020ccc0211422031451b81b70c4e06645788960833318640cc8529004604547008d191946382c13d82b6833314a4429802d14a9021e31e8086821b0d8c60440c581860084062810d1dd6010c128843f04d2262c77e851921160662134c491008638240898e8513163bf413d851921b61dfc84582bb0faa031c41480890a2e106c0cb8001002611941cb808484a3097c79341278c6e42f2086c10d00422842086c25104ee043408a8e1115ce1fe43f0851b008618d4550856b024d07ee0098864821b04341288277008618d40628b870042043c13d8268821b010c062825104ee07ec39c8aa10a2e043213bc2710922045470081bd1c2509c64c5804284d3183c39c86dd0d7e1b3424587a884a3094461f82678086097e307832284a3258402180478c1e0f5c023424986c230220fdc56b06ca0efa0f7c491037b15b45be41999e1a3c9c3a18f32818b030c44181150cc9030e01080c5033206f40668ee71c0a147c26282850a0e13845d484eb09da351c6648d3301da012477c827b11661464176877f02261d9c0618041032e149c0be8abb05a605220dec199019a0b4479041358a0e247409a85e5167226bc50f41998086066431b89cb0189066606281990092010a0ccc021018a066477d8eff115a190a0ccc19900e63ca428c90db0ef2180c7968507143e2ea46a3851719960b0c69a83ff1126106c5b741999dd222b447240c5819a03140de41778a5e1ed2098c6391509031602180c50c1e0f74882810e818b031402180cd0a3d031601080cd037a0f7430780c5008e30fa062c41900e71244149402f8c6e0a22010c02100e600bc0cc894b07da008401781991296099a017c073019a042430d8917004201cc2d5802f1d0e03143648285151503167438177151500be0108073005e0c4c062402f8b56186c48b81770d810086039842b00e604c407f802100e603340de402180e60084021861b122e2b02010c0730042010c30d8917141500860398021005e044c7088521121211a4705402f808616ac5ba402180e600846cc807317fd00860988073004200bc78680cd1e11010674280cd1d0100be01080730d9200bc5fb40218626150c039804304be07bc73f8e7d0d92) (ReplayFast.packedGroup 6 0x1964042858511de01fc64884ef16a205fc1e38143073d021601e839d003203dc27f803b010a2e440bd8529007a1964461814f003205ec17380f70a0614a40a6414f803200ec03580cd08ea053c0898ec4829f044c3018ec0810b00f420f80850c8101ae035801901ee140c0a7858500fe13a427783f101ea11720a7c14f00d600640bd82e70a5200f407b865909fe140c01d831d03322e440fb815709de0e0c2b5843107e2119426b84470c6620240fe82212096079402682f709c1066600c803b068a07da0a7c06b003203dc27f803b03322e440bd82e70a5200f432c8503046e230c0a7814d82ae0e0c21883f109ae18cc110804d0cba0c340a6415787ba006441c817b05ce03dc27f85030a52139c2988b5100b20d54218847b0099053e066819900d608dc10d8411003203dc27f803b172205ec1738529007a1964281815702ee053c1c1843107e2135c31981fd0442013432e835512420c8c03b87ab07f21f0c09681130342147a0abc411003203dc27f803b172205ec1738529007a1964281814f09de0e0c2b5843107e2119426b863303fa0884026865d06aa248419180770f5e422c30184472046147c80f87df18e9053e00c817b05ce14a401e80f70cb213fc066851702ae15241a0835502a601341f88221083602ac0a783fe846f01ac01e839c843701ac00c80f709fe00ec0cc8b9102f60b9c294803d0cb2140c0ed84710c1e02ac110804d0cba0d540c0857d086601620ccc06b033219043e9419980d600f404241779a4a044c6984157819a099456e80d780ee2d42061c6030711021630b8529003205ec1738397009a03dc281803b04421a3c05589d518e6452c1c1815705a901ae294803d019a01ac042858500fe13bc27688ff1a1e19640bf817704b6030c06b821a82ef161427684ef051218dc03f80cd014e051452480cb141208f4073c4bb08b9030e2948d0f0b0a13bc06180d794920bbc36286a8818716141a2807f0a5200f4276865902ee05fc56e835509de155428b82890c6e03340658a09047a117424580d9080232443fb80110f1a10f41a28c6709c615a4341823706c9021603580c30332086c1928a4916d60bbc17b82d901ae021401e8b6b0ffe310422d8525083a309a042cf9b1f2e3e447138f9d13920d3c08985010a2e3a7427781790109035e01e806b01860664073821a8187066406180d7047e0bbc45982d906aa0d0401e8a4905ee00ec5b581db15aa0dbc14884e318c6093c11a87c10c0a340c22f8de086df0bbc16c8355149214a429540d781860bbc5b5803b007a22cc56a823f1b8a3f446a88e3f02263ad406b8fe2847f030c01e819901cf0bbc16c835516d6292401d8529019a0f743078d0f1876204402684e30a021a3c631862f229610f42f084cf113e19f2061c199047e104401e806b0a5203340ed80c301ce409c72d902b205209f408987311da204740ca82a51baa16d451a40e7807a14a4066807301ce0dbc1df83af139214940088a09141a10742848c9e877f0f746f3883906ce00940d280110ad623a46838c3d0a2e20243fa85d486df35d46b88d151ae61cc413e811c81cf039c2b58a3306c9030e294803d018508fe01e806b033214a41ee81db018618142128e6d00e60ad41b78839002214b417381cf047d030e6a98fd31fca01cc6e38b1106ce1e0c2b580c28333066417785291a1e062a1b2ce7302263b82035c6950a5200f406683dd00d61614140807f024e13bc27680cb15ba23fc28b85551412196411e835502fe117424584bb01b21004053915f089a1fdc12d843d0f1a319c271862f0d060f2c11b86030c123f8a11bc27d0cc104761b387830ad61d6a035c03d046e01ac34a83dd06ca1824301811d077e3f8c03985d9139228cc15a813f0ad63132035c2370d2a00f40ed8467002214b417381cf00d614ce5c8897d0abd01ae30780cd0c622d14035423f800208fc0d289d512fa23a2233c69507961a541ee86091696047403982b510720dbe089813e846f1a540ccc529007a03346338345072e107c026864104421a3c23389d50ad2004436f841b087a133c4fd851703320dbc1ff867d05b61fdc13a83410f8608dc1e5452d8c1e14a416c82d706aa14ac18184e3009a1a3c4ea862f0ac62e42295c913063e074c1e4826e8a530bac0dd44e3839e08840dd804c88cf05ec17382eb019a0f741cb804d04421a3c0ea89d50ad2452c36f89fb0c8e19f423384cf184610f223dc691044218ca219c68d086218aa00fc01f08410f363018d5e873b130c00f8af885cb09741108c62851b0c941108c6302ea03ee8a580e2807b076c00a807104c600f407b880302f613fc17582e701f6146c32e8355030a15f42198b1281f700540bd82e705d603dc27f880301f6138c02681b301560b3429440fb802a05ec17382eb13660ef429080fa84c701c400a835f1382193c8be8263048a0e8c02641f79b7a36ac30181131c6505ce186835705b500f601e801500760f2a035c60f05ca18c4346843c807b005401d803d14be01d40358585019605ec23d819305ce1d4449081b2826f0e7428d409b8bf607da035c015051a03da01ec01500760f7409b803d0fae0f3404d80cb0afa05cc28a8b45195601c44d18227015e0b9c03581b3013e24820b9c01500760f741e687d70136032c6338397036605cc16c82eb0a35)) (q (ReplayFast.packedGroup 6 0xbac034801901ae04b412e824312420132034c08f064a01ac59880690152024408a83d4812301a40478091161a02a6047809100d200f4583409185de054a047c06922320454054806980d2005401d806b011e01a416a803d01b6034401180fa80d303b4048806905de01ac52482d905ee0d0412f80e714920bbc16c834105ee18148298e6a81cf414c71f409186ba01a6075806901da039c035808f012203b400c8117033611cc6fc419b803211cc15b409181da024400c80e6812302440478115046d0246048817a82a7054c16c41999a4a182468d4147822634aa048c09101d703b4073cad71695036608b813e812301ac047809101b2039c07681db032a0bac393803d01d6143c39f855d04f6115428990db1b7e1cc44e78b3d149d039e06c809100d600f40ed87d3057a055c575843100fe03ac2878feb01cd0366035803d03b601ec17580d705ce03ac06c81471fd61fac3508921009a088446f80aa81b30f6c03d800d05ce0bac2fd8157124205fc02680d9044211747f586a10565055e228880d025f0ee41f840ed822a023a048c25f00d5023e035808f064a2cc4048806b011e00ec12f8a4905de0b641cd834105ee03b413e884d0f561f0c195823081db00f4302902c8123023c177806b007a024471d883b18d6093c0fe8a61008e398a048c08f00d62dac01e82ef0076006452482d91166370417b834102263ac408f90531fb5023e047803d1639023e035808f01da024401e801501f600f471d847317c903ee03a8015216e108c20480db08f223148a38485164d03b6047806b007a0eac068c01507b600f485b8591118a143c8a385e9101a16a43f7819b09760344343408f807a07dc035808f00220c8401e806917c9023e035808f007a0eac01e8af10032108c1f98a7b12c61a847f5408f807a07dc047803d05a103ae03f8019029e44f43578c9108ee15fc0bf81ad035200c2047c03d011e03ac089806b007a055c0768fdd205e3b6412b81c1008e376c215903481db00f4035811302ae180c3dd8fd90382375c13d80ed008e12bc81640eb80320eaa047c19919f901ae035808f07aa045401e808f160601ae047806b1c4e00f408a8f92811f01ac04780eb16fe01ac04780eb022a00f409740eb9c7200f408a8fcc811f086c035828d059203ec0478c6314920bbc16c839b063a00ea047c2ef05b20d0412782350f8e1de401d8011002a0c8c6938cb505fa11ac0478893211a03ac6c3848b0ec90c8e17782d90682093c11a87c7211600ec00a856d17a630f469040fb85922c84177803d1a3e11ac01d80030022292416c8caf07360c8c1a08d1f064a093c1bc8235211a1f1c2458779011e224c07580fb1afd0b267228b21007a38ec2b682ef1a360b641a085db1c790a3608a821b16420a3410d803b0226292417782d907360b24195c24f0647318c18ec32f09c50b26294803d14920bbc16c839b06820bdc0018325046a1f04825832305220134459831d030e0b245ad8b168647181476a431da17e318a146c11504362c84035803d04360bbc6a7803b0a520b64459800306820d546e081131d620a440268fd9051a122c0c6421b80d6086c16ac24104b7045456b4241822a2d2a11fc2e70ca5086e035803d04363f74302902e8437182401e86031fb104b6173822503ad01ae00c803b00d604b410d801906e23052035c12d043601ac244421b803200ec11f821b00d600641b8811508e908fe10d823f022a12da11fc23f04360bf400c803d0ada045c5b68613084e0fcc53d81151bf237d46bb8aeb0a1e0cac38b827b10960cf40618933148108fe035840f0437006401d812c80d300f403441778052457a096c06b025a00f400c837105a104b601e821b03ed01ae00c803b00d6446408a8019007601ac054c03d113501ae00c803b025a01ac0548176846f39e43018e70815300641eb80a9022a08dc120855c846f045c6fa86031bf104b600c803b00d600f419f803d025a07de24f8e64825b04b401e81f70437044c01e87ba83ef22e42ca41998c0633e2035c019007601ac88c8115007a01ac44d406980d2130c00e8420825b0064054406b80d6053c01e80190286030c1eb868b025a0cfc0bbcc570c06045472d412d87ee00640bb8199022a04b20ccc019022a11fa0bbc019007a02a42ca41579ace180c6b141539076213c635414f80321a641c080d680d7053c01e80190286030c0ed852901ae01ac16d8181074a152a0a7c03d0032050c061806b0a52035c0a640c3901a162a035c341007a01ac0618df3022a3b2a061c113022e3952035c06b007a030a0a6c2db0306060418780770361050e28781532279035e32c865b2279030e06187bb05fa04542b685db1be9030e08980c3022e3992061c117093d01ae01e801902ee01ac05483cc80d70f5c0bb80c30226045c68f403d807a14a406b806b06be271403e877b0b1245f440082ef0cba013412e824518aa00640e7818f058a131c4fd8b450c5d035e1b18a950b0e243456e865901ad02162718c6280d701ac5b5814c80d701ac04280cd0a52343c0a788110285053e03580cd010a2f0c03580cd010a00f40a78157099a0bbc4598bbe82af00941b381a5148623a20a7c529007a196468781db029a00ec52482ef0006062c490852a829b0334035808502870dec066838e810b14a401e801901ee) (q (ReplayFast.packedGroup 6 0x8b413681db1e6633347048f271a6e1bfc742846d02aa249c16786dd0862121c3f183fa814301840028097015e0282059c40f123502be21a8c288143001404b8a551105025e49e80f9004a06941bb8b8280df0cd43194061812e02bc11680d100de02cc03d83dd0fae076c14482810b0a029c31b84ef09da09dc03082930a021fac1e385210b920284072870913060a8a059c0b300df035c5e783dd01f61f5c06b851d02060364078888b07ba1f5c0378291004a069447485170a62149c0b580590992040417b876511e603ba078c4a30df609f43ef87311d5e03c42b840d999d23f547f6820301b1040e07d80d7020e218207dc0d70a3a03ec0818fcb1c6e3f147e4873104fa044c7568c990239040e06b80fb0a3a0f7403b888b027a04340a3813306ce0694088856b0afa016409c810304a61d94077848b04ea08cc52287c11fae13d47e841338a3a04cc1298142828f0ed42ec824c82873ad47578ebb04fa14ec857410d9faa3fb45b1810d146504f6002851d003620e45b184a302661bec4ba87df040632f209ccd4d1466354207dc0d701f6218404cc88b00ee0262099c1471a3504362b5836681f7001400d83dd1072218206bc22d000a035c0028e0301f6044c73f8107804a0f743eb806f1116069447485310a4e016408085c081f7001470183dd01f6006c08988391cfd03ee00280771116044c73f809986ce06942be809901d7007402c81030b81034648e850701d6147406881350bf618dc371809c81d70f7407380d1943e24742de8d47111603b40b840c389fe0fba04bc097018603ac45c80d081d7030c63e807701d60342061c0fb1172030a07dc0c301db31f403b80eb804a0d9c0d283170ae623a4273854c81cf00140938108815f02bc28e83dd000a26f408440d9946629cc19840d780723c22057c0d7068a02ba06bc6b7068a030c068c13305f5030e00286eb0cc902be43080051581025e00289f880bf01d423c88c500be02c2048c1d112ed02060d98413054501b603880fd003a12c45af406b85e20202034c22313d901160378a6c807b0f744a880af09e2056201acb1d07550016002814100d10016034800506c22b3403480050c7a27041b083cf008a00f401a87450d720e4201ac069000a00d409e403d807a04f2022c3a7012d00f631e836113820f3c33989dd048e0b9c12e80d1009900d612486c7012d001603580350796076c034806d007a006409680050a52011407681730bf6054c026406d80da00d41e5408f802a0faa036c069000a00f400c8090806b01ac0348035000a035c03680030002006400a80d9172e0f948b882f7022a023c0cc827d03ce26b43d582570b063602047c34d1ce901b606b8069000a04b4036817306a20134061815280db00d406c80d700d200f40ed8045825a0014294917106c603b418f83a50bf601b40a78143008a0602036c3bb22e20e940968071124201b40c98581011d035e0348035000a01a451180d70032045c08a815081af01a48b883050a521f64026822114460754127806922e20bdc4d6827d130902468b883050fb214a4026822103aa06cc51183630c22035c0a1814d008b15dc0474005956a03ac00280e701f604b402280ae806b00d4035c84500d100d6034803513460bac04880eb047e01ac061c5fb01d901ae05782270022054c22784d915c22fbc0838318806b01a40618351002a00640008003012203ac01e81db22e2210c1b180ed10660bdc17381cf0bf60e94227831f009a0b841568691172e05140d481390972455c19f834703ce1ebc845806b006a10f423781830ad6112458e879c818700f419f803d00d204b41a8809101d603b42fd8153009a05cc8b883a5021a01c4036856b160a144c845858f0892123c48d80c3182e0c22047c08f00b21a84154415384420754165844e821b00f4034917105ee0d4404880eb01da0d8c0ed854b074a44bc41981d500ee07f41a3849903c21ee43d581130f8639840d08d1e81d72ad4002812d06a203cc075804c81e7183c11089d50d1e1fcc3174091821a01a400889a3015e08fc022803d015e268c175823f00d245c43ec82f7036602440794045870e0d5c02281b305fe03ca086c03d021a005400c806901f645c451182f702a609f44d687b90226398412b8d1e82a70e647ed410d80d203ec0968069007a14a48b88a2305ee0c3c026822103aa093c4d6827d160903ee3088ab50c6a1ce400580050012039c547812d06a20d5c169804d21ee1b34110868f0ab218bc8aa867681db45c41b18b0b021903ae1ab80d081cf00140bd40d18c6a0fb2061cebf1b1e0f640bb40918022087c209824f229605d4265849880d7337467d8c9b0b061eac856406980d601a417282ef14920b641a98349009a30ec372837d1e21020611281d280d701ac01e825b163901ae034826300d602044e0863f0ef6162440a879904ba0ea4026889722ee0cbc181833318d623242f8840309ae18b2035c06b01220902054c35f22fa200448f409180d2098c00c8069007a050c06180a910760bac04840a9807a00640a180c300d20984048c0d7012101ae01e806b075502461af807d030501ae0348263003204b4034806b18d620ec1108261009a0d4c16c408f8bde10c4575406b80d6092c034406b85d601a400c812d00d602ac110804d06a60b6c1d2877a80d7) (ReplayFast.packedGroup 6 0x205c02040db9172035a05fc29710c602fc25480d5003a208206cc48f167503460668e95022a37aa05ec3c905820b0a05aca671f01028666c860319b502663018db2811b181c7c14089800a043a030c2730cf5017e02f860d00be011c0308089011a005c08b81150c0e0dc46fa408980c2017c023808909fa023630380cd16290226044808d0c0e0264540820316a6370a04cc1151a35023604483d9000a006c0bb408981120264101808d014225d45a981151b05028606688b5022e04540688d231a2e26ec11587ab0b063472046c08901190266044851d011a184c2138117022a328464b8cb504561e8c656848b0379023628e83d9045a00a43098a31094a3412044c6070112080c57a808d16a61cd2046c607019a001468980a11261022608a8cb080c3011c02f8061019a2ff402f8607011a011a030c0610a3a033404c808904a613f47f08fdb17c209f48578763085e1f0424586d70cc21544341890b1fbd026603080cd01323f6c671897f1a9d026630380cd045a00140ed8099032a0d1c05a84230216358c67c826d017a375a05ac0cd0c16147400280b50406071c6808cfb19fa33cc64d81bf057233fa05ac0cd068e00140f187af0f561dfc84587c30466094c4e98d651aba22d425540998052181c30580cd013207f410181c70f9a33ec8578a310d061f04245892c813300a428e809912ea09f406680051ad6359c51881bf1442122c20b8d68813303348164061819a01843038bfd011b033400b837118e1018630c80cd00c2181c0118fd88113033427e8d4e80c3018406686070112080c0468b531bad02360668d628113033467c4061819a2bd45fe405f80c2017c00281b680e7001427b405f80c2017c002860500e5017e0238061000a017c4e84061800a011c06684f9008e033400280611e1a03341b64061808e017e0028af50081011e023860d00be011c0028bf680bf011c306804700be018400286051e6601ce08a8e0a80c3001402086051c16010c0308113020e3a1a030c0051c1601041ee804307be01dc0308099097d01860028e0b0082006c089906d1d0d017e0028b9f008f0184023805f00e501d655f8fc080e700145e5804080bf01840398047000a01040738607162a14743038fe90aea20c412f892b0d8627ac4698fe6808f01cc00280610082022404680e5000a0104023860701b2093c0e380a121ce005c06d847900ea07ac47690b7016a02c41a0805f190e0dcc3b582d881b324dc49887c104061fd406c8cb11cd6398442e89cf1cdd0366089811519f21da476a40a18896045437f408d800a01040468871080902362f2827b000a010428e822d03b615d428c88b310621de4303860b008e25940ca826d190a02841298b53011a19d44ad820103fe0bdc3ac8d0f13b2166c1ba886b01b21d2c3c440d9872a350c43887b0814335b46b78c390b95022606c80a1000a010402389651bc2344c4ba820318422ea464e407380c202240398005080e0102039c0050082039c5e5860700e62c52073c0051361028600286070081022603080890142001402080e581ca181c72540e58c0e04547fe40a1800a01040508d470809028605080050082182c0728ff91aaa2ea43928b5281cb1acc2028a1f123a141c445856b088e11942bc83ee818f00143058040814300145e680408113018405080050082031c073860701ca147407781150112397a077c27b0a3a40746b5849104a62f544fa89f71a01039e00280410a3a377c08a8d86818f001402080d90c0e031c072c0170aea219462b9016818f181c06380e503de395a072cd1f1caa2f5450c8013195d031e08a9017011314643bf8575101e1ff4459827b0112286424887d508ca000c0638b7d0836065c2b583ef190205fa06cc0050082181c6c080050082181c08a8dd681a3344408a8d0a8143001402080a101a2351c0398c1a81a3351c00282a68143001402080a100e6181c6af8c1b17aa2ea467a40a1800a010428e895f1842181c50f891d1752141c6e985df0b7a327410180d1046a08cc1a0827505b61a5c0cf85bd0a0e222c0ad80590d1a10c41f783290cf902560898d9280c3018404a80a118962ff2068c7c10f7e412c3d281e516f60722050c005012a0184786800513a1025603080a101a203bc04a40af822e330a04ac0d9012a022c0728115015e31244ba82030c0e32c2057c11f015d039608a86071a4102564f0808b01ca147408980951dba340408f820312ea40e204ac3d7011603945f683070c0e009408f81a5012a22fc2b5902d04fa2d644a48ba681cb181c6b140d998fa03641eb851d01ae10ea06ccc7d07ae147418380d7804a069407840d180c2039405083d700c2039c63e80d7000a04241eb8ab5000a28dc00283d701b2009406881151c26381c0d282ab012a122c45f80ad0b15035e1eb8c7d01ae00940d28c6101e3025445f83170b1503460028a7c81430f5c03080a10282039c06888b913ca03c44b990b70a16126c3f782650e3d03c640f808b08f2036c00b83d7216e180409781570b5211843f740d181a20c1c045800501a208e40ed8117022a261468b84c112e902be08b872c8143018405080f1015d03be45c80ee81e30344077c43b060d02be05780e59172035c06cc117000a28a206bc005170102be2b780af01a331f445140af98fa00140b18a55000a)))) (q (q (ReplayFast.packedGroup 6 0x20c7b680651ea6019c04c80331de2016c3b48cdb0726351400b8479023d020e03380991f1a19540328f53019a14fc7be8f8b07ce08ac00740679c42020c7b680cd00cd020e019809700ca3d4c45c8e2118fa0f5c041800f00b6019a041c3f7034a009421f80d713920d9c27388e880c701947a980330282288c0078f8b016e3e0a019c06907d200cc04c80631efa0f74041801900ff01fc710408380c63df47af809f001e00cc04c8e21014e020a04fc0631efa03347b6809f0022005466d869b1a89027e0318f7d0066026471083dd00ff044c41c8e98806701a47c680651ea600cc007807f0682163416d8f8b1c420c54041c1131d3101fe0668f6d00ca3d4c5268a730f9100ce0668f6d092e3e340328f5300b63d7c0198b5d12aa1f047c587f50dae168c1fe88a519b6106c34182270ad100ce1a0807f0b0a032c3c9803280cb01947b680cd00d101963b78f8d06be01f40418065001e027c7af80a305b2092c4c588011c42085c17a85af1f1211044ac83c306fe0e042478e9913ce336c62a817d02aa0e144648945128e1bb449d40a3813e3d7c1eb83f70ede3e341af8065001e3df408b8e99009603e47c58ad901b6026204fc523010701b4040c98f1f0501b600c817b05d6098c00c807d06be1dec12280a880d33884033c1151ef9019631f806305123df2031c1151c4101767a9810300b7016c4b28d4480b73e3471080cd1eda10fc041807f0b0a00cc0898e99014e14dc14480991f1617d4596403386822b72007c033001e016c7ab400f801e3dca019c0331ee1016e3028f728067045470d400f8c0e3ba400c8603071a3dda004c0090fad002e0c1827902f90026007808300660f5c00483dd01e2019c0e280050016088c083865700d2194c031809f01461444279833910ee21d4444887d112216642a9811b0285002e1eb83dd01e2019c002800b1036045c58c8f58808b18147b4400b80ce05740d3804507ba0f640a880650016019c00283dd01e2011403680990bfe07c400483d707b20f6c2fe800f061a1d5402d8c93131a075402e85410146177428682db026e1a040a3814d110a221c1f0888c80cb01140368757061a1d52005c067000a0f74078804500da02641ec800b0bfe0f6c2fe80650eaa0e8c1d3839b01020a9433c84d1096a16fc0c2408187b217fc1ed85fd0d020202032c0450012003c05d815f0aae019205dc75700ce00141ee80f101320f6400585ff07b617f42a085bd030a04dc4cc8081829a21fc43980bb10f101b607e81af00da1d54075855b19250116004800b024a03f4040829f00ce003c0d9851b008a0762040c125017a053c1ed83d9024a02f452e80fd0bfe019c0f883dd01e2003c06e808100da1d5407a8227182502062ff806703e20f740788080817b17fc03381f1017904961ec83db02a60a941ee80f10bfe019c0f88195000a02640a6887f0d6204940e28033044e023c43d831b055e081c44081dd0f65054e033815302ae0576113808e82af0f642ff83db0bfa0c6c39e8a150da5054e07c81378bfe019c0f883dd01e21f6c09b4151874e05443aa815f076105461d683a7192503761ec800b07b60ea426980dd0b9a24e422984b4829f0f641ed82a501fa0024005800f01be173425985ef099e2d6c4c040bd87ba03c4004800b01fa427407083a905461d9405e414d829a3d942498f6a829b125c2488f74828f06541ec83db054a02641eb8f57130e106443f410580863b9a075c3dd00120f6400580e10eaa17142a040e78c1a0312022c381008901b6004800b07460e9406f406787ba03c403683d700ce02c67ac81151c2d019e03380e680db017c2ff824b07ae043a033c06d0792019c07e800f0452132a036c00900ce002c07e80df0356003c03682d9100201340c8837f008901b60048067001603f406f85ff0496003c1a5816d04d60112033c5ff0496019c1e483c104d632541ee80f10bfe092c1e482a1054601b407e88010016003c05891330b5a05b4075816104d21fc463d4067992a17fc12583dd01e2003c03382a1009a0d2c0c887710089019e00483d700160f6c00782c1020a0afc03380b1226613542d6848081e317f40784143864e0dac0ae83b3040904f630a8153089e0b1435a41398bde1b9c246412f91320c2c644804c8253226418889ef0ba60b6a063c18b0b4e06ec421872a813335ec04c81151b5902561f480cd07ba04bc3088345018e025409486dd007e23ec2ef846304ca0862063c12f018e04460888020825f04bc09c8095023a031e0638098827304bc5b58ba9027104be1ee812f01320014020860d0c16181c04a8129007e03346f08dcb1b86082448a8dd28273307c02041338a0e287c48e84310d4e0944367412f819a008444c812f0c2a084c117844f0a6612345a284db087a0b7c62388bb01560bac1438ae0825f008409485e3149104a6094809900be00144cb804082532da40104095856a04a400c8094825300846d9805f042e36ea04ac005012a36ca08fc295025d02666d78a511b5e264c02084690131047636d8020812b157445e80948223226418989e90c460b6a086c0050a3a0102085c61b122d041e19b833b03ad040e0e182b081f704a4010404f809e3bba078c93500a903be03b80e281cf183402040e5884e039430380e7019a045481940e7884e129c072c00500e6) (q (ReplayFast.packedGroup 6 0xcb41af800d000a076c02380a902320edc22084fa81db025c05b40858262044c04240d18c1e09cc33c40b7801a00140668131021102762b3809d001a00141ee80b7007e010a05bc407008e306a04ec00d000a159c0668f190c1618347fc80471f7d025e0668405008e2f3a043c283078a29cc54c406f85ae2e44037404b822a00a62b3800d000a15843038e57010a0034002856113c2003400285610096025c043856d0c1a147421f80850c0e027441581171762392c6c08e3d1bea01e44ac88b900510276006804b000a15843038e6e810f021c006404b8096025e006800518921582025c00d000a158405b811701a2181c04b804b1be9025e00680050ac2025c04e80b701a2182c08b856d091e112440487f507fa106c00285610a3a076c16787071bf1034605b8117001a00142b0851d0c1a1c1c6f740b7810a003400289e10ac1027600680050ac2182c00680050ac202743038e4b0c1a181c00680051c7a270c0df81171bf10276042800d000a392473281bf1849025e00680050ac2021e28e84a6810b003400285610c1a02140068005185e1582042c04701a2003203fc70507422cfc277407d98fe10dc2828c1880e717842f7851480e3136c349400d80e20034106830b06a60b6a038c0fb001901b603682130c2a113c5f7813915c101b603985f917de1232006c07d00e201b400683f7131601fa036c08500f2256403e835d0ede03c4036800d0ace003c1af89c513162004176818f18aa1fa41fb81050c0e3e04090882b1f09021604c856700da0034007876f01e22b6408b81151c462d946f5406d80da021438180c4810b01c403ec07d006201b4046407d8062013e08a809c805b045405b8030801b00b4042800d009e0102006ca39022a003202dc1151c3d00360368567001e016c006807d034634fc2368f7880fb0034232805b010a000453d400d810a01f4000806d001a387203ec05b010a021c036805b034634fc2b3800f005a0214062807d19ae025c70e81131d2a14fc014809911261ddc403885b088901f602d84fd010900a61af8589005212f408e84ad03f1016e016808500da031430680f8805b0214036802d00b603b470e405b810a00b40368e1d010a006402d402d822a00b40368071006900361ec806d001900b603683d900320036089807d1d2a00b4006408580da0212022c0451ea901b6098806d0062011c066807f00da00c4038c2ef138901b6066807100da020207ec5010d5615642754073841e185403940f1820e03f40788f62824b084c09e411f844a138a079c3c901e5044610a8110823b01dc205411b8012047205cc0b9008104660108216803f130c00e801e820f041c7bf40f1808e03c40184107822a3892076c0ed01f103f63028f8681db0454076404f80a6013a07cc0cd016103d63018f8481e3180c7c340ed8c0a387a075cf1b000a3d9a06bc0d701490376303804281af02fc02040d1800a0344305866481a300142cf8e0e81973d6c06582571a7a2c8403440cb9ec2020c3988a4905de0bdc16c8341046a1f043e288410fa21af41e886f28017011c0324007800e00ac0138833001606c405ec5dd031102b60138020805300a406683d9057602b420a915709ba320a042c0851ecd02ee013915e816f182470b40a9800a0bd2042c1151c3101ae0358355010a00ea053ce1f0147011c034409f80321f9430882eb01ee0134281822103aa0b2c63980590afa14ba04ec6031c3d01ce2fc862c808f141c05182ed09d6011c37480730bce156439586a680e7027403980a305d2141c27684eb0b7a2ea414280cd0a9205ac053809f05b5029e051850709d6027403984ed0b7a03342a48d4705da1d9c26282d3028a05f2051c50709da1ab438082d8813b11a4142809c813f05e40a4409d82ca0082039c46917520b3c36e8132808f141c066804700e621c448e84eb1a8e11a42de809d0a92222c0ad409d82d20082039c5ed008f2a5c0238507019a3dbc039891d09d6351c293809d001e22b40768098813b141c04e813480e7011c54b85a0808f033400280470a3a2a1c0844047819a011c0028f250c0e4032023c0730d6e141c27584ed0a2e027c3fe83ff08360fbc232823d008e114409a4047813e203c28384ed0ad6033402380a3088e3eba051c50709d6145c6a3809f0ffa10040ed84c5019a27148be835f190a181c4548aa7081613ea039c507013e1ff4276856b101e00141eb807309d6145c1ff841b024e0fbc5468f30813f2ea402f80a3013e338402482091a12245467b40a380be001403980491e0d027e02f90cd0406079417b860722fa3eea04bc2591ef102363018f78810700c4040c609159d01fe1c5810480e3182c08240698c0600c2033c1b500410196305803080b70dc408b80d080671824018c081011a3bc40328f5307ae00647c18069019a01747b6800f00b6336c0188d45006620e42bd809880630234778801907ae00c403f8098806302347788069100610b4066805b003202e401887e5077a018e02c857d0f9d016e034808d1de200f4032806900ba02341ce8ef0802f005c019ce990226388200bc0331de2018c22180331de201947a98067013209fc0418f6d00b6003c00b8d450726046466d876103f5005e04c8f6d092e01947a9827f00663bc400b80710b061fdc1fe841b1f060fc4232849c80b7) (ReplayFast.packedGroup 6 0xd6a010c05f000a04545c24013800201ec009805f004225642b38ca7022a3372010c01300be008400085671f2500862b3805f1619004e00080130116103400880550161004e0008013002f2a0467140138026005c00dccc70c0e336200bc01306ba0282009c00100aa006424a400f8616000402a81f5053606e2005c75f0219001e01d803280070da4000c0030c0e000c04280070016011c53a805f0001002e000808500be3eda003c60b000500060008003071600040058003800600040078041000a041c000800f008200140408001001e0104002801902f6029c17382eb008e00c40038003068a03cc272804c801f005c009800f000a006c04286051dee011c321401b801e0214002801700be3bfa00bc0850026005c0238752802f02140098089001d004e02f800f801e00040098eed07160004007801300163bb2009c0010146003c0008978801f003c00c804700020f740098e1f10721c62009c00100d1003e00180010026003c2c280d480270004001843f013a020a003c6030e320006001807306160c04009883f0a5207b400082d3011e001a000c003002601cc41f800102f5004e001802f013a0fa4039830102220f7401080ad0e660a7403b80bb0026204c00b80e30cfa014426f8ca9163627e200bc00300420a742cb80030222186c48b8073060200840568733053a0f7405d8013078e0a4c2b984a100b22d14185810b05b2033c03b816f005e034c0e581cd0186006a009c07701d2037c2508051059a32a40ce89be8007000c16d82d70026185403340138026000c8b8401380060b5c009804705de03ec035801380260114041401380060b5c00b808500260b9c0218063002e000c16b801305ce01940214013802600e400182db06821d6416b8017010a046417a800f0062180c00c8f511f0203dc05b88c301320f8c1e94013810a00e432080030eb20b5c02e80470fa6056421c80130fca01b417a803d003d01b61e4886900dd017604280390c820f7409d8045016a011402e80f1002e01b47ad80cb01b901b607880170072003c247800305b60d043028f850e62163437b809900ee15ac00483670179017603e8045810a001407c4039810a00e4002805f008a011c0874045802e00e4002804300be02143a9403980723e040348039008e02d201cc05d008a03c400182db00fe005c1a080390bea1f2428b806b025603d40184039813201ec00b808507ba01ac01880810c06182c70f80390032044c8368e9680d7000c16b8017008e0bbc036405d810a3d4402e807c808b000c16d8341002e23dc2d980950a2e1f24081807c806f009c37a4003806e01ac0018017008a01b61c5804280d7021400180f9008b005c0018043010a011c022806380be1d4a022c0170006010c023803700c9000e01b8003008e00643f280f7025a05ec28182d305d60114026809f044214cc27d81d5059618cc2188062808b00dc0028003014e011c018830d0c061c62001c037000601b40028017001e2c841778b6b016a01f416c848f068201147ad818d1a79011605a801703be03642414003806e011403882ef05b2000c035407d810a2a72001c2ef05b200ec0e18003164202441bc833300fa0b8c2c2818909de05140bf4071806e01b60028082808b001401b88d3008a00c430183d2808b0bbc0634037810a033457b811106160c040228021015a115c026806d05b228fc0858037008e052c038828f01fa190424a807b0936006c0708da5020207a421e809a806f04441808045006d01b61858301022201140108457009a0bb401bc9f902220c04022806d0041005e01b801700e7185404b4037802e044400b8301008a008401b809313f201c610e85970126046c185830108ae013457b808502961a94147823b02ce0fd407e8641019223fc02c4037802e0c04022802108ae02b422c801706020114010803700db2c3c04288ef07d2190201bc017060201140108457015a2bdc30a853300da23340388073006d01c60668b45087a133c26e80ee80db113c0388630808b185406686db04262da4227853300da123405584db0089025e16d82d700cf1e3c0334045968a10f200bc0cd002e3dac002809701fd005e0668017008a001408f4045808e03340224017802e0014066811f812e042200bc0cd1ed2180c00b40bd819a13b42778add052615542e4834b0179046602380a882170f1c0bc8292820f00c412f809c820b0a2c14c804c81db01b45bb405d808e180c02e40b785e62d7204ec09d016e2dac1a282ef05b203f40238a49061a0a4406683dd156a183c01d8b21149214a408f806b009a061c165862f087a133c2f086970cf902de04e810b01da04140238085016d041602380fb810a03e602f810e81db03b4042860d15fd03b604e805f02162d8204ec0f901f60414076809c820b2da402f882481f703e402f804701f62da453b40fb81f2017c023808501da02de1a180b681f303e40238085021d03e6002808516d21cda076c61b00420a74056888f0e6619241ee80bb00ee011c10a830b085234e416382cd003603bc06f84a104ee05bc0e540b79dca017c77b409d808e0214043c10f0c1a181402f8eec810b021c04a84410109021e4c580fb01da003405b851d013a181c042834501f23f8c5f5808708f9021604280b717f2011c17d40fb8c1a02da07cd17d138a))) (q (ReplayFast.packedGroup 5 0xfc003800d000a010c101800d06be27148be880105ba0bb417b818f03ca31543d3824f0f4a072200cc007002a00340028271002a262c000800917f6005e02580148007000c000801500f22564004800d000a011408a802f0029000e00080150012005c00183d7001a002c002801922061c1a00cc00118a231b2004c0150c1a0034002800900020034002804100a6012c27c4015803200544b7801a803300641ef801d16d20f2a00ec0051886006e00080151dfa00147a7801101810066000801500363bf47c9800500323d3c45e80c08037005400d801d1e9a001477b401d8036005400e80b9000a310a00ec01512de0f5c00280190132457c0028025022e3a42007c00100aa084c00c864518d602ac44c811106ba003c092826e8037006c000805500222f4200dc00100aa006445e8c14802b0004303870d1f61004e009860700b5004e0008702800f0004009800700aa38640008013000e015400a4013800a004c70c8001000a004c00ac1151ecd003e00a82130c8a0d7444c811101da003c0474013800202cc008c02b0065001e02f8001000e12247cf4007800e0044024802880230454000800d03b62f1c0754007800e0034002860d001301041af88630211001e00080748007000c00386db0006001c0048021001a007c0108007000600445b5802c800f000c63e800100aa00840068007010e3b92003c0210715000e01080030002015400d400380220084001800719a62b9401281171971000e0088021001a000c01381c50026082c08a8bf08027004c1098733022a32ca009c013004e00dc00e803386221bd200ec0271056045c0008cc51982015c65d40118002008401d800118fa00447ac80e700023d645b580328023000402a8011047e007410881290c96294c082812f03e50086000800500be008401c8cdd1dfa183463e8f92807300840018001007a00e4005804719c60f5c026803f19f5013600083d71a0233b467f848f05f2036c65f404780f225640008005008b2ff4786403d800200143068ccd014a0024307867f0c72218c14b837900c203442588c528073000403c800519e63c9c4ac8c30806f0454656402180420454017c35f10c600a2010c02100be00bc08a8ca6805f017c63e8b0c802700dc18880ae8007004c001802f007200f43068266807b00f4003c007022a0044652403d8db600dc08a8311189d00e600080390077335c02a8037062231b201cc001081a0044073402f800200bc66a8055006e0c44059402f8002103400880551801000e009800500be000c2b38c048007017c002801307be00bc0018001002600bc002860d01ad00be0028021017e) (q (ReplayFast.packedGroup 3 0x17c0014007845a000e00a898b0002000c0048015001a001400b804480070054001804b13160052001c0150006189c000917d05ee1624006800509f2008c0058007084e03940df8607205a33e48188b35040607943d687e112461af428b86d511ba048a003c001000a30a427c4003802a001c001801b00320f5c01f804b00020034002804107ae00fc2b3800b003a0954000917d05ee0034303902d13220a0c1ac874d20610076000800d000a2f24020401b802a000c00680050082182c3038e6d000204546144003800e00540018019003600040068005049618e4021835f138a200405483811852047421a401b87ae) (ReplayFast.packedGroup 2 0x6000400980048003001c0008054800f0714002c00b00120014003835d0062013c0008005000e0d740468030800f001c007400b8012002c0068b69002204fa006c00116d2045c01a400b8016002400080050161002e0048605000a387c0008005022a3de2004c0030002031402a8a108007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37593 : (runProg 6 (evenMask 217) (s37593,get4 s37593 0) p37593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h89 h116 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37593 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7779,(R u65 Z19 65)⟩,⟨Z991,Z5501,Z991,Z991⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6412,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z7203 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z239 65),Z4484,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,Z5731,Z1165,Z1165⟩,⟨(R Z1971 u118 118),(R Z6676 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2839,Z7311,Z2839,Z2839⟩⟩,⟨⟨Z383,Z4870,Z383,Z383⟩,⟨(R u89 Z1388 89),Z5992,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2165,Z6868,Z2165,Z2165⟩,⟨Z3141,Z7508,Z3141,Z3141⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5198,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1557 96),Z6168,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2337 77),(R (R Z7048 u74 74) u118 118),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3393,(R Z7623 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7809 u118 118),(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),Z5551,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1844 u52 52),Z6458,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2617 113),(R Z7224 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z4742,Z288,Z288⟩,⟨Z1195,Z5815,Z1195,Z1195⟩,⟨Z2013,(R Z6748 u74 74),Z2013,Z2013⟩,⟨Z2962,Z7335,Z2962,Z2962⟩⟩,⟨⟨Z475,Z4938,Z475,Z475⟩,⟨(R u32 Z1418 32),Z6046,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,(R (R Z6912 u74 74) u118 118),Z2209,Z2209⟩,⟨Z3191,Z7536,Z3191,Z3191⟩⟩,⟨⟨(R Z748 u13 13),Z5277,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1602 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R Z7090 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3464,(R Z7655 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3852,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1077,Z5579,Z1077,Z1077⟩,⟨Z1873,Z6542,Z1873,Z1873⟩,⟨(R Z2731 u118 118),(R Z7254 u74 74),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z320,Z4776,Z320,Z320⟩,⟨(R u96 Z1232 96),Z5855,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z6774 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7365 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z555,Z5028,Z555,Z555⟩,⟨Z1466,Z6086,Z1466,Z1466⟩,⟨Z2236,(R Z6966 u118 118),Z2236,Z2236⟩,⟨Z3260,(R Z7559 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5353,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z6268,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z7130,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,Z7734,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z187,Z3871,Z187,Z187⟩,⟨Z1126,Z5681,Z1126,Z1126⟩,⟨Z1922,Z6602,Z1922,Z1922⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7273 u74 74) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z348,Z4818,Z348,Z348⟩,⟨(R Z1329 u25 25),Z5938,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2083,Z6828,Z2083,Z2083⟩,⟨(R u116 Z3087 116),Z7392,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z611,Z5105,Z611,Z611⟩,⟨(R u89 Z1510 89),Z6124,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2281 112),Z7014,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5453,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1723,Z6366,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z7163 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,Z7753,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7788 u118 118),(R u65 Z27 65)⟩,⟨(R Z1014 u52 52),Z5511,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1800,Z6420,Z1800,Z1800⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7208 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z263,Z4596,Z263,Z263⟩,⟨Z1177,Z5748,Z1177,Z1177⟩,⟨(R Z1976 u118 118),Z6690,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2865 u52 52),Z7316,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z400,Z4882,Z400,Z400⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨Z2176,Z6880,Z2176,Z2176⟩,⟨(R Z3152 u121 121),Z7522,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z689,Z5216,Z689,Z689⟩,⟨(R u96 Z1561 96),(R Z6180 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2341 77),Z7054,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3399,Z7627,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,Z7815,(R u65 Z127 65)⟩,⟨(R u116 Z1034 116),Z5559,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1848,Z6466,Z1848,Z1848⟩,⟨(R u116 Z2674 116),(R Z7229 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z292,Z4751,Z292,Z292⟩,⟨Z1199,Z5825,Z1199,Z1199⟩,⟨Z2019,(R Z6754 u74 74),Z2019,Z2019⟩,⟨(R (R Z2994 u114 114) u121 121),Z7340,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z515 9),Z4960,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1431 32),Z6054,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z6918,Z2224,Z2224⟩,⟨Z3207,(R Z7541 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z763 77),Z5291,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1606 96),Z6238,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7094,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,(R Z7662 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3857,Z175,Z175⟩,⟨(R Z1091 u81 81),Z5583,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6556,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R Z7258 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z329,Z4790,Z329,Z329⟩,⟨(R u96 Z1241 96),Z5859,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6797,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,Z7369,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u73 73),Z5053,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1497 89),Z6094,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2240,Z6975,Z2240,Z2240⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7565,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5407,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1652 96),Z6280,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7138,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,Z7739,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z191,Z3877,Z191,Z191⟩,⟨Z1142,Z5693,Z1142,Z1142⟩,⟨Z1930,Z6614,Z1930,Z1930⟩,⟨Z2817,(R Z7277 u74 74),Z2817,Z2817⟩⟩,⟨⟨Z352,Z4825,Z352,Z352⟩,⟨(R u89 Z1337 89),Z5960,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2130 u121 121),Z6846,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3105,Z7493,Z3105,Z3105⟩⟩,⟨⟨Z616,Z5117,Z616,Z616⟩,⟨(R u32 Z1522 32),Z6138,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z7020,Z2292,Z2292⟩,⟨Z3337,(R Z7600 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z967,Z5477,Z967,Z967⟩,⟨Z1751,Z6374,Z1751,Z1751⟩,⟨(R u112 Z2478 112),(R Z7174 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3619,(R Z7762 u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3672,Z7792,(R u65 Z64 65)⟩,⟨Z1018,Z5526,Z1018,Z1018⟩,⟨Z1812,Z6434,Z1812,Z1812⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7213 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z276,Z4664,Z276,Z276⟩,⟨Z1186,Z5785,Z1186,Z1186⟩,⟨Z1990,Z6704,Z1990,Z1990⟩,⟨(R u116 Z2885 116),Z7320,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z405,Z4911,Z405,Z405⟩,⟨(R u89 Z1400 89),Z6016,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2186 u74 74),Z6894,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3156 u121 121),Z7527,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u77 Z705 77),Z5229,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1577 32),(R Z6188 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z7063 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7644,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3825,(R Z7825 u118 118),Z139⟩,⟨(R (R Z1064 u17 17) u53 53),Z5563,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u116 Z1856 116),Z6480,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7234 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z296,Z4760,Z296,Z296⟩,⟨(R u32 Z1209 32),Z5831,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R (R Z6759 u74 74) u118 118),Z2023,Z2023⟩,⟨Z2999,Z7355,Z2999,Z2999⟩⟩,⟨⟨(R u9 Z524 9),Z4981,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1445 96),Z6066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z6929,Z2228,Z2228⟩,⟨Z3222,Z7545,Z3222,Z3222⟩⟩,⟨⟨Z775,Z5318,Z775,Z775⟩,⟨(R u32 Z1629 32),Z6246,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z7103,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3506,(R Z7668 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z1100,Z5597,Z1100,Z1100⟩,⟨Z1905,Z6572,Z1905,Z1905⟩,⟨(R u50 Z2753 50),(R Z7263 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z333,Z4804,Z333,Z333⟩,⟨(R u96 Z1247 96),Z5865,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6805,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3049 u121 121),Z7374,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z564 u73 73),Z5064,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u77 Z1502 77),(R Z6104 u74 74),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2259 48),Z6997,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7573 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z926,Z5423,Z926,Z926⟩,⟨(R u96 Z1656 96),Z6290,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z7145,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3533,Z7744,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3884,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1146 u118 118),Z5701,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1950,Z6624,Z1950,Z1950⟩,⟨Z2829,(R (R Z7286 u74 74) u118 118),Z2829,Z2829⟩⟩,⟨⟨Z359,Z4846,Z359,Z359⟩,⟨Z1348,Z5968,Z1348,Z1348⟩,⟨Z2136,Z6853,Z2136,Z2136⟩,⟨Z3121,Z7498,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z653 77),Z5148,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1533 32),(R Z6150 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z7031,Z2327,Z2327⟩,⟨Z3352,Z7605,Z3352,Z3352⟩⟩,⟨⟨Z980,Z5486,Z980,Z980⟩,⟨(R Z1761 u114 114),Z6388,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2482 112),(R Z7179 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3639,Z7766,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3708,Z7799,(R u65 Z71 65)⟩,⟨Z1023,Z5538,Z1023,Z1023⟩,⟨Z1817,Z6444,Z1817,Z1817⟩,⟨(R u113 Z2613 113),(R Z7218 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,Z4735,Z284,Z284⟩,⟨Z1191,Z5806,Z1191,Z1191⟩,⟨Z2004,Z6738,Z2004,Z2004⟩,⟨Z2958,Z7329,Z2958,Z2958⟩⟩,⟨⟨(R (R (R u9 Z429 9) u13 13) u25 25),Z4928,(R (R (R u9 Z429 9) u13 13) u25 25),(R (R (R u9 Z429 9) u13 13) u25 25)⟩,⟨Z1404,(R Z6034 u74 74),Z1404,Z1404⟩,⟨Z2191,(R Z6903 u74 74),Z2191,Z2191⟩,⟨Z3167,Z7531,Z3167,Z3167⟩⟩,⟨⟨Z741,Z5252,Z741,Z741⟩,⟨(R u32 Z1582 32),(R Z6200 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7085,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3829,Z7829,Z160⟩,⟨Z1070,Z5574,Z1070,Z1070⟩,⟨(R u116 Z1860 116),Z6492,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2720 113),(R Z7249 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4769,Z300,Z300⟩,⟨(R u32 Z1218 32),Z5836,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6766,Z2027,Z2027⟩,⟨Z3018,Z7360,Z3018,Z3018⟩⟩,⟨⟨Z544,Z5001,Z544,Z544⟩,⟨(R u96 Z1452 96),Z6074,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z6956,Z2232,Z2232⟩,⟨Z3248,Z7550,Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5333,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z6260,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z7113 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,(R Z7680 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1114,Z5652,Z1114,Z1114⟩,⟨Z1913,Z6588,Z1913,Z1913⟩,⟨Z2796,(R Z7268 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z344,Z4814,Z344,Z344⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5872,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R Z6813 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3077 u52 52),Z7380,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z588,Z5078,Z588,Z588⟩,⟨(R u77 Z1506 77),Z6116,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2274 112),(R Z7004 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,Z7590,Z3318,Z3318⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5429,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6354,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),Z7154,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3578,(R Z7749 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1159,Z5724,Z1159,Z1159⟩,⟨Z1957,Z6638,Z1957,Z1957⟩,⟨Z2835,(R Z7291 u74 74),Z2835,Z2835⟩⟩,⟨⟨Z378,Z4860,Z378,Z378⟩,⟨Z1380,Z5980,Z1380,Z1380⟩,⟨Z2155,(R Z6864 u118 118),Z2155,Z2155⟩,⟨Z3133,Z7503,Z3133,Z3133⟩⟩,⟨⟨(R u77 Z660 77),Z5177,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1547 96),Z6158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z7039 u74 74),Z2332,Z2332⟩,⟨Z3378,(R Z7613 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z986 u81 81),Z5496,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6400,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7185 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3647,Z7773,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7780,(R u65 Z20 65)⟩,⟨Z992,Z5502,Z992,Z992⟩,⟨Z1796,Z6414,Z1796,Z1796⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7205 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z247,Z4512,Z247,Z247⟩,⟨Z1167,Z5738,Z1167,Z1167⟩,⟨Z1972,(R Z6680 u118 118),Z1972,Z1972⟩,⟨Z2840,Z7312,Z2840,Z2840⟩⟩,⟨⟨Z386,Z4875,Z386,Z386⟩,⟨(R u89 Z1389 89),Z5994,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2167,(R Z6874 u118 118),Z2167,Z2167⟩,⟨Z3146,Z7509,Z3146,Z3146⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5208,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1558 96),(R Z6170 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R Z7049 u74 74),Z2338,Z2338⟩,⟨Z3394,(R Z7624 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7810 u118 118),(R u65 Z118 65)⟩,⟨Z1029,Z5553,Z1029,Z1029⟩,⟨Z1845,Z6460,Z1845,Z1845⟩,⟨(R u116 Z2664 116),(R Z7225 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z289,Z4743,Z289,Z289⟩,⟨Z1196,Z5816,Z1196,Z1196⟩,⟨Z2014,(R Z6750 u74 74),Z2014,Z2014⟩,⟨Z2988,Z7336,Z2988,Z2988⟩⟩,⟨⟨Z478,Z4942,Z478,Z478⟩,⟨(R u32 Z1420 32),Z6048,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R Z6913 u74 74),Z2217,Z2217⟩,⟨Z3203,Z7537,Z3203,Z3203⟩⟩,⟨⟨Z749,Z5284,Z749,Z749⟩,⟨(R u96 Z1603 96),(R Z6224 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7091,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,Z7657,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3854,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1078,Z5580,Z1078,Z1078⟩,⟨(R (R Z1893 u5 5) u33 33),Z6544,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u50 Z2745 50),(R Z7255 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4778,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5856,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6777,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z7366,Z3031,Z3031⟩⟩,⟨⟨Z556,Z5030,Z556,Z556⟩,⟨Z1475,Z6088,Z1475,Z1475⟩,⟨Z2237,Z6967,Z2237,Z2237⟩,⟨Z3261,(R Z7560 u118 118),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5362,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6274 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7132 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R Z7736 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z188,Z3872,Z188,Z188⟩,⟨Z1127,Z5684,Z1127,Z1127⟩,⟨Z1923,Z6604,Z1923,Z1923⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7274 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z349,Z4819,Z349,Z349⟩,⟨(R Z1330 u25 25),Z5954,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2096 9),Z6841,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u116 Z3092 116),Z7489,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z612 u74 74),Z5106,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6130,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2285 112),(R Z7017 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,Z7596,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5464,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u50 Z1724 50),Z6368,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2475 112),(R Z7164 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,(R Z7759 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7789 u118 118),(R u65 Z30 65)⟩,⟨(R Z1015 u52 52),Z5513,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1808,Z6422,Z1808,Z1808⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7210 u74 74) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z267,Z4620,Z267,Z267⟩,⟨Z1180,Z5749,Z1180,Z1180⟩,⟨Z1977,Z6692,Z1977,Z1977⟩,⟨(R Z2866 u52 52),Z7317,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z401,Z4900,Z401,Z401⟩,⟨(R u89 Z1397 89),Z6004,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2179,(R Z6884 u74 74),Z2179,Z2179⟩,⟨(R Z3153 u121 121),Z7523,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z694 u13 13),Z5223,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1573 32),(R Z6182 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z7058,Z2342,Z2342⟩,⟨Z3403,Z7630,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3822,Z7816,(R u65 Z128 65)⟩,⟨Z1036,Z5560,Z1036,Z1036⟩,⟨(R u116 Z1850 116),Z6468,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7230 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z293,Z4752,Z293,Z293⟩,⟨Z1200,Z5826,Z1200,Z1200⟩,⟨Z2020,(R Z6755 u74 74),Z2020,Z2020⟩,⟨(R (R Z2996 u114 114) u121 121),Z7342,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z518,Z4964,Z518,Z518⟩,⟨(R u32 Z1432 32),Z6056,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z6922,Z2225,Z2225⟩,⟨(R Z3208 u118 118),Z7542,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u77 Z764 77),Z5309,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1607 96),Z6240,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z7097,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3501,Z7664,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,⟨(R Z1093 u81 81),Z5584,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1899,Z6560,Z1899,Z1899⟩,⟨Z2749,(R (R Z7260 u74 74) u118 118),Z2749,Z2749⟩⟩,⟨⟨Z330,Z4794,Z330,Z330⟩,⟨(R u96 Z1242 96),Z5861,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z6798,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u121 121),Z7370,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z560 u73 73),Z5056,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6096,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2241,(R Z6977 u118 118),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7566,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z5414,Z920,Z920⟩,⟨(R u96 Z1653 96),Z6282,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z7140 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3527,Z7740,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z192,Z3879,Z192,Z192⟩,⟨(R Z1143 u118 118),Z5694,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1931,Z6616,Z1931,Z1931⟩,⟨Z2823,(R (R Z7283 u74 74) u118 118),Z2823,Z2823⟩⟩,⟨⟨Z353,Z4828,Z353,Z353⟩,⟨(R u89 Z1338 89),(R Z5962 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6848,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3108,Z7494,Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z5128,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z6140,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7021,Z2295,Z2295⟩,⟨Z3339,Z7601,Z3339,Z3339⟩⟩,⟨⟨Z968,Z5480,Z968,Z968⟩,⟨Z1753,Z6376,Z1753,Z1753⟩,⟨(R u112 Z2479 112),(R Z7175 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3620,Z7763,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3675,Z7794,(R u65 Z65 65)⟩,⟨(R u116 Z1019 116),Z5529,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1813,Z6436,Z1813,Z1813⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7214 u74 74),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z277,Z4720,Z277,Z277⟩,⟨Z1187,Z5788,Z1187,Z1187⟩,⟨Z1993,Z6708,Z1993,Z1993⟩,⟨(R Z2890 u118 118),Z7322,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4912,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u89 Z1401 89),Z6020,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2187 u74 74),(R Z6896 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3157 u121 121),Z7528,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u77 Z706 77),Z5234,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1578 32),(R Z6194 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z7065,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7645,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7826 u118 118),Z141⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5564,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1857,Z6484,Z1857,Z1857⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7235 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z297,Z4762,Z297,Z297⟩,⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R Z6760 u74 74),Z2024,Z2024⟩,⟨Z3005,(R Z7357 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z525 9),Z4992,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1446 96),Z6068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z6950,Z2229,Z2229⟩,⟨Z3223,(R Z7547 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z777,Z5322,Z777,Z777⟩,⟨(R u32 Z1633 32),Z6248,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z7104,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3508,Z7670,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z180,Z3862,Z180,Z180⟩,⟨Z1101,Z5610,Z1101,Z1101⟩,⟨Z1906,Z6576,Z1906,Z1906⟩,⟨Z2754,(R Z7264 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z335,Z4805,Z335,Z335⟩,⟨(R u89 Z1281 89),Z5868,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),Z6808,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u121 121),Z7376,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z565,Z5065,Z565,Z565⟩,⟨(R u89 Z1503 89),Z6106,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2261 48),Z6998,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7575,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5424,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z6292,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z7147 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3564,Z7745,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u118 118),Z5704,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1951,Z6628,Z1951,Z1951⟩,⟨Z2831,(R Z7287 u74 74),Z2831,Z2831⟩⟩,⟨⟨Z366,Z4848,Z366,Z366⟩,⟨Z1351,Z5974,Z1351,Z1351⟩,⟨Z2144,Z6856,Z2144,Z2144⟩,⟨(R (R Z3127 u53 53) u57 57),Z7499,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z654 77),Z5150,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1534 32),(R Z6152 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2328 77),Z7034,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3357,(R Z7607 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u81 81),Z5487,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1762 u114 114),Z6392,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2483 112),(R Z7180 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,Z7767,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3756,Z7800,(R Z87 u74 74)⟩,⟨(R u116 Z1024 116),Z5540,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1818,Z6448,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7219 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4736,Z285,Z285⟩,⟨Z1192,Z5807,Z1192,Z1192⟩,⟨Z2007,Z6741,Z2007,Z2007⟩,⟨Z2959,Z7331,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z460 9),Z4929,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1405,(R Z6036 u74 74),Z1405,Z1405⟩,⟨Z2203,(R Z6907 u74 74),Z2203,Z2203⟩,⟨Z3168,Z7532,Z3168,Z3168⟩⟩,⟨⟨Z742,Z5255,Z742,Z742⟩,⟨(R u96 Z1599 96),(R Z6202 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7086,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,Z7650,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z7831,Z161⟩,⟨Z1071,Z5575,Z1071,Z1071⟩,⟨(R u116 Z1863 116),Z6534,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2724 113),(R Z7250 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z308,Z4770,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5837,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6767,Z2028,Z2028⟩,⟨(R (R Z3020 u51 51) u57 57),Z7361,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z5004,Z545,Z545⟩,⟨(R u96 Z1456 96),Z6076,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z6958,Z2233,Z2233⟩,⟨Z3252,Z7551,Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5336,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z6262,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7115,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3514,(R Z7681 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,⟨Z1121,Z5671,Z1121,Z1121⟩,⟨Z1918,Z6592,Z1918,Z1918⟩,⟨Z2797,(R Z7269 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z345,Z4815,Z345,Z345⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5874,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3078 u52 52),Z7381,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z590,Z5088,Z590,Z590⟩,⟨Z1507,Z6118,Z1507,Z1507⟩,⟨(R u112 Z2275 112),Z7006,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3320,(R Z7592 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z936,Z5430,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6356,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z7155,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,Z7750,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4284,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z5726,Z1160,Z1160⟩,⟨Z1959,Z6640,Z1959,Z1959⟩,⟨Z2836,Z7307,Z2836,Z2836⟩⟩,⟨⟨Z379,Z4861,Z379,Z379⟩,⟨(R Z1381 u25 25),Z5982,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2156,Z6865,Z2156,Z2156⟩,⟨Z3134,Z7504,Z3134,Z3134⟩⟩,⟨⟨(R u77 Z664 77),Z5189,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1548 96),Z6160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z7040 u74 74),Z2333,Z2333⟩,⟨Z3384,Z7614,Z3384,Z3384⟩⟩,⟨⟨(R Z988 u81 81),Z5497,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6402,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2511 113),(R Z7186 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,Z7774,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3660,Z7781,(R u65 Z23 65)⟩,⟨Z1010,Z5505,Z1010,Z1010⟩,⟨Z1797,Z6416,Z1797,Z1797⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7206 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z261,Z4560,Z261,Z261⟩,⟨Z1168,Z5741,Z1168,Z1168⟩,⟨(R Z1973 u118 118),(R Z6684 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2862 u52 52),Z7313,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z391,Z4877,Z391,Z391⟩,⟨(R u89 Z1390 89),Z5996,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2168,(R Z6875 u118 118),Z2168,Z2168⟩,⟨Z3147,Z7510,Z3147,Z3147⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5213,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1559 96),(R Z6172 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2339 77),(R Z7050 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3395,(R Z7625 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R Z7811 u118 118),(R u65 Z125 65)⟩,⟨(R u116 Z1030 116),Z5557,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1846,Z6462,Z1846,Z1846⟩,⟨(R u116 Z2672 116),(R Z7226 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z290,Z4745,Z290,Z290⟩,⟨Z1197,Z5823,Z1197,Z1197⟩,⟨Z2016,(R Z6751 u74 74),Z2016,Z2016⟩,⟨Z2991,(R Z7338 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z512,Z4952,Z512,Z512⟩,⟨(R u32 Z1426 32),Z6050,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z6914 u74 74),Z2218,Z2218⟩,⟨(R Z3205 u118 118),Z7538,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u77 Z761 77),Z5286,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1604 96),(R Z6226 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7092,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3855,Z173,Z173⟩,⟨(R Z1089 u81 81),Z5581,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6552 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2746 50),(R Z7256 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4784,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5857,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6778,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,Z7367,Z3035,Z3035⟩⟩,⟨⟨Z557,Z5034,Z557,Z557⟩,⟨Z1481,Z6090,Z1481,Z1481⟩,⟨Z2238,Z6968,Z2238,Z2238⟩,⟨Z3262,Z7561,Z3262,Z3262⟩⟩,⟨⟨Z883,Z5375,Z883,Z883⟩,⟨(R u96 Z1650 96),(R Z6276 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7133,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,Z7737,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z189,Z3874,Z189,Z189⟩,⟨Z1133,Z5686,Z1133,Z1133⟩,⟨Z1924,(R Z6610 u118 118),Z1924,Z1924⟩,⟨Z2815,(R Z7275 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z350,Z4820,Z350,Z350⟩,⟨Z1333,Z5956,Z1333,Z1333⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6843 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u116 Z3093 116),Z7491,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z613 u74 74),Z5107,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u77 Z1512 77),Z6134,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2286 112),Z7018,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,Z7597,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5473,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6370,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7166 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,(R Z7760 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3668,(R Z7790 u118 118),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1016,Z5519,Z1016,Z1016⟩,⟨Z1809,Z6424,Z1809,Z1809⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7211 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4624,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1181,Z5752,Z1181,Z1181⟩,⟨Z1978,Z6696,Z1978,Z1978⟩,⟨(R u116 Z2872 116),Z7318,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z403,Z4903,Z403,Z403⟩,⟨(R u89 Z1398 89),(R Z6012 u118 118),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2184 u74 74),Z6887,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3154 u121 121),Z7524,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z695 u13 13),Z5225,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1574 32),(R Z6184 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z7059,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7631,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7823 u118 118),(R u65 Z129 65)⟩,⟨Z1042,Z5561,Z1042,Z1042⟩,⟨(R u116 Z1852 116),(R Z6476 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7231 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z294,Z4754,Z294,Z294⟩,⟨(R u32 Z1203 32),Z5827,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6756 u74 74),Z2021,Z2021⟩,⟨(R (R Z2997 u114 114) u121 121),Z7353,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z519,Z4969,Z519,Z519⟩,⟨(R u96 Z1440 96),Z6062,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z6925,Z2226,Z2226⟩,⟨(R Z3210 u118 118),Z7543,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u77 Z765 77),Z5312,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1608 96),Z6242,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z7100,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3503,Z7665,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,⟨(R Z1094 u81 81),Z5585,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1900,Z6564,Z1900,Z1900⟩,⟨Z2750,(R Z7261 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z331,Z4799,Z331,Z331⟩,⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6799,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u121 121),(R Z7372 u118 118),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z561 u73 73),Z5058,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 Z1499 89),Z6100,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2248 48),Z6993,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7568,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z921,Z5417,Z921,Z921⟩,⟨(R u96 Z1654 96),Z6284,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7141,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3528,Z7741,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z193,Z3880,Z193,Z193⟩,⟨(R Z1144 u118 118),Z5696,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1934,Z6618,Z1934,Z1934⟩,⟨Z2827,(R (R Z7284 u74 74) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z354,Z4839,Z354,Z354⟩,⟨(R u89 Z1340 89),(R Z5964 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6849,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3109,(R Z7496 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z647 77),Z5137,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1531 32),Z6142,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R Z7027 u118 118),Z2312,Z2312⟩,⟨Z3341,Z7602,Z3341,Z3341⟩⟩,⟨⟨Z970,Z5482,Z970,Z970⟩,⟨Z1756,(R Z6382 u118 118),Z1756,Z1756⟩,⟨(R u112 Z2480 112),(R Z7176 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3632,Z7764,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3677,Z7795,(R u65 Z67 65)⟩,⟨Z1021,Z5531,Z1021,Z1021⟩,⟨Z1814,Z6440,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7215 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z282,Z4732,Z282,Z282⟩,⟨Z1188,Z5792,Z1188,Z1188⟩,⟨Z1994,Z6712,Z1994,Z1994⟩,⟨Z2946,Z7325,Z2946,Z2946⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4923,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1402 89),Z6030,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2188 u74 74),Z6898,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨(R Z723 u74 74),Z5237,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1579 32),(R Z6196 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z7082,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R Z7647 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3827,Z7827,Z158⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5565,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1858 116),Z6486,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2718 113),(R Z7237 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z298,Z4767,Z298,Z298⟩,⟨(R u32 Z1215 32),Z5833,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6763 u74 74),Z2025,Z2025⟩,⟨Z3006,Z7358,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4993,Z531,Z531⟩,⟨(R u96 Z1450 96),Z6070,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,Z6951,Z2230,Z2230⟩,⟨Z3234,Z7548,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5330,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z6254,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z7108,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3509,(R Z7678 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z181,Z3863,Z181,Z181⟩,⟨Z1102,Z5624,Z1102,Z1102⟩,⟨Z1911,(R Z6584 u118 118),Z1911,Z1911⟩,⟨Z2787,(R Z7265 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z342,Z4807,Z342,Z342⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5870,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6809,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R Z7378 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z567,Z5073,Z567,Z567⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6108,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u112 Z2269 112),Z7001,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7588,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5425,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z6350,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7149,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3566,Z7746,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4096,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z5706,Z1148,Z1148⟩,⟨Z1954,(R Z6634 u118 118),Z1954,Z1954⟩,⟨Z2832,(R Z7288 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z374,Z4853,Z374,Z374⟩,⟨(R Z1359 u74 74),Z5976,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2145,(R Z6858 u118 118),Z2145,Z2145⟩,⟨(R (R Z3130 u53 53) u57 57),Z7500,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z658 77),Z5157,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1535 32),Z6154,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2330 77),Z7035,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩,⟨⟨(R Z984 u81 81),Z5493,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1763 u114 114),Z6396,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2484 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3759,Z7802,(R u65 Z115 65)⟩,⟨(R u116 Z1025 116),Z5541,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1822,Z6454,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z7220 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z4737,Z286,Z286⟩,⟨Z1193,Z5809,Z1193,Z1193⟩,⟨Z2009,(R Z6743 u118 118),Z2009,Z2009⟩,⟨(R u50 Z2960 50),Z7333,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z471,Z4931,Z471,Z471⟩,⟨Z1406,Z6038,Z1406,Z1406⟩,⟨Z2204,(R Z6909 u74 74),Z2204,Z2204⟩,⟨Z3177,(R Z7534 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z746 u13 13),Z5257,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1600 96),(R Z6206 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7087,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7651,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3831,(R Z7843 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z1072,Z5576,Z1072,Z1072⟩,⟨Z1866,Z6536,Z1866,Z1866⟩,⟨(R u113 Z2725 113),(R (R Z7252 u74 74) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,Z4774,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5849,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z6769,Z2029,Z2029⟩,⟨(R (R Z3021 u51 51) u57 57),Z7362,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z547,Z5014,Z547,Z547⟩,⟨(R u96 Z1457 96),(R Z6082 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,Z6961,Z2234,Z2234⟩,⟨Z3255,(R Z7557 u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5339,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z6264,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z7128,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3515,Z7685,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z185,Z3869,Z185,Z185⟩,⟨Z1122,Z5673,Z1122,Z1122⟩,⟨Z1919,Z6596,Z1919,Z1919⟩,⟨Z2807,(R Z7270 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z346,Z4816,Z346,Z346⟩,⟨Z1307,Z5907,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6822,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3080 116),Z7382,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z591,Z5092,Z591,Z591⟩,⟨(R u77 Z1508 77),Z6120,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2279 112),Z7009,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,Z7593,Z3322,Z3322⟩⟩,⟨⟨Z941,Z5437,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7156,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3594,Z7751,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4288,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1161,Z5727,Z1161,Z1161⟩,⟨Z1963,Z6648,Z1963,Z1963⟩,⟨Z2837,Z7308,Z2837,Z2837⟩⟩,⟨⟨Z380,Z4862,Z380,Z380⟩,⟨(R Z1383 u25 25),Z5984,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2162,Z6866,Z2162,Z2162⟩,⟨Z3139,Z7505,Z3139,Z3139⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5192,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1549 96),Z6162,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),(R Z7043 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩,⟨⟨Z989,Z5498,Z989,Z989⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6404,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z7187 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3651,(R Z7777 u118 118),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7787 u118 118),(R u65 Z24 65)⟩,⟨(R Z1012 u52 52),Z5508,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1798,Z6418,Z1798,Z1798⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7207 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z262,Z4592,Z262,Z262⟩,⟨Z1175,Z5742,Z1175,Z1175⟩,⟨(R Z1974 u118 118),(R Z6688 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2864,(R Z7315 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z392,Z4880,Z392,Z392⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨Z2170,Z6878,Z2170,Z2170⟩,⟨Z3151,Z7511,Z3151,Z3151⟩⟩,⟨⟨Z671,Z5214,Z671,Z671⟩,⟨(R u96 Z1560 96),(R Z6178 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),(R Z7052 u74 74),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3397,(R Z7626 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,Z7812,(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),Z5558,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1847 116),Z6464,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2673 116),(R Z7228 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z291,Z4750,Z291,Z291⟩,⟨Z1198,Z5824,Z1198,Z1198⟩,⟨Z2018,(R Z6752 u74 74),Z2018,Z2018⟩,⟨(R (R Z2993 u114 114) u121 121),Z7339,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z4957,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1430 32),Z6052,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,(R Z6916 u74 74),Z2219,Z2219⟩,⟨(R Z3206 u118 118),Z7539,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u77 Z762 77),Z5289,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1605 96),(R Z6228 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7093,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3498,Z7660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3856,Z174,Z174⟩,⟨(R Z1090 u81 81),Z5582,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6554,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2747 50),(R Z7257 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4785,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5858,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6793,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3043,Z7368,Z3043,Z3043⟩⟩,⟨⟨Z558,Z5035,Z558,Z558⟩,⟨(R (R Z1489 u13 13) u25 25),Z6092,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2239,Z6973,Z2239,Z2239⟩,⟨Z3264,Z7563,Z3264,Z3264⟩⟩,⟨⟨(R u50 Z896 50),Z5389,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1651 96),Z6278,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7134,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,Z7738,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,⟨Z1138,Z5692,Z1138,Z1138⟩,⟨Z1927,(R Z6612 u118 118),Z1927,Z1927⟩,⟨Z2816,(R Z7276 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z351,Z4824,Z351,Z351⟩,⟨(R u89 Z1335 89),Z5958,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,Z6845,Z2110,Z2110⟩,⟨Z3101,Z7492,Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z5109,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z6136,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7019,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,Z7598,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5476,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z6372,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7167,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3618,(R Z7761 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3670,Z7791,(R u65 Z62 65)⟩,⟨Z1017,Z5524,Z1017,Z1017⟩,⟨Z1810,(R Z6432 u118 118),Z1810,Z1810⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7212 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4628,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1185,Z5760,Z1185,Z1185⟩,⟨Z1989,Z6700,Z1989,Z1989⟩,⟨(R u116 Z2873 116),Z7319,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z404,Z4906,Z404,Z404⟩,⟨(R u89 Z1399 89),Z6014,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2185 u74 74),Z6891,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3155,(R Z7526 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z697,Z5227,Z697,Z697⟩,⟨(R u32 Z1575 32),(R Z6186 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z7061,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z7643,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R Z7824 u118 118),(R u65 Z130 65)⟩,⟨Z1044,Z5562,Z1044,Z1044⟩,⟨(R u116 Z1854 116),Z6478,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7233 u74 74) u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z295,Z4758,Z295,Z295⟩,⟨(R u32 Z1206 32),Z5830,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R Z6757 u74 74),Z2022,Z2022⟩,⟨(R Z2998 u114 114),Z7354,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z522,Z4971,Z522,Z522⟩,⟨(R u96 Z1444 96),Z6064,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z6927 u118 118),Z2227,Z2227⟩,⟨Z3211,Z7544,Z3211,Z3211⟩⟩,⟨⟨Z767,Z5313,Z767,Z767⟩,⟨Z1624,Z6244,Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R Z7102 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3505,Z7666,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z178,Z3860,Z178,Z178⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨Z1901,Z6570,Z1901,Z1901⟩,⟨(R u50 Z2752 50),(R Z7262 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z332,Z4803,Z332,Z332⟩,⟨(R u96 Z1245 96),Z5864,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6804,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3048 u121 121),Z7373,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z562 u73 73),Z5063,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u77 Z1500 77),(R Z6102 u74 74),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2254 48),Z6994,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7571,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z923,Z5422,Z923,Z923⟩,⟨(R u96 Z1655 96),Z6288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z7142,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,(R Z7743 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u118 118),Z5697,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1943,Z6620,Z1943,Z1943⟩,⟨Z2828,(R (R Z7285 u74 74) u118 118),Z2828,Z2828⟩⟩,⟨⟨Z356,Z4843,Z356,Z356⟩,⟨(R u89 Z1342 89),Z5966,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6851 u118 118),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3115,Z7497,Z3115,Z3115⟩⟩,⟨⟨(R u77 Z648 77),Z5142,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1532 32),Z6144,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R Z7028 u118 118),Z2326,Z2326⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩,⟨⟨Z979,Z5484,Z979,Z979⟩,⟨(R Z1759 u114 114),(R Z6384 u118 118),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2481 112),(R Z7178 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3633,Z7765,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3704,(R Z7798 u118 118),(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),Z5534,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z7217 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z4733,Z283,Z283⟩,⟨Z1190,Z5794,Z1190,Z1190⟩,⟨Z1996,(R Z6731 u74 74),Z1996,Z1996⟩,⟨(R u50 Z2957 50),(R Z7327 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4927,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1403,Z6032,Z1403,Z1403⟩,⟨Z2189,(R Z6901 u74 74),Z2189,Z2189⟩,⟨Z3163,Z7530,Z3163,Z3163⟩⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨(R u32 Z1580 32),(R Z6198 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z7083,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3828,Z7828,Z159⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5573,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1859,Z6488,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7248 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z299,Z4768,Z299,Z299⟩,⟨(R u32 Z1216 32),Z5834,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z6765,Z2026,Z2026⟩,⟨Z3009,Z7359,Z3009,Z3009⟩⟩,⟨⟨Z543,Z4996,Z543,Z543⟩,⟨(R u96 Z1451 96),Z6072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z6952,Z2231,Z2231⟩,⟨Z3235,Z7549,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5332,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z6258,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7111,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R Z7679 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,⟨Z1105,Z5649,Z1105,Z1105⟩,⟨Z1912,Z6586,Z1912,Z1912⟩,⟨Z2795,(R (R Z7267 u74 74) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z343,Z4812,Z343,Z343⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5871,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6811,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,Z7379,Z3075,Z3075⟩⟩,⟨⟨Z579,Z5074,Z579,Z579⟩,⟨(R u89 Z1505 89),Z6114,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),Z7002,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7589,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5427,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7153 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3572,Z7747,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4164,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1149,Z5707,Z1149,Z1149⟩,⟨Z1955,(R Z6636 u118 118),Z1955,Z1955⟩,⟨Z2834,(R Z7290 u74 74),Z2834,Z2834⟩⟩,⟨⟨Z377,Z4859,Z377,Z377⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨Z2146,Z6862,Z2146,Z2146⟩,⟨(R (R Z3131 u53 53) u57 57),Z7502,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z659 77),Z5164,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1546 96),Z6156,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),(R Z7037 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3372,Z7609,Z3372,Z3372⟩⟩,⟨⟨(R Z985 u81 81),Z5495,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z7184 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R Z7771 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7808 u118 118),(R u65 Z116 65)⟩,⟨Z1027,Z5543,Z1027,Z1027⟩,⟨(R Z1843 u52 52),Z6456,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2616 113),(R (R Z7222 u74 74) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z4741,Z287,Z287⟩,⟨Z1194,Z5813,Z1194,Z1194⟩,⟨Z2010,Z6745,Z2010,Z2010⟩,⟨(R u50 Z2961 50),Z7334,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨Z1411,Z6040,Z1411,Z1411⟩,⟨Z2205,(R Z6910 u74 74),Z2205,Z2205⟩,⟨Z3184,Z7535,Z3184,Z3184⟩⟩,⟨⟨(R Z747 u13 13),Z5269,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1601 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7088,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,Z7653,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3832,(R Z7846 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨Z1076,Z5578,Z1076,Z1076⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R Z7253 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,Z4775,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5852,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6772,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7363,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨(R u96 Z1458 96),(R Z6084 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,Z6964,Z2235,Z2235⟩,⟨Z3258,(R Z7558 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5342,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z6266,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7129,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,Z7733,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z186,Z3870,Z186,Z186⟩,⟨Z1124,Z5679,Z1124,Z1124⟩,⟨Z1920,Z6600,Z1920,Z1920⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7271 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z347,Z4817,Z347,Z347⟩,⟨Z1327,(R Z5934 u118 118),Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6824 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z3086 116),(R Z7389 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z600,Z5101,Z600,Z600⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6122,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2280 112),(R Z7011 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5448,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1712,Z6364,Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7157,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,Z7752,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4392,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1164,Z5730,Z1164,Z1164⟩,⟨Z1968,Z6652,Z1968,Z1968⟩,⟨Z2838,Z7310,Z2838,Z2838⟩⟩,⟨⟨Z382,Z4868,Z382,Z382⟩,⟨Z1385,Z5990,Z1385,Z1385⟩,⟨Z2164,Z6867,Z2164,Z2164⟩,⟨Z3140,(R Z7507 u118 118),Z3140,Z3140⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5193,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1556 96),Z6164,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2336 77),(R Z7046 u74 74),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩,⟨⟨Z990,Z5499,Z990,Z990⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6410,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z7202 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,Z7778,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37593 ok37593)
