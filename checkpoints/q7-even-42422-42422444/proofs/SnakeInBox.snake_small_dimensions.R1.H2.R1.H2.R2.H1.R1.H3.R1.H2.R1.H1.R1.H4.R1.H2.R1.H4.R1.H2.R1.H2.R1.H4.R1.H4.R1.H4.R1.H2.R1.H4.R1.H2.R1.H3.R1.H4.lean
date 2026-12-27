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
private def s9594 : Store4 := (node (node (node (node (node (lf 1122313) (lf 2105561) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3211559) (lf 1384489) (lf 1384489)) (node (lf 12416639143) (lf 78070828662798) (lf 12416639143) (lf 12416639143)) (node (lf 1646665) (lf 1125984577425801242) (lf 1646665) (lf 1646665))) (node (node (lf 97316511015053) (lf 202318730371152) (lf 97316511015053) (lf 97316511015053)) (node (lf 11678351531) (lf 3195211) (lf 11678351531) (lf 11678351531)) (node (lf 16711622837) (lf 90165456699412) (lf 16711622837) (lf 16711622837)) (node (lf 122059751022734) (lf 1098968476817178660) (lf 122059751022734) (lf 122059751022734))) (node (node (lf 3959676955) (lf 16712114393) (lf 3959676955) (lf 3959676955)) (node (lf 11879702699) (lf 117657408552976) (lf 11879702699) (lf 11879702699)) (node (lf 16845856939) (lf 5503500308) (lf 16845856939) (lf 16845856939)) (node (lf 16711885001) (lf 1126034055449444420) (lf 16711885001) (lf 16711885001))) (node (node (lf 1351717) (lf 17114816735) (lf 1351717) (lf 1351717)) (node (lf 11879686313) (lf 141298250596388) (lf 11879686313) (lf 11879686313)) (node (lf 17114325179) (lf 1107967979624628246) (lf 17114325179) (lf 17114325179)) (lf 14832853149))) (node (node (node (lf 112711552966797) (lf 958533) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524455) (lf 3162411) (lf 12416524455) (lf 12416524455)) (node (lf 16577454263) (lf 738672804676943892) (lf 16577454263) (lf 16577454263)) (node (lf 181424653697099) (lf 747687703600218148) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 188437) (lf 2007157) (lf 188437) (lf 188437)) (node (lf 24741897609229) (lf 3514795) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531963) (lf 91264028819476) (lf 1531963) (lf 1531963)) (node (lf 14027399313) (lf 1098969576328806438) (lf 14027399313) (lf 14027399313))) (node (node (lf 990895282853224588) (lf 139654890217690) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96218744414351) (lf 11677859886) (lf 96218744414351) (lf 96218744414351)) (node (lf 12685107381) (lf 134148203888660) (lf 12685107381) (lf 12685107381)) (lf 67626072694859)) (node (node (lf 11544101029) (lf 9445881521099733975230) (lf 11544101029) (lf 11544101029)) (node (lf 1523892) (lf 675614715459846152) (lf 1523892) (lf 1523892)) (node (lf 17114325151) (lf 738675005847797786) (lf 17114325151) (lf 17114325151)) (lf 6375989279))) (node (node (node (lf 1216014783430770703) (lf 2031784) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11342749833) (lf 3359031) (lf 11342749833) (lf 11342749833)) (node (lf 105015642742935) (lf 84666958954516) (lf 105015642742935) (lf 105015642742935)) (node (lf 42336231399437) (lf 9002776810074652622884) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 679963) (lf 138554908508340) (lf 679963) (lf 679963)) (node (lf 11879686309) (lf 3506545) (lf 11879686309) (lf 11879686309)) (node (lf 16845873339) (lf 93463991631892) (lf 16845873339) (lf 16845873339)) (node (lf 47834326425623) (lf 5503500356) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 105014031999119) (lf 14020102025499227619420) (lf 105014031999119) (lf 105014031999119)) (node (lf 11745419407) (lf 14630649946) (lf 11745419407) (lf 11745419407)) (node (lf 12685058221) (lf 738672806824542230) (lf 12685058221) (lf 12685058221)) (lf 138003676356763)) (node (node (lf 30239724216359) (lf 2105597) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443187381) (lf 1098955282677137420) (lf 16443187381) (lf 16443187381)) (node (lf 1548465) (lf 9002749782979330211866) (lf 1548465) (lf 1548465)) (lf 17114587351))) (node (node (node (lf 113261375897743) (lf 1671340) (lf 113261375897743) (lf 113261375897743)) (node (lf 163830319906859) (lf 3260743) (lf 163830319906859) (lf 163830319906859)) (node (lf 12416639145) (lf 765702099425329172) (lf 12416639145) (lf 12416639145)) (node (lf 1695823) (lf 90165456977956) (lf 1695823) (lf 1695823))) (node (node (lf 117658348617879) (lf 139654621749430) (lf 117658348617879) (lf 117658348617879)) (node (lf 12684992653) (lf 3342715) (lf 12684992653) (lf 12684992653)) (node (lf 16845889723) (lf 5503483924) (lf 16845889723) (lf 16845889723)) (node (lf 135254427492502) (lf 134148203823172) (lf 135254427492502) (lf 135254427492502))) (node (node (lf 1319071) (lf 16980549821) (lf 1319071) (lf 1319071)) (node (lf 7583703057) (lf 88520752545812) (lf 7583703057) (lf 7583703057)) (node (lf 4228309039) (lf 82468070260758) (lf 4228309039) (lf 4228309039)) (lf 137453853434010)) (node (node (lf 100617059377319) (lf 3293455) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098981675520925860) (lf 1125976880844406796) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1459212463857270853) (lf 84667093516314) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1827037)))) (node (node (node (node (lf 110512261243017) (lf 1777825) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 3260711) (lf 22542605918217) (lf 22542605918217)) (node (lf 12416639127) (lf 6051225688587089690638) (lf 12416639127) (lf 12416639127)) (node (lf 40136939708425) (lf 84667898871834) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 97316511015049) (lf 202318730371120) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483657899) (lf 3293515) (lf 12483657899) (lf 12483657899)) (node (lf 12416524441) (lf 1098968476816801812) (lf 12416524441) (lf 12416524441)) (node (lf 7583965201) (lf 1125990074984054820) (lf 7583965201) (lf 7583965201))) (node (node (lf 102265185861787) (lf 9445854497302812229816) (lf 102265185861787) (lf 102265185861787)) (node (lf 97318524477583) (lf 119856431841296) (lf 97318524477583) (lf 97318524477583)) (node (lf 16845856923) (lf 134148203790356) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 134148203888710) (lf 14564270233) (lf 14564270233))) (node (node (lf 1315079681447624741) (lf 17114816703) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 11879686289) (lf 141298384797734) (lf 11879686289) (lf 11879686289)) (node (lf 12819292335) (lf 1125982378402545686) (lf 12819292335) (lf 12819292335)) (lf 14832804045))) (node (node (node (lf 94568470151309) (lf 958501) (lf 94568470151309) (lf 94568470151309)) (node (lf 11342766217) (lf 3195179) (lf 11342766217) (lf 11342766217)) (node (lf 12282290327) (lf 82467935666196) (lf 12282290327) (lf 12282290327)) (node (lf 181425459003467) (lf 9002758795676143108132) (lf 181425459003467) (lf 181425459003467))) (node (node (lf 221205) (lf 136905641074869) (lf 221205) (lf 221205)) (node (lf 97318390292645) (lf 3285391) (lf 97318390292645) (lf 97318390292645)) (node (lf 67624193450027) (lf 91264968343572) (lf 67624193450027) (lf 67624193450027)) (node (lf 5839167571) (lf 93463991844906) (lf 5839167571) (lf 5839167571))) (node (node (lf 86441664369572614550798358) (lf 139654890217658) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226795) (lf 12214730806) (lf 12819226795) (lf 12819226795)) (node (lf 12685107373) (lf 1126034055449444372) (lf 12685107373) (lf 12685107373)) (lf 50033349713947)) (node (node (lf 12080971941) (lf 1056893) (lf 12080971941) (lf 12080971941)) (node (lf 1523894) (lf 74772294172680) (lf 1523894) (lf 1523894)) (node (lf 1564861) (lf 738675005982015514) (lf 1564861) (lf 1564861)) (lf 14967070927))) (node (node (node (lf 95668115996815) (lf 1638568) (lf 95668115996815) (lf 95668115996815)) (node (lf 11879653513) (lf 3350935) (lf 11879653513) (lf 11879653513)) (node (lf 9076653869361651826838) (lf 84667361607700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432077) (lf 90164920090660) (lf 14027432077) (lf 14027432077))) (node (node (lf 1237015) (lf 1684415537923154006) (lf 1237015) (lf 1237015)) (node (lf 11879686285) (lf 3277175) (lf 11879686285) (lf 11879686285)) (node (lf 138001394393243) (lf 1098971775351734292) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 134148203790404) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 8191210140627843104918) (lf 16980599029) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226767) (lf 16912449648) (lf 12819226767) (lf 12819226767)) (node (lf 12685058205) (lf 738672807764066326) (lf 12685058205) (lf 12685058205)) (lf 137453853442267)) (node (node (lf 161631296618535) (lf 2105593) (lf 161631296618535) (lf 161631296618535)) (node (lf 12685058213) (lf 675616914483101708) (lf 12685058213) (lf 12685058213)) (node (lf 1515697) (lf 9076536759274302636058) (lf 1515697) (lf 1515697)) (lf 17114587343))) (node (node (node (lf 82209907429036952849072140) (lf 2080974) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 163831125213227) (lf 3293511) (lf 163831125213227) (lf 163831125213227)) (node (lf 16711622839) (lf 90164517175316) (lf 16711622839) (lf 16711622839)) (node (lf 44535523139655) (lf 90165457010724) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 117659959279767) (lf 136356019486902) (lf 117659959279767) (lf 117659959279767)) (node (lf 6936768500368374268044) (lf 3375485) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 138001528610987) (lf 134148203773972) (lf 138001528610987) (lf 138001528610987)) (node (lf 135254830145686) (lf 134148203888708) (lf 135254830145686) (lf 135254830145686))) (node (node (lf 1319069) (lf 9445872513900345000124) (lf 1319069) (lf 1319069)) (node (lf 11879702701) (lf 10805198868) (lf 11879702701) (lf 11879702701)) (node (lf 12819325111) (lf 82468338696214) (lf 12819325111) (lf 12819325111)) (lf 1810525)) (node (node (lf 11678318759) (lf 3490065) (lf 11678318759) (lf 11678318759)) (node (lf 1499191) (lf 1098955282677645324) (lf 1499191) (lf 1499191)) (node (lf 179225630408775) (lf 84667898822682) (lf 179225630408775) (lf 179225630408775)) (lf 1827033)))) (node (node (node (node (lf 92369178460297) (lf 2105553) (lf 92369178460297) (lf 92369178460297)) (node (lf 11342766245) (lf 3309863) (lf 11342766245) (lf 11342766245)) (node (lf 12819292327) (lf 738668409717555214) (lf 12819292327) (lf 12819292327)) (node (lf 14027399305) (lf 1098962979259039770) (lf 14027399305) (lf 14027399305))) (node (node (lf 114908697059465) (lf 1657395039200477232) (lf 114908697059465) (lf 114908697059465)) (node (lf 12483674283) (lf 3342667) (lf 12483674283) (lf 12483674283)) (node (lf 16711622825) (lf 1107975676205760532) (lf 16711622825) (lf 16711622825)) (node (lf 14027448521) (lf 765703201621360678) (lf 14027448521) (lf 14027448521))) (node (node (lf 119859250970779) (lf 2056315) (lf 119859250970779) (lf 119859250970779)) (node (lf 11879702695) (lf 138548129792016) (lf 11879702695) (lf 11879702695)) (node (lf 138001260044443) (lf 5503533076) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711884953) (lf 134148203888714) (lf 16711884953) (lf 16711884953))) (node (node (lf 99517413531813) (lf 140204578693311) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879653521) (lf 17247551556) (lf 11879653521) (lf 11879653521)) (node (lf 17114325175) (lf 6125057707475405668378) (lf 17114325175) (lf 17114325175)) (lf 16980353229))) (node (node (node (lf 112160656195725) (lf 565285) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879653541) (lf 3309867) (lf 11879653541) (lf 11879653541)) (node (lf 16577388711) (lf 738675003700232212) (lf 16577388711) (lf 16577388711)) (node (lf 181425459019851) (lf 765702101170208804) (lf 181425459019851) (lf 181425459019851))) (node (node (lf 679957) (lf 138555110105300) (lf 679957) (lf 679957)) (node (lf 11879686315) (lf 3375473) (lf 11879686315) (lf 11879686315)) (node (lf 12685107371) (lf 1098969576328445972) (lf 12685107371) (lf 12685107371)) (node (lf 1761367) (lf 1098971775352061994) (lf 1761367) (lf 1761367))) (node (node (lf 87421577519247) (lf 138555311210682) (lf 87421577519247) (lf 87421577519247)) (node (lf 11745452175) (lf 119861129461846) (lf 11745452175) (lf 11745452175)) (node (lf 12685107357) (lf 6051225692985136201750) (lf 12685107357) (lf 12685107357)) (lf 67626072694811)) (node (node (lf 12081004709) (lf 1056881) (lf 12081004709) (lf 12081004709)) (node (lf 1482805) (lf 1098953083654389768) (lf 1482805) (lf 1482805)) (node (lf 1564857) (lf 738675006250450970) (lf 1564857) (lf 1564857)) (lf 17114587355))) (node (node (node (lf 113260302041231) (lf 2064588) (lf 113260302041231) (lf 113260302041231)) (node (lf 6789194545579406164104) (lf 3178821) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 3825655849) (lf 1098962979258581012) (lf 3825655849) (lf 3825655849)) (node (lf 14832738445) (lf 90165456961572) (lf 14832738445) (lf 14832738445))) (node (node (lf 100615985504407) (lf 1684415537855774774) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992677) (lf 3187075) (lf 12684992677) (lf 12684992677)) (node (lf 12819325099) (lf 4698177556) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415255) (lf 137447141326916) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 270367) (lf 139105067245789) (lf 270367) (lf 270367)) (node (lf 7010555477762724118670) (lf 8043744273325080887326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16980091061) (lf 9002749780780306956310) (lf 16980091061) (lf 16980091061)) (lf 122060556427418)) (node (node (lf 161631833489447) (lf 3350935) (lf 161631833489447) (lf 161631833489447)) (node (lf 16443220149) (lf 76970512121868) (lf 16443220149) (lf 16443220149)) (node (lf 9445588753034933305504) (lf 9224110711864247484442) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14966972575))) (node (node (node (lf 82209907429036952849072136) (lf 2080942) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 163831125229611) (lf 3342663) (lf 163831125229611) (lf 163831125229611)) (node (lf 12416622761) (lf 90164651393044) (lf 12416622761) (lf 12416622761)) (node (lf 43435743043599) (lf 1098968476817113124) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 101715094462601) (lf 2039929) (lf 101715094462601) (lf 101715094462601)) (node (lf 1433647) (lf 3473789) (lf 1433647) (lf 1433647)) (node (lf 138001528610971) (lf 135247849619476) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 135247849734212) (lf 14564384969) (lf 14564384969))) (node (node (lf 1319065) (lf 2089087) (lf 1319065) (lf 1319065)) (node (lf 11879702697) (lf 88520753037334) (lf 11879702697) (lf 11879702697)) (node (lf 12819325103) (lf 82468875567126) (lf 12819325103) (lf 12819325103)) (lf 14832853205)) (node (node (lf 12215189671) (lf 3359007) (lf 12215189671) (lf 12215189671)) (node (lf 65424633159703) (lf 738668406630416398) (lf 65424633159703) (lf 65424633159703)) (node (lf 179226167279687) (lf 1098962979258925082) (lf 179226167279687) (lf 179226167279687)) (lf 1826977)))) (node (node (node (node (lf 1155085) (lf 9445732885817342951584) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 3326247) (lf 11879653543) (lf 11879653543)) (node (lf 12819292311) (lf 78070829056014) (lf 12819292311) (lf 12819292311)) (node (lf 118761216090248) (lf 747687702660694052) (lf 118761216090248) (lf 118761216090248))) (node (node (lf 7674638256168252833928) (lf 1657395039200477232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 3318163) (lf 1417261) (lf 1417261)) (node (lf 16711622809) (lf 1125990074983677972) (lf 16711622809) (lf 16711622809)) (node (lf 14027432137) (lf 91264968589350) (lf 14027432137) (lf 14027432137))) (node (node (lf 103914386186381) (lf 1702429936633724986) (lf 103914386186381) (lf 103914386186381)) (node (lf 11879702671) (lf 11275206696) (lf 11879702671) (lf 11879702671)) (node (lf 9224227824150619963546) (lf 134148203823124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1794139)) (node (node (lf 98967590600869) (lf 17114783935) (lf 98967590600869) (lf 98967590600869)) (node (lf 1491124) (lf 1098953083653881864) (lf 1491124) (lf 1491124)) (node (lf 17114325167) (lf 6272631660065350516762) (lf 17114325167) (lf 17114325167)) (lf 14832738461))) (node (node (node (lf 1171471) (lf 2031816) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 3326251) (lf 12416524453) (lf 12416524453)) (node (lf 16577388695) (lf 747682203089190932) (lf 16577388695) (lf 16577388695)) (node (lf 1679437) (lf 765702102109732900) (lf 1679437) (lf 1679437))) (node (node (lf 679959) (lf 138555110105268) (lf 679959) (lf 679959)) (node (lf 11611234469) (lf 3457393) (lf 11611234469) (lf 11611234469)) (node (lf 12685107355) (lf 93463052107796) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003847) (lf 4966629444) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 122606218076303) (lf 139654822838458) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226791) (lf 14362214486) (lf 12819226791) (lf 12819226791)) (node (lf 16980091067) (lf 693636810550755350) (lf 16980091067) (lf 16980091067)) (lf 67626072629275)) (node (node (lf 1368103) (lf 2105599) (lf 1368103) (lf 1368103)) (node (lf 12416622757) (lf 76970377510924) (lf 12416622757) (lf 12416622757)) (node (lf 1564849) (lf 738675006787321882) (lf 1564849) (lf 1564849)) (lf 14967038159))) (node (node (node (lf 113261375783055) (lf 2064556) (lf 113261375783055) (lf 113261375783055)) (node (lf 1400875) (lf 3211591) (lf 1400875) (lf 1400875)) (node (lf 12416639157) (lf 747687700647411732) (lf 12416639157) (lf 12416639157)) (node (lf 120960239378572) (lf 1125990074983940132) (lf 120960239378572) (lf 120960239378572))) (node (node (lf 100066162573463) (lf 139654621749462) (lf 100066162573463) (lf 100066162573463)) (node (lf 11611185293) (lf 3219847) (lf 11611185293) (lf 11611185293)) (node (lf 12819325083) (lf 4966613012) (lf 12819325083) (lf 12819325083)) (node (lf 135254830153943) (lf 5503533124) (lf 135254830153943) (lf 135254830153943))) (node (node (lf 270353) (lf 16980598973) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 981902374027870294) (lf 1450033) (lf 1450033)) (node (lf 16980091053) (lf 765694405528338454) (lf 16980091053) (lf 16980091053)) (lf 137453719216282)) (node (node (lf 161631833538599) (lf 3482023) (lf 161631833538599) (lf 161631833538599)) (node (lf 16443154597) (lf 76971317428236) (lf 16443154597) (lf 16443154597)) (node (lf 5704851525) (lf 747682206042079258) (lf 5704851525) (lf 5704851525)) (lf 17114587295))) (node (node (node (lf 79724190736521) (lf 1687726) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266259734699) (lf 3162443) (lf 102266259734699) (lf 102266259734699)) (node (lf 12416622745) (lf 90164919828500) (lf 12416622745) (lf 12416622745)) (node (lf 14966972559) (lf 1125990074983989284) (lf 14966972559) (lf 14966972559))) (node (node (lf 972878685320454280) (lf 16712130805) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 25841409253391) (lf 3383707) (lf 25841409253391) (lf 25841409253391)) (node (lf 12550758555) (lf 137447141310484) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 1108019656671526980) (lf 16711885015) (lf 16711885015))) (node (node (lf 1319057) (lf 17114816759) (lf 1319057) (lf 1319057)) (node (lf 11879702673) (lf 1157516374705487908) (lf 11879702673) (lf 11879702673)) (node (lf 12819325087) (lf 1098960780235669526) (lf 12819325087) (lf 12819325087)) (lf 14832853197)) (node (node (lf 12215238823) (lf 3178789) (lf 12215238823) (lf 12215238823)) (node (lf 11437260579666835849238) (lf 78069889138702) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 179226167328839) (lf 1107970178647883802) (lf 179226167328839) (lf 179226167328839)) (lf 1777873)))))
set_option maxRecDepth 524288 in
private def p9594 : Prog := (q (q (ReplayFast.packedGroup 6 0xfa40f3816102d2010a004c16f02c205a405d8009008504f6129824b049204f40ef80b9032d051612983fd02f608540c981a7039a092c0a283e6839b08540d38193039a015c10941cd82ce0fb41f3410d8492093413281cc80ff07e4086807e83b3097c0f24111828204440ec41e3827e0fac0f180a283f703c407a8174838302041714187842608440d381c1030d07de12c8174837b042c0fb40d9837a03620fbc0e700ff03ac062807f03f609ca0b8c08d00d104ce0ff839e808f01340b881750266011a0b8c0c70042004a0b5c1c1048503560b5817101a9078e074825b011507161eb81110385068e12f821c8247048c04a415782ce09a20a7c21502ae0862092c15b038903760a78174803b078c13d801c807300e41e540538426083c06e812502e900d601a81f700a500760d1801c84e705240ae8174816b042c05a41bf809a00da06cc1bf041d007606c801c84db08341d541cd829205d201cc039039902d601c80b4818300e40604111807204420cac0390329093e01c8272817300e405c40b1807202c2036c03900d9028601c80a0838b00e40e2408b8072022a099c039026508c601c83a280af00e402b4175807205d2101c3d7028603ec18e824e83fb043c07541ed815202620a0c14101d5017615082a5050209d402cc2b104da0f3201cc20303fa016402e81ed006e00e408781b6840b04a415441ed840a07b416c420583da00b416e41ed805e00a416d41e582c2051a0eec1c1078d07560328230839f065c0f2821681c7038c05d41cd81ee100a088c117040a0a6c1e740cf84a6093412581ed03ba0752065c0cf0221030606580c08397072c1ba836f03920db20e5c1cb039e07341cd406781ee019a0fac103023e00da00bc01303ea005a201c06d01d10f9e1e98212831706440c5422f822e046c11740c1818205d2124c253049105ee129821680e70a5c140817b07ce01ca03ec08500f91006104837087cf02041f3438b84120e2a1ffc20906450ff6129823087f7071c12643f984120eb21fbc20907090d261048348878b08241e243d184120d1a11bc23f046d09ce1e8808500d609cc03443f581fa01d20cac1930329003600f800c879306741e441f583ea014a1f9c1630439002e00f800a840b05040514195832a081214dc163011502e605c80b302e907e608680e683b3050407441c3827e03a200dc0d90035016e0b4829a8007070c001401b8346006c13d805a83af07640fc81d687e3052c0b7813501750316062807e87df043c07343e9816e01a203cc0dd02c601e406a43e384be093a02dc0d900b50b9611f820e85c708fc10842e1805600c4190425183be0942097c12f01d101ee064807a82af055c06d80ba849b094c12642df81e603a214dc1f704d1096e074811701d501b60ad806d04b601aa143c25f043507ee08e811700f9012605b806c808b0134022804303c201220ddc0e7029203aa072c0e501ba005a0dcc1bb03f606e20d0c1a5034102d603f807d01ce03ac0ae80dd023a03d40ba40b1816a02c40ba4111822201fa139c07d02c6045c04541f383e6059413441e783ce0122137c0d100fd096e08c81c48143029405081c581c2052c0ba4155842e08640aa81e504b5049e0e28127007d081e10f81670435022e04583e28267022c09940578116015a102c08b040d05d60458174840306cc07e828681170fa405e8273040a0804108820f0116061c048826f03320b8c10682df05360b82171c08b05ca0a6c171426f84de086a123c0fb01da039a04ec24701390fb60a280a487d704fc05242b7856e06221f4c26f0439000e0018123007d0f9e0c0821287cb00b4188402781be009a1f1c15101b605d21f0c0f302610f7e149828287bb00b419a43d1810a01ea1e5c0f701cd0c6e1a8802906350f1e08d8242808f011c0214309805a00bc184431d84ba08d218bc08700f50afe016831c857300b418b407781fa01da159c02d06350ac605f807684e30f1c04c426d825203ec075426b809a004a098c13101d104ce099813d02e90956068807a84a309541264233828603a2113c25d046505fe0ce817e80af04741e8401b80ae006a111c26d04450886136822080ab09ac128404b80aa012a00ec0570039078e136822680bf069c0f1402780be009a029c05900a500fe02e803e848709cc121426984de09a212dc27104b50abe0268014808b013402242ab835e07241e4408b81160aba153c0c900fd09e6153827885270aac159409b8152026a147c04d0075091e147824705260ae200cc04d00310ab60cc818c85530f2c04d4225820e03ac0af803680b709b4112404980b60122143c28700e909ee15882a904f50a4615f829084fb0ab415f827c855f09cc1028201030e083a045c2730116084213bc277055d0f6e0488068844f03640d1822687b304fc07543d7828603aa14ec14300850a1e143829d02f90e8e13781f3040d078e0f181968227021c089439f83f606820e5c3a303960e7a1eac139020a03aa1e9c0e102a2019405d43d182a203840ba43cf828202921e5c3cb03150f3605f809c84eb09d414742b7856e05ea15ac28702fe0a7613a829c853709cc1078211030202040bd807305360a9c142427f856a09fa1e5c28d05470a9c15143c9831a05fc15bc29705410a5615a8294852f0adc14b43c780ee0a2c140c2b70501) (q (ReplayFast.packedGroup 6 0xb419a802f061600c4188804500a60bfa021c04900860f141db404380860d2419c404380860f6c0358057024a02c406280a480af0824014835d015a01ac1ed80b1026e07f4052404380d6019c1dd83c305f6015c0c882b70332081c04580f30085019e10480ad076200a41ae804500a60c1a022c06b00ce011409b808a80d703bc047806a80cf03cc0974065825e05d2019c0e9006604d4033817500ca039a033c0ab011a019a073c0af00cd036e10483328197082418a40c5821204dc07540b7824e083c0018210816b0d2c0788346814b02440734049816e05540244099817a09c2045c0b1014901761c4804f809e0152002c005060a045c002c05d000a0e6202ec2bf000b01540028389073603fc0508098800b001402a82b8800b040402e8005005a0c940458299052606bc01880170792071c101400582020174002825f016a071c12440b584be0f240d6823680bb04540ce802d06320174193400580aa001406d80b504120e340298392816b0e44029839c80bb072402e400580aa044c050803100090266029838e80b300b4191405580b201540de831a80ab016404c80b506a6032c08580c5010e015205ac059020a026602c82b30612032c08580c5010e00b41ff4059841a016403f835d0216032c0628087013d01fe014833880b30164038c02d05fd016603f80b5013200bc02c83610216032c062820b010e0efa02cc12b0216032c0628087017e01c402c412b86c601c41ad4099837a0264017835b0062005c1e4814307f6010205ac3b1011202d406640d1805a0cf202dc0cd0761015e17681830775013e06881bd04aa09bc03f83d500b6013c02b825702a2085a092c02b0709048615182ac823b0cc4014835681a301fc13780d10095039e0738212804f009c00c411982da05cc0818086822f00b417e4115814201e2089c055072904461a9810580520c82080c02d063d03fe170836e81fb00b418c4027804e0aba07cc1cf043103c60e4818a801b077c0f0800c81cf05ac10840dd81f205b40a3404181ba083402040dd86aa08241a840bf817e0e5a027c119009d015e1ea80568023018400840db87160e1a05fc20b078102861ec81e302c60faa04ec18f0409004605081c5013a0284008820d067200a41ae8047808e02fa04ec20d014200b411983d70286082c04e833a81ab00b419b40cd805e0d62064c33900520d7205fc1430466013402281530539011e1eb8233022e041c02340a1802e01e40504099835e06c41b0407b818e05d203cc031002d01ce106832e80a7067405f807305160a8404c811503110046008801702860f5c11981c500de027403c810907c6068c14381d101aa0684029407980f201ea04ec13b04a60594125407980f2044a02cc20b041a0ee2020c20b06bd0046018801100560c02008c09d00620324088802b033a0cc405f805900e609e4145801100820f3203dc21d043e098409981a100f6083a064c02b06890276018809c81870a4c07f4059850a0a3402c40c181fa06cc06e409f841a027a050c20d0175027e10583ba813b00ac1a04089841a082c1d9408783f6039a03dc243078e0484073407780f60a9c0448087019204140ba812d013e0544074406d80da085a02dc0c3062d005e00b8125000a083402d80b50279005e00281bd002d017e0fa80f880bb01740c64005824a00141f2405b805e0d3a002c125000a0834104837100b608fc108802f069a0fbc0fe80f501e204d406080a080b708240178371069a08fc1f781fd021e03d40ec8238806b00b418740058202001401a805b03ae0e040e4837f06f20aac0d78199043e086c16681f102ad016e1bd803581b6083401a404b843e07cc10e4035800a04740eb810106ca0dd40e5836b055601c40d7819b060606641ba821f043602f4066825d00b6055c1b380770012027416b82d50256088413e804a802f0d34014830c800b04c400b8369000a04f200bc20d080200160028253006a056c117817b042a005c05c805f042504c60928131041a050407380eb027204ec09ec20b06f904ee00280f1045605ec10880b907a504c6016830c824b04741bd4115831e045208ec20d06dd045605382188227084c0ee8210821b07ec0744101870600b418940ff841e086c11e8226809f044c0ba4015809e005206ec2b500e9036e106837281af086410f8207019a02c40a740cf805a00bc18540bb80560ce2059c339015b00ac1bd407781fa01dc1ef8234814b05c40ba408b835e05fa038c19d055501b60ae80dc809707a4025403f823e00fa032c119023a039a02bc13101ce04040ba405584120e82021c0e900da039a01ac0cf000900ce09682de802f0464092400983de07c410d400584a60ff4116812102f6002410a800503aa02c41f48213034e065c0ef825102c20922004c151015a05d409d824b01160292002c253045a0904004817b07fa0484129821502a2005c07183d3000a061a00bc0b90166065410381eb02190016000825302a208a412280bb07a605bc06b80db0426001410e821f034a09840d08231001e004c00b81db00ca00d4019805505760af4148827704460b2c16382c9022a01c40ac80fe80130ff40bd815104a608b40908215028a04f404583ed00ae010c00480b9032e050c128406585a60074162405782a2015c03280088117059c04540438162) (ReplayFast.packedGroup 5 0xbe40548081003606ec01280e301f100060008011001e072400c801f001a0b0c00e82d08037006c075401981a20aac018802d0332009c1578019004602f4069820b05de02a413880fb010e0cea013c033002d008600a80070022004c0138021005a0cfa010c033041603441558031005a066400b82af00320084069833b023207ec03240278022025c01382f90152020404c80ea804f00cc037802d00620cf41558199002e01341578019004e037c0d4820f04260254091811b006d00560678006801b075c006801503a5004e0038011012e004c067803d87de043c0fe814900be023401f40138022025c0198013021e022c022823f0472099c04380930421004e0198013007a04a407480eb021200bc03f8040807b00cc01782f30152026c03181c10081004e0198013025203a40758109005e010417181fb05ca038407281a501f1004e01782f305d202a404d808300c5001e03a8011011e01b4003807b003e025c009801b020601ac05c814d0015006e0dd803c800f007c1de8007001e06e41ae81b30582006c167406d80220ef4175808301220d74036807b813e046407480eb01ea041c03d804a80db0ef400882eb010602441ae8097013e046404c8107009602e4063806c813306ec05b805e812306cc1fa820101820a0c0c081990185023e008809701920fbc08781fd0292022c046c01f0079022e1f7809703fa0524008810f007e017a03fc1fb01260b8a03ac01100fe0bdc05480c900ea03ac040c0fb0132012a03ac2f700fe01d417580110152025c01981290136027c08c80630102084c0c280f902960fc4071806a80eb0044054808300c6026c0f68129017a012c075406385160a24140827f00ea091c031407f85ee02a403f835d07de07f4076812901360a2413f809f0382018a01ec01300be00f4035401381a6057c009406b828e05d4063826a807f049c01f81b50475019e019839500660aca02fc225037e051a02bc30900bd01161f781fd008a015a02fc0330221015e0a480dc8093005c01982e0808b0fbc0fe804d0292017a00ac01f033e0052021c049008a0eb2019c03307c2010c035808a808704e413183f301d500ce02b80f70066010a02bc043015e015c033808d006200b4065408d87ee00ac1a4406780ce00c40338043015e015c1f24067808602bc0598057827e028a024c02d06660824197404584120eaa021c03900920114021802d01b5012602183f9008b010c197802d0755010e01c80490086011402b83d1005a010a02bc04301aa0116022802d04120d0c1788191016a0a8414f8297052a015c0d5817702f9015e0bc818103060b9c0488212808b))) (q (ReplayFast.packedGroup 4 0x1f2002c0390019000e00180070009000e0018005800a002c00780130021003e05080790009002e005800d074d002e016800f0015001600280a106ed004e07b81c2802300c401a400f84120ca2006c20900170cb401683a880130e9c0168328800f02140578068800b00ac195400380ee0152000c001041a00340048033000a025c001800f000e002c184400f8066001404b8321000e00a41a9800b8232002c08380810096029c0074003806600140098031002e0b94171830900060042009c033000a0c8417282e305c200a4001801706a6004608781be801b0004019820900b20e82004c033000a0b8400b804700ad0006000800901aa0eda004c00900a60ec402983dc801301c4183400180ce000400883b1001200bc1ac8097001a022408c80070016041c02580b9001f031c0fb8216801b000400883b507620ebc004802f06b2072404b803305ea02a404480070016041c02580c7029e0274086400b837603ac01d828f00a2051a004c001076200441d78097001200f4000805a801300441da81c9012e0bd405480cd07de043c0fe81bb0252017c154809b023e063c146812101ad001e06c8009036d000600380d5000e004c00a80210022025c0198001001a007c00d8107020602fc02580b9018e002c0ba814d0219003600880970066) (q (ReplayFast.packedGroup 2 0x22002c00300660012001c00100ba013c15c40018002000c00380a1001d000e00680110176000a008c0a1000d003e0188003800e009c001400d800e0834001803301420122003c0070072010a003c00d01fa00341c78033074a001c08e400d84da00b4039400b801600b41068328801708341d340078216) (ReplayFast.packedGroup 0 0x200140058002800b013c03080038006093c00280030066))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9594 : (runProg 5 (evenMask 217) (s9594,get4 s9594 0) p9594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h9 h50 h74 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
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
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s9594 := ⟨⟨⟨⟨⟨Z141,(R u112 Z2482 112),Z141,Z141⟩,⟨Z989,Z3500,Z989,Z989⟩,⟨(R u89 Z1388 89),(R (R Z7046 u74 74) u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z1818,(R Z7452 u98 98),Z1818,Z1818⟩⟩,⟨⟨Z382,(R (R (R Z2861 u52 52) u54 54) u55 55),Z382,Z382⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z3663,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1452 96),(R (R Z7208 u74 74) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2025 u99 99) u101 101),(R Z7549 u105 105),(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩⟩,⟨⟨(R u9 Z630 9),(R u116 Z3092 116),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u119 Z1178 119),(R u97 Z4028 97),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u89 Z1510 89),(R (R (R Z7258 u74 74) u99 99) u105 105),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2285 112),(R Z7767 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z883,(R u119 Z3251 119),Z883,Z883⟩,⟨(R u96 Z1238 96),(R Z6368 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1602 96),(R Z7360 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2378 112)⟩⟩,⟨⟨⟨Z293,(R u50 (R u49 Z2530 49) 50),Z293,Z293⟩,⟨(R u116 Z1024 116),Z3517,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u89 Z1399 89),(R Z7174 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7494 u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z2946,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1101,Z3763,Z1101,Z1101⟩,⟨Z1466,(R (R Z7217 u74 74) u98 98),Z1466,Z1466⟩,⟨(R u112 Z2074 112),(R Z7615 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z3152 u117 117) u121 121),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1186,(R (R u97 Z4408 97) u120 120),Z1186,Z1186⟩,⟨(R u96 Z1546 96),(R (R Z7275 u74 74) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2312⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3260,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6769 u98 98),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1608 96),(R Z7401 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2410 48)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u116 Z1031 116),Z3572,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1403,(R (R Z7192 u74 74) u98 98),Z1403,Z1403⟩,⟨Z1931,Z7509,Z1931,Z1931⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z2997 u114 114) u121 121),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u118 Z1134 118),Z3831,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u89 Z1499 89),(R (R Z7231 u74 74) u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2204,(R (R (R Z7734 u98 98) u99 99) u105 105),Z2204,Z2204⟩⟩,⟨⟨Z767,(R Z3179 u54 54),Z767,Z767⟩,⟨(R u119 Z1193 119),(R (R u97 Z4696 97) u120 120),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u96 Z1556 96),(R Z7310 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2337⟩,⟨⟨Z941,(R u112 (R u96 Z3306 96) 112),Z941,Z941⟩,⟨(R u89 Z1337 89),(R Z6914 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u96 Z1649 96),Z7408,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2433 112)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z3647,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1444 96),(R Z7203 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1977,(R (R Z7532 u99 99) u105 105),Z1977,Z1977⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z3047 u115 115) u121 121),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u118 Z1141 118),Z3872,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u89 Z1505 89),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R (R Z2239 u99 99) u105 105),(R (R Z7745 u98 98) u101 101),(R (R Z2239 u99 99) u105 105),(R (R Z2239 u99 99) u105 105)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u118 Z3202 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1221 32),(R Z6170 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u32 Z1577 32),(R (R Z7353 u98 98) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2347 u101 101) u105 105)⟩,⟨⟨Z967,Z3388,Z967,Z967⟩,⟨(R Z1359 u74 74),(R Z7000 u98 98),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7444 u98 98) u99 99),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2472 112)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u112 Z2483 112),Z187,Z187⟩,⟨Z992,Z3503,Z992,Z992⟩,⟨(R u89 Z1389 89),Z7068,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z1822,(R (R Z7461 u101 101) u105 105),Z1822,Z1822⟩⟩,⟨⟨Z385,(R (R (R Z2862 u52 52) u54 54) u55 55),Z385,Z385⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z3668,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1456 96),(R Z7212 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2050 48),(R Z7551 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3101,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1180,(R u97 Z4032 97),Z1180,Z1180⟩,⟨(R u89 Z1511 89),(R (R Z7262 u74 74) u99 99),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2286 112),(R (R Z7779 u99 99) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R u119 Z3252 119),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1241 96),(R Z6412 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u96 Z1603 96),(R Z7361 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2385 112)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u50 (R u49 Z2531 49) 50),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u116 Z1025 116),Z3519,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u89 Z1400 89),(R (R Z7178 u74 74) u98 98),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7498,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z2988,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1122,Z3823,Z1122,Z1122⟩,⟨Z1481,(R (R Z7220 u74 74) u105 105),Z1481,Z1481⟩,⟨(R u9 Z2087 9),(R (R Z7645 u98 98) u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩⟩,⟨⟨Z747,(R (R Z3153 u117 117) u121 121),Z747,Z747⟩,⟨(R u119 Z1189 119),(R (R u97 Z4500 97) u120 120),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u96 Z1547 96),(R Z7291 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2313⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 (R u32 Z3280 32) 48),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z6841 u98 98) u105 105),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1643 96),(R Z7402 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2429 112)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u116 Z1034 116),Z3613,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1411,(R (R Z7194 u74 74) u101 101),Z1411,Z1411⟩,⟨(R u118 Z1966 118),(R (R Z7523 u98 98) u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩⟩,⟨⟨Z512,(R (R Z3020 u51 51) u57 57),Z512,Z512⟩,⟨(R u118 Z1137 118),Z3855,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1502,(R Z7235 u74 74),Z1502,Z1502⟩,⟨Z2209,(R (R Z7738 u98 98) u99 99),Z2209,Z2209⟩⟩,⟨⟨Z773,(R u118 Z3189 118),Z773,Z773⟩,⟨(R u119 Z1194 119),(R (R u97 Z4716 97) u120 120),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u96 Z1557 96),(R Z7313 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2342 u101 101) u105 105)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 (R u96 Z3309 96) 112),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1338 89),(R Z6922 u98 98),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u96 Z1652 96),Z7409,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2435 112)⟩⟩,⟨⟨⟨Z377,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z377,Z377⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z3649,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1446 96),(R (R Z7205 u74 74) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1978,(R (R Z7539 u101 101) u105 105),Z1978,Z1978⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z3049 u115 115) u121 121),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1142,Z3873,Z1142,Z1142⟩,⟨Z1507,(R (R Z7254 u74 74) u98 98),Z1507,Z1507⟩,⟨(R (R Z2241 u99 99) u105 105),(R (R Z7751 u98 98) u105 105),(R (R Z2241 u99 99) u105 105),(R (R Z2241 u99 99) u105 105)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3207,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1229 96),(R (R Z6206 u74 74) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u96 Z1599 96),(R (R Z7354 u98 98) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2348⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3397,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1360,(R Z7019 u105 105),Z1360,Z1360⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7446 u98 98) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u112 Z2473 112)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2484 112),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u116 Z1019 116),Z3505,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u89 Z1397 89),(R Z7088 u105 105),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u116 Z1863 116),(R Z7471 u105 105),(R u116 Z1863 116),(R u116 Z1863 116)⟩⟩,⟨⟨Z386,(R (R Z2865 u52 52) u55 55),Z386,Z386⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3670,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1457 96),(R Z7213 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2061 112),(R Z7571 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3105,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u119 Z1181 119),(R u97 Z4044 97),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1512,(R (R (R Z7265 u74 74) u101 101) u105 105),Z1512,Z1512⟩,⟨(R u112 Z2287 112),(R (R Z7800 u101 101) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z920,Z3253,Z920,Z920⟩,⟨(R u96 Z1244 96),(R (R Z6536 u98 98) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u96 Z1605 96),Z7398,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2388 112)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u50 (R u49 Z2532 49) 50),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u116 Z1028 116),Z3524,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u89 Z1401 89),(R Z7188 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7502 u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z2993 u114 114) u121 121),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u118 Z1125 118),Z3826,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u89 Z1497 89),(R Z7224 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2189,(R Z7670 u105 105),Z2189,Z2189⟩⟩,⟨⟨Z761,(R (R Z3156 u117 117) u121 121),Z761,Z761⟩,⟨(R u119 Z1190 119),(R u97 Z4676 97),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u96 Z1548 96),Z7293,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2314⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 (R u32 Z3284 32) 48),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1307,(R Z6866 u105 105),Z1307,Z1307⟩,⟨(R u96 Z1644 96),(R Z7403 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2430 112)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1036,Z3632,Z1036,Z1036⟩,⟨(R u32 Z1418 32),(R Z7199 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u118 Z1970 118),(R (R Z7524 u98 98) u105 105),(R u118 Z1970 118),(R u118 Z1970 118)⟩⟩,⟨⟨Z544,(R (R Z3025 u51 51) u57 57),Z544,Z544⟩,⟨(R u118 Z1139 118),Z3866,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u89 Z1503 89),(R (R (R Z7248 u74 74) u98 98) u99 99),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2225,(R (R Z7740 u98 98) u99 99),Z2225,Z2225⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3190,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1195,Z5298,Z1195,Z1195⟩,⟨(R u96 Z1558 96),Z7317,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2343 u101 101) u105 105)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3328,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1340 89),(R (R Z6992 u98 98) u99 99),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u96 Z1658 96),Z7410,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2436 112)⟩⟩,⟨⟨⟨Z378,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z378,Z378⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3651,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1450 96),(R (R Z7206 u74 74) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1990,(R Z7543 u101 101),Z1990,Z1990⟩⟩,⟨⟨Z599,Z3052,Z599,Z599⟩,⟨Z1148,Z3877,Z1148,Z1148⟩,⟨Z1508,(R (R Z7255 u74 74) u98 98),Z1508,Z1508⟩,⟨(R u112 Z2273 112),(R (R Z7752 u98 98) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1232 96),(R Z6266 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u96 Z1600 96),(R (R Z7355 u98 98) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2375 112)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3460,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1380,(R Z7039 u74 74),Z1380,Z1380⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7450 u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u112 Z2476 112)⟩⟩⟩,⟨⟨⟨⟨Z247,(R u112 Z2487 112),Z247,Z247⟩,⟨(R u116 Z1022 116),Z3506,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u89 Z1398 89),(R (R Z7130 u98 98) u105 105),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z7491 u98 98),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩⟩,⟨⟨Z405,(R (R Z2866 u52 52) u54 54),Z405,Z405⟩,⟨Z1095,Z3756,Z1095,Z1095⟩,⟨(R u96 Z1458 96),(R Z7214 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2067 112),(R (R Z7590 u98 98) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z705,(R (R Z3131 u53 53) u57 57),Z705,Z705⟩,⟨(R u119 Z1184 119),(R (R u97 Z4300 97) u120 120),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1516,(R (R Z7269 u74 74) u101 101),Z1516,Z1516⟩,Z2295⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R u119 Z3255 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6761 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1607 96),Z7399,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2389 112)⟩⟩,⟨⟨⟨Z300,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z300,Z300⟩,⟨(R u116 Z1030 116),Z3525,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u89 Z1402 89),(R Z7189 u74 74),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z1924,(R Z7505 u105 105),Z1924,Z1924⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z2994 u114 114) u121 121),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u118 Z1128 118),Z3829,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u89 Z1498 89),(R (R Z7228 u74 74) u98 98),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2203,(R (R (R Z7733 u98 98) u99 99) u101 101),Z2203,Z2203⟩⟩,⟨⟨Z765,(R (R Z3157 u117 117) u121 121),Z765,Z765⟩,⟨(R u119 Z1192 119),(R (R u97 Z4680 97) u120 120),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u96 Z1549 96),(R Z7297 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2315⟩,⟨⟨Z936,(R u112 (R u96 Z3300 96) 112),Z936,Z936⟩,⟨(R u89 Z1335 89),(R (R Z6907 u74 74) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u96 Z1645 96),(R Z7404 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2432 112)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1042,Z3644,Z1042,Z1042⟩,⟨(R u96 Z1440 96),(R Z7202 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1972 u98 98) u101 101),(R Z7530 u98 98),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z3046 u115 115) u121 121),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u118 Z1140 118),Z3868,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u89 Z1504 89),(R (R (R Z7249 u74 74) u98 98) u101 101),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R (R Z2236 u99 99) u105 105),(R (R (R Z7741 u98 98) u101 101) u105 105),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u118 Z3193 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1201,(R Z5853 u120 120),Z1201,Z1201⟩,⟨(R u96 Z1560 96),(R Z7336 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2346 u101 101) u105 105)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3335,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1342 89),(R (R Z6994 u98 98) u105 105),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u50 Z1726 50),(R Z7416 u105 105),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u112 Z2437 112)⟩⟩,⟨⟨⟨Z380,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z380,Z380⟩,⟨(R (R Z1089 u69 69) u81 81),Z3661,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u96 Z1451 96),(R (R Z7207 u74 74) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u119 Z2023 119),(R Z7545 u101 101),(R u119 Z2023 119),(R u119 Z2023 119)⟩⟩,⟨⟨(R Z617 u74 74),(R u116 Z3080 116),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1160,Z3881,Z1160,Z1160⟩,⟨(R u89 Z1509 89),(R (R Z7256 u74 74) u98 98),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2274 112),(R Z7766 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u119 Z3248 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1235 96),Z6352,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1601 96),(R Z7359 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2376 112)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3488,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1381 u25 25),(R (R Z7043 u74 74) u98 98),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7451 u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u112 Z2481 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9594 ok9594)
