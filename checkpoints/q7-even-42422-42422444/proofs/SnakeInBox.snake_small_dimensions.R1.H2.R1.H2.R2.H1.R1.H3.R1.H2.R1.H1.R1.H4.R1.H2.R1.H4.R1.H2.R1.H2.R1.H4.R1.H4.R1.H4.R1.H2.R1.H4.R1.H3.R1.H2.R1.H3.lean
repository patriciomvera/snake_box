import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s24470 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9224173755661961019406) (lf 90119) (lf 90119)) (node (lf 135802102669479) (lf 1126035154961088620) (lf 135802102669479) (lf 135802102669479)) (lf 6241820749) (lf 3522881)) (node (node (lf 5570453523) (lf 84666959036442) (lf 5570453523) (lf 5570453523)) (lf 8523341855) (lf 136354878521512) (lf 6862999529118679597084)) (node (node (lf 87421577519247) (lf 1071965570347876388) (lf 87421577519247) (lf 87421577519247)) (lf 42336231399437) (lf 140204310421719) (lf 1071939182068416520)) (node (node (lf 4228243471) (lf 7453376416366379712562) (lf 4228243471) (lf 4228243471)) (lf 65426915254355) (lf 3318163) (lf 108856349065228))) (node (node (node (lf 9740205152083120300038) (lf 693636810550755350) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 9076653868811560468630) (lf 6376054815) (lf 3277139)) (node (node (lf 47830836371463) (lf 8781451904489196240922) (lf 47830836371463) (lf 47830836371463)) (lf 1564833) (lf 1648386740367253550) (lf 7527091332868290822190)) (node (node (lf 1319065) (lf 134148204101668) (lf 1319065) (lf 1319065)) (lf 131405666967751) (lf 69827243499579) (lf 135247849357320)) (node (node (lf 1071961176664227982) (lf 108858899480644) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804653068487) (lf 3293455) (lf 1107983372787269644))) (node (node (node (lf 9887797121270329483274) (lf 7453232285785140805654) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8254873651) (lf 1827025) (lf 3309935)) (node (node (lf 1269787) (lf 9224470999834437779482) (lf 1269787) (lf 1269787)) (lf 47834057990151) (lf 111225898279995991998988336) (lf 91262015537185)) (node (node (lf 126455515512999) (lf 1098969576328691750) (lf 126455515512999) (lf 126455515512999)) (lf 5436465229) (lf 114852675792886373586534460) (lf 7248314376)) (node (node (lf 1378133375436881971) (lf 130849266565188) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14564368585) (lf 3440927) (lf 1126010965704917004))) (node (node (node (lf 9346855575561) (lf 891795196839772182) (lf 9346855575561) (lf 9346855575561)) (lf 4094074925) (lf 565285) (lf 3309947)) (node (node (lf 120409073901723) (lf 97863783039012) (lf 120409073901723) (lf 120409073901723)) (lf 118761216090310) (lf 16309182643) (lf 135247849160712)) (node (node (lf 3288702989) (lf 1107976775717978150) (lf 3288702989) (lf 3288702989)) (lf 120410953392339) (lf 9445881521099197104318) (lf 1108016358136594440)) (node (node (lf 134702591025331) (lf 9224444002425929318470) (lf 134702591025331) (lf 134702591025331)) (lf 138003676356819) (lf 3457327) (lf 891790796242845710)))) (node (node (node (node (lf 1006706695) (lf 1071934784022282254) (lf 1006706695) (lf 1006706695)) (lf 100617327796375) (lf 14832853205) (lf 3227975)) (node (node (lf 1745049) (lf 84669643391002) (lf 1745049) (lf 1745049)) (lf 17114325179) (lf 16846250187) (lf 9371729702649489375262)) (node (node (lf 105014031999119) (lf 945866977925742628) (lf 105014031999119) (lf 105014031999119)) (lf 13960323274) (lf 9372063017957968232630) (lf 747682203089190920)) (node (node (lf 91277957943850287122137102) (lf 9224263847445717893170) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 65426781003799) (lf 3449251) (lf 130849265975308))) (node (node (node (lf 106507) (lf 747680004066017302) (lf 106507) (lf 106507)) (lf 12416639145) (lf 14967070927) (lf 3391829)) (node (node (lf 84023517546408279781031942) (lf 84669643653146) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2105533) (lf 132507192090831) (lf 9371873826633658515502)) (node (node (lf 3557138469) (lf 1108016358136594468) (lf 3557138469) (lf 3557138469)) (lf 131405532717255) (lf 1702429936633724986) (lf 909818389160312840)) (node (node (lf 11879702697) (lf 1126008766681628740) (lf 11879702697) (lf 11879702697)) (lf 9076798002144061571270) (lf 3277079) (lf 7248314380))) (node (node (node (lf 25840603750407) (lf 801723201607843862) (lf 25840603750407) (lf 25840603750407)) (lf 103916399648923) (lf 1777873) (lf 3506545)) (node (node (lf 32437673615379) (lf 891803990382395428) (lf 32437673615379) (lf 32437673615379)) (lf 118211393167559) (lf 132507191877809) (lf 10805084196)) (node (node (lf 22542605918217) (lf 9076689888258703278118) (lf 22542605918217) (lf 22542605918217)) (lf 16174948559) (lf 9445872513900345000124) (lf 137447141310472)) (node (node (lf 102816619602099) (lf 1099009158747635780) (lf 102816619602099) (lf 102816619602099)) (lf 52232909905947) (lf 3309861) (lf 675618011847245838))) (node (node (node (lf 82209907429036952849072140) (lf 8781559988681230073878) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685107373) (lf 1892519) (lf 3416479)) (node (node (lf 119859250954395) (lf 1125997771565187108) (lf 119859250954395) (lf 119859250954395)) (lf 1486237360156401674) (lf 136905641074869) (lf 801718802353078280)) (node (node (lf 4094009357) (lf 9224443984833743274022) (lf 4094009357) (lf 4094009357)) (lf 133055538446547) (lf 1056889) (lf 909805195020582924)) (node (node (lf 16443220149) (lf 1107996566927278154) (lf 16443220149) (lf 16443220149)) (lf 138003407855819) (lf 3277107) (lf 1071934784022020110)))) (node (node (node (node (lf 1543626759) (lf 909805197302775822) (lf 1543626759) (lf 1543626759)) (lf 135802505322663) (lf 14832804045) (lf 3162443)) (node (node (lf 14295670941) (lf 1125984577425539098) (lf 14295670941) (lf 14295670941)) (lf 12819226783) (lf 62129722466349) (lf 7896134291938117009438)) (node (node (lf 8191210140627843104918) (lf 1107996566926999588) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 61028331806735) (lf 2039929) (lf 97859890610184)) (node (node (lf 105015105872015) (lf 9224281861844227407922) (lf 105015105872015) (lf 105015105872015)) (lf 135804250415303) (lf 3178761) (lf 91264028819468))) (node (node (node (lf 5033287691) (lf 909809593067274262) (lf 5033287691) (lf 5033287691)) (lf 12416622745) (lf 17114587351) (lf 3408225)) (node (node (lf 117658348617879) (lf 9224263834251578359834) (lf 117658348617879) (lf 117658348617879)) (lf 2105521) (lf 140203773255855) (lf 8043744288718243676218)) (node (node (lf 25841275035655) (lf 1126035154961088548) (lf 25841275035655) (lf 25841275035655)) (lf 131406606491847) (lf 140204578791643) (lf 1107976775717404680)) (node (node (lf 11879653521) (lf 1098989367538040900) (lf 11879653521) (lf 11879653521)) (lf 9076798002144061472918) (lf 3244315) (lf 137447141310476))) (node (node (node (lf 81605370723245044522893318) (lf 891795194289618966) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 138001528610995) (lf 1990887) (lf 3309943)) (node (node (lf 50031738740763) (lf 1071947978161569828) (lf 50031738740763) (lf 50031738740763)) (lf 126458200129735) (lf 16846332147) (lf 17247862820)) (node (node (lf 101166882300070) (lf 8781559997477323096102) (lf 101166882300070) (lf 101166882300070)) (lf 14027432081) (lf 69827243728991) (lf 1126008766681628680)) (node (node (lf 133053390684339) (lf 1126034055449444420) (lf 133053390684339) (lf 133053390684339)) (lf 67626072629275) (lf 3309863) (lf 693632410356760590))) (node (node (node (lf 936845490254913678) (lf 1125982378402873366) (lf 936845490254913678) (lf 936845490254913678)) (lf 16980091037) (lf 16577781959) (lf 6862963493724590800912)) (node (node (lf 12684861595) (lf 7248314404) (lf 12684861595) (lf 12684861595)) (lf 1053962173398221003) (lf 1117027414004367540) (lf 1098956382188716040)) (node (node (lf 1441965) (lf 891810587452407858) (lf 1441965) (lf 1441965)) (lf 64327135158341) (lf 2105593) (lf 801723200399654924)) (node (node (lf 30239992635415) (lf 9076897073632771997770) (lf 30239992635415) (lf 30239992635415)) (lf 9224371956933029675210) (lf 3391803) (lf 747675608032788494)))) (node (node (node (node (lf 4764917767) (lf 1107963581578444814) (lf 4764917767) (lf 4764917767)) (lf 9076653869361651925158) (lf 14832738461) (lf 3293515)) (node (node (lf 47830836387863) (lf 9002758790178584969242) (lf 47830836387863) (lf 47830836387863)) (lf 96718788214909369626001440) (lf 1957999) (lf 9371729710346070769708)) (node (node (lf 270365) (lf 1098993765584617508) (lf 270365) (lf 270365)) (lf 61029271330887) (lf 9445854497302812229816) (lf 115454224138248)) (node (node (lf 855780697969049742) (lf 1098976173398786098) (lf 855780697969049742) (lf 855780697969049742)) (lf 122609976631447) (lf 3244301) (lf 97861098684428))) (node (node (node (lf 42334217707533) (lf 1098960780235407382) (lf 42334217707533) (lf 42334217707533)) (lf 1531963) (lf 17114587295) (lf 3211631)) (node (node (lf 1253401) (lf 1125984577426128922) (lf 1253401) (lf 1253401)) (lf 5704884293) (lf 9372026984762365821102) (lf 9372026973210245202010)) (node (node (lf 1324087979945549830) (lf 891803990382641190) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 8781587041621250719886) (lf 9372081034555501134042) (lf 1125997771565187080)) (node (node (lf 1466419) (lf 1071972167417741380) (lf 1466419) (lf 1466419)) (lf 14564384981) (lf 3391773) (lf 1107994367903711244))) (node (node (node (lf 113261375783055) (lf 1071939182068793366) (lf 113261375783055) (lf 113261375783055)) (lf 1126004373065261210) (lf 892997) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 97861098684452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535120453641) (lf 16577880275) (lf 2416017416)) (node (node (lf 163830319906826) (lf 945847188461338662) (lf 163830319906826) (lf 163830319906826)) (lf 1522266157846528083) (lf 140204578889919) (lf 130849266565128)) (node (node (lf 33538661834789) (lf 9002956972751445442630) (lf 33538661834789) (lf 33538661834789)) (lf 121510733439131) (lf 3260715) (lf 9002704740385986658318))) (node (node (node (lf 3422740499) (lf 9224470997635414523926) (lf 3422740499) (lf 3422740499)) (lf 4228309039) (lf 16711753897) (lf 9371783738148436525072)) (node (node (lf 17044242358287) (lf 137447141310500) (lf 17044242358287) (lf 17044242358287)) (lf 128657491869899) (lf 69826975031351) (lf 747680004065902600)) (node (node (lf 7449485359) (lf 1071954575231582258) (lf 7449485359) (lf 7449485359)) (lf 134705007206611) (lf 3219847) (lf 909811792090447884)) (node (node (lf 101717107957927) (lf 1099009158747635820) (lf 101717107957927) (lf 101717107957927)) (lf 9224371956382669815962) (lf 3408193) (lf 9076545759876487626766))))) (node (node (node (node (node (lf 155655) (lf 891790796243107854) (lf 155655) (lf 155655)) (node (lf 105015642841255) (lf 9076897093423981297774) (lf 105015642841255) (lf 105015642841255)) (lf 8389369941) (lf 3178821)) (node (node (lf 1286297) (lf 891797393312612378) (lf 1286297) (lf 1286297)) (lf 12819325111) (lf 136355549610152) (lf 8043591149838238384156)) (node (node (lf 122606218076311) (lf 1098987168514752548) (lf 122606218076311) (lf 122606218076311)) (lf 51132458688525) (lf 140204310192311) (lf 1098960780235292680)) (node (node (lf 7449600047) (lf 891810590002561074) (lf 7449600047) (lf 7449600047)) (lf 65427317907539) (lf 3326211) (lf 111055640756236))) (node (node (node (lf 9740205152083657170950) (lf 693636813235109910) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825655861) (lf 6375989279) (lf 3293523)) (node (node (lf 47832447049751) (lf 891797393312874522) (lf 47832447049751) (lf 47832447049751)) (lf 2105535) (lf 1648379043718479918) (lf 8855256906177794457646)) (node (node (lf 1319057) (lf 135247849947172) (lf 1319057) (lf 1319057)) (lf 114912858267791) (lf 1702429936701104186) (lf 137447141048328)) (node (node (lf 3288719405) (lf 1071965570347876420) (lf 3288719405) (lf 3288719405)) (lf 122609976533143) (lf 3326223) (lf 108856349327372))) (node (node (node (lf 9887797121271134789642) (lf 747680008763654166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 67623924949019) (lf 1826977) (lf 3342703)) (node (node (lf 32437673631771) (lf 9224480007033692536858) (lf 32437673631771) (lf 32437673631771)) (lf 1468216364308684806) (lf 13577380161132188794928) (lf 97859890610209)) (node (node (lf 126456052383911) (lf 1107976775717650470) (lf 126456052383911) (lf 126456052383911)) (lf 7583965201) (lf 139105067245789) (lf 130849266237448)) (node (node (lf 1378131176279400466) (lf 134148204101700) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 16711885001) (lf 3490079) (lf 135247849947148))) (node (node (node (lf 26939175854089) (lf 8781541974282720559126) (lf 26939175854089) (lf 26939175854089)) (lf 8389107765) (lf 1958119) (lf 3342715)) (node (node (lf 102265185861787) (lf 1071954575231434788) (lf 102265185861787) (lf 102265185861787)) (lf 1663051) (lf 8121131093) (lf 675618010907656200)) (node (node (lf 4094009381) (lf 1125991174495895590) (lf 4094009381) (lf 4094009381)) (lf 119861130461395) (lf 9445881518900173848766) (lf 1126030756914511880)) (node (node (lf 12685058227) (lf 9224471024023693590598) (lf 12685058227) (lf 12685058227)) (lf 122610245066907) (lf 3162419) (lf 909805195020763150)))) (node (node (node (node (lf 1543577607) (lf 1098956382189158414) (lf 1543577607) (lf 1543577607)) (lf 135801968418983) (lf 14832853197) (lf 3260743)) (node (node (lf 14295670937) (lf 1071941381091786778) (lf 14295670937) (lf 14295670937)) (lf 12819292335) (lf 137454927306954) (lf 6862999530218191224862)) (node (node (lf 122606218043535) (lf 111057922768932) (lf 122606218043535) (lf 122606218043535)) (lf 14765629642) (lf 9150697582724241866934) (lf 84666958954504)) (node (node (lf 97318524477583) (lf 909824988512075826) (lf 97318524477583) (lf 97318524477583)) (lf 65426780905495) (lf 3482023) (lf 134148203511820))) (node (node (node (lf 5033271307) (lf 801723200399769622) (lf 5033271307) (lf 5033271307)) (lf 12416639129) (lf 17114587355) (lf 3539291)) (node (node (lf 118209782161559) (lf 1071941381092048922) (lf 118209782161559) (lf 118209782161559)) (lf 1515697) (lf 132507192090799) (lf 8043618184630142189620)) (node (node (lf 1315079681447624741) (lf 1126030756914511908) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 113813078204559) (lf 140204713140459) (lf 91266713174024)) (node (node (lf 11879702673) (lf 945866977925742660) (lf 11879702673) (lf 11879702673)) (lf 8191327264458147414166) (lf 3293463) (lf 130849266237452))) (node (node (node (lf 43433863667727) (lf 801723204292198422) (lf 43433863667727) (lf 43433863667727)) (lf 138001394393267) (lf 1777825) (lf 3211639)) (node (node (lf 50029859659795) (lf 909818389160312868) (lf 50029859659795) (lf 50029859659795)) (lf 1035945575865450695) (lf 16174948529) (lf 8657600548)) (node (node (lf 31338833174537) (lf 9224263840848648126502) (lf 31338833174537) (lf 31338833174537)) (lf 14027448465) (lf 1153060609606779068) (lf 909835981346619400)) (node (node (lf 102266796671155) (lf 1108016358136594500) (lf 102266796671155) (lf 102266796671155)) (lf 67626072694859) (lf 3211559) (lf 6124994650483552600078))) (node (node (node (lf 114910844559503) (lf 9076707893861119770646) (lf 114910844559503) (lf 114910844559503)) (lf 12685107357) (lf 16577847527) (lf 3383707)) (node (node (lf 119859250970779) (lf 108856349327396) (lf 119859250970779) (lf 119859250970779)) (lf 1486237360290619402) (lf 139104664330421) (lf 78069889089544)) (node (node (lf 7315234829) (lf 9076897053841562697766) (lf 7315234829) (lf 7315234829)) (lf 1744981) (lf 1056881) (lf 78072573444108)) (node (node (lf 1499191) (lf 9003083075740035301450) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 3309875) (lf 1098956382188896270)))) (node (node (node (node (lf 2617368583) (lf 945833994321805326) (lf 2617368583) (lf 2617368583)) (lf 135802505322647) (lf 16980353237) (lf 3195211)) (node (node (lf 1745077) (lf 747682205102555162) (lf 1745077) (lf 1745077)) (lf 17114325167) (lf 7315497005) (lf 9150512888952648220702)) (node (node (lf 8191210140627843104910) (lf 1126010965704917028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 61028197556295) (lf 113643749955258445950812216) (lf 4563697672)) (node (node (lf 131404458746023) (lf 945853785531105330) (lf 131404458746023) (lf 131404458746023)) (lf 119311441649815) (lf 3211529) (lf 891803990382395404))) (node (node (node (lf 221195) (lf 945838390623109142) (lf 221195) (lf 221195)) (lf 16711622837) (lf 14967038111) (lf 3514795)) (node (node (lf 963870386419859607) (lf 909811794372542490) (lf 963870386419859607) (lf 963870386419859607)) (lf 9445588753034933305504) (lf 9372026984762366017742) (lf 9371927876426256826426)) (node (node (lf 30239321546759) (lf 801731997700866086) (lf 30239321546759) (lf 30239321546759)) (lf 122609439662223) (lf 140204578791611) (lf 1125991174495322120)) (node (node (lf 16174686377) (lf 1107996566926999620) (lf 16174686377) (lf 16174686377)) (lf 9076798001593970114710) (lf 3277083) (lf 909835981346619404))) (node (node (node (lf 113811198828687) (lf 909809593067536406) (lf 113811198828687) (lf 113811198828687)) (lf 138001528610971) (lf 1990891) (lf 3342711)) (node (node (lf 50031738707987) (lf 1098969576328445988) (lf 50031738707987) (lf 50031738707987)) (lf 126458200178887) (lf 16443662547) (lf 137447141048353)) (node (node (lf 3959808045) (lf 9002920926362240368678) (lf 3959808045) (lf 3959808045)) (lf 14027399313) (lf 115457138711704186634616894) (lf 111057922768904)) (node (node (lf 133053390700723) (lf 1126035154961088580) (lf 133053390700723) (lf 133053390700723)) (lf 104576584825608357357961242) (lf 3326247) (lf 693632412504244238))) (node (node (node (lf 936845490254913678) (lf 9003083047152732979222) (lf 936845490254913678) (lf 936845490254913678)) (lf 1564735) (lf 16577781927) (lf 7527046280379342618640)) (node (node (lf 14832345243) (lf 130849266237476) (lf 14832345243) (lf 14832345243)) (lf 119860593524939) (lf 1135041812513849524) (lf 1107963581577674760)) (node (node (lf 1540269) (lf 909824986230325298) (lf 1540269) (lf 1540269)) (lf 12544308438262711230532) (lf 2105585) (lf 82467935666188)) (node (node (lf 65424633258023) (lf 9224471026222716846154) (lf 65424633258023) (lf 65424633258023)) (lf 9224371956933029675162) (lf 3473723) (lf 747675610717143054)))) (node (node (node (node (lf 4765048839) (lf 9224443971639603740686) (lf 4765048839) (lf 4765048839)) (lf 9076653869361651925142) (lf 16980353181) (lf 3342667)) (node (node (lf 30238650327059) (lf 9224119719063502241818) (lf 30238650327059) (lf 30238650327059)) (lf 1564861) (lf 69826572574767) (lf 9371783753541599313964)) (node (node (lf 270361) (lf 1108000964973576228) (lf 270361) (lf 270361)) (lf 61028197523471) (lf 2056315) (lf 7248052232)) (node (node (lf 1071961176731410598) (lf 1125997771565662258) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 135804116164807) (lf 3293453) (lf 891810587452260364))) (node (node (node (lf 42334217805837) (lf 1107967979624366102) (lf 42334217805837) (lf 42334217805837)) (lf 4228341811) (lf 106390194915959185433296928) (lf 3244399)) (node (node (lf 12416393367) (lf 9003083049351756234778) (lf 12416393367) (lf 12416393367)) (lf 1459212463857270853) (lf 9372026984762097385646) (lf 108860308766732)) (node (node (lf 1324087980348203014) (lf 909818389160558630) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 8781650092566125297806) (lf 9298289549712696230074) (lf 108856349327368)) (node (node (lf 32439284441139) (lf 1098993765584617540) (lf 32439284441139) (lf 32439284441139)) (lf 14564384969) (lf 3473693) (lf 111057922768908))) (node (node (node (lf 927837191354318991) (lf 1098960780235669526) (lf 927837191354318991) (lf 927837191354318991)) (lf 1126003273486450842) (lf 892965) (lf 3219847)) (node (node (lf 85232590957988797898440714) (lf 891810587452260388) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 48933166964745) (lf 16577880243) (lf 91262015340552)) (node (node (lf 163831125213194) (lf 9224317884044176670758) (lf 163831125213194) (lf 163831125213194)) (lf 1522263958689046546) (lf 9445881521099734106334) (lf 134148204101640)) (node (node (lf 64324987412517) (lf 1098987168515063878) (lf 64324987412517) (lf 64324987412517)) (lf 121510733373595) (lf 3309867) (lf 747675606019506190))) (node (node (node (lf 5570224147) (lf 9224480004834669281302) (lf 5570224147) (lf 5570224147)) (lf 4228309023) (lf 136355549855944) (lf 9371900831738748370960)) (node (node (lf 34636696838159) (lf 909835981346619428) (lf 34636696838159) (lf 34636696838159)) (lf 1679437) (lf 1684415537923154006) (lf 801723200399654920)) (node (node (lf 4228243495) (lf 1098976173398458418) (lf 4228243495) (lf 4228243495)) (lf 14832804051) (lf 3227907) (lf 91262015537164)) (node (node (lf 101717107957911) (lf 1108016358136594540) (lf 101717107957911) (lf 101717107957911)) (lf 1810525) (lf 3440961) (lf 9224119712466432475150))))) (node (node (node (node (node (lf 155659) (lf 909805195021025294) (lf 155659) (lf 155659)) (node (lf 105015642841239) (lf 9224471046013926146158) (lf 105015642841239) (lf 105015642841239)) (lf 6241820701) (lf 3162439)) (node (node (lf 14295474329) (lf 909811792090529818) (lf 14295474329) (lf 14295474329)) (lf 12819325103) (lf 16846282987) (lf 6862963501421172195358)) (node (node (lf 105014032031887) (lf 1107994367903711268) (lf 105014032031887) (lf 105014032031887)) (lf 59928551710733) (lf 9372063017957968363734) (lf 1125982378402168840)) (node (node (lf 7449468943) (lf 8781541989675883348018) (lf 7449468943) (lf 7449468943)) (lf 65426781003847) (lf 3350935) (lf 115454224138252))) (node (node (node (lf 1006739467) (lf 8781343815899115896854) (lf 1006739467) (lf 1006739467)) (lf 3825639449) (lf 8523603999) (lf 3342675)) (node (node (lf 84022336846697872777953286) (lf 909811792090791962) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1548473) (lf 1648386740299874350) (lf 8043618181331607306286)) (node (node (lf 3020234789) (lf 137447141638180) (lf 3020234789) (lf 3020234789)) (lf 131405666967695) (lf 13946306041455445753914) (lf 91264028819464)) (node (node (lf 3288703017) (lf 1098987168514752580) (lf 3288703017) (lf 3288703017)) (lf 135804653068439) (lf 3490065) (lf 111055641018380))) (node (node (node (lf 1171471) (lf 8781397859094644441110) (lf 1171471) (lf 1171471)) (lf 8254873627) (lf 1810649) (lf 3457393)) (node (node (lf 50029859676187) (lf 801731996492808228) (lf 50029859676187) (lf 50029859676187)) (lf 1468220762355195910) (lf 16175194321) (lf 97865192325156)) (node (node (lf 126456052433063) (lf 1125991174495567910) (lf 126456052433063) (lf 126456052433063)) (lf 14027448525) (lf 139105067245757) (lf 134148203773960)) (node (node (lf 1378133375302656018) (lf 135247849947204) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14564270233) (lf 3522847) (lf 137447141638156))) (node (node (node (lf 26939175837705) (lf 9224263832052555104278) (lf 26939175837705) (lf 26939175837705)) (lf 8389107741) (lf 2023655) (lf 3375485)) (node (node (lf 119857371906203) (lf 1098976173398310948) (lf 119857371906203) (lf 119857371906203)) (lf 50033081294923) (lf 8389566517) (lf 78067741605896)) (node (node (lf 3020201997) (lf 9003083055948826001446) (lf 3020201997) (lf 3020201997)) (lf 133055269994707) (lf 1056895) (lf 78067741605900)) (node (node (lf 134702859460787) (lf 1071967769371443274) (lf 134702859460787) (lf 134702859460787)) (lf 122610245001371) (lf 3195187) (lf 945833992576598030)))) (node (node (node (node (lf 2617319431) (lf 1107963581578117134) (lf 2617319431) (lf 2617319431)) (lf 135801968418967) (lf 16980353243) (lf 3293511)) (node (node (lf 1482909) (lf 1098962979258662938) (lf 1482909) (lf 1482909)) (lf 12819292319) (lf 7584194637) (lf 8043591150937750011934)) (node (node (lf 7010483411371519295630) (lf 1071967769371164708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14765654221) (lf 9372063017957162926262) (lf 1125984577425457160)) (node (node (lf 131403519221927) (lf 8781560004074392862770) (lf 131403519221927) (lf 131403519221927)) (lf 119311441748167) (lf 3547567) (lf 135247849357324))) (node (node (node (lf 1812062219) (lf 82467935780886) (lf 1812062219) (lf 1812062219)) (lf 16711622839) (lf 14967070879) (lf 3318163)) (node (node (lf 118209782210711) (lf 1107970178647883802) (lf 118209782210711) (lf 118209782210711)) (lf 2105529) (lf 132507191861423) (lf 9371783759039157452854)) (node (node (lf 1368103) (lf 1108019656671526948) (lf 1368103) (lf 1368103)) (lf 122609439694991) (lf 139105067163867) (lf 1071947978161569800)) (node (node (lf 16174686383) (lf 111057922768964) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571222) (lf 3326231) (lf 134148203773964))) (node (node (node (lf 81604190059559036492267526) (lf 8781451902290172985366) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 138001394393243) (lf 9445732885817342951584) (lf 3252619)) (node (node (lf 32437673615371) (lf 945847186716147748) (lf 32437673615371) (lf 32437673615371)) (lf 117661570236615) (lf 1153054011731607728) (lf 17247535140)) (node (node (lf 11879653543) (lf 7748542329347709157414) (lf 11879653543) (lf 11879653543)) (lf 14027432137) (lf 2089087) (lf 108858899480584)) (node (node (lf 1089973376620331187) (lf 1126030756914511940) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 50033349713947) (lf 3227943) (lf 6567716508253387145230))) (node (node (node (lf 96767761850510) (lf 1071939182069121046) (lf 96767761850510) (lf 96767761850510)) (lf 16980091067) (lf 16040911047) (lf 3539327)) (node (node (lf 1286173) (lf 111055641018404) (lf 1286173) (lf 1286173)) (lf 120410416455883) (lf 1135043461982863572) (lf 78072573444104)) (node (node (lf 90673421238059478307602444) (lf 9224471006431507546150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48933972369477) (lf 2105599) (lf 1125977980355592204)) (node (node (lf 65424767508503) (lf 9076870052035007725642) (lf 65424767508503) (lf 65424767508503)) (lf 138003407855771) (lf 3326259) (lf 1107963581577854990)))) (node (node (node (node (lf 4764852231) (lf 9076743918260092289038) (lf 4764852231) (lf 4764852231)) (lf 135801968320663) (lf 14832803997) (lf 3244363)) (node (node (lf 116560313417880) (lf 7453232287984164061210) (lf 116560313417880) (lf 116560313417880)) (lf 17114325151) (lf 68726792233005) (lf 9371873817837565493278)) (node (node (lf 8191210140627843072142) (lf 115455969345572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 43435743043599) (lf 16712130805) (lf 108856349065224)) (node (node (lf 131403384938639) (lf 9002956961756329164850) (lf 131403384938639) (lf 131403384938639)) (lf 122609976631495) (lf 3326217) (lf 909818389160312844))) (node (node (node (lf 5033385995) (lf 82470620135446) (lf 5033385995) (lf 5033385995)) (lf 12416524441) (lf 17114587343) (lf 3539297)) (node (node (lf 117659959230615) (lf 1098962979259252762) (lf 117659959230615) (lf 117659959230615)) (lf 5167980613) (lf 9372026984762366017710) (lf 9372026955618059157562)) (node (node (lf 1324087980348211239) (lf 801732000385220646) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 131405532684431) (lf 140204578660539) (lf 97861098684424)) (node (node (lf 16174686353) (lf 1126010965704917060) (lf 16174686353) (lf 16174686353)) (lf 5973401685) (lf 3293467) (lf 108858899480588))) (node (node (node (lf 95668115996815) (lf 945838390623371286) (lf 95668115996815) (lf 95668115996815)) (lf 138001260109979) (lf 16242262246) (lf 3424633)) (node (node (lf 50031738707979) (lf 1107976775717404708) (lf 50031738707979) (lf 50031738707979)) (lf 1646665) (lf 16443662515) (lf 10805411908)) (node (node (lf 3959808011) (lf 9076707902657212792870) (lf 3959808011) (lf 3959808011)) (lf 16174948497) (lf 140204578889967) (lf 1071967769371164680)) (node (node (lf 1482805) (lf 8781560015069509140550) (lf 1482805) (lf 1482805)) (lf 121510733439179) (lf 3195179) (lf 693632415188598798))) (node (node (node (lf 114361021759633) (lf 9076870023447705403414) (lf 114361021759633) (lf 114361021759633)) (lf 4228341791) (lf 15503777959) (lf 6715398548333900709904)) (node (node (lf 14832607389) (lf 134148203773988) (lf 14832607389) (lf 14832607389)) (lf 128656686547147) (lf 2023543) (lf 1125977980355592200)) (node (node (lf 1433647) (lf 945853783786160178) (lf 1433647) (lf 1433647)) (lf 134704738771155) (lf 3162371) (lf 84664811470860)) (node (node (lf 65424633258007) (lf 1098993765584830546) (lf 65424633258007) (lf 65424633258007)) (lf 9224371956933029609626) (lf 3350935) (lf 8781397854696597929998)))) (node (node (node (node (lf 79187223900077411688054791) (lf 9224480000436622770190) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 9076626847213796245654) (lf 6376087583) (lf 3195219)) (node (node (lf 47830836371475) (lf 801725400631099418) (lf 47830836371475) (lf 47830836371475)) (lf 1564857) (lf 62129856700463) (lf 8043744281021662281772)) (node (node (lf 270353) (lf 1126015363751493668) (lf 270353) (lf 270353)) (lf 114912858300615) (lf 69827377979483) (lf 130849265975304)) (node (node (lf 1071953480082833550) (lf 909835981346619460) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 118211661586583) (lf 3211535) (lf 97863783038988))) (node (node (node (lf 9887652997286160605194) (lf 1125982378402283542) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 4228341787) (lf 1827037) (lf 3260783)) (node (node (lf 14563877015) (lf 9076870025646728658970) (lf 14563877015) (lf 14563877015)) (lf 1630279) (lf 9372022478413690945710) (lf 78073982910478)) (node (node (lf 100617059377319) (lf 91266713419814) (lf 100617059377319) (lf 100617059377319)) (lf 8781650092566125265038) (lf 9372076526007534436538) (lf 111055641018376)) (node (node (lf 32439284424723) (lf 1108000964973576260) (lf 32439284424723) (lf 32439284424723)) (lf 16711885015) (lf 3359007) (lf 1071967769371164684))) (node (node (node (lf 113261375897743) (lf 1107967979624628246) (lf 113261375897743) (lf 113261375897743)) (lf 1126004372998078618) (lf 958533) (lf 3244411)) (node (node (lf 85232590957989897410068490) (lf 909824986230177828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14027399367) (lf 16846315731) (lf 4563501064)) (node (node (lf 163831125229578) (lf 1071947978162143270) (lf 163831125229578) (lf 163831125229578)) (lf 1522266157712302098) (lf 9445881521099734106302) (lf 135247849947144)) (node (node (lf 11363716799950966136868) (lf 1107994367904022598) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 138003542139035) (lf 3326251) (lf 801718802353258510))) (node (node (node (lf 3422773267) (lf 747682203089272858) (lf 3422773267) (lf 3422773267)) (lf 8523341879) (lf 136355549855912) (lf 9371729699350954491928)) (node (node (lf 86441664369572614550798358) (lf 945864778902454308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 51132458688581) (lf 1684412239320891446) (lf 82467935666184)) (node (node (lf 3154436111) (lf 1107983372787417138) (lf 3154436111) (lf 3154436111)) (lf 16443416787) (lf 3260675) (lf 97859890610188)) (node (node (lf 135802102669491) (lf 1108019656671527020) (lf 135802102669491) (lf 135802102669491)) (lf 6241869909) (lf 3473729) (lf 801718803561332750))))) (node (node (node (node (node (lf 141838208024582) (lf 78072573886478) (lf 141838208024582) (lf 141838208024582)) (node (lf 135802505322675) (lf 9224480053213180903534) (lf 135802505322675) (lf 135802505322675)) (lf 8389369885) (lf 3211591)) (node (node (lf 1482905) (lf 945840589646364698) (lf 1482905) (lf 1482905)) (lf 12819325087) (lf 16040943819) (lf 7600842271570151194654)) (node (node (lf 122606218076303) (lf 1126008766681628708) (lf 122606218076303) (lf 122606218076303)) (lf 59928551661581) (lf 9372063017957968363702) (lf 84664811470856)) (node (node (lf 61026049777679) (lf 9076689894855773044786) (lf 61026049777679) (lf 61026049777679)) (lf 47834326425623) (lf 3416479) (lf 7248052236))) (node (node (node (lf 1812045835) (lf 9224065673668950442006) (lf 1812045835) (lf 1812045835)) (lf 12416639157) (lf 14967070935) (lf 3375445)) (node (node (lf 84023517546404981246148614) (lf 945840589646626842) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1548465) (lf 140203907735787) (lf 9298086850338686091310)) (node (node (lf 3557105701) (lf 1099009158747635748) (lf 3557105701) (lf 3557105701)) (lf 122609439695047) (lf 1702428837122097210) (lf 891803990382395400)) (node (node (lf 7583703057) (lf 1107994367903711300) (lf 7583703057) (lf 7583703057)) (lf 135804116066455) (lf 3211543) (lf 115454224400396))) (node (node (node (lf 43433863553039) (lf 9224119716864478986262) (lf 43433863553039) (lf 43433863553039)) (lf 94905178124558541550665754) (lf 1810641) (lf 3482023)) (node (node (lf 50031738724379) (lf 91264028819492) (lf 50031738724379) (lf 50031738724379)) (lf 1468220762757849094) (lf 16175194289) (lf 4563697697)) (node (node (lf 1384489) (lf 891803992932794406) (lf 1384489) (lf 1384489)) (lf 14027448521) (lf 1153060609606975676) (lf 135247849619464)) (node (node (lf 1378133375436873746) (lf 137447141638212) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1794139) (lf 3178789) (lf 1099009158747635724))) (node (node (node (lf 44531361882121) (lf 909809595349286934) (lf 44531361882121) (lf 44531361882121)) (lf 12685107381) (lf 1892551) (lf 3391869)) (node (node (lf 981886983952629915) (lf 1107983372787269668) (lf 981886983952629915) (lf 981886983952629915)) (lf 1486230763086635018) (lf 68727329169461) (lf 747675606019325960)) (node (node (lf 7315234853) (lf 9076870032243798425638) (lf 7315234853) (lf 7315234853)) (lf 133055538430163) (lf 1056893) (lf 78069889089548)) (node (node (lf 16443154611) (lf 1098989367538319434) (lf 16443154611) (lf 16443154611)) (lf 138003676356763) (lf 3227955) (lf 78072573624334)))) (node (node (node (node (lf 4764803079) (lf 1125977980356034574) (lf 4764803079) (lf 4764803079)) (lf 105015642742935) (lf 14832853149) (lf 3342663)) (node (node (lf 1745053) (lf 1107970178647621658) (lf 1745053) (lf 1745053)) (lf 17114325175) (lf 7584194605) (lf 9150422816960100646942)) (node (node (lf 8191075032088930599054) (lf 1098989367538040868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1695823) (lf 9372058511608756486326) (lf 91262015537160)) (node (node (lf 131403519221903) (lf 9076707909254282559538) (lf 131403519221903) (lf 131403519221903)) (lf 119311441748119) (lf 3424519) (lf 137447141048332))) (node (node (node (lf 122891) (lf 891795194289356822) (lf 122891) (lf 122891)) (lf 12416622761) (lf 14967038159) (lf 3375457)) (node (node (lf 100066162573463) (lf 1125984577425801242) (lf 100066162573463) (lf 100066162573463)) (lf 1450145) (lf 140203773485263) (lf 9371864826031473524794)) (node (node (lf 30239724216359) (lf 1126034055449444388) (lf 30239724216359) (lf 30239724216359)) (lf 131405532717199) (lf 139105067032763) (lf 1098969576328445960)) (node (node (lf 11879686313) (lf 1071967769371164740) (lf 11879686313) (lf 11879686313)) (lf 9076770979996205891734) (lf 3195163) (lf 135247849619468))) (node (node (node (lf 81605370723237347941498886) (lf 9076599807470062682134) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 105015911276699) (lf 1925351) (lf 3277175)) (node (node (lf 50029859659787) (lf 91266713174052) (lf 50029859659787) (lf 50029859659787)) (lf 126457663258823) (lf 16577896691) (lf 10805411876)) (node (node (lf 12416524455) (lf 909818391442309158) (lf 12416524455) (lf 12416524455)) (lf 16174948557) (lf 69827243729007) (lf 1071965570347876360)) (node (node (lf 133053122248883) (lf 1108019656671526980) (lf 133053122248883) (lf 133053122248883)) (lf 67626072694811) (lf 3260711) (lf 675618013994729486))) (node (node (node (lf 114359947894926) (lf 1098960780235997206) (lf 114359947894926) (lf 114359947894926)) (lf 16980091061) (lf 16040911015) (lf 6862900443329807499280)) (node (node (lf 10478164998020239958028) (lf 115454224400420) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 129206509478091) (lf 1135043461982863540) (lf 1071934784021839880)) (node (node (lf 12617908397) (lf 9224480013630762303526) (lf 12617908397) (lf 12617908397)) (lf 51132995625029) (lf 2105597) (lf 82465788182540)) (node (node (lf 34638307680295) (lf 9224444004624952574026) (lf 34638307680295) (lf 34638307680295)) (lf 138003407790235) (lf 3391797) (lf 1125977980355772430)))) (node (node (node (node (lf 2617434119) (lf 1098956382189486094) (lf 2617434119) (lf 2617434119)) (lf 7010591510958326464662) (lf 16980353229) (lf 3260747)) (node (node (lf 1237015) (lf 7748380193164053757978) (lf 1237015) (lf 1237015)) (lf 516157) (lf 13429788193594314162220) (lf 6715398563727063498796)) (node (node (lf 270367) (lf 1071972167417741348) (lf 270367) (lf 270367)) (lf 61028197556239) (lf 16712114361) (lf 111055640756232)) (node (node (lf 131404458745999) (lf 1071954575231909938) (lf 131404458745999) (lf 131404458745999)) (lf 135804653068499) (lf 3178765) (lf 91266713174028))) (node (node (node (lf 614411) (lf 1071939182068531222) (lf 614411) (lf 614411)) (lf 16711622825) (lf 14966972575) (lf 3178861)) (node (node (lf 117659959279767) (lf 1107970178648211482) (lf 117659959279767) (lf 117659959279767)) (lf 5704851525) (lf 8855513644349823500462) (lf 9371909873022863589454)) (node (node (lf 1324083581899038726) (lf 9002812839971183280166) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 8781650092566125297862) (lf 138004481663163) (lf 97863783038984)) (node (node (lf 8855234388183685070992) (lf 115455969345604) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5973401625) (lf 3326235) (lf 1071965570347876364))) (node (node (node (lf 113260302041231) (lf 82470620397590) (lf 113260302041231) (lf 113260302041231)) (lf 1126004373065261234) (lf 958573) (lf 3449251)) (node (node (lf 85231410240267290920763402) (lf 1125991174495322148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 40136939708425) (lf 16846348531) (lf 17247862852)) (node (node (lf 163831125229612) (lf 9224281855247157641254) (lf 163831125229612) (lf 163831125229612)) (lf 1728595) (lf 140204578889951) (lf 1126010965704917000)) (node (node (lf 31339638579237) (lf 9076707920249398837318) (lf 31339638579237) (lf 31339638579237)) (lf 138003542139091) (lf 3244331) (lf 8781343811501069385742))) (node (node (node (lf 1812127763) (lf 9224443976037650251798) (lf 1812127763) (lf 1812127763)) (lf 8523341883) (lf 16174882985) (lf 9371729694952907980816)) (node (node (lf 1302559) (lf 135247849619492) (lf 1302559) (lf 1302559)) (lf 128657491853515) (lf 69827109511223) (lf 82465788182536)) (node (node (lf 3288719375) (lf 97863783186482) (lf 3288719375) (lf 3288719375)) (lf 14564368595) (lf 3195139) (lf 84666958954508)) (node (node (lf 65424633159703) (lf 9003083080138081812562) (lf 65424633159703) (lf 65424633159703)) (lf 9224362949183415074970) (lf 3375425) (lf 9002758783581515202574)))) (node (node (node (node (lf 40134926082057) (lf 693636808403271702) (lf 40134926082057) (lf 40134926082057)) (lf 9076653869361651826838) (lf 6376054863) (lf 3227987)) (node (node (lf 30238650327047) (lf 7305712378589747757082) (lf 30238650327047) (lf 30238650327047)) (lf 1564849) (lf 69826438094895) (lf 6863008546213539004462)) (node (node (lf 1319071) (lf 130849266565156) (lf 1319071) (lf 1319071)) (lf 114912858300559) (lf 69827377979451) (lf 134148203511816)) (node (node (lf 1071961176731410574) (lf 945864778902454340) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 135804116164759) (lf 3244303) (lf 1071954575231434764))) (node (node (node (lf 9887797112474236461066) (lf 747680006079299606) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 3959840795) (lf 1827033) (lf 3285391)) (node (node (lf 972878685320454294) (lf 9076897047244492931098) (lf 972878685320454294) (lf 972878685320454294)) (lf 47834058006599) (lf 1974385) (lf 891795198249058326)) (node (node (lf 100067236446375) (lf 1071947978161815590) (lf 100067236446375) (lf 100067236446375)) (lf 8781650092016033906830) (lf 2072701) (lf 115454224400392)) (node (node (lf 11289668611578937106450) (lf 1126015363751493700) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 14564384921) (lf 3408159) (lf 1107996566926999564))) (node (node (node (lf 1187857) (lf 1125982378402545686) (lf 1187857) (lf 1187857)) (lf 4094124077) (lf 958501) (lf 3277179)) (node (node (lf 120407194837147) (lf 945853783786012708) (lf 120407194837147) (lf 120407194837147)) (lf 14564270279) (lf 16846315699) (lf 7247855624)) (node (node (lf 3288703013) (lf 1098969576329019430) (lf 3288703013) (lf 3288703013)) (lf 1522266157846519826) (lf 9445881521099733975230) (lf 137447141638152)) (node (node (lf 12416622771) (lf 9076870049835984470086) (lf 12416622771) (lf 12416622771)) (lf 122610245066955) (lf 3391789) (lf 78069889269774))) (node (node (node (lf 5570256915) (lf 801725399423025178) (lf 5570256915) (lf 5570256915)) (lf 4228243487) (lf 131956832010408) (lf 6641539521041959993372)) (node (node (lf 86441664369572614550765582) (lf 108858899480612) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 59928551710789) (lf 1684415537855774774) (lf 909809593067159560)) (node (node (lf 7449468967) (lf 1125997771565334578) (lf 7449468967) (lf 7449468967)) (lf 1761367) (lf 3293443) (lf 4563697676)) (node (node (lf 101717107859607) (lf 1126034055449444460) (lf 101717107859607) (lf 101717107859607)) (lf 6241869901) (lf 3506497) (lf 801718806245687310))))))
set_option maxRecDepth 524288 in
private def p24470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da2cdc5f50b5916562fa85948b3318b42da45938c5a16aa2c7c62d0b35160e32385e0803b195c00e45758cd217c22b9c63f0b6515c632685988adf196c2c942998bfe0a6200ec58f0039001e2ba80068adb160c00340fd822e03f207fc11701fd15262b68548880715bc20144bb8ade12ea03ac12300e901be091806e80db048c0364071824601c208ac11f0229044608f8110899b15cc26645638ada158a28cc5710a31043e08f810e8227047c08945618ada15822afc56d0abd15762b6855c8ab715b42ad454b8ade152a2a3c56f0a8d01ce09180728c03071c2f4815a88770a6421d86310c0117de2fb8298954f071c0ae85e9954e17a258bc10100ad2c56236833505a50ce61c283cb067200040018b1385d60cfe551835e86730e141e58339000a29a219cc385079628ba0d0c33f08820ce20cec19d053e06822e2c02d0b892c462698454961f04f423e4b0d89ba1152550c015145d18662948aa10c3115f62be8006961701840274b09879e0d72583c3cf06bd2c160f5837f14f9168e2fa85a295332a6409d45a18c5a1682581c38b058d2c061e78a0a8af715ec0034aff87d60be2327c63f0c9d197e31f865e95fb02240584afb8cc614a257cc2c715ef28842ea4af5858e128c31d8608950b006c5428a0895d32ba41634ae795ce182231dc64d0c752bce52082ea94cb0f345324af18a9e14a2577c03515db0f441754aeb827615fe003857f0ba129f600d8a7c95d318242a78ae78c9a18ec2524ae582ca056a571c209016d29e601b8a7895c30e1c00c860695bf18341634a8f8a522a3c1af46238c5a188c1af4add820202da56dc10101d517762ee85290bea198a2e5c65b0b962b6609d8ad783d6074a303c2c70aef001c303865b0aed2b0632d8ac095ab07cc525451f810e02ba28ec51f0a3a2a0a569c54f09492b4604180ae9513040402e46398cb618e253eca75027528fe1bf82c6824300dc0904665860a05ac315ca8902b5171603b80f90022167e0288007147e167a2dec4a305ce28dc32045498856158a0abc1f3048204ec509815689d708140e98287015d01ce1aa81b500e512ee138854a88270d34205844c880713ac209854884f30ac43324263887618ac07f41a384c6159c0d1849504f212ec20143d381fa0f4c2de85c48807159c20184e70a81035e0038a7d01ad1926269837d06cd169632486330b492b3e267846508a92ace26784548bf3119c16944bb897617e236bc46708a91b4626a81e703a119ae18682f28ccf134c50d458d8b1a17122fec5fd0985192e122815a81df046407745898b120a62317c46308f902ae05580be8c570ac431745bd8b1a18aa158c66b0b790ab627f85e50553196c32542a3855a0ac433386d705520a8c22d8ab28ccf1164333464587962b222c5c58b0c89199e23086d0897719a433344b98976113c25c4acd89be09540e94acb80620b9a564c24114a702045294ac786be188600386210c7e15f2259c46b096529ce23682d28ce704040724659800e008c2c885748c530c040b280610ce5164632c85908ba7174c53982c48bf70e7416945ef87960d7213cc27904460a622c4c5890bf516e62dc80ee8b0f10ec314837283bb161c2f781dc958b0a2c0d4813d03312b0e26884549583181c1624abf8bf20a6255ec151157711a40a2450d829a087a284c50908a2143232ac4d70a0918d612081c68c63163431a45898b1219522dcc43b0b7219a431845df8cd2177a314c6310cd218a22d3c65b0b4d2ae648e83cd12252ade0ee82990bde19a42fc4ab581ba187c2d8c64d0b612ace36686c905652ac6128820309be074a557c4d708a92ab623a8454955724bc22b892494c30d7c53085a6955316cc553c63f0bb12a9622b890a82430b9c51c815a817f048405f410d823e0a1c086459d8b3a196c3094aa38c2a187a550c62d0cc12a7e0288a9d952e182254dc46d08a92a6602885cd152f19342cf4a9588d611522bcc6070af2184c1734a93890a1152548c4630aaa143a2fec2990c8a191c2fe4a8f8c3e1976326865c951b079c3c54a8b89b6115231bc6590c6d2a2651c8a3a950f28f42ea45a98c7e16a2542ca6d05851836316860c95070bac540ca3902b929fe017817d02b929f651f85b08b0b16142ee4a7b8bb61606003857f8b0215fa53cc2eb14722892515ca2b058529de2c285d294eb174c1638a738b0a183a2d7c07701f2037402885af14e3196c2ce4a4b949604ea537c39d016d29b6306862d0ba129ae2bb800694d30d7c53182c694cf118c22a4a65870a0b1c5058a638c0e298632d861c8c2b193430a4a5f83e6071a52ec4df08a929460e28a5106b9296e316862294b318fc3104a57803604e252ac17f02b1294e1af81c714a3188c31685ea949f004c0c3813a949b04e4525c5cb0af217940e34a49942217922e3c6590b8d291e0ed81c48b2f19642cb4a458c7e17a2521c2e91483001c30a8a3f8c9a15ea51eca11026d28ee01b82e89473176c51bc62d0c3128d617f82e8946700d41754a31862628be1758a2d858e28ae51086128c0719643014a29811202d2513ca1302b92896019815c9447176c0ae4a218cb6181a2ebc64d0bad287e00d8a14943b114c50dc39d06d128660bf8a17941a285609d8a138baa284632d85ca941f0c4c1634a0d806605fc0ae4a0b80fe0d7a504c01b0275) (q (ReplayFast.packedGroup 6 0x2a045e84a83806e2a0a528c08114a12d3601b8b4d05cd2f6607c80508bbb17740ae4bd78cbe17625eac21b02852f4e0c38013026d147601b851c97a300dc1734b2d804a2cb2326c0250c992f3e0148600979b00a40ac4bcb805209043004bc988120fd25e3c053177d2f1622782df05a20ef423d4bc3835a13325e0c19d033e06a40a14bbf8522044a5dec3c107720b2a5ddc00d002e1bf25dcc4dd07da0d9a5dbc57705852ed616a847e8b6701f42d94a1783a2073c11c81eb142d2ece02e8bb180ae2ebe0d580748c47188c2ed4b2382ea2c8a246c31309192eb60018a148b6708fc2d94bab820a064402e4ba9862e06142464b7983d62de2249c63b0c2a175c01b8317030a124c0ac4ba794f6056a5d2c3ed0c912e8e1bf8ba187da18da5cfc1eb14112e760fa8079038d2e6e088805c972f11b41674b9594f605625c4c1c30bd205625b9c64f0b9d2d9605783bf07512d8607b80a89697005c09c44fd80f60e240fb8b64892f0d24167404381da010a020c16b00810f8616a837f05a1088622d845907c223ac24b8313091a05fc463817508d205140f582211696115c47a803716e60b9c3098a2105520df427e4b4d96c2186a366c1450a2307ac0e344fd89ba0d9c1b2852d06fe283c27e800f0a2213b438f449385ce124425143e18442116c24b8b9708ea0f8422c8457091a1b243668b9511e90f865cb84750442116c24b818508b2115c36486cd0fbe23d4249833306461b343648b8907c20ee45a64b9986fe13fa5cbc22108b6125c22c8457118e1b2436688f502fe119c2468b95861e124e5b482ce891f08fc553448d806e123c2468493094605645c9c5850c852e4623382ce971f0e742fd82d1068e0f825c6c00b0af52dde0078b7687c30b4431b82df07c12e2e522857c97131b2436684dd06ce0d941c683e0970f01dc2b64b85827a120a5c1c22d0a312e0619082dd059d2dfe0ad85e90389125e22d8459044223cc14ec46316e9088622c845b092d0876110829d04392df603e823f14bd2dee11c853c96eb13745494b6989ba0b7416f83e10c6e0d9c1ca8b4d86f211321e9c41d07a5125e24b88ee96930dec1b34b03878e0dfc31b43e187ae0f84226463789ba0da224bc459092d18c60a781408a872c0c1af44f988d22d2224bcb750a86116c27c8037169a18c4416845711ea134424b88eb003215e224bc6370fbe11a4416835709ea125c18782d3059e0eec16e83ad0866017402b818b00e9125e234845711ea01ec01b82e716d2125a318cb1911021b34364863f11b2020431885e70c3e0d7c31b83c70fbe2b6c11c81c703d611a40a281430316053c1264631806e175c30a82e705d20c3c18b83c70c621f7a5a4c14f03fe050a2a1c45b09f20dfc1c2838916ea2d345a4803708ea0b4c168830f068e0b9c22c86170d921b344168a4508ae2d2c31b848f11ea0b7c22987df02ea0ccc0a08145089a11e40f582090a862364277808116f307540e14b7780121f825a6c4f908d2116c22c8b4c96eb116c5b9c30505fe1dfa5a6cb4d11e515e61898579141d18de18b8185091d126e1a484cc892f184c30886170c360aa431b8a590b0a0d6c0ac836b02ea05140f584fd09fe144424d849709d92a8e1758aa306b91fae22b87ea96e3153427f4b6f801e0b1224bc53f092d2db6234818d16d705340a04b5180121f3a58dc3cd16352d3e2d085da964318841ad44f9969e2ce422d8b6702fe13e45908b1908b222045a88713001a28545b54b5183d607cc5a84b6b806e05645b4c16b0efd123e01b848e964305fc01b837f070a1164475846705a60c3c24744f996722d3c22d8b6702fe00dc17f84f9092612340ac85d50bb6284431c8a5b09461784172888106be000c040813b1642236227cc2ff02fe00dc389800d092612340ac84f90ba92d9e22c88f296cb005c0544b638356066a2dec1f7002e04ea247c2e70b7a186c2478b618b0a056227cca110c7204ec27c84a096bf06140ac4b5d8b4e02a25adc16b08b62d622d9c1f3154d0a662d9829896b311643bf4b57861e2a225aac30f16a703dc02e4b51959a23625a7c45b08c62d362428b4b88b2115c56188f4969311644754b4788b21f7a5a2c17d002604ea5a1ca1502b12d0600d82c4967f115c469423788fe11ec11b8b3d877a146259dc23901c52ce622d8b3788b2231a56bc23915ad073611c81cc9537137c2428a9a966b05f40ac4a2d802a0c5451682e6966700242c04b318b0217ac0e14b2f82020152129c22904350936126825305652cb60308040965700641624b2983ce18b2593c385071220ba592c08111b12c8e0f58144964307ac5664b1f85d62c761bf830f05a52c6e1758aa30bc12c661e685e116072a8c51d4ac180161602334c58f0bb5196e0ca81408caf00dc1e685e1047e187c52985d703d605740ba81448c9b0024030857b0ae20102323c4df0412074a31fc209159917c604080370be118ce11f86008c632a2456d817504720572316c4df04aa07422ffcac114d5170e00a85c28beb0c1417345f1879a08fc17581c70bdb16b430d45e1879a282a2e1c315058d16e627f835f0a9a0f1c29e43d3822e0f4a2dbc1190b7116d600c8b028aa715942a945138ad2144a034c11d00d1130e2b584c28a83159c2a044c18ad613022d9c6330b8515b62fa856c8b5b17d42f645ab8bea) (ReplayFast.packedGroup 6 0x17aa54fc015153e0b0a381c00f00321c0a66fc019105133761c580a899b729c40264cd980320c6c0c280f9160d335e1f782f89987003c6614cd58bb6056a669c5db16692bd60c2831b15e9334654b8050999f05d46474ccd802a00b42c04ccb915e08fc4bf454d8a9a12925aecb5d0bc9332611f815a97f7183c3128bfa998f0e1c5644cc5870a0b12661c0190df5330600782d705850ab60fa82ac997f16b43314a17879a00d450b4337887a111c19b4cbd85220442595c387165532ee0fc814499730e141634cb7887a11141d54cb588522f22643c37f08712f561ce82d096df099c2604a69870e006453446ab8032321a346c20d15990aae14f82ab029a2f52345c2930a0d1a06141825c8cff0c9c1ca85f884a70b5c5b740c7828a094c0a040c5850632d2061c0c5018619fc063868c8187034406140c58d021aac062868a996b0a1461a4c1785f231ac60b4c3783fe30dc0a14cb3885a043a658c38d05be1692657c54d0a0d32b61e682e8989301ec6244cab8416073a639c32905f231cc17a4ca98412073a5fdca0b17f60b1a653c24514190e4e16f839305a13296204841105ed2fbe0ed8bee970f00d45c34ca38172008a1c7c38f06c932861638bfb06bd304e1f48c1318320be264fc3c71925290e1e68035148532761bf8a90993700cc11f8c999716291a64bc243079e294a528c243079e294264ac41305f1308e03d8019070e31c46114a178c420d722fec17f142d047608e85fc82e70a0c0b943b380620eca583c02f160d302e00b8c0a980300a460045b3806616ca226c467089931fe0198c7e986300d461844b788da12da55ac07f156901060148040945b00c45164069834e01a2315c0370c552a562428a94990b11946424c9389c20da2259c48509652da62328b68982712246094a9189ae2a4260ac4d71829324600d8136970311b45c04535851214d2056c28d015910e623a82d2852b0a5421c45a588ea0b420dac3550369130627081d2897713840e8441b883612ea1fcc3c706fe0da2034c34300d2169426043f787f210f41fb418d88de06340a24c8f88e608540a24abf89b608340e7411b8236089455f45358a6a15062158560880f101c2a045fd834e0d0c2fe4683806a0f3463a40c381861a0a646c47308a9322e0088af2956711ac5594c6589b20e6c1b4458b865e3192260c1a70981130e2c584c29913153c27f4c8780f21602642c51508f50cfe19f82e897b70e145ed4c8388de136c5494c8189b6074a63fc17f0b652bb601a824307a22bb42a7861898fb31541594c7b8492074259ac02f166900f608c811d005200f263cc55f180e158a056c0ad0866044263bc02d00fa15b263ac081158d31ce5398413172d31c6019856c98df006c2b64c6d842a30ea58dc03516352f7e168834705a52c1e5ef815c956b2c1c1e78ab498d70bdc1a282f88ccb00a43324c6980120c5c57944398872157a57fcaff07d6114c1b44c19868a13745ff84dd0c6e30641b34c6786ee0e3c1b14c65890e0be2631c38917c512ce2aa84b295ab00140008ad482470b540a38480823f048c08f86d58656015a367c46108b21b3a364c6c908b61b52630c51509dd317e28a848098bb13540e74c5b9716071a299c5330ac131661158142985308bc113814282e70974124821a82e305c415381728767005418a8606875f0ecc21f83ae821b138461481d3021a0a1c089839918b130a6270828d1852044c62cc42d06d12c2603f8b0898af114c22781450286073c0e98285035208bc0f2825c98ab0f041dc82d098a711d41fb83f508520e54169440384de100a25cc32b05e912de16984b709721214281465b88de196a628c46908fd313e2398aae989b121c19782f49897083c0a24c49870e0d6a039c07300de0d4c23f4c47828e00825e1c34f178531160278a970c120b0a206c40d0a95310e21e830c988310d4147855e8827109c2094c3f88662efa551c3cb154530f61dc83b0987711bc0ca814486170f2c1af43098616111c1844c39886a158261bc235015d30d623a814498670f2c5894c31870a2c6a617c3e90c6d104e1dd8412985b0c5c1754c2b8c9e18f2614c28d015a10cc08a4c27851a10dc0d0833b022a11d41a380ad05a1167618b82eb0b3a0142134c437087212f20d7c1af04d20972612c3d10a51300e2388c02984718941ad4c21805e15b260fc4e106c9307623a82ce983710cc087459b8b36183a60cc3b9182f10bc1594c1588d615542824c1387d20bda608c4df03a1303e17f8bd0981b137c0e74c0b83e201e4604c57f0271301e2428463158530161cf84d906c9140e218828f0a06157a0dac1b500e9300e1d382d2980305ac020866917992a5626b8a9497ff102c2088366971f004453885a700a22c740544b69829e08040a142a385462da2226c2a3171d0936151824c88270a8c20942b38546113212ec2a30565096e12d829b04b92ff600a82c297f70f1c18782f897f3121c22a4bf782d62f325fac3ed01c904860b581208d9b05d43664bf383e2005c52544958cba175c0ad84950a4d2fc6122815c97df01e40f881c297db135422a4beb84822a9a5f4c3d1048a29e25a6c16b16992f9e1e6835c97cb00bc0274be38a9e2a3a2d7c02d002216ba5f0c3eb05ed2f7e5a7805097bb0c5400a8a2b159513ee2a784fa97b707cc53e4a81806e))) (q (ReplayFast.packedGroup 6 0x35ac4a744f18a4a133c22c80970caa13c400b872a8a4b149423080811ad6235a292c0810a49112e26780d508b2118438d84f11215104e4aa846901aa117422c841314f2279a209c45d08b2276a06ac081184625bc2098461012e0d5c40e80cf13ae112c379861d01aa24c24ebc96f103a033c209846116f12076209845d08c202044968caf0e3d104e0408c2308ca25bc69c845908c2275c2678515191a121c4ee84130e3624941bf8033001620724eec45908c223fa4ebc4651a72117422c808113fe352c3ad496f88b21184040896e8a4b0f3c292496f806608fc62d88ce92ab117423080811ad6234a4a4c23f14fd20761e78c748de70d5c04b838903ea325c0408633019e112c65786f48c3b020440e8d4b0de5112e2348d9b0656307416e82df075a10f4213866a81ab020422540cf88d22772066c3890102005c0678d650bd62e7406680d50b4e1874505473181022524019823f12de25541e6873092df08fc019846713ae0f3c4b789dd89122b0a4ebc0810e6334343984949810235aa27ec949002e275c5c3861b146a2772066c081002e13f40668d64995f002c0198d6496f3025c6c3890689e3145401a84650102002c5608683142e17ac1bf836b0a162de4278448f806a123a32ac51509ae119404081b90d06285c1bf836b0caa142c2788559044e085a292c52506d6090c65f4a51802e347229fc5151829149628a84cf04860f3c23280811612294430f862503aa19742d68c61038e14fc0f58caf0a4914161958504997f133c2788d8903aa14fc0e28cbf0a4d366e19582d29b330cac16744a389460b0a6cbc1f31689365623088369a230e1441d4593862630c2161c01b1442284416185931921335e2448d109893122466b41559892363c2e885eb02aa28226c7c019070e363c5904d9383ee2d12310c0190c412e7e0058d64955f1194557456782fe2e7a266c211032205121a7c34f0999148e2b285670a4529a61e5831314d131263068a5b16560adc62444cd836613326c8c3851261308e0198c231b1f0adc5154d8d88b2258a310c0350c4233da559c487156505b622c816c9b170e145f14c61899e31822c1c45912bd03be2c180ee9b13133c28a84ec991b133c6464d87920a2c9c0fa8c968c9700cc3254d858ba22f4a067c017019e16026c1c45d1119360622e88e49aff117423088e494670f345194d7d96e632226bdc1b100e135e6218855a9aef0e245904d75899e14542094d73879e09140c28d6e9ae30f3c1228d6f8a9e17726b6c17517e12ed665f85288b27051c5da40cf8712164c52d84fd019e0d7a6b5c033047e316a6b4c4591245359e22c88ce9acb0e240fa857d18ea16a452280a901a22e726b1c46108b2117449044bf88ba24b2251c4bf09453586009802d1abf15fc5274d5d80522faa6adc1f3149d05560aa81c6971f03e45c74d59924a341448f4d4f88b2353a6abc45d121d355622e892e8ed300a43b44d5388c2233a575c01703e205fc5754d5181f203726a7c4611229353600b80110fe5316e00b81f118b5352e12183cf006634360058b8d0afa31d42d88a451a19352653c872a9a8f06140ae4d45860205943154d05802e07c4682441388e2104a6a1c0371a83090462d4d3f893e14a2682c2411a0934f61e58241150534ee01b82ea9a17004c120802f1a3d21e622e887899ff16146894c9588b2210a634c03118d116261e689568a2716242894c3982fe059c019815897e300cc5f8466d88621582319c02d002203e4221c4430af916360b380330c6514161678c9505a514060178c3888970f3c121843b805a004407c8d0b0af90dbe67f850486db0dbc1b6843a888716a405443298a7e13ca157c44708820d341f982f28543133c27841998b1a19b208fc329090e31cc169845505420abc221844b023e06641d68501097934e62448aae89e314542784c95823e0cac64a84b89a6f13444964d358a2a1412549c4df152534ce1e882e89a630dfc58a4d2f85ba1332696c48914b934ae120889a8e53002c00b87288827142c282841305a5105e20b830c9a530cd40ca84b71875349e0048c7698e7121c6394b0d89122c3250cc017047e07c450c4d25802e07c45754d23862e1712690c033141a005c53d4cd3874e2c5261cc01319a512c614984b1187129e611f83cd0cae0dfc169830f0be22c8c53c4d1f94f629fa68ec1f11661346e0c380509a3307ac61a4d1782ce05622e2c1850b89345619983230565338667081c69a270f34312861b0bc20dfc169830f146534461f782f68ef300a43bc4d0f80161b92669c58119a52e560b385bb802206145ca45838b0616ea686c0dd0146071a685c57301b9342611f8a0c9a0f0a2c0cc42ed85f20bb417a4d0582fe292a681c167199103d607a80949a0300446104cff8a16104e1478c3885db0bb460e8413087133f60fa8c8899f70b7c1c882d084d309a40884a35806a0f3451a4cad806a32b267cc28702212a8618a8aa096ab05d45aa4cf7870e17822f4c23f199217a45234cf584820572664c033199133ce05180dc99e30b042f04a2b803215dc59542e794560b9a5f3c37117cd33be00a8c77062a186c5654ced82d6056a66ec0f919b933ae21b8110947f0c3c51f4ce98aaa14f22a6c54d0a1d339e013856c94c72cac5318c4899cb009c2c04ce3804a1602670c0dd0b32) (q (ReplayFast.packedGroup 6 0x54229ec2510a7a0a3c0e9419f85360a9c0cf4e1788520cea645c3170062322a70ac3bb056506be14181ae94832f4401b8a40880f134c1be836484cb0994203413d827a11fa709c2411351384617083330bf1383e1598d15074617e2143c28702293836208834d05651ed63da88ff02d61e023dac16702ca1ed21cbc4d9072e0da2705c267050a097265dc4690412135462b845489cf11bc65d435d8102291452c865f038a0d7427385269c132e0465882b3072a381e19885f8846f113c11b4e05862605fc5414b43806e2d0a6c3c34b1b0d380e03f8ac6994b2de4635839d18e60cac1938363194a2252156c2ad173934fe1e5808104822a8c1ae861f0bae197469f815c87870f0c1a382b28b1316240a4895a9bef12fc47b48e59bee23922a9c101015d08ee1b084f2833308ec212823f048203f40cc85529c03117c23089c29bfb37f441d4dff85ba0aca190c321056537f6230885c9bf705246d84df982ca29ec5e64c119822044a6fbc45d11b137d623089769be711844994df18102071259bcb37119d37be23089ac9bdb23c4180890a9bd70fb456681c90c5928a610a839f145230126f4c4290bf1379e23a843917be10a41594de5820202c26f1c0b3073e32040708c929bc3039413582569b67119c2fd8a1b073a11341c98429196a2f7c1ec82b28f2b00dc01487948a1310b42198c92896308541d38471087216940a2814308f236cc2588508995f0c5c65782ea8bbb153c122817f0bb9377e12285dc99d3135c2428ce89bbb07ac31a4ddb88c2116c4544cb586ca32d41b448b39166116c4424dd988b622026ebc45912292e7e244850494c70b5c5314a7594ea3242364c6c9173d2c2e3648b0a982f1b2460b4b798d922de257ac6c915e9089e3648226912b1b2444a42ed8d920bb268ac6c91a29253e364894e98e71b2463941738d9205ca62bc6c918ad30663648c18835f1b240d742a38d920a8a226c6c908990936364824c85671b24159425d8d9209726eac3cb067d2dc656684df04aa07ac5b8853c990308346404dd3820e2eca6e8c031062a15de00a857717f9373e0bf8a229b9b16046e5c5eb173937261cd8ba0809715b430d82eb0096288a6e3c315159537161898aee9b870f2c1744db5873610e2367c4e106fa36d201dc03b01b51b2636786c88b9701dc00b8d2102fe29ac11c85ca9b830f4421d4dbf870e2b1a6dec4650a1d36ee1c48ac69447160451146f38de615ea2b5c1650ad536e65608cd49b6f05940ac4db583ce13ca6d9c4d70a1517d601585f48ba7282400d85d29b63006c2bf8c909b5f118c5494a8b890e11ac5454dad83d608e42604da59b4a29fa6d5c31305cd04de0a481368a6f14dc5614b4d860a05f45a64da9862e06145694da7966a36965098b449b470c6c163443b80ee10ea505c07b141536860be8c90963f29ec3254a5180f229421afcb1f06bd2fce1448258957b074c14f8285157a2fca646c4e1050e32326cfc3c70c912dbe1058b6f0e6136762158c928ac7324c65f83b9085e0ec22a5c143035205122a3c547081a1a042a545498ac615242188c929b1f0a146254cab89b632aa6c3c1b100e93596122824110fd304614680b5021d092e1258c1099c7004c671435b87120d6a6acc39f174107260e48cbf012203a2340c37917cd0efe11583be815708ac0554227844e1a026a8c07f0b01352e0bf81369a9308fc2ed85eb1992347609481c49a1b2df40198b8a98272b4c2a78c1299f707f40ef81ce8327064c6254ceb842a050a63ec4d503a1309e654820908a2050a1dfc3bf01552ae601680771aa122964528ab9079a0f3c4da4ab9937e0f444d548a5915e229c1e588a492b7256c4488887079622124adcab907a20f3c484494d8342309c21b8bbf1869226e495888b07a2243244bcb27070e241244acc7d067916262c4895b112e0f444a645898b120f3c1e588948b13162444d4cbf89c20d9a585cca5161502ce602839f041a2afc04580b2982714a432f863c83f707e461b81fb182532be3098a618c722b4a054ca61015107ee0fd8231015d32861d783ad07760b3a64dc0e3191b0a340e94c7580aa33ac02c4c2389c2073a609c451039d2fce104813e97cf134c1b34b9f851606b412e4b7988a2113c17b836706d21044585c3b9182d2bd620483b9084e0aca575c02b06020ba2550c227045a13ba24bc2dd092e11ea505c3cf08751bce54b8b0a82ab01ec6c7411f82aa01ec230811f0912121c22c8d58823f1184278807b012e0d5c09689dd0de611b408f49dd88ce14120aac1f100f605524edc60f0c4a32824ebc07d1935123e03e848e855f0d1c157458d80fa16324b7c0311541255603f8be68bd3005457a456b80fa17a2155c469055504762b5811c929f122460944cd88e6133240ec46719f51cc626c8caa8727119c1c946f388b21bcc01787e68de72bac692817d0fd115962b585650941195611c80f701d518761e380ea8a4b05f40178d2489fb116438d44f188b223fa225c489189d104e0be8aa684d305f45f940d5832a0cbc134805c819b020461180d508b20334096846908262774019844b0a4a002c6a4444b810227a45cf87528827112c20940cd8826118404084f109fa1cc406680331aca002c38745258102285c15c8a4289fb13c406a845909fa03344a344f18826035422c808109e2) (ReplayFast.packedGroup 6 0xdc403d8d7681eb078c1bd80f49dbb0c3c76e4edf8062160276ec17515113b6e0f9823f08250de61ca83790565092e743824a9db3095431683ef011a03a276bc37f15b9310653f8ad71689140e2818c4105a530ce03d8c329dab078c63d41c98982072425d4ed3802a0c6c57c8d469da30c5419c4ecf83e609046d24ecd81020e144ed4e5186fe394206cc1170232036275dcebb039d1046208830c9d9708bc7054423884603f2764c35100dd2f6614f8bd8947b00bc0be8a3d14d5303618b8185150516d618d85b48497092c60681f904b93b1e007801b0e1d3b1619682b29d87116441a4ec197da3afe22e89189ad3375c4774c759ad223da62cc8f508ae23c25a7cb4f17c92f660d88c748df332f45a786e7805a00445ec46e38dc6005c37346e38df21f2c00686e28df3004c00886f8821f306c087843705a508d611a8c588df3002437c46e78022002c3734cff99fe192a68ccd190c6915360f5854c85530aa452c85b895eb07c457a4cf5806e33d21a7c481069e11ea754cebf1d521fc275fc17d030a24fa2a0c3d505650a3e28a82790a160a3c2a04ebd88e232ae655820b1d7730a40e94e119c22383275cc215016d31562048c551bcd38462208e109a7f00dc69f4df9805237e255ec2051579337600c8cdc9a1b01f46864d2580f234926b5c0771ad529e623a8a788b7700bc2dd459d806216726efc0331bbd32be0188cae8bbb00cc2ee4dd38882374a631c07b18c5225e04b889681ab11bc06a463380ee18ca515c07b1455290e03f8a42942f01fc50b41bf80fa06fa699c0351a6514f626f853c95ef00bc57b4db7805636da64dc24f1935341603c8d049d5702040e1428185023aaa75bc34d00e909e626782789c4b13747124b5f805e2d7a0acc03702b106be11481ae972f0cd45cb4e4189b2390271dc40b1c7538361e08e0c832711bc0c94ce180fa338262dc07918b509be28a84cf09da09bc1504eb5806e2bca0dfc23f037d3ace10480b49d63201c22d87de996f25dc22d88d895eb07d44a143ab87562bd200fca21001e007c5a043bd8a1e141c65b83ab08660ef41594b4b86a601ba053c45b100d007e50885a7014e007c5a54eaf85220a2c0574e859d0a05940b3876a9d5b01f411f8a22860f0c1c60046f188be1bc2755c42501fd3aa60bf88089d4f0eec1a982b294eb006c53a4ea587220aca751c80908c21fa2750c92708ba23ca74fc8e708c225f274ec32f18912d9e5b3891e9d370a9c0cd4e7982ca39e2248c4610f5101a60a486de807300e424880689d3311844cf49939326116c46f4e97878e28c24f8c45f13e1104e01784129d2b11844a14e9388be2722748c46110a12cb60b58b2c9b7b11c41cd82ca8a6b0834640839f0a6a36f2734c731041611cc7344dbd89c236f25f9c55517e53a3e21383b1088a0fd2299c20d09b63204238853308a93a361ec837b06c53a2e16b8b4083f7082408081fb015e31a4744824f04ba04fc0c581b100a93a2604381ca98d303c412480e2842301fc1e68c6884030844100825c9d0f07840f2825c976b2ed45ce4e858eca05ac3f34dbb80f636ea5c7c02d171d0f0e1cd832708e20f0c1684a619a8e061453085d49d0713641b44e81801e0b5c1898bb6992b325441f4e7f861e290273ec461107d39ee2fa830500c218442cb8040944f0014001817f144e352a73cc01b1ce12a1e0be8b3500262a1a73bc475028139d6007858091430fac5f082f308a60c9c18e836706d20a1c1dc841505652136426807d00f22092426c84d00ee2282739c02f17a6284c5af4e719a96284c71b4d1783e604e265ec02f1a2d015e02b8cbd00b1348603b8d209cdf118442c47bb8f76059c3c14e6d89c2082473481ce8757110422483aa885b10a4216805c990b14542278c85090206cc0a84a6980f629a2735cc231cd330a4260466b87be110421e866a9ccf0f7c220843d192610bc335466d8a16141c144866c9853152c0a28c291c1514be0f1824a81ab121c06a423b89a614bc11d4e6584162b32731c34706a6015a730c31f05e90cc60ed8b3086430cc41904e5f83ce2afa72ec4cf0a2a11942854d0783ce31720d6c485096612f40d68d069cb3073c72c81d09cb7079c63e81cf1cb308e472bc1eb1b49395623a8e33028207ac0ba848e9ca7079c6554e51878e25ba727c473099a152c12e4e4d8e36115c38f4e4b88ba1c7a625c191189539261208b7e9c8f0c6c2e24e4588b2208a3bcc03700661de25dfc42d177e0fcc1fb805308160bd2616c03118592efe2168bbe9c8703dc1bf80b69c8311c41cd8e3f86d238f61b282d317be10a42048c55056514ce229847105a6143c21a8289095e14ca2bac575048d089e13382269c7710a41a282b28863156c215843106c534be23384811a5e11f269ac07b14d509e62328d3484cb09e4132413f831604fa70dc46b1c35351e0178d469c730c545fe4aff886610dc57f4af796be0c6c57b8bfc86970d2c1594e3782fe2f3271ac31706022b2a719c475028538c60d8806c9c5f12242688aac9b0f01546c3805c9c5b312c1078291015d0a1e072828701d138ae04780e89c530f645a44e2788520f6c18f82b29c4b0fa41b34e2380fe009c2be4cfd8b6a0e2c305864f19f92b8603d8ae09c43378c08680b29c3f082461a4e1d836608a412e4e1b8aaa121425a4e19846a)))) (q (q (ReplayFast.packedGroup 6 0x17442ed8a5703d628f43b38165025607540e6815a947b01fc00d8149147927de4fb86ea9f230494280476b88b61daa4fbc07f003627da51fc46b147d3e3e1c28bfa9f1b0e147014f8b88b61d027c3c45f0e893dfe00680331efd3e1622f87ac8a7720547c28b9f091214ec006801315861bc229dc53b102a3e145cf8c7309122b0c230807f025a3e1a7c4c46108be202a7c3cea908be37e43d64f8588ce20527c1c1650a013e0600b8dba9eff35442e88f7d8bb6352c0928a549e3705f46fc4c79802627de2808125147927660098a3c902b118422d89a08a772054233853a9027116c409453b929e3a6217bc46113450a262448c6b08a2119417b830d0a7614e421e828918f1269623087a2932b118422f89a4902b12244fb8ac3161a27645cf84891a5a34e45618033132a01f463f8d49102a004c2c0499588be265261ccf1b187136160a48b331b0927de2448ac3161a3df4639845f13ed3df62448ac313b3117c4ec4f7b946e34ea7bcc6cf0c921b44136840c9eef061c5694f758c1a198274bc6491d2e101a7b9c1491ce13dc601b8f6f82fe3492791cc1f1d2e32fa119c519170608cc0e74b2384822c8a74bc37f1d2d2f1e647821518063c8c21b8bc69edb01e47acc2411eb13dae0058dba9ed313747a04f6787962bca5b5c18b16d53d9600480311ec72bcc63e8ac6964700245914f6180f63402694cb971a5211dc32d4f5f98fa0c2a7aec1e303953d6e0088dba9eb3002c5914eeb84822c8e01b8d431646288a581c60716062bca287c39f0a1d105e26f8209082e191a1ebc3d716910de65c08f57196229241bc8eea9eaf134c36b4483958217aa1a4c50d04ba120c159424b99622ac452482a318520e5460e82b3069231440a6824a9b7f07d46a146198c3234ea6c4c2b305ba0b42548c0191b7d14b626c852c947f28445108555090a006c52b8c9103d605d45488a3f09792a867a285c28cdb136c33681d286df14542678aa106dd2b6627582589543133c36b8c03074e12bc13c436f98060e9c1b7455984722b62298c37d180914b61cd828f18c9128e0bf8313094514ae0bf8313094629aa059c39f0165048e0f581228a172abc1be86490a5a3622251c6390945085e557851509ae11341cd82790a1614c42ac852b1542324c10b435b80f60d6a738c1651ce13d5618983389ea7115c4444f51824e2cc278cc54f1e310ca61b583290a4d3d3e18782d5059d3d3622e837f1e97101c4464f49873a199a7a2c3c71e893cde1e38cbe85a33cdc1684f479e1622026eccdd908c23c2a7a2c37f19253c960098ede987f02bc61f80b4994702d40a38ca29d9711cc6758c8f157e32040a68eca99572ac4125468b88e6080412e868b1869321e26d8caa98fb0c3c6434b419d0e31f2299c3a70a65143e23984d9180a0854741850f08562f2429884548167324c60f8535041a02cc5488f248247006c5108a111682048c09c4e3d898e09726afc0131abd199e2698e3d0ccd3cde79b82ce9e8713847a0c39d1c7a286a241c2dd0996120a78ac4d91e292b9e507831315cd35d61bf8d7498530f5c34044179852073a17bc2f718d6105a79fc037163b3ad458e8ac68a1b143412e4f3d873a0d8a526c241149925ee230897a9c2b109c70a4f3b84823b4a6f0cde101d53ce623086ea9e6f0e3468a4bcb82ca2f2a79ac8db08c225c2776c1651dd915a621a855a8a2715a40ed81d90a2534ae11f8d2a8e9b116c3a64f3388c225ca608cc1101613cc622d899a9e5f11844744f2d830a288a65cc01519712a1e0b28a869e5700dc0ae4f29829223e2793c1ab050a066a5b1ca8916c62c5a792c50917913c8e1d380b69d370a1474d82589e43090c0e24ec5863e3b1250ec2f5089e0b3a450c3eb17c20bcc50e88a09493138462a498994be292468b44b9931212e278fc1b106a201d278ecc8d022126262278d9a913f227c11f82451311227e44f82411161126e22982f8878711c426c83c306dd06ce0d9847709362e42753c2dd1d4b15041598bff05e5228619588a080af015c75382ce967b08cc59e43a187423a9278dca131a953c660bf84fe9737015c03a8baf053e2e6a6d2c1f71b492ae62338ac2955309145f88aa915713c5e4bf854f12f12ec65d88a8897a3286c1ce845105a52a3e122807f151d15d60808e89015d1076009803102fa2d0c5a28da51532097c2e88275146e160469d8bd1083a0ffc07e83d30b7e02042ba4b1381022c4a62ac47506ca31541b442df88ce2f7c16f82d09e2b11cc632839b18aa0d92789ca770b0a3102788c3eb16f13c3e22c8f0d88c22492785c45911113c2622c88e09e0f11644904f0588b2212a781c9c708b623e26eccdd911513c0622c8a009dff01fc0198a22951f0f3c5474efd88b227fa77dc46110793be61228a0a9997074c13381ce8a830f7c2a04b7399960914120889c84d3090403c826889ff07dc2de8b7309fd3bde22c845708b623d2178c2b3061a109c1784ef588c21eb2779c4610f4d3bc601780330fa1196600486589ddf1e2c1b8877e85bf0b7c1594eed82fe287c71b4eeb89aa315c5b681f90406097474381d104da13ca774c4d10a8a13ba773c00913ad042e626858b065e102c544805d02160fca772c3850b85221646e8885121203344184cf98a1233e2771c0111aed0e8e1d1842905a53b860088ede9aef) (q (ReplayFast.packedGroup 6 0x34e0698d3a958711840534aaf88b6117c4f349e5847e347a4ddc4611339204622d8810934b116c4f2494988b61d4a453c4611f2e229c22d87a8914f029c03f8f829007117c4e147d988b626b23ebc45f13610a260098802839b05ac4704043929e010c0e687d70512221a3ebc1cd0086122438c800d0fae1f62144c1cd00860fbc66b88ef05123afa3ebcd0d0fad1f660e6804311be36bc76c88868faf2abc48d452580f214920e6c04308c207341f78c4919ae306414489ba839b010c0e68461129e229a32ac46716190c7e040807b1055010e02186550fb21f5c66b8e9d07de3b64624830f12920204244831f0f1205fc5ed8aaf0f190c7e18f830f003600a43038387061a10643398e848fb3010c4d28765005e1f624d2c0290fb31f5c66b8ed907de010c3ec8081129323641448d7e8fb31f6424c865500361f5c624830f0c0e0e140218dce8fb319543eb8cd718920d1415e8c4306791f5e02189491e8d195632a80430fae312474e83ef1db20cac3c088eb11b624040148081023e05fc4178adb0472288c00687148cab010c3eb8c4907de3b6418787d90eca1df401780810ca91f6602187d718920fbc76c8cd705f61f640408029061e0a2432a87ea9153117449347d98fba05f438880611802238232ac17d0026288c32a859e8faf010c4a484891106220422e8ab91119010e3eb87d91892335c74e83ef061e0bec454801b1db211844d2804301021cd47b98978934b117c14487ac8087006c0b28029134a001c33985970085269600d81650052160430385db070e38dc42c48a98fb21f5c624832b134a1f5c3ec8c4906563a7476c846112e2268c39d808102fe00346fc428989120a24561480386362b7c62047d78fae020440187d91db23e4c7ca8ed918920c3c0be846112fa1cd41c2814914e91f6622d894908c222a23ebc8030fae1f646248ed9061e3b6c2448aaf0ed605f45ed8f1a8fb325243eb84610eed1f5e3eb8c49100600a4187801b0c0e0e147c18489155e118440647d79006006c4a4816500523e0c2c085db1c6e1f5c603845f0fb136160458e5890072524739808108c236144018c790ecd200e66b848902ca200c7c1845f1572202a401c2fb1006193439d4d858fa6228c3bb802518e622ac6c2870a8b3f00bc009817d0b3d39ce4a484611f5e3b643fe89710f321cd46398165029239cc4bc4faf8fa6228c3bb870b18e605940a48e7311553e9e2c08c409f3700bc7964e859d8620b264ec4f111d525264a4801b06ae36bc03f81cd006608fc6868c710b02176c2f58d09038e07ac64e815b02d63a143c6494986ae2522672cc7f107525264a48daf0912277403e81cd0f021c540068ce51a1a176c6848f9a9f3b23ac066882e8fd71fac3f34c9d89122fec4918c9d123d3a1654a8788929336bc0e68949047e006c7ce8d510bb629fc7428cc89b9f122455788f71252301c25f4ce380fa00cc11f8dce929307346d7807d1f4e3ebc7d68ce30bb625227d6c7e118e61fa27cdcf9b09ae3eb463989289f5f1e0463987889f5b241454a89009f4f07347ce8daf00fa122411f817f18fe288c0098f8f09ae1fb27cec027005a1d927cdc4891f1f1b5c7d84daf839a36bc46f8f9b039a1df40e6848911b2006c7ce4daf839a3e3c6d788ee9f1f36bc0e684df1f363ebc00d85fd03ce3afa6d7c07f09be3e6c00d81cd091200cc6378d511f1e25d46d784891f593e6e7cd81cd09123e9c4ee88da9f4f3e6c7d381cd091227744754fb38ba215660bf855914453eae0f385fc9f4f07342448fab1f4d3ec655789049f5712244ee81cd09be1c540068faa9f5f36bc48b4fad955e24a27d5c5fd03ce3ea622e89029f4f137c6d786d712013e9654a891e9f470b540f585d29f3b01fc6738f8f11ce2b3c6bf4f9b839a3e744778f9d1f36073446c81cd0fbe137c7d18daf039a23ca7d1c07f199a25d27cecf9b039a375c00d807f1f3a1f743be817d19ca176c5fb88e09f3b3e747d0c4590fcd3e7601984df003635446204f9b839a3e747cd88eb08ce34b446c4f9f88ae23fa7cec1cd091201fc46f88fd09be1b5a7cdc1cd1f36003400986e49f3707347cd8489157235fc2338d2c9f37236c3f0878109be3394620c5d10bb631027ccc4611f2f116c4db4f918066172a779c4611cf3116c42b4db188c2094622d8976840f137c103825103a52be623089ba8a77118457c41cd839a14ec4a78ef292eb176c2e8817f141a2b5c504453b839a14ec2308489003601fc6388f8f1f2a1eba0e6c1cd0a76006c73c8db108c23e4403e894f12e93e460b280270b02176c71b8cc912ea25e41f4858a9b6339e429d84610912006c013807f18de3e3c6a885db02ca33246d84e798a763e444a784610e7e052473c8daf13713e4629d84890036009c03f8c6f1f1e35442ed8461155e3e427cac489155d3e460b28e371b5e272a4ddc45f13752be622d89c4839b122429d801b08c2073457c8f909f27116c3ff4f918ffa34344eb880d159e202a78dc45b0f853b6e22d879c95f30734230848915f21e6403e8eda95f314ec23081cd00362be478d807d0e693b6e76d8aaf0f5d36c6557897c839b118405381cd08c236c43d383e90c923e126d8caf90e7e0fa43248f8695f305245434a3d80360c6c57c8e3693ef3e446d841cd89be00cc230853b003627dc0a48d510b92) (ReplayFast.packedGroup 6 0x18743ee882b118a23a400886fb10fe3c5447386e911c60c5c0c28ad30c8218f42d085810c9e014404d809d19111ba646c8e0907b21a046c0461d8c3a3764374879d006e1f344008701170e0f44122857b0c3634cc24a87fe8f3b3cc41e882450df61dc46a288488df709146e0461d8c3a390423087fd12fa25fc3cc81851b522e4c6db46e98f3a1ba400886fa8f3b002400587cc8c3b18746f98e0907b21a044bd462985c60c240b8879d0c521ffa4ddc03500fe26ea5aac03b02b5107618b841c960b0dfc2034a5787da2b2c5dc45f19cc629b2247c3cd006a08fc24785f116aa3382310c07b0c4126661e383cd1bb2095456d498b94d616045088f7c914f119425145578aae09e2103c98b08b225ca069c20701a6010c45383ed17422ee41bf8ba5155e26645658b05006e2ec40a4846114ae302c14e885897632e945a6c4611f0d2c165dc8ba107720f5c53e8ba513292b2e047867294fb119c1ca8d8894eb052452bc17f062629d22e4c1490102172251ec03713b3052460545c99bf616042e485d10bb617ac52b8a3d025206ec0ad48a7808626644d584611f2e02040a4800d114e00dc2c085d11a96213c22f87ad180e1eaa427c00d006e16042ed85d10292059442789d902b5229e0a4800d0f4a39c445389ae935711847c5499988c2081c53e8149001a26ac3cc8e71133225e24d5c62d03ce26aa53ec2070e6a18b40f38f8694db04045d84a3d8256054c6f849f7874e2b724fac31302fe29f24ecc1bb0271213e0b287c78b022cc42e48df9025e04aa2cfc45f0f8d0b462c08fb2840f118410382d11bb2167c03e89d904a1167e00d80430b3e00d43a7845b109d276611d89ab88b6200a427c29d1381167e2cf807d12e608ec3eb459f803600cc2c085db0f4a059471b859e8e9700d400d831312ea183451b8a0f07f20baa36bc37f1d15156600d83130e96352a29fc07d060716046a442d181a614fc10382a308ce137471f839b089a37644d5803505a20c0c2308559001a05242c085d11a960a74749430380fa01dc4258221109d0b4629f820709ba11346ec8461053a0c0a151c46718520a8c1684207840e3e6229fcdd90a7e118439d86d7053a268a36bc149001a30e44d0453f9d32081e1038dd9135600d41e686d700361a0c7c6845b06fe276423088030a7e27124ecc07f006a31bc30d89d9136f116c23089c08daf26ac1038dd908b626dc700848508b6134436b8a6c936f116c23089a108ce344c2c28d091381048e2aa8515024526ae02187bb88b637ba30ec46112f1081e6ec82071332118439a8f7f12f1172e42b850184422172259c385070e2172103c0431bb211843ec8501040e006c0068a9b0e75081e26f83cd0a5e00cc03f8af308b60c3c54d89a11f1a271467d82071c7a12ca280c4df0a02006c00683030e9a14cc2acc74104421d1a280c4df006601fc6a8845b0ba215644e04303806639e42e581ef88b62702069c0d31585056607b861c81a705f401787bb0086034c6ec851b02b227d40f783151a4a10740f984610ee61ebc1818d590f4d0c0e0be802f010227da0f7c04301a637643dd815913ea07bc23087a70f462e841cd87af04421ea20f7c0810a02059c248415982fa00bc00987bb01a6376428d8f8302ca020403c89ab02b217542ed8a71142228dc6cb8461136e0c546e38a091a76014418181ef07a526de4db8ba1147a0e6c226885c947b21441cf89a6936f26f442a899f18060c3c5a689b693571eec03c808102ca010c0698dd908c226ac4298ba1053a11341bf89af147a26724fac4610f49266622d8c0713311eee3dd8db09333117c4cc497b88be25ea3ddc7bb13ea3e240698a99965237624fac0d31bb22b340f584df0a3627d418a8031002605f4620841d14fa2a6404e8f2493eb034c4fa845b153629b623089a093eb37646f5825514da116c36889f494db2b340f582550a361b445368a9d88b6117c4fc4a6d80620c5c6af807b083920462328b048f77010c408804301a637643dd8f32944f020c07147bb80862b340f58da702ca1eea10bc467042d27661898a3293ab2a7437349bb8ada186c51949a5862e2b2a453cc070fad1d3e1898b028e0301f403b87cc81a7034c561423b8c92101c36881e704751bfe3248e51080d034e37f80d30086276403e8f330086229c4ec86ff0e9e1c024a4c46113611d3e060810d053a052415e812d034206744d2817d0636289c06486868e9729b4660470181a6252237fc9d9114e010c03b86ff02921c043a5829d09ba0bdc6d98e6e8e9700b40098187062e1d2c5e9470189ba01dc380829d13aa36cc4344701829201dc00984dd137636cc61c88668dff01dc26e86ff053a1c0237fc0770dfd1d2e2e885a1146e01440658c2c8e031d3c6d987008dff137437f80d1862e034237fc74b1b661bfa4ecc9e5114e347c0a489d8932f25e422c89969a3f347c39a84590e6d347e26e802d00263e9a42dc45f10b5345e5358a1103e63d4468b49e580fa00b400989e48b3f0a744d740d3862a0346016801302fa034c2cf8a2301a22bca1ebc4dd07ad310e1898c4312e92c1628a8279160a141a62fcf7b1881260e1108982988728dc51940d382fa034c53880510192032c54140d38baa184c0698a7e9833119462f4c1588c226ca091cc150a0e0dfc0914adf88be27aa4fac45f13e9))) (q (q (ReplayFast.packedGroup 6 0x88447b42cf842e1f9c4788d010c360f5c70487871c6a247a10bc03705c6116c10b8dd9047e0b3c0088d2308c2275c4e08321980e270a167c4670dda2b040058c990bd6205c5ce829d10320e6c6da8bdf0aae0cea10bc46108be2e944e140ab80921134055821700ee325210bc321042e3762055c049089a325459b80490156085c6ec866f059e11643f884ad127d0b3e4ae8d230fe5085e6f582ce815701242268c95166e01241988dd90cde1b8c10b80ab0dd11b8e11f8037089a1b8c2bd89d70bae25946a387f6866301246e48331180e1bec055c22101551bee4b087f9095a259a198ce95006e07d41108d4d0662257a374c9430d9311644b0468f88b21fc2337c0490ccf119c5ba43c398e60f0a147c465051d18f626a8e5a835b15540d6452d88ca14b2286c2b71ba108a6114850c88230d34208461d83522f622fcc07b1521169e6528bd08abf01dc66e436f88ce0dba1e0c3c11c21144e2138de88a0711cc64340b39bc602ca1d5c3610755098e2398cea835b11ac0d64117822e098a25bc077171d12d603e8d48895b00bc5ca449780663ab223ec4d30c820f6671f81db871a29f2089c1db02250de62c18940864301e464a42cf9266116449a42cb80160cc2164c45f13a108de22d89c683cb01e478441c388ce125a089c5eb03850216230807188b624f2024c04900e2021459b409b862e026c6d68a60810b0b8c02484e11b6601c40428dd908c220fc4a286fb0fe1021602484e108ce021471f40ab88c224f2042c049015613841c680851c520c82042c04905c6119c089804901560b8c1ca833b07360e342708467010902ae0f280ab172107962338c1f19260b2c1e083e307b237fa055c395071a0b8c2708db305ba1e72038cf1508ea39ac2818a49071a13840388379046602ac16481e5095a2e120f2c2c908ea07942548aac83cb08dc25a40ab88ea0b3c0558477155a12ac0a040ab88ea2c3c25b407188ea29241ca82e300e20cec089847514920e3478a84e1010901c61718f1508ea39ac5248395071a0b3c16e80ab056601c4089c48b17d901c627082331cd6080c0fc8e6d01ea01c2061c45d10e5026e6448c2b1b510216119849680e314340a086c908f9012e0f28c7a809300dc171809b00960e740248439061e01c46ec825b1caa11e41db839d18aa114c78a85a508ea11dc04281931c0e044c2af8a6f158a12d2042c39d047e01f423a8bdf0872253470b8a6f01623cf40f5808b010a180409480c288f301f45778be90c2e043e0ba8a451a3101c6038810f073a18f421c410f85c611d41ce8439061e2f7c78a8e1706763cf408180b1010a039c11c8119021e0ede47c81bf88b2249208ccb470fcd043e05284591246298448f40a591e6298447b4071873a11d43338f1508720c3c5ef82e30c7a385c19d8f3d020602c404280e7047201c4230880f0e921ec473d89c680e3118422f880b139229844e740498096026c0388dd900fa0e7423385fb0cce0c3c02487db11ae1c3c1e880091d69012602487fb12da3b9c3994049847e01f401b83d115de2fa475a86170ae6291406e8a4700921fda038c04b05c601c46d984d9073a119c5ef85fb1c2e0cec79e810314de02c4115808504320a0c0734071873a119c2fd83930c39012e04d85f91bb2012c23a810f00fa096c0528071107a1f243fe8eea80e311d403e80710fde343c7754071847e01f401b82e3002234046e0843b1a4603e4756861b11362db45c080710cde011c06bc925181e23e2052c475021e02944b4847500fa2d4477540a584b602943748800814b08fc03e803700223b7c07c8a6b1d5a17ac06b85a702ea06040bb8b9d023239dc61a81eb0c6606fc052837f076e075c2d2851308f21a3a374c4750df63db479c404b813617e46ec823f00961f6c46b8dc11051012e371823f00fa00dc2bd85b10dd2211c3e583d100960372374c03700fa16042ed8d0312c61bec3f945f9813617e459b8f1508ea1ba45c180790dde21125c1c83d10761f24120831714c1211601b856d1dd6186c3f788f91c6a1e3a374c6e90dde1f243fec0090ded1bbe0088d0e8dd332c437786e9106d1bbe658847500f23bac49586e99c122e0421e879c8bf3026c37486ef0bf22d44008800b1e7117e63fe896919623c5412085f909a6190462a839505660b744228b908bf311d41208cb11e2a146424b879d072a17e4422c30f08c2217453087ce8f3b1e7415945198a322e0c0a78e328ffb126478a8475006e0b8c03c85811dd617ac3fa87fc9003118440746ef908a1bbc3ff8e8d1001211642286ef8dde2d4623086f196a21bf2377c01100161bbc70486410de121163ff884492d3118442f4845872a20043cec3d90f3920067048e6e8fff3c5423a803700f216042f58eeb0ffa1904704846113991ff60e181db0f9b11844e841c380f2070c22f846103ea273a374c09b0dd2119c3fe8e3f0dc613643e647fd873639f43e6801108c21fc23fac48b1ead1f3601b8c9500f21f343fd8b9512c51f36120803700f23cb46a181f50ff11ba604d84670f9a38fc26986e88f9b0e6c3e6884512d21fd44b38079002236fa3e6c395071a2e0415983d90d021ba23cec0f3050d1ba6230845f128119061ec86808137026c1ce864108ce199c472464181360e74233866712f518f61ce8cb10c3b3a34190409b806e) (ReplayFast.packedGroup 6 0xe740588d85183d07460168348822b13840868c8d15fe0fac50d8114813307dc09684e1030e153c52784ff0b9a0dfc32e8c93183e0f1c294823903a2022c0ce867d01321a22143c233166e01244018a49071a0e5418e84af05661504340423388c201244018655073608cc639812d033a0244086841908ce3d0c2708ea91de60a1c4568f9113950a1e00981f70b7a17442e7864f005e160403b88af115632242a7809d0d1108ce230833081230e6c2338f4318e613841f588a105de32fc649838d072a0a1c706834f012207241198517039e093c10f43318092200c1cd84671e8619541e183311de50f0e024880318e6106427082ef033a3aa449f89451286153c49e817102ce1a621cdc65508ce0e6c6328c1f07aa0f0c6de8bbd108d0c7618e82dd18390cc60088c7306623aa44a28893005a2102198c3311bb510de53782451cad10666bc8d9d0ab50d2603b81f71abd0cee0be884085db11744a9404985da31cc02487f100920bb417acc730f750bb617a873705da0bd419d8419086e20aa044c34908a20222176c2f5132e004404b82f50676253c20c88e910962314176887f005a169e0c2884088330bd46d842ed9e220bb219dc2f50092081a17ac33b05ea3a8a19dc2f51c82012419d890d1252106421b8836811302245bc4419809224344a78819125502261ef839d182202241b242ed87d62284177845305da31ac1938418867726dc17ac2f502322b0c17ace410b4e202c19d894f10e60edc17a843710750bd60c381f31ab617342e7863b0c9e2b4c644830f06fe0b34169844f08a22de417a836507be3832439c873086e20a2439c47506923a1219dc80b009220c4233833a9017202c03c8011129e1fdc1db480b80921fc22d3c5a710163bcc21bc46706910cee1ce8bdf0bf60cec70b84368b4f169c0c3802f1a49169e042889510e611d47798349873a3d045ef8bd50bf6114c19385a707d60d242a0489590e6012444a889a886f3cf421b8afc912b012423a87fa90e721cc0424419850e106444a82b3071a0d8a44dc461127521ce43987f910f50bbe45083eb18aa2ab41b3839505de383460e487b88c208da439c0971c82012426e894f18aa0dfc1ca88731bb22ee41f6808f050d21ce31981f51829219e1228d209097061c425887f07d63194473854f09fe155c42dc37f09a60da2425c18700ee212c47381f71ac1212e63283c71551211e16e8540902f01f440b484587d61922420c077048a288a40cc079048200bc3fe4817847e3e6a405c4610092119c3eb480380921fc402487ba8ffb00446e647fb88c21f5e4298f490fad1fe603c80110fef09047cd47f191da1fae22c890a8fcf20c406988408f97214c22c88668f3b08ec7bc46cf87a21772337cc1b196618da2a6c22111e1113622c8786883b17ec1878aec84970e7420340d18ba2364a024c0490496034c068844d0092092c06980d1083a1f746f58dd90d9e1fa426e8f90883b012412580d301a21074226c44d0f91107602486cf0496034c0688f710fd10346367804904961534337841d049637ac02480d11bb119be069844d106d1536024824b083a37ac6ec801300ee3b7c26e8c40883b00c402480130d9e092c06984dd083a11c41cd8dc91ed23764337882b106e31dc03e8317030e357c321854c8cdf37246ec80310026034c03b80f90af62a5c3ce88e30cde23ca3cec03100260c5c68d466f9b92376403b80d303e21e7220ec0490496034c3e588d911ee012412586cf0f9619bc06984dd0a3607cc4f28dd907da286c20e88368cdf034c01888d90cde23ca3e5c0490496034c3e584dd05c636cc76147cb80921b3c12580d300621f2c473866f12511f2e0fb81e50f3b00c422c8d5f123d1b3e333824b895e3de4125452d8a7631d2206c4e10c921b3c76a840c8a4b122c22a424b8a4a12bc2968525095e0b8c238839b049609e239bcdb10fb9149629286fb9b621bb6470845911b11b8e01587648a4b1494366cac30231149623385248cdf061c6924525895e14940248f490cde1b34767883c8d9b00c4024817d1a4919be41d8269126114962578f490062012422d85250026345c03c8ecf10e114967a4866f0a4a21ea337cf491a1601e46fe46298b3a118442d459d90721174416455792f62392297cf890fd514067828848849713641cd845514e62f7c125443f888a10fc1c682de895f3bdc21a880311e110d622e846112410f160c2859c86930f1460840478bea0c145fb804700810b3e22c897c8593272c22c89fa849710d4257833a842f0b2447c409b813606141bf8c9f195d070e1208c0c8157251457a8d4280db0c046994049809202ac78a806d0386085c2268500842f116403641c380da085c0e18f1500ee376422c8deb044225f2036c2170386137462a83951e2a32c422684670d9a01b4425824b046639ac55881f90a5e0f5c1a4406d80ee37646f582ab12ee1cdc03686288387137462a83951e2a01f46ec8cb1089a2e943ce85190385085e2268217059e1b342ab8217059e1b3423384590fbe19bc46c46cd889a119c3f388350cde2382167c2cf08b6085c2338461100e25dc337cdeb1bb20cc65248e6b06fe07ac3194217889a085c1988e848aaf11644164331842e0b3e2268ef2842f119c01b82170dde15f452282cf1bb208fc3668496859f085c6e482cf08b2)) (q (ReplayFast.packedGroup 6 0xb7c7468dd9061e11d47a4823308ba118423c892e81eb0b8c02b80f5049713846d9421f8496015a0edc07d1e4103d6119804900ae39041ce8b1508ce0e4c7a485fb1a2a0c3c7468dd90aae03d44a2893f15da250a07ac05708ce3d241c985570092015c1ce85fb1a2a3a346ec830f1e9208cc23c821680af3904024805709c2119c71f81db072a10fc1eb82ad066a03d410f41e187a2091433241cf83c2073a070c0931cc6038425d42ad888e13840248e291735087e223805709c20124714837b1692103c10f8ccb03a633e474d825900aa0a7c03a421f877e02b404a81df043e0a7c145807500a903d675d80bf040603d4151c4671d7607e4114825d031639da11ac18b0c3a39da10ec8f311f23c64416421b97da12ba08acd5711d9030e22e84610f1502ae3bf802b11d9015e37d8057015637f204ccf0113a5015e1ea80ab0f96012404c80570156199c2338349006e07cc08a821b08b221c406188228437090411f8826822b00dc5b9882110be030e1e880c28157015c04c83d508ce02ac3bc8235095d02ae0248b1506fe0cd41c6405780ae1ba402b80ab1929030e03e8335154e33840ba8b52815702641ea846700ae01e40fa8b750156255c39486350bd61e542c040ab83ea119c0558235055a00dc03c80c31a86002c387845b0e55030e03c87330596235a055c03700f234ac5ce85eb0bce28dc0558ac10e661c2417f872a815700dc4498945127a0f4424a8d32813302646fe809901560f5423381f10186045411a821a822b04546b588bc81870f5406989111ee20b2204cc0ab07aa119c0f982a30676087411a809905da05fc061885885db099443c885e84cb00dc1208cf5175a2a9a10ec04908ce02ac151833b05a60f540f98057043a01143bc825b05da0e6c4128877109a08fc5be85b308b2117435685eb0bce05ec2a885990cba09941e8886884cb338407f80db04ca149a1cdc1f318fe209c120854f0d590cee233833b069308d4314433b87aa0cec4348c7f11650cee176833b044221b219dcc7f1c890bb642c8c7f10410a8e05581f307aa119c00b82a3046a0bb410dc21b067611744f98d0513d50cee4da8d05135d086e00b80791ee2350c10d845d14090a8e05583d505460cec230839b069222a21cdc3d505461fd219dc77916e6316a151c0ab01a60f541518ea10ef23dba176c04900f22e845dc833b06fe076c20a823917ea2e7407b8b5c8157015c3748057192a0f54233805704660e6c11a80ab05da119c11a81f508ba0ab603c896d055a1cba1cdc46700ae08cc16981f507aa0874695825b0d5a0e6c1e143d5809210fc233832b13ba366c5c88453072a3a9a1e1c9510a9e255a1cdcd2b173a17ac03c803715821cb42a7873285a735e42b482d2871b07c400b80791a4a15f40ba85a916c2017217fc2ff1a650d266ec8a1919c90cee1f68e2b1771086e4d78d43139902ae03c893b0e4a002c05541159432341446141138a9e309202bc0491a52015c4cb80570226365442c41138436015c23a80790692044c060811505560cec0fa89ed0ec23d64503433b80f20cec3aa89ef0c6a17ac56080290f790cee03c84750676002c77587ff12550cee230871c855701e44d787431eb22732089c21b0556044c45e8a030ec2002c4eb89288227086c089807911661d5411f80331582372a089c079006e0cec110875913f2247c56081128693086c02b8475046a0aac1648475046a01e40fa82a3067622cc4f787550066120c31a433b80f211d4230892b1eb21c72151c2a300910aae03c89af139622ac01b823f173a17ac5608742843732c423a82ab0091041610d810501d50cc60148ac085df01e422e8461121e1c7c7ac892e846b11f4024405780ae0bbc11a849909163d5c25742ef88ea0124282845305dd0ab60058d4280af015c6ec42ab8656141418e867f08a63a9211ac057093204560248cb1055637645d083ed17720a8c0ed8519082a03a4126814f1a5d015e02b82330182096c08a85011bfa11d414382350ff620c211ac2351ca90a1e77d885e846b08fc01984990a9e11e41e8830f1ade10e460e849d1af211dc35a423380920a8c2574057818211d4024832b0a0a366c229838d072a015c2238ea4822b04541198e9f00ee11d411a846112621c847ac8910846b11d44e989b31eda1d1a119c1150466030412d8499046a081c2ab846109a619241be88e90efa314c21882450a9e0c045ff86ae846b03045b988d912fe25cc78b879907a205942948bd70c9508ce08a8077047e07d40e385eb146e00cc119846115821c5c391806d0db108ce03b823f03ea071c2f580330c021604005871302ca1b720e8c1750a2230d208ac4dd08ea01241eb83d881a3153c15640bf846a02fa04cc8530123117422c89e6811305d468c4049809204645618049900601240488049100608cc14380890132034408a81d110060e6c02441d1907610dc44740d1802631cc068888b005a0cea068c4e107363e4444740998112200c1438043046631cc02484e1125624c47108c65107a0fac7c888908113200c02480910092200c639811504660a1c0e8809901123a1204cc04309ea10640098099111600b403b858101a107461438803008608cc024811509c207441f58a1b01d620f411c8da483a308cc4018287008631cc4958049022a138444881d1107a) (ReplayFast.packedGroup 6 0x351c297451f9982117438481eb1a0e234c297817f0a3d1cce11c86d08b43000c0028ed9058e1d841048ecb1a0e14bc18d81850a3e1c8c390838515d1147e0018cc10c122a5c5f2806101850b1e3bf871311f21f7c030831b030a013c3aa85a109b63b2c62088c683370a2c0018083020207ec76c82bd03360c3c196851f067a15d40f58709058e330439947098c16183c3278a770972233446b84e511a9147e55f820d0a3d0a2e041828b0e111cbe38786e50c7a392a384c6550e121cbc3ca831b005e3e6c2bb86070ec208e416b838519021c823cac7db0eca0f7426a852e8e5f1c2432a82091d96341c297831b005e15dc303876105ae1cba384c6550efe1c4c3ef802906360614379428b8516020a2bac10116ca2b7219ec8c711f205fc3aa428b83f63b1c19e819b061e1c24014877b02fe1b6416b8a8508ba07ac5468c5d0f15066e080805d162e06ac0cd824f051615d219ecec711de231c3bf802907ba15b422984db0e5a276a041c33d0105135e00280030ec20204388877d09ae1f723b0c7190f0a1f9426bc2d700c20c6c0c28c44867b0cf417f44319b0e050219ecdd701023c2217fcb2511dd020e17f808309ae0cf40218b36867b0cf4187843089af312419e83450863195405882d7176e0fbe0178fa0868b0c6c7d0433d8caa1d82081c17f0482135a058c7230dca1fdc38840838caa0af42188c4919ae0fbc1a2833d020610bc0728083016110c63b084310e221df43ee82d700520c6c5db443188620c6c01787f7176e0b5c39144318fde10c43b285db005214023b0c8d911f21fdc3ef473783d63b5a17fc2ff00521cda3aac72d15d223da39bc44d0efd1cce38c872f870a1c82396c8ef070a23da17fc2ff095d1cae22e871285ff0bfc007872989fa1c4a17fc2ff0e130c3c303837f1bca020c05e8e270ce50bfe0808c4900ba2c5c0ba8baf14460d4411c8e6101c6114c047808d05fd10b62168f1d00b91bee1a88e3b162d1bc61e386a68dd30f3403f800f006e388c73a8a430ae6176c5aa46a7873e3a0a28ec3131a76184c5088e051b5a12e2219c3ab076210cc07244039cb2147420186a68d9f11a473646b583d611a473546af81ee0dfc57146ad862630c41e688d51886381426f81fc8d33091430c468988d2105a340c2890fdd19fe18d818515d119f600a80190f91199e00a801b0fb5195600a800f0dc9187639082410a9e18622fdcddd028916f60f58e428b6705d42f581c70b5307ac55d457f847e0f34702456980521e0a2adce750a31154638b8f550e4115060148a7b09fd14d610a8adc8a33176c280c2410a020572289c78f0db21dd4007807d0a2300cc24b85018afa05d45228ddd157513fe0148cec88631d9421886e489e739d466a44e5870a322226bc029144512ee0148774897305fc504445788ae233a0c3c01b0636061c5744483801e006437b447d80ee2c7a23cc4e11e26190c18d8f76887f006c66f4437863632e2218c0291ce910762a78a8e83fb24c4122888e839f07f40e7441b878e037220ac92d1c4220e2207c31b005a2eda1f3c1eb1a0d0f7601482d087b3135416843d78fde153c3f643d5967e233a1e1c4e1073e14d41b443c187962c721dfc6eb00221bc21cec16516fd0b2e230839501a608ac04082cb0e8e274c00683cb08ce2c7401587ae85970e54069822b01020b2c00680371a2d0b2e0f980810e920f2c01b82cb04ca2b243758d310e850e6e018800916390e56230810500e10c8e187805f162d0416230810486432b6c08083a3064504167c5810508be116c190822b01020e546948806872b119c59189c6820b116c4e0853b1f16041422d822b138e02041208364820b08ac22f8081037229e46ec803708b6270c3d48ab907262b0c08285db1582172c27c810105da062c0c881b3849a097407880e2820b059401b8467009236dc0ad8175047239dc3188c3503662f1408283e707ba379c68a8a890759041656d8104872706140048df8871b0b7453643658796153c5f18c7d0c310d2676e813a8677002476f432387e2103c07142ff883613ca176cd871ced0b360248f988597004c2bf8d9685930f2c57542b9857a11747c784d71a6d02262ed85eb011233d2156c3cb1ec5092e0088d011dc2001c30d85db0b2e011a119cd09121908ae024822b0092353a115cf9711dd087e15c8a4281eb045c06e405791de01246eb4055907e034c416404980ae0e7402480550656366c25c82cd08a20f041b2405588ce087c02a809100aa015c04b87d711d9015602b82e3049608ac02a821f1afd015602480571c8208cc115821f01ea04b402a839d162a117416488bb117e0ab446042c98456118422e821f0466012402b8e41073a2c54493892d125e119c20e422b845603d409680550466012402b8e41073a2c544be897f12f21b3c44e42ad83e60992115c0f5025a015410f80f50466015c7208dd9042e119c01a807d07a2090c2fd830f05d6185c522865f03b6297c29384e5139d015602480571c820e740808de515ba08ac10c829f0516017402a832300e909960bf826481eb0b8c1198057073a012407a8c93183e144c5e4810115f903d607a821f055a08cc02480571c820e7458a845d12da24dc4b5896508ce0e4c5ef85fb1c1e0c3c7468aed11310ab602b839d08ea29247a48d7f0092015c1ce84390666))))) (q (q (q (ReplayFast.packedGroup 6 0x84e00a831b0c0d02d62b6860f070a331415b8b2080bf017c5b34083843e285a02fc05f062600dc0418483016a084c6ec89bb0e3220cc03b8e80842700dc1098483062608cc38c8ae10ded08ce01b83131d020b5c6608dab0c120c0430a8d3b0f0a01ec22e83cb054220f2109c19b1d021c640aa86f6816b00dc18988ef15c220b2041c05f010602d46ec82131bb208cc13187190e1e1ab426d8c4284c70b8c6ec803706263a04660807f0c121834466861512ea156469d84df0b1108ce01b82330e321c442bf870e8427098c16c8313001e26ec1094263806e0c4c11987190e220f34618823f0e42333c54142338626003c74089bb00fa237a05ac08300be02d41318233058a1cba163c31302050b1605a82630caa00dc16b8dab06021e141898cc10c12185469d80370caa0b5c6d5830108ba0f2c15088d7125e18f43f742a1951a18b2119c05f010602d4119426385c608cc281863f04c61c642a8872284c70c4c66086090c2a18ec69d8263123a1f946d4891a84c711741e58cbb125d08ce32a831304661c643888081020508ce01b84d71d0102d618982331d8e02d413186090b9a283c660837f0e1e159c56e42638bae185469d83c715b608e412a8f2b02fe23341e588d6816b3b1c01b8313016a1c64388870f010205fc5ed872108ca14aa119c1fb016a13f2081c037176e0ad452040b5806e003c74082d71b560c043c280810ef9020e02f831311de1c4c007808313763762041c05f01061f7c0c2848d11e1020e389800f006e020c46380b5118e23bc081868d190223e411c83cb1c09040e477803706260cf43968999146102d60bf88ef006e0c4c46c82ff17b629ac45388f681070404389800f062607ec17f860706fe3ae4396405f810602d4119805f12121c5c3bc82631061017e24181030e3220cc44382d7006601dc20785ff176e29ac3f2838b061e15bc48d805f119a010c433891c80bf11cc28188df092e05d402c814100be311a131c2d71455040e24182a104c60b1416b8103006628ac414807f06320b1a081c2d7103e21f41c3845d02fe040a131c4830a06098c162c6f70e0e00cc0aa426385ae098c019807f058d0a8624182a105a200cc18f82c485a3207c43f811f10f90a8618f848305a21c44150870685a30c7c16b826300660b1c225855a84c70b5c40f84bb145508ce4768881090620b401988ef070e01ec63885f913b60f3c24488f8816b020c05a88ed12121c5c6ec8779001e0b5c03f8d510bfe29ac2ed837f070a15bc488845d04c6243c46584cf04660b4446e431989b60b42118c07f010221fa05ac0b51ad1084e1048d071d7d04fe1bf820915c63acc08480b90046051c613813f028608c42288ccb04b902d605a807f1e8d040e2e983e7111902d60818213016a1c1c01982d91d8e1c3c6a8804302fe176c5f8872285b3117465d871e816b040c109800f05ae0b640e785ff06fe0e1422e8319157e083404380b4863323541ec892c85b33b2c16c838508ba32ec49642d985ae003c22e85ff006632ec4464213842613f2150c23f0066354424b85eb02ea05fc0e385a90e1d084e007821306fe0e1415082c5006621f443f888f008605fc4488d6508ba292c44681eb1cb90b162bd85d7058a21fc4628043194e23a2162c57b0bae359c021817f1a1222446b28a228543084c1c2837f05ae003c0e78a6b0ade1174131821d11cd098e10a8ca304c508762bd85d7125a1404067893084270b5c00785ff039f00cc25d41038e262204007803318e235442ed85eb0206084c0e788c68427010c65388f8839f082476584691d761cb42298bfa8207003c46c8497047e34240ba81c70b52231a041c08311da242438b82d7039e1f8c08188310ad228aa0e7c31b005e2ff42bb86090102175c46e8d470e660242081c08311da1c5c16b800f1212040c16281cf08ba020448788dd03f6079c6838e5f0c5a07ac38441cf8e2e0b5c00781ce820704041bf838502062b7448888cb03d6084c0bf8a85061e2d8a0e7c5690bfd040e1bf83851d722442041c083020635a403d8e84820735a40818ed9043a0b64761838708ba0a84391870f0e3e3c640bf84d50e4211945678515039e19b47d18c8485433b6416c8ec3070e117416b8a6314560dac014878f0ef61e2c5468f1905421e3216dc1e70c510b662818ec309fa0e1c22e848305ae17fc59580290c16193c3c7878d0f16341c0f584e4843b040c76c8483105a0e1c16c88c7043a23dc26d83dd0efd0b6647c882d0906140c47b83870e261b1c365877f005239d45158ae10bf22c8432882db05b20c641fe84fb09c6161a081c10303370c7c46f80791065040e0cd85a10206237c46688330086341448e41038206010c6b347558e221c8c3878d050ded040e241875505ae040c415877d005228aa081c103023e28ac014877a820720a43b781031079168624185a111be1c643c282d7005239d45db85db061e3124280891c8b43120c3aa82d70b4231241878bb70052033c06147558db21bdc01481548b430b5c2ad80290899156e515857b105620f428fc5d70a010d1612080d0858f28ac68885fe8337120c4778713105a0e1c0cd848913b615b4145c0290efd066e41688d911f23414463877f0052156a041c0830516066c00280031db20b1c2d083450e5e330430485d70a3e2afc64081e70472) (q (ReplayFast.packedGroup 6 0x77e46c831305c623e410e88c703be37642878aed11ed087612082651c0a07cc0f2c3c70d4e23da0efc8d911f2090451488f70a9e18641e381c995b619cc13a826b04ae11446c740638516018c3f5417980320e2c57440b182d6242a031c063043a0a2c02f80b10392253c0bc8ef10cfa3b0c78585a71f4105e644887ef1c8e20f2058c063043a0a2c02f81e502f20be4129867d129e077c1e380b084a701dc03c887e8163094c6b28ef1016216042bd8f9b05ae17ac2d887dd0fa217fc679863483bf05e44a782531aca19f4741837f1da63c2c38081de85f319f4415881f102e1f220f2c21d00be0a2c03181790cfa13f40bc894f04a6359426b82f90fb905e633e83eb129e06fc0bc8e8306fe3b0c0f281df81620b5c1f785fe82f30d3c0bc81df00f2239a0bcc17907160d143ee434f907605e43e442d9997e30f4649421d80be0a2c031821d05b213841a78e69072e3c2c7c88d66872f120c270881f10523eac2ce434f929e0d3c2418ec3072e0f1c1ec888f0e4200cc03b884105ae2edc0ba830f08590f662a78f0b00ee09146388afa872f253c1a78ec309060af465f8c930ac60ee41d88f0b0a1200cc420817500b90d3e24184e1107a1c8c44882d700663e4403b85ff11ae0e2c734893085b30fac6498cbf07720d3c27082bd09ea103a10ec05f00c60a2c16c821c86330e2c1a2421d929e120c10e8711105623a443f82d71aca00cc6908077108217fc5db88c502ea0dfc1c5830f11ce017474184cd07be044210ec483129e10546b282f90632136441d807904390c664a7841509060c641e383d91a0a01e46b38f0b00661aac28c421d872e223c019845d04390f6624186f7103e0b5c019807d092e31c45db849f15f50c664a7841509060da41bf83191a0a01e422c8d670a22222218cc4830dee207c16b803300fa17fa17cc4830a9e106c1e3831908a6134c1ec82f888372ed4294881f0cc601f46384415890620f4391889100f20b5c0198497047e15ec5db85ff02ea16c4187837f0716017449880f708363a0a207c3eb06ce0da41dc83b1085e19aa16cc2d900bd0ff61be84ae872f20ec68288d4869f14b41cb84af07d63c4432085151d8a0acc179834d069d0f661878cfd0c510f0e1b38369011e0ddc219431986d20dfc0688ec284eb2b2c1b3425391d222443f78015102d05e60bc84d683bf239c3f680150fed05e61208f0882db05a414c40fd96160da2031c097051605e438b800f05ae077c3f1831b005e06142bb8af7153e33043048a970bae18ec027815d094a018403180c904be09d421280fd0b7e177c0b641df851605e402f83191196077c46e879d0121077e0bf8717001e125c6ec825303be244429880908633017c367828b02f2017c46e8717001e1e0c01483191bb208fc03e84970b0216ca18cc717145224440ef825394ae244a0efc2410a9e02443248407078e0dfc2948f7504a505e6145805f02f20f0c0ef83d906321384021848907d230bc29e87db06fe15245bd8ed28633017c0ef83d90392073c04b83fd1ace0c640bf815d0baa284425c81eb1a0e103c23c852e881f117420a43fd91ae1fbc31e8d5483930fac64981c906fe08e47698fa087b31384736820919523c4408680af011638940c341df929e13841ec84bb030e077c18c8d6702fe05742ea8a11097207ac61184c11996021c56c4319847209143688d8283bf3b1c27088d70e4622442fe89750126183436b8c1e830f13841048ca90982332c0ef8abd04b105e6145805f0632103c763818707fa05e4388877d10fe1f744628061194e0c6c0c28b4e82f30ff428d81cf02f10ff61fe88e9008623121fecec707fa010c43e88170fb5061e20783eb129e1a9c22588e711d21f74462818710b61392225c44b0482192427184be889719246aa440f929e12ec16881790e2223a443f88c5194e1754510840f1d1505e676383fd1aca05e403e844b111e11741cf8f4a82f315b42c08a230cc6176c2f5817f030605e422e852302b618d40e286c10ef605a41118ab687fb235c6718890863312341f7848d09f61954514894f06320ff427ec8e7111e205c3f644fb87d6253c51486491aaa12fc272c4e30482155a271c52f09af0c6c530448d891a12ee16881ce891b12ec51482d11aca0ff4473888f00fa123225dc94f05a20c62246c4fd001e288c0ba845d191e08721fecd6507fa112c03e8f088897153c3838f4d04a6182422e865d111a367c29443fd87fa1c4400782d70bfe103e5828d7e87fb13f400783638b02146218cc72311d2003c16b889100fa17fc1bf84071aa90b461f58acb0ce6319c1b1836701e6114c60b428b80be23b418c88ed105a253c14588c711e2253c47c886711020fac3248ef6851723e441682d100320af473488f707160a2c1fe807711020fac65f8c931cce0ddc1d843fd9cd223dc2b686530d6a3222168c8d9129e23e468282d1118d0f767698b0701462a9a168c8d900f20a2c168431980be0c641e188f709c21c4c00786cf118e010c47c84790fbe0f6444085fd0bba024c79b43d987d62b2c65f433d8d9e231a18cc8d905161c4c007833d118e05fc24b8318867b0b4403e831991020b661f58649095d0b46389800f0b02176c2348501161a23e2162c68111ad0ade76a825c8543153447b426388b2055441a42338a9a23e210fce8718b9) (ReplayFast.packedGroup 6 0x103e197819500b2313218cc46108b636c429d88570632271a201c45b08c21ea442b80191bf10ffe4da87a51aba25ca054c019070e02a202cc0591e3e05021f7c3f3065b11041968bb287db35f409d43df84221c821eec0370ad10f661c4844302b236ea1e9c83110760a8e11088348097140c0fd847508ba246426a8ebb0406012c15143c3892a187a1ddc00b1e7d0eb61228c62872f0f2c0058b1c871f11d421c8dd319410dee778883d0f92207c6b9883a846b140c0568913122237644ad82450a9e377c63181751c3e20c2056c50308ea14146cd832b08a6307475d83bb041202b41d682350daa109c75b82f286ef140c23a85051b360cac2298c1d1d760eec1048dd307590dd6482822111fd0d8600680170ded0d3e2338b1c868b2b741cf8904867b09046b78af102ea198c55d85ad1bb90bf63ef87ed019a2f1c3e442c78e422f1c37b42c5801200343ed40b181621e0a145c17f001a3bfa144c7130efe032e00480ca850710a41f8427787960e6a13ac8dd0fc6244c3fb80090e2d087608082571cc60f6c70a410f821e15f20efc019170d072618082e6838711645888434830f00c4371417985ae19620a6c50d1545043616b871e814b00d405240d781ae244a065c0250de5032621383f1088a0ea2052c3cd1461026e47788f90e5a23dc20e8880811f0e2c06840639e26317c3078aa080ab01545b3405f89a60dd41c7405580be018c02a808f0136029406583131bd6376426e874b0192348c76140cb847614ba064c82d118e1f7c0c28cd90dce08e454b84c10c12082c2da88f6814b017c031808f0136015405280c9006e0d12064c8d901c218dc1bf85c30c12124c47840a58cfa00dc3e487dd00f21d3a04dc055011e19f4031803700be0294791809b0192032c463845d06fa234a065c4e10a3a3d1414440c98cfa00dc791837d0a5d026e33e80371e460c4c06481850196026c398820b08e6130433682c7047213a47698b07013a18a204dc0cb006e043404d8e97097d043641e89310716077c51640cb830a0c4c41688f902f239a447b40c98cfa3c8c3e480c90e62082c239866d09d214ba064cf23057a0b8c0d0831308320f5c3f6838b0d6e0d84324852e814b0154047867d00c6017c06480a5006e0a0a052c313006e032c0c280a5048233d454082b50baa288471c40a5862600dc06580a51079032e0c2882d11b223e413a824107b9032633e87df0f921f74052c079058d023e15e806305c601540d0831300be029426e814d1bd63764086874b0d12067433387db030a1a1c04780cb019230320a6c05f00c6015404b80a5030e00dc7d080150516061400a851b006e0c4c1ab80c117420dfc7698a310af2283c573827705fa05320c3c51b006e0c4c1ab88d90fbe00540c280e10c6e0dfc7698a310af2283c5738277047e0ffc0a6c60907a63342070c3c707da303411f8dd8814b0af403182e300aa068401b831300be03840ce8667014a13840598f230832061c0a6818501361aa420188d4830f138446b82c51e8a14720a6c6670fda08743ed40a586260294189814d0d4e0f1c69d861314423304372872303861c420a6c667006e3a5c0a640e180be018c02a80e0814b236447c87df048202943788c0c81c31b3c18980e10caa00dc74b8a29029b030c29783011c6a2f7430982d70c721c8c6d4872081c3236447c87df048228a4052405580c6017c0c38054811f00dc18986071e8a3ad202ac03700aa023c6f58dd909061d3c03b80938f3a18a2047c48300aa023c04980371d2e117438f82d71b560c043c5409391f2231c0bf851d043a0f1c47b84651926128c1bf85d515ce1484795408f890600dc02a8f2309c20af473481c9058e0cf403b837b06ee376476a80930786023c61183e3193607e4159825d01c205342658c50867b0c4c37b883d107633042a786090c16185432784691a7639ac1e381eb1732324a0e4c0551cd21384241803706260af441688f911ee094c1c58dd914620f1c1e14055806e072419e8055068b120c3a7828b174a0d1202ac05511b2231c0f88a1913ea2e8c6ec433d890600dc19e834f1d021d521a7c33d006e3a5c1a2cd7f00f218a219ec82d11b223e468288c68393120c01b81c90e9e09d41458ba106fe15e417cc45906021e1a13ac82d00f223620e4c483006e3a5c24181c905c611a4135c62905de155a0e4c313105a236447c807919fa3bac23988f6830f017c0e484e1030e018c1358deb1bb21d2c367845d0f3a160a135c2e30166138401b83130d9e3b1c791826b1bb21d2c46b825311a909ae080827506c22bf20e4c18700c6017c13581c885173764189828b00fa2c0a135ca571bb200dc135828b8e22003c141ce970aad09ae01b807d08b23a0438d426588d211520e4c03706260b8c13281c91bb235941298dc507a238143098a2119821c3c2878720839300dc18981c91d8e095c1e38d3b1462184c1bf8a2114222b7466081eb09721c3a12bc10115b619cc135825705062b420e4c03704ca0c4c51481c9078e34ec3098a211982187438842658e46003c16b8dab03bf0c043c7418780c6017c0c381de84a7153c1e88698830f13840c38deb1bb21d2c19e41878e26003c17180b311ee23e410e88c703f6061a10ec31302fe14747a28ae883bf018c02f88d9006e0c4c389800f03be2c0c03e8a571bb1))) (q (ReplayFast.packedGroup 6 0xe2403d800b0885032621880f7028a0504318820303d607ec281841b045210640b980f101d20f1c20a8628817b02f4029850303f60324083c19508de10c40838c3b04060654273865b08de07ec281841b045205cc0f180f105ee03a2064c055120e23ac417878111f60f741e5807b112e0c0419f40bd80a607ec281840f00aa240448388eb105e241403d889704da1174328890307ce3222029c0530456014c4c980bd0322014c06440bd820202f40ca846f086102f612b80bd05060a34113419180a635a2064c461133e21544df873f0f4e00a403c824102ca13ca05ec053081e02a67cc805980aa23f2029c0a908ea032402c8053017a3cbc23a8461027b0c7c415871111ba0f741cb40bd92fe212439a897300f6002c04ac3cb1e7d014e05480590192014c04a8461012a34a405e80e5810211d41ee80e51dd604f436c800b0edd04f623a830104d635d46ea40e590621c5c05fcb8d0016147a05ec095099a020423a8913107a1c8c0058f3f08362da41e382ef04ba07a41384095810234a423a82ab017a0394266808108ea090409580371a7e106c40e8b6906d602fc12e80f1012a07540e2839d0bd61b7456087728257214c3d284e30e79039623a8081046e02f647688f9105a3d64389405380b203240548475071e031c187833302ea06440298de1078e0fc405e80f31675016606480a91a5211d41958d9b09ae30741c880bf00b20f6c16e83a080b32eac179841100b22f0c20d8b690566025470580e881bf09042a040c9815234a423a84b10202095c176821d078e0e8c0ba832107e208e42238a6d061e02f40648a83131a304c4c740c99506264205ecd29025a02f423080c91a7a2434609891081932a0c48940bd817a0e544d789b3182626d205ec8f311ee304c47c40a9817a02a40648f3508e6265c0ca8c3b18da10c40f58cc301ee039423088490f3201ec06f40e5863e20ac3be80df870e00a422140c981523cd405484991b62015205ec0a90402265c05e8f35040201542348cc3018e05d423088490f3201ec6fc40bd84ae0a342ba80a91e6a083c0ff8257078e0404100805508d2031c0ba818b04ba03c4071823908c225fc4be8799005235ba054c0c901ca02f423983c701020a3410a813d032a30ec32d843103d6051c07b80df05ee075475585eb0bc6171c054826d08c204ac0b287a284db1c5441783310f0102a604080a904da11841438bcb0ee50bde20783f1088a102405f809484db20f43b784830052350209ec4cd0ac204f402a8279153908562398101186e08546368e4f01e2038c133826d18c22a740fac055120102f607280c901020a3410080bd120227843db89df179607d40f5857510c502f610080e5017a080418c40bd851a15d405e832c844f0fc42238a6c817b083c0ff8101078e0f6c05e823901c603c420d825c8403065423780c7818e040421840e58102095c0728473044e08041aa82f684e3133420d8c6104ba09b413880e885ef241c38a882f1eb223ea100c22701ca0804266847304ae020420d8b6904ba03c4074826704da31841d2420184ae020402a8483187607ac17b81c7047203a40788b6d04010bde2f583dd0b01089e12b80e5099a378408380c90102162c2b0830d03d6089c48089e117961eda113c58b00aa106c10080f101d2089c1368c611539039623482570192031c0ba819501c90aae155885881cb039409ec2f712010396040840300a9034624c8055120e24144178b2701a10326072834d01920d8c09e8499099a0a342b08473010209e41d2c45f08c2265455782170e063baa19bc03713610a0e19b8282851b10a46e940c7828a031c146843086ab11844ce89a910a23db439d434d8192039409e8499099a0f942b084af04f312741d58278827b0394266841b16d2097407880e904ce09b409e430d88e605141de805309350ace07980f1061a09741a6814f18a103960648363102a126418c40c986c60acc080849908d2106c27c8c4b04ba03c407180e50472032475c83a5065b0fc4223833714d90326080808101922b740f581c70bce175c21881751e56020423083fe8567095c1e383db02020cb4234841b09f2312c12e80f101c608e4133826d017a15d409ecc61095d02f6234810103d6294c1bf8de5017a3b14159805d162e398c1aa813c86c712640408055120e11dc1b1882e893b133420d8b6904de09721b1c7150f02002c014836288ef040448382410102095c3c083c700520cf44828c8f1d7205d41bf862302b9094e1e882450a9e094c6b7830f093a05d460e86b908ee39da1cec0290739138e01481651b710dde1bb80ac89bb2c0464b861f03d6175c6b68c3489af0cac1c7821d8656307423a821d1b35132e01b82410c6a17ac2f38a371476125447f44bb806a28dc52d8d5119e22bba25cc62108f220aa251c8e9122620f41c38656857f0c4c129413f879a01fc00789bb14d618845638313057e15bc09f8874858312d451b8a5b146617841608d50893f23744898911070a325a249caf9091b106c20e4479879618d477586450bd60b047bd44539172266c3af84518066109a225c7af13a60594325443380522b92216c2450a810c6602a8319136d109e73a84b4883b11a42818bed083a315a212c1f902e5107610181f90831106e2348b6a883305cc5a0440f88de103a20ac07b0151) (q (ReplayFast.packedGroup 6 0x2dc05540e597e2377c2c28d13032102b648989310f1e0c0422e8b19125e0e2465d883c81573764019895b07ee11d412d817301562f1c072813c815737646b281c48137016423a8053009602b46cd837f08c23c240df84dd1e150166029804b00b2026c28180ff1876196c1048461075e37641fb80ab020e241459380ee820f1de413140ab9226241c310883c8137014c2308059009603fc6ec807f187607ac4ad809b120e02f447d409b80b2012c4ad80ff187607ac6ec812b013631b4083409b9bb2026c05584bb0bd502ae01a807f1aca18d405588e6825711bc47489130946195c6368d9081ff014c230805509e10166029804b081e0164281846100aa24144418901120e0f3c1d680d5905e11741048d071205016620780530096118402c40c9848210ca02cc23100aa236c44f88831202241c7ce83cf039e0cf44828c8f02ea2fc42ed85d914b60d74584890306d61272029c04b00b2140c02984751a520ddc6ec80c9114a03fc06a8d130b0a01fc122844b06ca10cc3d541139a2616146b68e1e81ab26cc4d787a5048a035207fc03308ea26d43d88d1302ca16140ad8733042d0326025805900a60ddc1fb8dd90066140c23a8d2905a6032447b88f904a623ca064c05900a60ddc694804b016f08d4486405380b2140c025805307ee02dc6ec80c91876196c10483af114a03fc08989a710a20e240774113841200cc089812b041e3e12095c2090da208e431086fd0dd21dca089c5f910a503fe4d489b50c42217a077c245079e1ac40d787b50d39036e22f87cc8193140c45280ef0192268c4d383ad132a32ec42840c98ef2140c06d8d07041217e406440ef935226d44e6859313a5036e28180db041e03bc09f86e081df083c15f859e81b709144f883cf00fe362c56f40b78096014c02c850312b623e46ec807f01a230ec10488ed11ee23ac4168035070a091467b85430c3e1254478405380b2140c025840f1e06014c6ed83cf00fe00cc12280b713461e8c4d380d588662f5c57840b781461eac6c587ae814710cc2ed85d91cea197c3a18af10e8d01660258059014602dc06a8dd908ea036c4b9879902ca33fa06dcdd90066090c1e7807f09ba29e425a837f0b32037407b87a503fe04aa06ac23700b102de23a832b1b3630741bf8b73055e106c03a86d501ee08dc6ed80331569028e06a804b00b203fc1fb80a301fe376401983cf187607ac0ca849904b6091435280b712e625c41078798816f09141e7807f008a04b425a8ce10c022f2c2cc8a5b04fe058c0af80db1612062420280ee8147012c02c80ff01aa376405180b712e625c4107879f062629a45f48ccf0ee102de12283cf00fe02dc10a8987130a1e6c0898bd708650856107879f1eaa1e82107c245086612ec2ed40b79302263c6c5898c814709141e7807f0ef212d42cc8a3714b6037406d80d916022c2407b840506fe083c75c80a305822bbc6998341016e1e8a051c07f079e091406e8853070e028c5e587b2841f12d452d8b0116120ed403f8245079e166406d840501ba108407b80d9146e011410782c115de34cc1a080b70f721aec3db85b718c60a5c08b40b7876a0dfc21080f7179615ac0f580a30b0e02dc35f420f933a0dfc1c3838510d61efc0ffc0b703d62f2a06ac04b01aa016207fc40f01aa2dcc0ff803301fe083c2ed84b508661e62107c3cf00fe166452d8d5101ba2c0407b80a106fe3ae44288e750df903fe01983cf00fe011410784b50b32296c6a880dd01b62c04584845f014210141da842106e6189c15880ff050209fc6ef420f879e01fc4cb89711b1625f20ffc70b113a228c3bb800f010207560148a7b08650356457897f13521d2403f845080b3012c02c80d507ee256c12d8d2908ea37640e781731aca07145e388ed14f204f20e2c17308ea0b4c359819114f2239c12988e2832324442a7890c82e723a453c891281ab11d46cd837f11b2220426e88f880b3012c47c8059099a034461d8c6d01aa07ac4ad810788e637641188107097202f2083c8fb11ba331c41840d180aa23aa02cc04b04b6012c47c82311aca073c02983f712b601642378c3b1bb207ac04d80bd015611e447340ab870a178458c83c3015502f626588da815711bc32b88e08137127c47d405980aa236c48089050a9e2f8c06886b306fe0a542ae820f016d014e025840f11d6026c479404b80a607ec02c80ab017a124c02540bd838a02ae029850303f601641c7830f06ee02ac23080ab03f602f40834115871200aa05ec50303f634a40b9807b022a24443c680bd0e4104561ee850303f634a40b983891866064408a4173906220dc41d83cb0a9e117430c87331071041e41e878f0e46244c03d80bd80160c0452040ab9a5207ec28180ab017a041c03d847503f6140c0b981d5079630cc79f838900161d1a0eac1fb155e064620d8190820f214c42e88590796153c30c87330c5102f60fd841b0322085a055c8ed105a1c4c47b88f90156062a02cc1d508c202f4029810700b1075605e81c580a607ec24988ee80570c040158dd483170f2c7b5417388be123419b40c990a621647aa885c817b02f4029846908c207ec28180c902ea062c0c8899502e63e120c8c6d1084a341a0b9c41d005205945e685d70c5201ec00c857a819307ec2818145086207ac07b80c90f461cec4d388510052) (ReplayFast.packedGroup 6 0x2e9c2f58d1c80df134c07e8be680cb09040b38ba6803b007440a403d805e2faa00ecdb1023a00740248812803b047409f801d00ca118401e4065806e1da201ec08101fe02fc40287cf09620b2a00ec11d027e0c74639808100de1dac1208475025a05945e580c903aa0e740f585db0bb2075c0ec8c350a962f042c7865f033e05bc13980c505260a4401e85230d0a1a6c338809f05021704158801d00ca17da09fc11d019e200208ec22b019e21ec0178081023a00245998518823b033c08e887b08c203fe04084750e7a0b2c1e584f501fe3cfa08ec0cf023a11846398049029e04fc04089b8827f0904639802f027e07ac61a817502ba176c5998742829f31cc4e6413f848200bc0e386010bd6059c5998758823b1184166887b0482351c2ec8a450baa18e42ed831d030a31cc0178475010237c40e38b33148e075c0ec81eb186a38cc2a58bc1033e053c6bd8273018a0a4c08e87450a2a133c345411d8e8e153c22d84a1023a19e2094ca59022b020412183cf1602071c2de80dc81ff0efc2588746819f033c07f86ec820b00bc12540ff9b62033e06780ff1939038648080e10c9103fe40a80cf819e1b32077c6ef0f91033e11580cf010203bc25784d10e521fc4004802f0676001c2b685db0b2e186c02382f9134a2d9c2428aac808f1dfc02388f081df033c07780ff180e26da07fc45f08c227244d88a95059503be040845b08c203963a083930f51033e06780e5009223bc7178ebe81cb033c02480e4819f03bc63980cf1d42061404080ff020a3d4c624830f08ba0a22082c81700121caa07fc1850e3e1e2c00480cb102e0c3c624888c81df0204077845f019e31cc54e83931de903be0678b4c817b17ac2ed81d11e55023e22d8490807700d402584af06fa127201ac08f0096012401a80bd130e260c01d40bd811e00d401d80bd04420b3a05ec04b006a00ec6fa80ac806b023c01d803501de012c0248374806b012c01d80a90076023c05e8dd9006a015403e8427135502f6025804917422ee452b83b9076210bc6e9403b817a00ec6d840bd8dda00ee05e803b01df012c063c049102902f60478037018e30ec0f5803b017a376403e823f0b1a180423081291662003c3a040c78096023c171848b08d22c4401d8049132a023c171804b017a376403e803b096a28dc234848b08b6115422984d31b8a2a7205ec0c7095d00ee257808f018e0b8c0258dd9047e134c2348455091630ec0f5804b1bb201f40e385eb006a0124300803b120e0f4405e403b946e16640258dd900fa00d432483b7078e144c01d8d32818f023c171804b09a611a422a848b032a031a071c10101c5028e2698264811f023c051845f1549028e207804b0092117c02a8f9e811f028c0478949121d023e0258049081e03bc4ca804b081e0124077897b081e012c4a7845b13fe27e44fe8241011e21bc16888b500fa00cc25a8581001e1d6a077c0551205028e07780a3019e1eea077c0a3019e012c02488fb015b0154054c46f16e9028e05180a9081e1eea054c0a3081e1fc2051c0a908c211a405480a30096134c29240a38096012432483c707d62dcc22d88151b62376c11b87a900fa00cc05140a98096012402a8c9c809702a411580ff08c202a40258475173e02b42818115020a26b44bb88570e8200dc04080ee822b116c07fc0a9015a04140258475173e140c07f819b1216238441a871b006e03be53c800b1bb22c741e380ee81ff116407f4105978e0e9c29a40ff81fe012c0548475015a140c38988d905fe29e46ec84b101de20b41e383ba81ff02a40258475173e02b447681151aad02b60568f991ad202b605480ff027e04146d880ad009504fe07f804b015211d45cf87ba81ff012c0548475173e1fc409f88f10f0e37b421a841b0e3632ac470808114f2376407f83d3071e002c73f413f809602a423a8b9f0fe20884296413d845e13ba078c4691a5902b605684ae815312bc054804b015b106c65540a9815203c47cc40a98152012c07880ad027a04fc257413d9212012c48d8221122902a605480f181e202b4025813d040e155c09f8db111c20884473413f89a2121432d8c3b032a13346368e1b0aaa387413c85450a7104f60788db100aa236a078c0f1025503be266841b16d2097412680ee8257205464e4115899a106c5b4851502560972083c9a10442269a07fc41b08d2040427c8c4b036503c607880ad0096041c07f82010229041e0258107083613345b4825d095e1454095c1e91dd1041e05680f1020e04566ec8779058212d4040845b1cea1d4a083c0ad01e204540ba812b03d6106c02584690286053c12681070f7504ae078811502ea02040958037154e08e4083c53b006e020408383c715b6100a095c0ad0f7603c208ac469018d041e1c28b13062626da078c055009602b40ca8c3b03d611bc07f83dd018e03c46ec40ff890a313a078c081047e071c2f58d51091e003c38b40ef81e203a2072c0cf15f102de1c285b8815b012c055c0cf095d0286187833881370f2c24a8a3a80b3116c3e2404b80963e646b44053806601f453d8cc88097014c23080591a52026c025895b1bb20fdc23a8053006602ac28182d3015a02dc23a8d130b5601fc12280e502ea387c06e80ef0f1a20ec01580a119cd03be03f8253106e04543c440b78096014c02c8d290136)))) (q (q (ReplayFast.packedGroup 6 0x203476587cf00320e1c03d80a51012320c01b880f07962b1a052cecb0f9e0e1c00c8a69014a203c73287d2819f20140728809000e033c40783cb01de1f3c1048193031a087c29740ef806e17e2072cf55101e033e1108806807f029c011803f000e00bc76587d9062a2b8473c403f8046029c00380cf007e0394077885d0412064c0c6845f043e273a077c0ef0412064c0c6821f042e3b4455740ef90be3b4442940e580f60e1c1d987d8819f001c067846f082e12cc07285cb10a5039603d80e5076626ca072c015005e34d45108ee50fb1033e003802f01de033c03d80e50c5a18fc16d40cf8766084c4d740a79f32029c00380cf1516001c067820b1d96136c01180151ca6074c11c80f100f618a2078cf9b1539033e00380cf007d028e104819309f2028a067c48708de086a01fc023000e033c03d803e819f033c4e5874707261eba072c07f00f622ac0728820819f0e1406781ee81df0e1425989cb01cb061418d80150c8e08e458386af1da5028e5b680a304b9035e00a867e819f00bc1094023814e008c40a40b9805a0f3c70140258062062a011cf99004a008c003887b05ea024401f40a384923d72048c031002201ec156406f8a06001a012c815004601bc0128f9880df001c26d8ebc804b001c012803f9de632ec257402580f600fc01289ca807f3d84329807b002200bc1c4887b136e12bc0c28a231912135456b4023800e008c01f8c8300de041c4ce406f9536001a01fc00708d23e5c20b8e7900f6116c07289c0804b12b44e2402381e2001a00ec3890c65001e00e86ed003a001c7d08007003a1f7a003c01d01de00940678007007e01bc01183150fd5008e120802f002a0154237809108ba0ad45fe86050c12182c2c885d70cba29140ae815b0a4605d40c08177028205140a381eb038209840518023044a077408d40a38e2e1bfc38f4091805e005422c80910dfe242a048c45d01220434173406f807e23b418a82410efe035c478403f802a23e4489802f062a1c8c16b81c90f1d0096003801d00aa121c067802500de00fc23781c2807f01542438be105f60904389877f007e23c2037c007003a015424380cf004a0fac03780ef15550096003801d00aa033c01284d90179009600382bd003a015400a80ef01ea121c06780a31b0600740778007002a015423782bd00fa00b4666823f0bd6071c0f58abb0286051c07b8c3f017205e4012872281ef08fc016807d004a20f43fe893081eb220403e80f6819f043c00e80ef000e045407a80cf0102066c48e8909191e0c5412081751502039e1808784819f005415e80e7019d03d600e8115021e001c08e801501ea242418a8102822b043c00e8115023b02046eb4115800e007408780ef002a0af408a80251239045602a8487002a0af408a8acf08ba0094497411580aa121c00a82bd18423b340128930821f0074077800705fe005415e80f7804a23e207ac0e7002a244405ac02f016903be003801d00aa301c25740ed854223b2073c315002a040a06bc3050241033e0128912815715ec30a82e31ece035a033c31514c900766d88ac3095e001c03386ff095e019c269801d000e1eec4a783eb017a0da41bf887b1e7626da044c51509a613b4137854680cf001c0338f99062a00540408eb5079621ec00a80811842183c77283151d6a0f1c044802f013e08e44db8ce90a75019e03380811f31019e0038015005e027c120887b01561eea00ecdb100ce007403380070196003c79c40cb806614fa033c00700ce376205ec46f17f1022600a8081005e29ac5388c210c86183c18d81851f3610dc57084a503320142033c07d199a12d201ec3151635007622d87d4800f00740678007120e236c120871516ee1f840128781007a23ec475830111fe00fe27f8669165900f6003801d11b600f404088fd07d623ac3248fa8807b007400388db110601f406789070e2a2ddc3f08025848200bc3fb8a230afa07d40ba8a4508de17ea003c01d0dda0074003803d18e608ac0408089007e0024040847504ee00943c1403d807a0204115403d800e007401e8066807f00fc3f140898e2e00fe0c3803f011100f601e87e90e3a1e240048025804a09040878a22807b04640738475030a1fe401e86f703d630d45e082850522289c7164067800e007406780bd00ce09d44864067819e00740038ef10196096c024847501da1af43f28fad0eca1f4412084dd079e0dfc21c85a5064e2d2c3ef82fd019a13d42a78d6f15e20e041c182d30cf2060c33082df00ce16641fd80f481db00740038ef10196012400480ed122e1e244458e23047e282c2b98a4514b2045441b40ed803a001c77880cb01cf00243fb40cb80921c64372871d0e0e08fc1e781851ade2aa416340bd8456061c01f86610bd60f2c23a8dd90486344c29481c703d630d40ba80bd01961fa41eb82ad178e03ba065cd271bb102f6372871d062e012438c86e50e3a1c1c1e782430b5e304c16340078092007406784750fde24743c78723010200940048581017a24ac6398007122502f60128049123a020400485810bb606145fb8924807f0f2c51b8a5b1ebe0baa003c173017a0e6c6ec8239000e054c326830111f1001e1e38009000e165c5358a7100c2032c02682e501ee00fc07680e681ff24ac3f482770e3903f62b98a45025102fe120809f8b02) (q (ReplayFast.packedGroup 6 0x1240118907008623ec02788db01c23ea2027c0490046241c11d8fa8804701241ab8023120a1174481863d080e236c1cf82690039008e0248ecf11b618f47d44011809232740038023152a001c0118011007b12bc55987f08023008c26c831500222cdc0be86ed08d60edc257845519ea20442ea84a70585008e0248c9d053a008c59b86ed005b14b476783b680471384231801117f21fc2008cb37062a138403140078046046401180111ad200b4011804911d6001c024879d1f5100b603780110046001c01688ef11ee01542378e6d105a0e2c27080bd11da25bc1e383fd06cd00b601180550022001c016803d1066064c104818d043e3afa01ec05508de39b4761402d804601bc003802d09c200f4296838b145a0c0437f80c2807b015405e87ea805b008c037801112360e2c016890901ce28b2016c0070046004402a846f090e3b02012c04911d500764198049105d0046003850300460464003802306ae0074008802d11ee00bc0128155107500b64828c73122223dc012883b012224c424284df1f1d009623781930412152c10f84be80230d5c00e8023000e022c0088015004a3764016806711d900b61ab808b003a001c0118011009e11bc0128dd9070a00b420b803d106100b60128dd9005a00541ab895b1f19009600a846f004a121412a84df082e2b340f58051005e02944164051809e00942378417054620c2012c025009e23e476888ec809f01ec00a80b4804b0af4028401186ae022c00e846f0046001c054804f011a01ec008802511f223b404a88ea804b023404b88fb0e2a00944834097802200bc6bb87eb012e02445b6841d125d023604680a30dee20c441e83cb0ede0c0457586110b2e2cb441a404f86ae02a4045801d08de008c0038dd90172013c47c882d11da044c475404f80460d5c04580a9003a376403f80b912b60314027882e818b11bc6ec802d00fe008c0038193041205142a58175187e087c05d825d03c6072c11c8a251446176c0048a5b0e3e255438b40b98046022c6ec802d0152256c7ad40a9800e007404ec48508de2972046c0a31059022e00e848708de086c0034051814620bc41e8ed11061013e4188f650ded007600e8023023100760118055003a23f448288eb0e2a2ddc003802300aa240406a802f00f635dc7cd8733120500fe3098a7117c90076003801d004600fc027891711de1c640c2878500c20c1c48a403f88ea001c1048e1f007e2f02027c04f0e3a20dc49488f3001201ec0178d77124e1b4448f82390a821e22027c04f11ee1c8441d800900f63e6c22e82390da224b2027c02f1d0a01ec0088f5b0b020f1c2ed818502ba08e41ec80e903d602340e5401d88ea008c003804f1bb2007448b891b1212348c4198e1f082e05d44ad8caf12390076011804f1bb211d4003807f003a082470f84171a0e05d402880ff12190146016809d01150076011804f1bb200b4003801d0e3a20dc494890d079a3daa00ecdd908ea022c00e81eb1d76137c4ad802d1eb60142045c3df1221007600e80519062084437b404f88ea008c003804f0412387c20b8e331a0e00bc0ba8bc1187e0c741698d7b018a0a440e58ae301160dfc0288917110e246c3c28719123a01842a782450cf101466fb80a911161c74028892a8153027444087070eea224444680610a9e0dc433d409d9ae22aaa028c0090171013e0118007009e222c41b8929122e23cc01683891dc618cc1f38926809f008c7788185009e221c41987850e3201dc07c801100c2336c535404f8046001c7788475009e34b41bd404f830a00447b0807b1a6a18943218a230b7608e43688d2d03fa3d6c1ad85651dde0584028804f110101467b0862506b601ec2dd825f030a171477c84b7047a0f2418888f90da607b41b6404f9dc62232011cac3000e008c02780510416130404e824f031a087c257409d800e008c028820b0982013c5b7846f09c22fcc2838515095d0146003802300a237ac20684ae80a3001c011804f00a211bc7368ef280a3001c011804f019e3764054809d06fe0e2c64983c700a10276237863303d639aa028c43b08b60914500404f800e008c02786cf1de5013e00380231cd2118407280cf000e008c027837f0716324c1e389cb071600544d983c5013a322a027c0e50046001c07580c1019e013c4d786ff1539013e017801503720c6c0c280f10bd23b4c3048a970bae18ec028804f16be32f425280fb02c60594077824701ae148451887be81df0d0c0d384c30be503ae07280cf0046001c6ec80eb06fe0e2c64983c7139603e400a831b030a0f1437c89e881d7033c0728dd901d603bc4d789cd07a225ba077c0cf1bb203ac4e580cf01ca37640758023135e0c542e1859b01dd03ae18d818513aa03c2072c461012e033c0038023009203941f58c9305b20dfc28480eb04723b4c0f740e5819e001c01180e5071622b472389ca81cb03940f7831b030a03c43048a970bae1b9c65e88b701ae22e2072c09701c903c600a8da281df01240d0838b012e001c6f58ab10cde37642a480f90abe1a5434881eb09ee308c2608693167a13a42348537197d039602483e91c4a122461782d90ac60ee421e844105e1033e2308023014f116c02489a08047118401140a5871201ec69a82a90af900fe0628e891d5d008e7cc80a70046001c01f8805019e) (ReplayFast.packedGroup 6 0x1ec549802b12490146008803111da12bc54d86d10efe23e4478823900a100c6008804900ad00460088461002213c4008846100623c24008403180221184035801100aa121c0188d6280d70044230801100d61e743f58009006e116448a80831bb2341c3688b2903d608e4492803d02ea055441a8e5f15120284491406b9ac6004201eca1f1e550046008803d04a2002201ec0111d6218f42574011802236c446c801181d6004440a806b010e3e6401e80d30036117c04889b71dda39c40f581491a0e1d12048c01b0f62036c1f387ac807b00f4257408780d6034c26d8a8b1f32021c00d845b009605fc3d48df91ce201ec0784087957e08346408267010e03ca035c7d900d602447cc80af006e034c00d812d01760e1404b89cd14ea1d2204bc3cb06723d547c6830f11562c5c5448f27012d02ee3a387af1ee6272a057c06b1f3202440698237015e0e1429d40af8796006c01b812d158e01fc29d8339061e118c6ec8101162e2a2453681b503560d4c23d847f02a2386411680ae80d73e64048803701a639e42fc806b079607dc4e940918f763e640488e5f095d024601b84db0036024411c81d303d639e403d83870c4217e422181591bb1024600d845b10ae116c03d81d50f5101ae00d807b070e34d42fc801f07961d22008c01101d60344035848700623162035c8ef012203b43bf802911d6006c47788eb11ee23b447c8339061e0f2c1c28e03110204046e98097049e2c5c5368c6900d6112412e83a901763792048c8ed0efe00a447b882d04660f2c7c0401189b603ac4778011012103ce275855304b10246389877f01a223ac4768091105a397c62c40918052136c00d807b070e34d4048801f0c4a07ac18581d311f208e451f812f1445033e01b80ce81e3052437e40ef980e23e2008c01101a103ae257879d196d03a60c784c900d606da073c7490dfa34143a140e5806e3922055ca2101561cdc74540e3879a0372070c02902ba003450a40db8f461eac3d7817f070a0fb2027c487009e162c626810b08162efc1f740d785760f841ac40d5801a005c38240cf80521eca062c61314423a2a061c4630c5e120426282e0818311fc254805a809f0cbc626858b009e29b205ec9c7078226b2010c487004102e60808b97066a17c2031c39f09a6018c1b440b794da0d4458b40b581fa15f2055c01b144228441a48cc0815300dc01487a48107006c04140a588ba3bf2051c24507a218aa04bcadb01c603cc14683f0812b0f343324091801a15b2046cd330bda076a045ca13019101ce019847c80df118415c4063899e0a3a030cb4d1c99013e22486fa809b036c555404b936e2d9a023c0490ac500fe01788cc807700ec0034035806a001a017c04b000d00b600785c88043134c5334011890e299a004c119001200446b44009801200b40038021119200fc01788cb09122ae2017c8cf009e2a545d488d08013008400388d7005a232401f8009119631cc4688047005e231402687f6805f0084003802d119231cc4688185005e1b4411c8a23009b0b1438740478042001c01688c9007e00244658c7311a206140ce802f11ae020403d88c510521b446838533040a1dec387823911aa1574030854f14c235bc33b830f078e3b24179400991ae00bc36083cb009a011c46282410e1e002419d857d174e288c2b68d430bd6198452c861b1be2149c2f781a305d1013604088c5008f1b4411c877b0cca233a01fc021000e0f52010c02d193a00fc01084af0022018c5b380430fe200bc009804d0b0215ec2ed85710c2a011c4d240638086134400986d103ce08e412a8dd90bfa2434479891f14fe28e451a403f895e18f401f83b71a161bb201fc007095e008431e819d01020c7c0be87110efa018447188e908ce0dbc47382d30a9e19dc7188072804312bc60384af004231cc489863d11ba0204685402198e600bc0098011004237644ad807f007d0086017846d095e004c00880c10c7a01bc0108f250ada174430d8063007e0f2c6cb8930807f11b458e40218026020403d88e90e221b14361877d00c60f2c0be80610c3600fc7a7802080df00bc009804d1e4a15b42bd80ab0bb6186c2b8830f1806011c17483cb124a1e3c082883c80c723a446c82c90ef9013604082ff0e221df447082f900c20132028c3cb0cc901360be8c00808f0be4023403f807e34ea010c06102fa004c2ca85a314ee16140108be5009a2d1459a81a5029609ec0b68422805b00440168d68807b121c018c46317d900b60168007166d00b6257802d00a200f4031803100de3b94305864f070a01fc6ec8055090a25bc1e38b710dd900c60318031062a005403783850c0d01be31e88e680c70c540378c74807b12bc016803d00a3018c045863d00a1022e031808b00620c541e582eb0c2628845088e3905aa30640a38da0811718f4474406f82fa2f6a031c081062a01bc22c8063124901be47c817d1a79018e0188315029900b6257802d0086018c0168043095e134402a8485010201bc48881f31b2e104c2e885cf0472296c32780b680df00b401ec007095e05f4268805508d6155428a88110a0e0c3c0d6402d895e00f401687f100aa118c2438bed0dd9019e5598054807b00f402a40638c7a2372028c8e91da2239a027c8d50442233a011c4630385004602480070022015446488eb00aa))) (q (q (ReplayFast.packedGroup 6 0x34c481806503e900f602489e300ca278200fc01f007a0184032805501a61184073403d817202bc01b803500320074269806500b5007e01a801d0222007c0328037007a0064269805b820a040a01ec9d900a9007e01a8111017200f422e803703e2006400e80f51a8629ac6ec82171746007a01eca3d00aa07c400c801d11ea0a746a180a4806b00f401a87ca808b06e401d40358c5200d40108ef300a90106057803f929e038a01ec03d006a0b8c22e846100aa019441c403d837200d401d801d107e00dc00d882d01a602fc42f40358092218422c8850803b01f400e8f4700fa376c00ec03500f206e40248357003a3a44083401d803a00d401cc0c70049007601a804908c21174004890314ae00f40ba801c806b00d40ba81b9007601e401c8085001220a4257803d8c82134c02f8a89165e01c41a54039806a05f401a817500f200140018039095e116c23081750c92101c42b83c707d60dfc0028003022228bc1878a89158500e602a8009095e192420383c707d60dfc032811116ae28ba01ac039006a01e439484610dfa000c069845f08c2011436e874502ca0df407d8c050e8d00e601a81b900761c3c36d845f06f219245d28725078e0fac01c8d45015d00d60dc803b00f20d5c01e8035007e010201ac035007b001401e810b01a617342eb803902b900f6004807900b620b41688a5711da00e401e81eb03e62b741cf88f680b7002402a807900b6253c52b8a9501a220d202dc00900f2001401c815d0baa013622c80ab106901060dc803b000a00e40ae85db00f200d4004882905a202bc3bd8041119d00d60dc803b0109007603c81b90092007409680351d22035200ec005007205742ea8a11009200743a68714803b01e40018049015201241ab813b021607ac0f98009068a0072022c005007205742ea8a1100f201f4024804d008a22c2026c005007205742ea8a11037200ec0718c911e1e3ca43a4404590ca1d4448380350216038a01cc1b9048200e401d80e2807309040de807d000a000c024804d008a00e404884610226384c74b89cc808b3c3c42288ae807309040268241000600e408988f9168605943d8403980ca025402f879d08c6301c5888031014e021c01c829b054e08640a88045095612a45448dd904b608fc34f40458092019402f8463180e11fc170834706a6111c2208b1707ea192201cc04500ca017c053879d012a118c0188b1109320124184817100b605440d481b1053e131c10c86970d421a8c01c867480b7118c02d84c701d20b8423f405b88c609740cb810900b601d417080c080b7118c262832508fe0d4c02d40a7980e134c02482a50a2e151c09e80c280e30e641f1836880cb1e74088804900ca327423080a700cb00ec07780650032006c73e406581de00ec0628461022a0194069807080cb00dc2be8a4500ca116c42b89c703e218d2032c0e300ca24f208ac02b126503be01d80c502322cdc21f803701de2e2c22c883503e218d4603892481df10fc41681f11a8603ba062c04906ae0454203864906fe0f1c083803b023201e406a876f0dee20b40628aea823300ac46241159de601e46d8411391da034c4da41118f761fc2087c46108b200ac467404780923a3c023410d8a120442085c00d026d041e46d8079003902a60548938817302e41bc410586262bcc1fc8606820724fc22c895c8203008425740ff952a2572071cd8d128902de58b80b714da0d4c50e40898086022203fc07f01c503ee0ab802a81f33dbc01540f79a1a00aa07acd6b005503ce682802a81e331fc01540ed8f3a00ba075c04500110386427802a805b00b401540db88b61e5a06bc00d069d035601d882881a304b406987e7044220ea05ec01b1a2d00fe004882914ae00fa020ca370b1e0c1402083230be902ee51b8a5b06bd02e622f8456816b01fc05a40af9136232a054c459128d02862078006812f20dc479811f122d025604a802f08de39b201ac097005e28a401a4095812a001a04bc1fb000d02566368034812301544834089929e2562035c68f0fe5004e54a88f680230034391801300d611840dc80108027021c009880e810f1184004407b837200aa035c00d18e61d5c06a873919a60b2a02bc033060500c61be850b011100ae015846100560944008c0310056004402b845f08b601ac03d8149150e201a03dc6eb0c7a1d12035c7670c7a1eb202bc45b1f1600340a480570f5239c454e8d070da207ac11c8139142610ca02bc45b01a631cc19a80a91702015c03d807f1bb229b442b405788da31cc05e4051903639c43b6403180220b34015c6ed002200ac018845d1e0e341c36881eb047201440bf844d005211640ae85d5142204ec006871a80a331cc025403198e612bc68386d111e61dfc38981eb047205fc070402b802200c401583dd00d6341c36881eb04720144486817f02ba1754508813b001a1c5a028c06b00a21b4411c8d0703d60f7402b817f1e5617542ed8a11146e04ec00686d90602370c6568a990e45015e028806b09aa079c368823907ba1e2402b83010796370c308861708ce180c52c865f0652035a035cd6300a1015e36882390f1224ac594891f012a3762028c4af1a0e1b4447988ed03d608e40bf8f2b0baa284409d800d0e2500ae018801100a21fac0048b1506fe11b417c8b191bb202e422c8787106a) (ReplayFast.packedGroup 6 0x49c52880290dbd007e00a801303e2302c01080248017002c00a8009010209040ea808e8017005400980090032020463c8057004e04ac238800b0292116c01580350f82008c00f402b803200240098c7300a200646cc832b10e20e3445c400b80321d5c37a870d00161c12013c00908c2002400980190e9200b40148058804b006401487c4804300545268012803b004c0048019003604ac22f800d08c200945dd40178026002400b801d001a118436e401d802a002401b8081017e002400c84610f62005e00a80090026006401b808101c2007401080230036005c09584610dfa00961b787448047005400480130102027c0dd81271811008600480150026006404080e102ca11840728748803f0054009800902ca02043e3401d88be002200cc01301a6002200ac02b002700640428009800e00240178b368013001c6b480090e260024478802b002623b402188f90102003406f877e801300ac0048015003a010c08f801f025611640058834803f001c0048055009e3b0a00ec0130fd50056009801502563764088800700aa118c00d802b0012010c0128487065e313420583f3085612f40ba8496802b3764003802b001200540218c73065600741b08ce3012d0076601801d0e3a03c4390401d806600ac11f800d051602d44954015800e00ac11f8009002601ec4428717001a0a2c07b890d19a62442009c01508b2004c38d40158e26004e00980eb001a00546ec801d090a007c365802b047e00dc040857d01ea290c4dd8a170d06125c2b9834108020ed420f817b022e01fa00fc00d010604ac07b806e803b00546ec800d006e00ac00e80cd08b220d405a8924803b00546ec802b001a020447c88f1085a1dfa00ac01d006e003401580810ada186c2bd801308c6007c22c8015124a0f04095401f806e23e44788241013500760158081001a00dc535801308c6121425784d1157204ac00a88f10442048c2964015805602040068a6b001205540264013809600ac009823f1bb201540958037002a0034394401581f205fc015808114d615ec50885d7027629540f581f316b6002441a89f70a59004e02a812b006e00ac00e8dd9079a004c00f8a0d19c60a2c00a85d906c203f4391401f80aa04ac01b802b0102035c38e401d80aa04ac01b801d02fe012a00ec02b010200245118aa7001a0d840f581f313ee1c8200ac3cd006e00ac0408a0d01e2176c037844f0175004e479828b0e25003e0038f9880170cac05b40078016003c5618007001e0084015400f8012002e00a845b000e00ac005801d002a003c0098241003e05ac5e7810108b204440f981e50cc9007e5ac80148027001c00a800f08b223e402188ed0442004a00ac007003e00ac005801d009223fc00d8787005223c400a8a6b111202ac38d401f811e12bc003802b003a00a40638031003d001e0038023010a233a011c0071671007e05e852c800f00ec003841b003e07e4011820309c20ada011c01f0406003c2378e6d1cd204340508007032a009c02e84e10045009e04e800e803f003c61d8006801f007c00780551b62006403d801f010a015200cc03b01da12ba00ac459004e00f40138019007e005401c403f803603da01cc0e3126a0a74007402788c200540568f0c803300640138e690075009e22c84611245006601c800b00561b2422c8015001600ac07180271086006403b846501fe34e43a780ae8073005401c801b0056338c029816b02ca24947d289228073005407180390d92116454a800f126900e603d803901661b2201cc01500f600fa00ac015060201b430d81df0b0a185c32f8a450ae6009c01c824503c2028c219816102d2238412283d1003a33bc046863501ba03642918529044609f414c828080730054036861b03be078423080411069005600a803900831b3c01ec1b9021d00e622c8039005600ec49a40398076354c00d80f70196248c6b180671215005600a800b1e0a091400c807700e607540e64015802a002c0874015812600e423080148073006403984610161008e0238cb4802b028402a400f80aa11840228055002a008c392800b003a003c22f837909a624fc01c80af05a2032c4494039806e041201ac029006e1f02011c05501a6006c0058015003a008c4e6874902fe37ec24b8037115e0b444da40238016005402a80d300360074120845f03aa008c03187ac80470074120801b00461d0c3a3817f15aa262a011c01b01960904005801d0292027c01b8989115a0b444d9401580aa0114005801d002a034c01186eb1d52203c6fd824115aa3e24031880c8047015400a8021803a31e200ac055008a01ac00a801d1d5237e43c8400b837200ec005401f818e01242788038801700d400f800b0042031c02180490012241c07981f50b160fac07a88828043002c00f8043006a005c0f8801d0372008c01e8b73149612bc0bf8021009500f678883eb004a00f425780f31622121c4db403d808621ea012c0090b160152011c01f08c2015424380228017007c01a800b00320b8c00e80250ef6233c06f8040804b0d5c01280e308b60222012c019003a09040ea80da8017012400f879300162324024801d03aa09044a7894a8017012401a800b0e4d007e012801f009202a2012c035002e07c400f801d0092033c2c080f90bd618d401e8bef08ba009201ec049007a)) (q (ReplayFast.packedGroup 3 0x4a002c019001600140038003002600540048081137e1cfc4de814903e61e9c0458138801b00540008009013e000e00480150026002c00181f308b600343ae4003802600540048005001e003400e80030bca284409a817f0022032436e40118026006400d812b001a00443b14003803200540098005001a000c00b401d802a004c00c8005001a000c2ec8a45002f18d43a4400f802600240008015000604cc0988125024e2e22002c46100110006004800b08b600a43e180150012004c002800f08b600a400081f300d20082007c00908c2006401487b080170024007801d0012004c00a8081002e002c22d801f0292) (ReplayFast.packedGroup 1 0x1800b0002006404c40038006090400a4003800a0032000c0050002000c00a80091a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24470 : (runProg 6 (evenMask 217) (s24470,get4 s24470 0) p24470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h74 h85 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s24470 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z7127,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1395,(R Z7848 u118 118),Z1395,Z1395⟩,(R u48 Z2359 48),Z3619⟩,⟨⟨(R u1 Z426 1),(R (R Z7401 u82 82) u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1582 32),(R u116 (R Z2678 u114 114) 116),Z5116⟩,⟨⟨Z761,(R Z7535 u82 82),Z761,Z761⟩,Z1931,Z3037,(R Z6775 u68 68)⟩,⟨⟨(R u21 Z1162 21),Z7697,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2192,Z3326,(R (R Z6950 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z7297 u98 98),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1412,(R u48 Z2408 48),Z3703⟩,⟨⟨Z530,Z7440,Z530,Z530⟩,(R u96 Z1646 96),(R (R Z2809 u51 51) u53 53),Z5523⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7558 u82 82) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2009,Z3121,(R (R Z6804 u68 68) u82 82)⟩,⟨⟨(R Z1200 u85 85),(R (R Z7736 u98 98) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2232,Z3388,(R Z6990 u70 70)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z7324,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u21 Z1484 21),(R u112 Z2474 112),Z3824⟩,⟨⟨Z618,Z7487,Z618,Z618⟩,Z1783,Z2864,(R Z6349 u82 82)⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7594 u98 98),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u48 Z2032 48),Z3184,(R (R (R Z6843 u68 68) u98 98) u118 118)⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R (R Z7759 u98 98) u118 118),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 Z2279 112),Z3463,(R Z7015 u70 70)⟩⟩,⟨⟨⟨Z354,(R Z7365 u118 118),Z354,Z354⟩,(R u32 Z1530 32),(R u50 (R u49 Z2532 49) 50),Z3871⟩,⟨⟨Z660,(R (R Z7517 u82 82) u118 118),Z660,Z660⟩,(R (R Z1866 u68 68) u98 98),(R u113 Z2939 113),(R (R Z6729 u68 68) u70 70)⟩,⟨⟨(R u21 Z1098 21),(R Z7625 u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2110,Z3261,(R Z6879 u68 68)⟩,⟨⟨Z1337,Z7793,Z1337,Z1337⟩,Z2333,Z3540,(R Z7086 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7133 u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1400,(R u112 Z2375 112),Z3645⟩,⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z7406 u82 82) u118 118),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,(R u96 Z1602 96),(R u113 Z2724 113),Z5234⟩,⟨⟨Z767,(R Z7539 u82 82),Z767,Z767⟩,(R (R (R Z1973 u70 70) u98 98) u118 118),Z3048,(R Z6780 u68 68)⟩,⟨⟨Z1173,Z7704,Z1173,Z1173⟩,Z2205,Z3333,(R (R Z6955 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z7307 u82 82),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u96 Z1444 96),(R u112 Z2429 112),Z3708⟩,⟨⟨Z538,(R (R Z7448 u98 98) u118 118),Z538,Z538⟩,(R u96 Z1651 96),Z2816,Z5565⟩,⟨⟨(R u50 Z901 50),(R Z7562 u82 82),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2015,(R (R Z3131 u53 53) u57 57),(R Z6810 u68 68)⟩,⟨⟨(R u96 Z1232 96),(R Z7740 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2236,Z3427,(R (R (R Z6996 u70 70) u98 98) u118 118)⟩⟩,⟨⟨⟨Z317,(R Z7343 u98 98),Z317,Z317⟩,Z1498,(R u112 Z2481 112),Z3831⟩,⟨⟨Z630,(R Z7492 u82 82),Z630,Z630⟩,Z1796,Z2876,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨Z992,Z7603,Z992,Z992⟩,(R u112 Z2064 112),Z3207,(R (R Z6847 u68 68) u98 98)⟩,⟨⟨Z1281,(R Z7763 u98 98),Z1281,Z1281⟩,Z2308,Z3495,(R Z7054 u82 82)⟩⟩,⟨⟨⟨Z377,Z7373,Z377,Z377⟩,(R u96 Z1547 96),(R u116 (R u113 Z2605 113) 116),Z3875⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7521 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z1896 u33 33) u53 53),Z2988,(R Z6737 u68 68)⟩,⟨⟨(R u21 Z1103 21),Z7629,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R (R Z2135 u73 73) u97 97),(R u48 (R u32 Z3283 32) 48),(R Z6893 u70 70)⟩,⟨⟨(R u74 Z1352 74),(R Z7810 u118 118),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2338,Z3559,(R Z7091 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z7147 u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1404,(R u112 Z2385 112),Z3661⟩,⟨⟨(R u74 Z504 74),(R Z7410 u82 82),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1606 96),Z2750,Z5286⟩,⟨⟨Z773,(R Z7544 u82 82),Z773,Z773⟩,Z1987,Z3052,(R (R Z6795 u68 68) u82 82)⟩,⟨⟨Z1191,Z7711,Z1191,Z1191⟩,Z2223,Z3351,(R (R Z6961 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7312 u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1451 96),(R u112 Z2433 112),Z3759⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7460,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u96 Z1656 96),Z2833,Z5738⟩,⟨⟨Z942,(R Z7566 u82 82),Z942,Z942⟩,Z2020,Z3145,(R Z6816 u68 68)⟩,⟨⟨(R u96 Z1244 96),(R Z7745 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2240,Z3445,(R (R Z7000 u70 70) u98 98)⟩⟩,⟨⟨⟨Z326,(R Z7353 u98 98),Z326,Z326⟩,Z1505,(R u113 Z2512 113),Z3856⟩,⟨⟨Z634,(R Z7497 u82 82),Z634,Z634⟩,(R (R Z1815 u67 67) u97 97),(R u113 Z2924 113),(R (R Z6384 u82 82) u118 118)⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z7608,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,(R u112 Z2071 112),Z3223,(R Z6855 u68 68)⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7767 u98 98),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2315,Z3505,(R Z7068 u82 82)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z7391 u118 118),(R Z403 u70 70),(R Z403 u70 70)⟩,(R u96 Z1561 96),(R u113 Z2615 113),Z4802⟩,⟨⟨(R u74 Z703 74),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1918 u97 97),(R Z2996 u114 114),(R Z6745 u68 68)⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R Z7688 u98 98),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,Z2144,(R u112 (R u96 Z3309 96) 112),(R Z6921 u70 70)⟩,⟨⟨Z1374,Z7815,Z1374,Z1374⟩,Z2342,Z3591,(R Z7097 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z7165 u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1408,(R u112 Z2389 112),Z3668⟩,⟨⟨Z519,Z7420,Z519,Z519⟩,(R u32 Z1642 32),Z2787,Z5430⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7549 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1994,Z3101,(R (R Z6799 u68 68) u82 82)⟩,⟨⟨(R Z1195 u85 85),(R Z7724 u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2228,Z3375,(R (R Z6982 u70 70) u98 98)⟩⟩,⟨⟨⟨Z263,(R Z7317 u82 82),Z263,Z263⟩,Z1466,(R u112 Z2437 112),Z3820⟩,⟨⟨Z565,(R Z7482 u118 118),Z565,Z565⟩,(R u50 Z1729 50),Z2837,Z5865⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7588 u98 98),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2026,Z3152,(R Z6838 u68 68)⟩,⟨⟨Z1254,(R Z7750 u98 98),Z1254,Z1254⟩,(R u112 Z2269 112),Z3452,(R Z7007 u70 70)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7358 u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1516 u85 85),(R u50 (R u49 Z2528 49) 50),Z3866⟩,⟨⟨Z640,(R (R Z7512 u82 82) u98 98),Z640,Z640⟩,Z1825,(R u113 Z2933 113),(R (R (R Z6717 u68 68) u70 70) u82 82)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7613 u118 118),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R (R Z2104 u33 33) u57 57),Z3250,(R (R Z6874 u68 68) u118 118)⟩,⟨⟨Z1312,Z7779,Z1312,Z1312⟩,Z2328,Z3522,Z7079⟩⟩,⟨⟨⟨(R u1 Z420 1),Z7396,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1577 32),(R u116 Z2674 116),Z4858⟩,⟨⟨Z735,(R (R Z7530 u82 82) u98 98),Z735,Z735⟩,(R (R Z1923 u69 69) u97 97),Z3018,(R Z6766 u68 68)⟩,⟨⟨(R u21 Z1152 21),(R Z7693 u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2168,Z3320,(R Z6938 u70 70)⟩,⟨⟨Z1388,(R Z7843 u118 118),Z1388,Z1388⟩,Z2347,Z3615,Z7105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7128 u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1397,Z7849,Z1397,Z1397⟩,(R u48 Z2360 48),Z3632⟩,⟨⟨(R u74 (R u66 Z496 66) 74),(R Z7402 u82 82),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,(R u96 Z1599 96),(R u116 (R Z2680 u114 114) 116),Z5122⟩,⟨⟨Z763,(R Z7536 u82 82),Z763,Z763⟩,Z1933,Z3044,(R Z6776 u68 68)⟩,⟨⟨(R u21 Z1163 21),(R Z7700 u118 118),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2201,Z3327,(R (R Z6951 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z7302 u118 118),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1414 32),(R u48 Z2410 48),Z3704⟩,⟨⟨Z531,(R Z7444 u98 98),Z531,Z531⟩,(R u96 Z1647 96),(R (R Z2810 u51 51) u53 53),Z5528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7559 u82 82) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2010,(R (R Z3127 u53 53) u57 57),(R (R Z6805 u68 68) u82 82)⟩,⟨⟨(R u32 Z1203 32),(R Z7737 u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2233,Z3390,(R (R Z6992 u70 70) u98 98)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z7327 u118 118),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1485,(R u112 Z2476 112),Z3825⟩,⟨⟨Z621,Z7488,Z621,Z621⟩,(R (R Z1788 u33 33) u51 51),(R Z2866 u52 52),(R Z6357 u82 82)⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7595 u98 98),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u48 Z2050 48),Z3190,(R (R Z6844 u68 68) u98 98)⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R (R Z7760 u98 98) u118 118),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2285 112),Z3465,(R (R Z7029 u70 70) u118 118)⟩⟩,⟨⟨⟨Z359,Z7366,Z359,Z359⟩,(R u32 Z1532 32),(R u116 (R u113 Z2602 113) 116),Z3872⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7518 u82 82),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1871,(R u50 Z2960 50),(R Z6732 u68 68)⟩,⟨⟨(R u21 Z1100 21),(R Z7626 u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2131 u73 73) u97 97),Z3262,(R Z6880 u68 68)⟩,⟨⟨(R u74 Z1339 74),Z7795,(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2334,Z3553,(R Z7087 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z7134 u98 98),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1401,(R u112 Z2376 112),Z3647⟩,⟨⟨(R u74 Z501 74),(R Z7407 u82 82),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1603 96),(R (R Z2731 u85 85) u118 118),Z5236⟩,⟨⟨Z768,(R (R Z7541 u82 82) u118 118),Z768,Z768⟩,(R (R (R Z1975 u70 70) u98 98) u118 118),Z3049,(R (R Z6783 u68 68) u98 98)⟩,⟨⟨Z1180,(R Z7707 u118 118),Z1180,Z1180⟩,Z2209,Z3335,(R (R Z6956 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7309 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1445 96),(R u112 Z2430 112),Z3741⟩,⟨⟨Z548,(R Z7449 u98 98),Z548,Z548⟩,(R u96 Z1652 96),Z2817,Z5603⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z7563 u82 82),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,Z2016,Z3133,(R (R Z6813 u68 68) u118 118)⟩,⟨⟨(R u96 Z1235 96),(R Z7741 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2237,Z3428,(R (R Z6997 u70 70) u98 98)⟩⟩,⟨⟨⟨Z320,(R Z7348 u118 118),Z320,Z320⟩,Z1499,(R u112 Z2483 112),Z3852⟩,⟨⟨Z631,(R Z7493 u82 82),Z631,Z631⟩,(R Z1812 u97 97),(R u116 Z2885 116),(R (R Z6363 u82 82) u98 98)⟩,⟨⟨Z997,Z7604,Z997,Z997⟩,(R u112 Z2065 112),(R Z3208 u118 118),(R Z6848 u68 68)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7764 u98 98),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2312,Z3500,Z7055⟩⟩,⟨⟨⟨Z389,Z7375,Z389,Z389⟩,(R u96 Z1548 96),(R u113 Z2612 113),Z3881⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7522 u82 82) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1897 u33 33) u53 53),Z2991,(R (R Z6738 u68 68) u98 98)⟩,⟨⟨(R u21 Z1105 21),Z7630,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2136,(R u48 (R u32 Z3284 32) 48),(R (R Z6896 u70 70) u118 118)⟩,⟨⟨Z1360,Z7812,Z1360,Z1360⟩,Z2339,Z3560,(R Z7092 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z7153 u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1405,(R u112 Z2386 112),Z3663⟩,⟨⟨(R u74 (R u66 Z505 66) 74),(R Z7413 u98 98),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,(R u96 Z1607 96),(R u50 Z2753 50),Z5289⟩,⟨⟨Z774,(R Z7545 u82 82),Z774,Z774⟩,Z1989,Z3075,(R (R (R Z6796 u68 68) u82 82) u98 98)⟩,⟨⟨Z1192,(R Z7713 u118 118),Z1192,Z1192⟩,Z2224,Z3352,(R Z6962 u70 70)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z7313 u82 82),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u96 Z1452 96),(R u112 Z2434 112),Z3763⟩,⟨⟨(R Z561 u73 73),(R Z7463 u118 118),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1658 96),Z2834,Z5746⟩,⟨⟨Z944,(R Z7578 u98 98),Z944,Z944⟩,Z2021,Z3146,(R Z6817 u68 68)⟩,⟨⟨(R u96 Z1245 96),(R Z7746 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2241,Z3446,(R Z7001 u70 70)⟩⟩,⟨⟨⟨Z346,(R Z7354 u98 98),Z346,Z346⟩,Z1508,(R u113 Z2515 113),Z3857⟩,⟨⟨Z637,(R Z7498 u82 82),Z637,Z637⟩,(R (R Z1817 u67 67) u97 97),(R u113 Z2927 113),(R Z6397 u82 82)⟩,⟨⟨(R u21 Z1044 21),Z7609,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u112 Z2074 112),Z3234,(R (R Z6858 u68 68) u118 118)⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7768 u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2318,Z3506,(R Z7072 u98 98)⟩⟩,⟨⟨⟨(R Z404 u68 68),Z7392,(R Z404 u68 68),(R Z404 u68 68)⟩,Z1572,(R u113 Z2616 113),Z4804⟩,⟨⟨(R u74 Z704 74),(R (R Z7527 u82 82) u98 98),(R u74 Z704 74),(R u74 Z704 74)⟩,(R (R Z1919 u69 69) u97 97),(R Z2997 u114 114),(R Z6746 u68 68)⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R Z7689 u98 98),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,(R Z2162 u10 10),(R u112 (R u96 Z3310 96) 112),(R (R Z6922 u70 70) u98 98)⟩,⟨⟨Z1375,Z7816,Z1375,Z1375⟩,Z2344,Z3594,(R Z7102 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7169,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1409,(R u112 Z2390 112),Z3670⟩,⟨⟨Z524,Z7422,Z524,Z524⟩,(R u96 Z1643 96),Z2796,Z5463⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7550 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1996,Z3105,(R (R (R Z6801 u68 68) u82 82) u118 118)⟩,⟨⟨(R Z1196 u85 85),(R Z7726 u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2229,Z3378,(R Z6983 u70 70)⟩⟩,⟨⟨⟨Z267,(R Z7318 u82 82),Z267,Z267⟩,(R u21 Z1477 21),(R u48 Z2471 48),Z3821⟩,⟨⟨(R u74 Z594 74),Z7483,(R u74 Z594 74),(R u74 Z594 74)⟩,(R (R Z1734 u2 2) u33 33),Z2838,(R Z6067 u70 70)⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7589 u98 98),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2027,Z3156,(R (R Z6839 u68 68) u98 98)⟩,⟨⟨Z1255,(R Z7751 u98 98),Z1255,Z1255⟩,(R u112 Z2273 112),Z3455,(R (R Z7011 u70 70) u118 118)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z7359 u98 98),(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1517 u85 85),(R u50 (R u49 Z2529 49) 50),Z3868⟩,⟨⟨Z643,(R Z7513 u82 82),Z643,Z643⟩,Z1827,(R u113 Z2934 113),(R (R Z6718 u68 68) u70 70)⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z7617,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R (R Z2107 u33 33) u57 57),Z3258,(R (R Z6875 u68 68) u118 118)⟩,⟨⟨Z1316,(R Z7788 u118 118),Z1316,Z1316⟩,Z2330,Z3524,(R Z7082 u82 82)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z7397,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1578 32),(R u116 (R Z2675 u114 114) 116),Z4888⟩,⟨⟨Z741,(R Z7531 u82 82),Z741,Z741⟩,Z1924,(R (R Z3020 u51 51) u57 57),(R Z6768 u68 68)⟩,⟨⟨(R u21 Z1159 21),(R Z7694 u98 98),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u74 Z2169 74),Z3321,(R (R Z6946 u70 70) u82 82)⟩,⟨⟨Z1389,(R Z7844 u118 118),Z1389,Z1389⟩,Z2348,Z3616,Z7106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7129 u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1398,Z7850,Z1398,Z1398⟩,(R u48 Z2361 48),Z3642⟩,⟨⟨(R u74 Z498 74),(R Z7403 u82 82),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1600 96),(R u113 Z2718 113),Z5211⟩,⟨⟨Z764,(R Z7537 u82 82),Z764,Z764⟩,Z1934,Z3046,(R Z6778 u68 68)⟩,⟨⟨(R u21 Z1164 21),Z7701,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2203,Z3328,(R (R Z6952 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7303,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1425 32),(R u48 Z2411 48),Z3706⟩,⟨⟨Z533,(R Z7445 u98 98),Z533,Z533⟩,(R u96 Z1648 96),(R (R Z2813 u51 51) u53 53),Z5537⟩,⟨⟨(R u50 Z896 50),(R (R Z7560 u82 82) u118 118),(R u50 Z896 50),(R u50 Z896 50)⟩,Z2013,(R Z3128 u57 57),(R (R Z6808 u68 68) u98 98)⟩,⟨⟨(R u32 Z1212 32),(R Z7738 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2234,Z3397,(R (R Z6993 u70 70) u98 98)⟩⟩,⟨⟨⟨Z300,Z7328,Z300,Z300⟩,(R u21 Z1486 21),(R u112 Z2477 112),Z3829⟩,⟨⟨Z622,(R Z7490 u82 82),Z622,Z622⟩,(R (R Z1789 u33 33) u51 51),(R u116 Z2872 116),(R Z6359 u82 82)⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z7596 u98 98),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u112 Z2058 112),Z3191,(R (R Z6845 u68 68) u98 98)⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R Z7761 u98 98) u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2286 112),Z3467,(R (R Z7030 u70 70) u118 118)⟩⟩,⟨⟨⟨Z365,Z7369,Z365,Z365⟩,(R u32 Z1535 32),(R u116 (R u113 Z2603 113) 116),Z3873⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7519 u82 82),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1873,(R u50 Z2964 50),(R (R Z6734 u68 68) u82 82)⟩,⟨⟨(R u21 Z1101 21),Z7627,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R Z2133 u73 73) u97 97),(R u48 (R u32 Z3274 32) 48),(R (R Z6887 u70 70) u82 82)⟩,⟨⟨Z1340,(R Z7808 u118 118),Z1340,Z1340⟩,Z2336,Z3555,(R Z7088 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7135 u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1402,(R u112 Z2377 112),Z3649⟩,⟨⟨(R u74 (R u66 Z502 66) 74),(R Z7408 u82 82),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,(R u96 Z1604 96),(R u50 Z2746 50),Z5242⟩,⟨⟨Z771,(R Z7542 u82 82),Z771,Z771⟩,(R (R (R Z1976 u70 70) u98 98) u118 118),Z3050,(R Z6792 u68 68)⟩,⟨⟨Z1181,Z7708,Z1181,Z1181⟩,Z2217,Z3339,(R (R Z6957 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7310 u82 82) u98 98),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1446 96),(R u112 Z2431 112),Z3756⟩,⟨⟨Z557,(R Z7451 u98 98),Z557,Z557⟩,(R u96 Z1654 96),Z2823,Z5662⟩,⟨⟨Z936,(R Z7564 u82 82),Z936,Z936⟩,Z2018,Z3139,(R Z6814 u68 68)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7743 u98 98) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2238,Z3430,(R (R Z6998 u70 70) u98 98)⟩⟩,⟨⟨⟨Z321,Z7349,Z321,Z321⟩,Z1502,(R u112 Z2487 112),Z3854⟩,⟨⟨Z632,(R Z7494 u82 82),Z632,Z632⟩,(R (R Z1813 u67 67) u97 97),(R Z2890 u118 118),(R (R Z6364 u82 82) u98 98)⟩,⟨⟨(R u116 Z1022 116),Z7605,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u112 Z2067 112),Z3211,(R (R Z6851 u68 68) u118 118)⟩,⟨⟨(R Z1302 u81 81),(R Z7765 u98 98),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2313,Z3501,Z7057⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),(R Z7388 u118 118),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,(R u96 Z1549 96),(R u113 Z2613 113),Z3886⟩,⟨⟨Z671,(R (R Z7523 u82 82) u98 98),Z671,Z671⟩,Z1899,(R Z2993 u114 114),(R (R Z6743 u68 68) u118 118)⟩,⟨⟨Z1121,Z7631,Z1121,Z1121⟩,Z2138,(R u112 (R u96 Z3300 96) 112),(R Z6900 u70 70)⟩,⟨⟨Z1370,Z7813,Z1370,Z1370⟩,Z2340,Z3561,(R Z7093 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z7156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1406,(R u112 Z2387 112),Z3665⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z7415,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1608 96),Z2754,Z5291⟩,⟨⟨Z775,(R (R Z7547 u82 82) u118 118),Z775,Z775⟩,Z1990,(R u116 Z3080 116),(R (R Z6797 u68 68) u82 82)⟩,⟨⟨Z1193,Z7715,Z1193,Z1193⟩,Z2226,Z3359,(R Z6963 u70 70)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7315 u82 82) u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1456 96),(R u112 Z2435 112),Z3764⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7480 u118 118),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u50 Z1724 50),Z2835,Z5749⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7583 u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2022,Z3147,(R (R Z6829 u68 68) u98 98)⟩,⟨⟨(R u96 Z1247 96),(R Z7747 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2243 48),Z3447,(R (R Z7004 u70 70) u118 118)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7355 u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1511,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3860⟩,⟨⟨Z638,(R Z7499 u82 82),Z638,Z638⟩,Z1818,(R u113 Z2928 113),(R (R Z6550 u98 98) u118 118)⟩,⟨⟨(R u21 Z1056 21),Z7610,(R u21 Z1056 21),(R u21 Z1056 21)⟩,(R u112 Z2076 112),Z3248,(R Z6859 u68 68)⟩,⟨⟨Z1307,Z7772,Z1307,Z1307⟩,Z2326,Z3519,(R Z7077 u118 118)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z7393,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,(R u32 Z1575 32),(R u113 Z2617 113),Z4814⟩,⟨⟨(R u74 Z716 74),(R (R Z7528 u82 82) u98 98),(R u74 Z716 74),(R u74 Z716 74)⟩,(R (R Z1920 u69 69) u97 97),Z2999,(R Z6747 u68 68)⟩,⟨⟨Z1148,(R Z7690 u98 98),Z1148,Z1148⟩,Z2165,Z3317,(R (R Z6932 u70 70) u82 82)⟩,⟨⟨Z1376,(R Z7824 u118 118),Z1376,Z1376⟩,Z2345,Z3613,Z7103⟩⟩⟩,⟨⟨⟨⟨Z113,Z7172,Z113,Z113⟩,Z1410,(R u48 Z2405 48),Z3699⟩,⟨⟨Z525,(R Z7434 u98 98),Z525,Z525⟩,(R u96 Z1644 96),Z2797,Z5494⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7551 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2004,Z3108,(R (R Z6802 u68 68) u82 82)⟩,⟨⟨(R Z1197 u85 85),(R Z7733 u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2230,Z3384,(R (R Z6987 u70 70) u118 118)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z7319 u82 82),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u21 Z1480 21),(R u112 Z2472 112),Z3822⟩,⟨⟨(R u74 Z595 74),Z7484,(R u74 Z595 74),(R u74 Z595 74)⟩,Z1765,Z2839,(R Z6115 u82 82)⟩,⟨⟨Z967,(R (R Z7592 u98 98) u118 118),Z967,Z967⟩,Z2028,Z3157,(R (R Z6840 u68 68) u98 98)⟩,⟨⟨Z1266,(R Z7752 u98 98),Z1266,Z1266⟩,(R u112 Z2274 112),Z3460,(R Z7012 u70 70)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7360 u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1518 u85 85),(R u50 (R u49 Z2530 49) 50),Z3869⟩,⟨⟨Z644,(R Z7514 u82 82),Z644,Z644⟩,(R u116 Z1850 116),(R u113 Z2936 113),(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7623 u118 118),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R (R Z2108 u33 33) u57 57),Z3259,(R (R Z6876 u68 68) u118 118)⟩,⟨⟨(R Z1333 u10 10),(R Z7789 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2331,Z3525,(R Z7084 u82 82)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z7398 u82 82),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1579 32),(R u116 (R Z2676 u114 114) 116),Z4978⟩,⟨⟨Z747,(R Z7532 u82 82),Z747,Z747⟩,Z1929,(R (R Z3023 u51 51) u57 57),(R (R Z6769 u68 68) u98 98)⟩,⟨⟨(R u21 Z1160 21),(R Z7695 u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u74 Z2172 74),Z3323,(R (R Z6948 u70 70) u82 82)⟩,⟨⟨Z1390,(R Z7846 u118 118),Z1390,Z1390⟩,(R u48 Z2349 48),Z3617,(R Z7118 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z7132 u98 98) u118 118),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z1399,Z7851,Z1399,Z1399⟩,(R u48 Z2364 48),Z3644⟩,⟨⟨(R u74 (R u66 Z499 66) 74),(R Z7404 u82 82),(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,(R u96 Z1601 96),(R u113 Z2719 113),Z5227⟩,⟨⟨Z765,(R Z7538 u82 82),Z765,Z765⟩,Z1943,Z3047,(R (R Z6779 u68 68) u82 82)⟩,⟨⟨Z1167,Z7703,Z1167,Z1167⟩,Z2204,Z3331,(R (R (R Z6954 u70 70) u82 82) u118 118)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z7306,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1440 96),(R u112 Z2428 112),Z3707⟩,⟨⟨Z536,(R Z7446 u98 98),Z536,Z536⟩,(R u96 Z1649 96),Z2815,Z5564⟩,⟨⟨(R u50 Z898 50),(R Z7561 u82 82),(R u50 Z898 50),(R u50 Z898 50)⟩,Z2014,(R (R Z3130 u53 53) u57 57),(R Z6809 u68 68)⟩,⟨⟨(R u32 Z1221 32),(R Z7739 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2235,Z3424,(R (R Z6994 u70 70) u98 98)⟩⟩,⟨⟨⟨Z310,Z7331,Z310,Z310⟩,Z1489,(R u112 Z2478 112),Z3830⟩,⟨⟨Z628,(R (R Z7491 u82 82) u98 98),Z628,Z628⟩,(R (R Z1791 u33 33) u51 51),(R u116 Z2873 116),(R (R Z6361 u82 82) u98 98)⟩,⟨⟨Z989,(R Z7600 u118 118),Z989,Z989⟩,(R u112 Z2061 112),(R Z3206 u118 118),(R (R Z6846 u68 68) u98 98)⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R (R Z7762 u98 98) u118 118),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,Z2295,Z3488,(R Z7031 u70 70)⟩⟩,⟨⟨⟨Z366,(R Z7372 u118 118),Z366,Z366⟩,(R u96 Z1546 96),(R u116 (R u113 Z2604 113) 116),Z3874⟩,⟨⟨(R Z668 u69 69),(R Z7520 u82 82),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1894 u33 33) u53 53),Z2965,(R Z6735 u68 68)⟩,⟨⟨(R u21 Z1102 21),Z7628,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R (R Z2134 u73 73) u97 97),(R u48 (R u32 Z3280 32) 48),(R (R Z6891 u70 70) u98 98)⟩,⟨⟨(R u74 Z1343 74),(R Z7809 u118 118),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2337,Z3557,(R (R Z7090 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7136 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1403,(R u112 Z2378 112),Z3651⟩,⟨⟨(R u74 (R u66 Z503 66) 74),(R Z7409 u82 82),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,(R u96 Z1605 96),(R u50 Z2747 50),Z5265⟩,⟨⟨Z772,(R Z7543 u82 82),Z772,Z772⟩,Z1977,Z3051,(R (R Z6793 u68 68) u82 82)⟩,⟨⟨Z1184,Z7710,Z1184,Z1184⟩,Z2219,Z3343,(R (R Z6958 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z7311 u82 82),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u96 Z1450 96),(R u112 Z2432 112),Z3758⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7452 u98 98),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u96 Z1655 96),Z2827,Z5724⟩,⟨⟨Z941,(R Z7565 u82 82),Z941,Z941⟩,Z2019,Z3141,(R Z6815 u68 68)⟩,⟨⟨(R u96 Z1238 96),(R Z7744 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2239,Z3443,(R (R Z6999 u70 70) u98 98)⟩⟩,⟨⟨⟨Z323,Z7351,Z323,Z323⟩,Z1504,(R u113 Z2511 113),Z3855⟩,⟨⟨Z633,(R (R Z7496 u82 82) u118 118),Z633,Z633⟩,(R (R Z1814 u67 67) u97 97),(R u113 Z2921 113),(R (R Z6382 u82 82) u118 118)⟩,⟨⟨(R u116 Z1024 116),(R Z7607 u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u112 Z2070 112),Z3222,(R Z6852 u68 68)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7766 u98 98),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2314,Z3503,(R Z7058 u98 98)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R Z7389 u118 118),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,(R u96 Z1558 96),(R u113 Z2614 113),Z4773⟩,⟨⟨(R Z697 u10 10),(R (R Z7524 u82 82) u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1900,(R Z2994 u114 114),(R Z6744 u68 68)⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z7632,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,Z2141,(R u112 (R u96 Z3306 96) 112),(R (R Z6918 u70 70) u82 82)⟩,⟨⟨Z1371,Z7814,Z1371,Z1371⟩,Z2341,Z3564,(R Z7094 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z7164 u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1407,(R u112 Z2388 112),Z3666⟩,⟨⟨Z512,Z7416,Z512,Z512⟩,(R u32 Z1627 32),(R Z2758 u53 53),Z5419⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7548 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1993,(R u116 Z3093 116),(R (R Z6798 u68 68) u82 82)⟩,⟨⟨Z1194,(R Z7723 u118 118),Z1194,Z1194⟩,Z2227,Z3372,(R (R Z6966 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R Z7316 u82 82),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R u96 Z1457 96),(R u112 Z2436 112),Z3810⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7481 u118 118),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u50 Z1726 50),Z2836,Z5827⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7585,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2024,Z3151,(R (R Z6834 u68 68) u118 118)⟩,⟨⟨Z1250,(R (R Z7749 u98 98) u118 118),Z1250,Z1250⟩,(R u48 Z2249 48),Z3449,(R Z7005 u70 70)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7357 u98 98) u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1514 u85 85),(R u50 (R u49 Z2527 49) 50),Z3861⟩,⟨⟨Z639,(R Z7500 u82 82),Z639,Z639⟩,Z1822,(R u113 Z2930 113),(R (R Z6552 u98 98) u118 118)⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z7611,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2083,Z3249,(R Z6862 u68 68)⟩,⟨⟨Z1309,Z7774,Z1309,Z1309⟩,Z2327,Z3521,Z7078⟩⟩,⟨⟨⟨(R u1 Z417 1),Z7394,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1576 32),(R u116 Z2673 116),Z4825⟩,⟨⟨Z724,(R (R Z7529 u82 82) u98 98),Z724,Z724⟩,(R (R Z1922 u69 69) u97 97),Z3006,(R (R Z6765 u68 68) u82 82)⟩,⟨⟨(R u21 Z1151 21),(R (R Z7692 u98 98) u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u74 Z2166 74),Z3319,(R (R Z6936 u70 70) u98 98)⟩,⟨⟨Z1380,Z7827,Z1380,Z1380⟩,Z2346,Z3614,Z7104⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7293 u82 82),Z161,Z161⟩,Z1411,(R u48 Z2406 48),Z3701⟩,⟨⟨Z529,Z7435,Z529,Z529⟩,(R u96 Z1645 96),Z2807,Z5521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7557 u82 82) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2007,Z3109,(R (R Z6803 u68 68) u82 82)⟩,⟨⟨(R Z1198 u85 85),(R Z7734 u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2231,Z3385,(R Z6988 u70 70)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z7322 u98 98),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u21 Z1483 21),(R u112 Z2473 112),Z3823⟩,⟨⟨(R Z616 u68 68),Z7486,(R Z616 u68 68),(R Z616 u68 68)⟩,Z1770,Z2840,Z6259⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z7593 u98 98),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z2029,Z3158,(R (R Z6841 u68 68) u98 98)⟩,⟨⟨(R Z1275 u17 17),(R Z7753 u98 98),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u112 Z2275 112),Z3462,(R Z7014 u70 70)⟩⟩,⟨⟨⟨Z353,(R Z7361 u98 98),Z353,Z353⟩,(R u32 Z1521 32),(R u50 (R u49 Z2531 49) 50),Z3870⟩,⟨⟨Z648,(R Z7515 u82 82),Z648,Z648⟩,(R u116 Z1852 116),(R u113 Z2937 113),(R (R (R Z6726 u68 68) u70 70) u118 118)⟩,⟨⟨(R u21 Z1096 21),(R Z7624 u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2109 u33 33) u57 57),Z3260,(R (R Z6877 u68 68) u118 118)⟩,⟨⟨(R u74 Z1336 74),Z7792,(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2332,Z3528,(R (R Z7085 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z7400 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1580 32),(R u116 (R Z2677 u114 114) 116),Z5060⟩,⟨⟨Z749,(R (R Z7534 u82 82) u118 118),Z749,Z749⟩,Z1930,(R (R Z3025 u51 51) u57 57),(R Z6771 u68 68)⟩,⟨⟨(R u21 Z1161 21),(R Z7696 u98 98),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2189,Z3325,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨⟨Z1394,(R Z7847 u118 118),Z1394,Z1394⟩,(R u48 Z2350 48),Z3618,(R Z7123 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24470 ok24470)
