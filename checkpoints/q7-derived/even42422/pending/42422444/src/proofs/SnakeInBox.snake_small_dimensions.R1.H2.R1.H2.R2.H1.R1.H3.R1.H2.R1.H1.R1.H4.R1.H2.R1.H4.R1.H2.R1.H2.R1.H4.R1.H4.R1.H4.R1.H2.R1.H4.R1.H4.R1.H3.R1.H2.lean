import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s39112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 9076897047244492931098) (lf 57349)) (node (lf 270367) (lf 7379409283991684235292) (lf 270367) (lf 270367)) (node (lf 1736904) (lf 9372063014101892137072) (lf 1736904) (lf 1736904)) (node (lf 14967070935) (lf 891787497708077064) (lf 14967070935) (lf 14967070935))) (node (node (lf 5033271307) (lf 3359067) (lf 945864778902454322) (lf 5033271307)) (node (lf 1351112876781576204) (lf 7822176178857304195102) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1712333) (lf 909815644944941070) (lf 1712333) (lf 1712333)) (node (lf 1957999) (lf 747674507313201164) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 7600833256674315042832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538661834789) (lf 7379517376979811090472) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 1157555957124677668) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672231) (lf 9224110705267177717774) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416393353) (lf 9297915701458217795608) (lf 12416393353) (lf 12416393353)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1108019659557224564) (lf 16711885001) (lf 16711885001)) (node (lf 140204578693311) (lf 134148203626518) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1125990074983792676) (lf 1543577607)) (node (lf 98967590600869) (lf 7895963154052764991516) (lf 98967590600869) (lf 98967590600869)) (node (lf 1035945575462789254) (lf 891801246032773128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 106390194915959185433296928) (lf 9224281838754483224584) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 15944059559947) (lf 3408241) (lf 1126030756914511922) (lf 15944059559947)) (node (lf 1433647) (lf 6863008537417445982238) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 141298384551958) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317645164718) (lf 7748524300655548481548) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 97316511015049) (lf 8043681215233716191248) (lf 97316511015049) (lf 97316511015049)) (node (lf 30239992635415) (lf 8043681228427855724584) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 1157559255793827878) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259286072) (lf 7453376396575170412558) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 87421711769747) (lf 9297942723055982067736) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091061) (lf 9371927874227233570870) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 9224002615577585745928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 1108000964973576214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3440961) (lf 9076870031144286797860) (lf 1122313)) (node (lf 1035923583082487942) (lf 8855256896282189807644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270217) (lf 738678858970333196) (lf 14564270217) (lf 14564270217)) (node (lf 1982694) (lf 7748272099076415275020) (lf 1982694) (lf 1982694))) (node (node (lf 112710479126669) (lf 3506553) (lf 9224471024023693590598) (lf 112710479126669)) (node (lf 12819226767) (lf 9298059819944828796958) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491791) (lf 141304022384662) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 9224443970540092112908) (lf 2007157) (lf 2007157))) (node (node (lf 12147957907) (lf 7895909108658213191704) (lf 12147957907) (lf 12147957907)) (node (lf 8120639543) (lf 8043618180232095678508) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 909835987185123398) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229371) (lf 9076870019049658892302) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8043618172539944263818) (lf 7379535382582227583000) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 891787497707847688) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 7305658335394219212826) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 7748542329347709157414) (lf 110510650499207)) (node (lf 11879653541) (lf 9371900838335818137628) (lf 11879653541) (lf 11879653541)) (node (lf 113263389532298) (lf 1157559254048997388) (lf 113263389532298) (lf 113263389532298)) (node (lf 16174882985) (lf 693631311784656908) (lf 16174882985) (lf 16174882985))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 9224471030620763357266) (lf 81604190059559036492267526)) (node (lf 11879702697) (lf 7379472340983537303592) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 1098966830100152346) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 693632411296284686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650343447) (lf 9150296712871999160344) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9371909855430677545006) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1098989370558283850) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 945846087204503574) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615939724) (lf 9150512885654113337368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 9371927887421373104206) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 6125057697579801018376) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 8781541976481743814682) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 7305658340891777351716) (lf 155655)) (node (lf 1319071) (lf 8043492070646436053020) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 88521021857818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 1098953083654127624) (lf 14967038159) (lf 14967038159))) (node (node (lf 9814001127880497659915) (lf 3408225) (lf 1126008766681628722) (lf 9814001127880497659915)) (node (lf 11879686285) (lf 6715389548831227346974) (lf 11879686285) (lf 11879686285)) (node (lf 1679501) (lf 945833995731091470) (lf 1679501) (lf 1679501)) (node (lf 69826438094895) (lf 8781397853597086302220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574514024582) (lf 8855220860888101011472) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950966136882) (lf 8043600163634562908200) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 981902380739747986) (lf 1157562554194542628) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310421687) (lf 7748380186566983991310) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 32437673631771) (lf 7600833261072361553944) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 8855364996966898057270) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278219) (lf 1157562559697469558) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881521099733975230) (lf 945864778902454294) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 9002902910864219226148) (lf 2617368583)) (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 1477229061658452038) (lf 1157540562082611208) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2105567) (lf 9003083039456151584776) (lf 2105567) (lf 2105567))) (node (node (lf 24740957921293) (lf 3506545) (lf 8781560015069509140550) (lf 24740957921293)) (node (lf 61027123585063) (lf 9371765731446508404766) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 141300532297750) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 9224263826554996965388) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252833928) (lf 9371873810140984098832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 9150512894450206359592) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777877) (lf 108862456250418) (lf 1777877) (lf 1777877)) (node (lf 16712114361) (lf 9076689875064563744782) (lf 16712114361) (lf 16712114361))) (node (node (lf 102814874558611) (lf 7600869289869380583448) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9298276005921082507318) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 639585917232857096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 1108019656671526934) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 909818389160411174) (lf 22541666164741)) (node (lf 22542605918217) (lf 7527109337371195686940) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1157516373094875148) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 9224011624975863758860) (lf 1892551) (lf 1892551))) (node (node (lf 918820095555379338) (lf 3244411) (lf 9076743951245441122378) (lf 918820095555379338)) (node (lf 131404458746023) (lf 8043708244528061857822) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 747686059164614682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 738668406630432782) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670931) (lf 6346391613663047041048) (lf 14295670931) (lf 14295670931)) (node (lf 3825541145) (lf 9372062976718496792620) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 1071965573770756166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578660539) (lf 9224480000436622770190) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025421) (lf 7600959361861928157208) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 9372062984415078187066) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1098953083653898248) (lf 6241869901) (lf 6241869901)) (node (lf 3391755) (lf 9002758790178584969242) (lf 3391755) (lf 3391755)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 9224281855247157641254) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 9298140883638609985564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493458444) (lf 88520215674894) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131956832010408) (lf 8781343810401557757964) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 96216999387275) (lf 5829873768000938803216) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 7379481348182792060968) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 1125988427864424474) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 8781343811501069385742) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447049751) (lf 6420223625954293252120) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450035) (lf 9372062977818008420398) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 1126010968322555978) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 1125990074983677974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52231030431771) (lf 9371900836136794882072) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 8043744303011894837332) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 7748371176069194350600) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 7748542322750639390746) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9002758795676143108132) (lf 1204359)) (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849094) (lf 1157503178686709768) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 14966972575) (lf 8781541966586139164680) (lf 14966972575) (lf 14966972575))) (node (node (lf 13624254603) (lf 3514795) (lf 1107996566926999602) (lf 13624254603)) (node (lf 1417381) (lf 7379481342685233922078) (lf 1417381) (lf 1417381)) (node (lf 61028331806791) (lf 1157560353694859278) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648386740299874350) (lf 891789696731332620) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 26939175854089) (lf 7527091316375616405520) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 7600896320263237877800) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1157533967026012198) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968232630) (lf 9224119712466432475150) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673615371) (lf 6862972505321892069400) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 6124949611188743929864) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056895) (lf 1126008766681628694) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 8781559996377811468324) (lf 4765048839)) (node (lf 1324087980348203014) (lf 9297933718055750565916) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270279) (lf 1107974028146950152) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 9224470989938833129480) (lf 1810593) (lf 1810593))) (node (node (lf 80999653353768227677749252) (lf 3277175) (lf 8781596043866528170054) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8855274911780210950174) (lf 11879702695) (lf 11879702695)) (node (lf 131405532717255) (lf 141301337702422) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974449) (lf 9076707888363561631756) (lf 1974449) (lf 1974449))) (node (node (lf 5570224147) (lf 9372080975723843518480) (lf 5570224147) (lf 5570224147)) (node (lf 104465954168998) (lf 9372026945722454507560) (lf 104465954168998) (lf 104465954168998)) (node (lf 1761367) (lf 115459526115378) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 9002920913168100835342) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776339) (lf 7527091320773662916632) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 8781289765007005958152) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 7305649328194964455450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 1107976775717503014) (lf 40133852274697)) (node (lf 10920724719606218129416) (lf 9150422815860589019164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12175256455500821782538) (lf 1157533965281181708) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911015) (lf 891789696731103244) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3391869) (lf 9224444004624952574026) (lf 1171471)) (node (lf 3288719401) (lf 8043744273325080887326) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 8389566517) (lf 909805195020648462) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670941) (lf 6862900447727854010392) (lf 14295670941) (lf 14295670941)) (node (lf 12416639145) (lf 9150404811357684154414) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1157559257941311558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 909811792090447894) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478164982626875817996) (lf 8855337958876459368472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 499769) (lf 8043744299713359953998) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 6125012661583527231496) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 909811792090644506) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309946753158) (lf 3277139) (lf 9224317884044176670758) (lf 756688309946753158)) (node (lf 12550791307) (lf 6346436652957855711262) (lf 12550791307) (lf 12550791307)) (node (lf 14027432139) (lf 738668406630522894) (lf 14027432139) (lf 14027432139)) (node (lf 16980517037) (lf 738667308058443788) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938927759) (lf 7895909104260166680592) (lf 96217938927759) (lf 96217938927759)) (node (lf 11289668611578937106450) (lf 6715425583125804515368) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8855378520966094717072) (lf 891802896977936420) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 6125057700878335901710) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84023517546408279781031942) (lf 7379454317788934766616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751533025091610) (lf 9371900851529957670964) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 1157559258746617938) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663423) (lf 945847186716147734) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664369572614550798350) (lf 9372026936926361485336) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9372062998708729348180) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 747672308289945608) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9224281848650087874586) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483101701) (lf 3457321) (lf 909817289648783396) (lf 2483101701)) (node (lf 2751766533) (lf 6715371533333206204444) (lf 2751766533) (lf 2751766533)) (node (lf 127007083520135) (lf 738678858701897736) (lf 127007083520135) (lf 127007083520135)) (node (lf 778329) (lf 7748542312855034740744) (lf 778329) (lf 778329))) (node (node (lf 1269899) (lf 3285391) (lf 1108000964973576242) (lf 1269899)) (node (lf 11879686309) (lf 9371729702649489375262) (lf 11879686309) (lf 11879686309)) (node (lf 43435743043599) (lf 141297579147286) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452463) (lf 1098955282677383180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429036952849072140) (lf 7600896307069098344464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 7527172394363048755240) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531287651155091538) (lf 1157540564095877158) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 66528440393817) (lf 1071934784022134798) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85231410240267290920763402) (lf 7822203197156533583896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 9298122883533751631926) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 7748263089678137262088) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 1107996566926999574) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 8781596025174830497828) (lf 11208351879)) (node (lf 127004935774343) (lf 6863008536317934354460) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512009) (lf 88520081457164) (lf 13490512009) (lf 13490512009)) (node (lf 2105553) (lf 6124958620587021942796) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787531) (lf 3408249) (lf 9003083073541012045894) (lf 112709673787531)) (node (lf 131403519221903) (lf 7527172388865490616350) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 141303619682326) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 9076743917160580661260) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269907) (lf 6715317487938654404632) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 6863008545114027376684) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907539) (lf 141303619682354) (lf 65427317907539) (lf 65427317907539)) (node (lf 1702428837122097210) (lf 9002956941965119864846) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120409073868939) (lf 8043600154838469885976) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 9371873833230728282170) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 693629111150755848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 9002749782979330211866) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 8781541983078813581350) (lf 79791760533807327459983364)) (node (lf 11342766245) (lf 7896134290838605381660) (lf 11342766245) (lf 11342766245)) (node (lf 120410416455883) (lf 945844441829752844) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999689) (lf 1107962482066112524) (lf 16711999689) (lf 16711999689))) (node (node (lf 25840603750411) (lf 3506557) (lf 9003083080138081812562) (lf 25840603750411)) (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 945844442769276954) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 1107963581577740302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313417874) (lf 7822131139562495524888) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 945866983227408458) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084829) (lf 747687700647411734) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12684861595) (lf 7600977376260437671960) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 9371909873022863589454) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7748326140072920563720) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 1107970178647736346) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 9076897053841562697766) (lf 900812294652559497)) (node (lf 12483657866) (lf 6862945487022662680606) (lf 12483657866) (lf 12483657866)) (node (lf 13758980237) (lf 88520215904270) (lf 13758980237) (lf 13758980237)) (node (lf 16913399980) (lf 8781388846397831544844) (lf 16913399980) (lf 16913399980))) (node (node (lf 96217938911367) (lf 7526983229984559317008) (lf 96217938911367) (lf 96217938911367)) (node (lf 1378133375436873746) (lf 7896017203845363302440) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1522263958689046546) (lf 945846092506480676) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1684412239320891446) (lf 7748371179367729233934) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330573015638421454856) (lf 7895963151853741735960) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16845889723) (lf 8043618185729653817398) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1099009161767583854) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 108856349179926) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999903581619609754) (lf 6346391615862070296604) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14295867593) (lf 9372062999808240975958) (lf 14295867593) (lf 14295867593)) (node (lf 8523604055) (lf 8781397851398063046664) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 9224317877447106904090) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 9224470999834437779482) (lf 90117)) (node (lf 270365) (lf 7526983236581629083676) (lf 270365) (lf 270365)) (node (lf 1736908) (lf 9372081028500401651824) (lf 1736908) (lf 1736908)) (node (lf 14967070927) (lf 909801896485994504) (lf 14967070927) (lf 14967070927))) (node (node (lf 1812062219) (lf 3391835) (lf 1071965570347876402) (lf 1812062219)) (node (lf 1351112876580175884) (lf 7895963155152276619294) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14027432077) (lf 1157536164438687758) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 7305658327697637818380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842263877932630150) (lf 7895981161854204739600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 7600878305864728363048) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 1098968479837356068) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672183) (lf 747675606824828942) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 9371702677753190219800) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124077) (lf 8043699250522946633782) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1157560360539963508) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388959) (lf 135247849472022) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 7453376408669798318116) (lf 2617319431)) (node (lf 11544101029) (lf 8043537106642709839900) (lf 11544101029) (lf 11544101029)) (node (lf 1035945575865442438) (lf 1157533965012746248) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1827037) (lf 8781596009781667708936) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932939) (lf 3441009) (lf 1108019656671526962) (lf 42333143932939)) (node (lf 26941189316623) (lf 7600878300367170224158) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 10804936726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788145326) (lf 8781541968785162420236) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7674566190327676371080) (lf 7896134284241535614992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 9150485872852442087464) (lf 65424633258023) (lf 65424633258023)) (node (lf 1745107) (lf 1107976778603741222) (lf 1745107) (lf 1745107)) (node (lf 13872528070710125068344) (lf 7748524301755060109326) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 87421711769739) (lf 9371729699350954491928) (lf 87421711769739) (lf 87421711769739)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 639585915353808904) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1099009158747635734) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3473729) (lf 9224443983734231646244) (lf 13745036271621)) (node (lf 1035927981128999046) (lf 9150404801462079504412) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646729) (lf 738667313360044044) (lf 1646729) (lf 1646729)) (node (lf 958501) (lf 8781289767206029213708) (lf 958501) (lf 958501))) (node (node (lf 112711552868493) (lf 3187075) (lf 9224480031222948347974) (lf 112711552868493)) (node (lf 16040583343) (lf 7896125284738862252062) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 738678859909857306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 9076897039547911536652) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295441555) (lf 8043483061248158040088) (lf 14295441555) (lf 14295441555)) (node (lf 3825639465) (lf 8043708252224643252268) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 1157536168196784198) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 9224443971639603740686) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8043618171440365453450) (lf 7600896311467144855576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 909801896485765128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 7453232287984164061210) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3342667) (lf 8781559997477323096102) (lf 92919001325703)) (node (lf 12416524453) (lf 8043744272225569259548) (lf 12416524453) (lf 12416524453)) (node (lf 119860459298954) (lf 1107974028415385612) (lf 119860459298954) (lf 119860459298954)) (node (lf 16711753897) (lf 7305604284502109274124) (lf 16711753897) (lf 16711753897))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 9076897093423981297774) (lf 81605370651179753903570950)) (node (lf 11879702673) (lf 7600833269868454576168) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1157559254988521498) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 7305604285601620901902) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47830836387863) (lf 9297870665461944008728) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 8855419035764380090414) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1157559258209747018) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 1071946878649925654) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1302559) (lf 9298086838244058185752) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 9372026966613175435342) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 738665109035188232) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 9002902905366661087258) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7453232293481722200100) (lf 155659)) (node (lf 1319069) (lf 8855148809891132719132) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419398) (lf 141303619682337) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587351) (lf 1107960283043086344) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3440993) (lf 945866977925742642) (lf 9597722763)) (node (lf 1450157) (lf 6862963501421172195358) (lf 1450157) (lf 1450157)) (node (lf 1695823) (lf 1157555955648282638) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253550) (lf 9002758782482003574796) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1187857) (lf 9371729694952907980816) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136868) (lf 9150404808059149271080) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089988771796639890) (lf 91270270042150) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805995245751) (lf 8781397854696597929998) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50029859676187) (lf 7895981166252251250712) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 9150512902146787754038) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 5239505895649074839560) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099197104318) (lf 1071965570347876374) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764852231) (lf 3227955) (lf 9076689887159191650340) (lf 4764852231)) (node (lf 10846928735012546469894) (lf 6862963500321660567580) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039095304) (lf 1071945231127920648) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826977) (lf 9076870015751124008968) (lf 1826977) (lf 1826977))) (node (node (lf 42333143965709) (lf 3539313) (lf 9002920943954426413126) (lf 42333143965709)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 111061479538710) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395039200477232) (lf 7748542315054057996300) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1204243) (lf 9371900831738748370960) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 7896161319033439420456) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 141300532297778) (lf 16443482325) (lf 16443482325)) (node (lf 9445854497302812229816) (lf 9224263827654508593166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558603) (lf 7896017195049270280216) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 7305550239107557474312) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 1126034055449444374) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 945847186716246054) (lf 40133852209157)) (node (lf 26940786663433) (lf 7600896313666168111132) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 88520081686540) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 738667307118805004) (lf 1892519) (lf 1892519))) (node (node (lf 918828891648401546) (lf 3277179) (lf 9224317903835385970762) (lf 918828891648401546)) (node (lf 131403384938639) (lf 8855364983772758523934) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1157516374034399258) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131061) (lf 747675606019391502) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147990681) (lf 6420178589958019465240) (lf 12147990681) (lf 12147990681)) (node (lf 8120639529) (lf 8043591159733843034158) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1071965571623272518) (lf 135804250415303) (lf 135804250415303)) (node (lf 138005018534075) (lf 738675003700232214) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 51129237069837) (lf 7822320290746845429784) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1107960283042856968) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 9076545766473557393434) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187435657) (lf 3359055) (lf 8781596026274342125606) (lf 110511187435657)) (node (lf 12550791341) (lf 9371927859933582409756) (lf 12550791341) (lf 12550791341)) (node (lf 12249052440094493458444) (lf 141296773808142) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136354878521512) (lf 9002704739286475030540) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 113809185431691) (lf 6715317483540607893520) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 7600842277067709333544) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 1157562553523453978) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 9002704740385986658318) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 6641584554839210524696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 67623924949019) (lf 9372080992216517935150) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 1157562556744679498) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 91262820859926) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 8043744270026546003992) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 9371909876321398472788) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 8781388844198808289288) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 8781559990880253329434) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 9076545771971115532324) (lf 1204363)) (node (lf 3020234789) (lf 6346436651858344083484) (lf 3020234789) (lf 3020234789)) (node (lf 118211393167559) (lf 88519813021704) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 9002902895471056437256) (lf 17114587295) (lf 17114587295))) (node (node (lf 10403045515) (lf 3539297) (lf 1126010965704917042) (lf 10403045515)) (node (lf 12684992653) (lf 7600842271570151194654) (lf 12684992653) (lf 12684992653)) (node (lf 44535523106831) (lf 1125988427059118094) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 909804095509250060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 7896026197850478526480) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154597) (lf 7822257249148155150376) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045651) (lf 909818394999078950) (lf 64327672045651) (lf 64327672045651)) (node (lf 9372063017957162926262) (lf 891790796242960398) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029859659787) (lf 7379481339386699038744) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107741) (lf 8043744286519220420662) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 630578717978099720) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056893) (lf 945866977925742614) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9002920925262728740900) (lf 9597689991)) (node (lf 100617059377319) (lf 7600842270470639566876) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646791) (lf 1125988426656464904) (lf 1646791) (lf 1646791)) (node (lf 1777873) (lf 9224479997138087886856) (lf 1777873) (lf 1777873))) (node (node (lf 81000833945388945089052676) (lf 3309943) (lf 9002956972751445442630) (lf 81000833945388945089052676)) (node (lf 11879702671) (lf 9150422816960100646942) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 130852689133590) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 9224281840953506480140) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 5829873772398985314328) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974287311014) (lf 9372062974519473537064) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 141301337702450) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731871803) (lf 9076707889463073259534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194820755) (lf 7600878297068635340824) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 9298077849736501100602) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 9002650693891923230728) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 7453223280784909303834) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 1125991174495420454) (lf 40134926016521)) (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486230763086635018) (lf 909804095509110796) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577781959) (lf 909804095509020684) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3416479) (lf 9076897073632771997770) (lf 25840603766799)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1157533966220705818) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 945833992576483342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966516727954) (lf 7379409281792660979736) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416639129) (lf 9371765740242601426990) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 1107994370789785670) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135045111048782010) (lf 945840589646282774) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10478164998020239958042) (lf 9150485864056349065240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056829) (lf 8855401038958056620110) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 693629112761401352) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 945840589646479386) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900803498022609030) (lf 3293523) (lf 9003083055948826001446) (lf 900803498022609030)) (node (lf 102266259734666) (lf 6420223629252828135454) (lf 102266259734666) (lf 102266259734666)) (node (lf 114912724082829) (lf 1157515273717448718) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174915757) (lf 7305649320498383061004) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 8043483056850111528976) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378133375436881971) (lf 7379508369780556333096) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1728595) (lf 1157533966891794468) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 738668407570071566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 7527028270378879615000) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 8043744285419708792884) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 1108000967859552338) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227999) (lf 1098969576328445974) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592731) (lf 9372062965723380514840) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105521) (lf 9298140915524447191126) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 7305658325498614562824) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 8781596019677272358938) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 2483134469) (lf 3375405) (lf 945846087204618276) (lf 2483134469)) (node (lf 3557072901) (lf 6862945485923151052828) (lf 3557072901) (lf 3557072901)) (node (lf 118211393151111) (lf 747686057956655112) (lf 118211393151111) (lf 118211393151111)) (node (lf 761945) (lf 8781559980984648679432) (lf 761945) (lf 761945))) (node (node (lf 13624369291) (lf 3309935) (lf 1126015363751493682) (lf 13624369291)) (node (lf 11879686285) (lf 6862999530218191224862) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556239) (lf 90170758299670) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1107962482066341900) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849072136) (lf 8043618164838932889616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 7600959370658021179432) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531287651155116117) (lf 1071947981584711718) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528305946681) (lf 1098956382189010958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85232590831888008332066826) (lf 7895990173451506008088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980091067) (lf 9371909859828724056118) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 8781280757807751200776) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 1126010965704917014) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 9002956954059747770404) (lf 13355835527)) (node (lf 100617059360903) (lf 7527091322972686172188) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712329) (lf 725164211797442572) (lf 1712329) (lf 1712329)) (node (lf 1712289) (lf 639588116256112652) (lf 1712289) (lf 1712289))) (node (node (lf 95118293049483) (lf 3424633) (lf 9076870049835984470086) (lf 95118293049483)) (node (lf 12819226791) (lf 7822320294045380313118) (lf 12819226791) (lf 12819226791)) (node (lf 131406606491847) (lf 135250735710230) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577880275) (lf 9224317869750525509644) (lf 16577880275) (lf 16577880275))) (node (node (lf 1728659) (lf 6862891440528599253016) (lf 1728659) (lf 1728659)) (node (lf 135252682399910) (lf 8043600165833586163756) (lf 135252682399910) (lf 135252682399910)) (node (lf 52232641470487) (lf 135250735710258) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702429936633724986) (lf 9076743918260092289038) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6862900449933387776138) (lf 9150404799263056248856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 8043735281518988918842) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 738665108095549448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 9076536759274302636058) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 9002902911963730853926) (lf 79791760605864921497911300)) (node (lf 11879653543) (lf 8043708243428550230044) (lf 11879653543) (lf 11879653543)) (node (lf 120410282221707) (lf 1157540562351046668) (lf 120410282221707) (lf 120410282221707)) (node (lf 15503794345) (lf 1125976880844029964) (lf 15503794345) (lf 15503794345))) (node (node (lf 43432789794827) (lf 3359103) (lf 9076870056433054236754) (lf 43432789794827)) (node (lf 3288670225) (lf 9372026940224896368670) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 1157540563290570778) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1125977980355657742) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417880) (lf 7895918115857467949080) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 1157540566511796298) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619420) (lf 90163309215766) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345243) (lf 7822347312344609701912) (lf 14832345243) (lf 14832345243)) (node (lf 1564857) (lf 8855419053356566134862) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 9002704737087451774984) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 1125984577425653786) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3490133) (lf 9224471006431507546150) (lf 1138699)) (node (lf 12483674250) (lf 7379454321087469649950) (lf 12483674250) (lf 12483674250)) (node (lf 14832738507) (lf 141296774037518) (lf 14832738507) (lf 14832738507)) (node (lf 16107798700) (lf 9002749775282748817420) (lf 16107798700) (lf 16107798700))) (node (node (lf 113810124955783) (lf 7600770206279531741200) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 8043591156435308150824) (lf 1482805) (lf 1482805)) (node (lf 1522266157712302098) (lf 1157540563961659428) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1684415537855774774) (lf 8781388847497343172622) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330573028833030774806) (lf 8043537104443686584344) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 9297996782744185028662) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 1157559260625666158) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 111055640870934) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843104910) (lf 6641539521041959993372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14228750536) (lf 9372081014206750490710) (lf 14228750536) (lf 14228750536)) (node (lf 8523604047) (lf 9002758780282980319240) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 9003083049351756234778) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 9224480007033692536858) (lf 155653)) (node (lf 270361) (lf 7600770212876601507868) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 945830694041829384) (lf 17114587355) (lf 17114587355))) (node (node (lf 5033287691) (lf 3318163) (lf 1098987168514752562) (lf 5033287691)) (node (lf 11068316686594672459788) (lf 8043537107742221467678) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1810637) (lf 945833992576573454) (lf 1810637) (lf 1810637)) (node (lf 69826572574767) (lf 7453232280287582666764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581174410) (lf 7600842263873569800208) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987412517) (lf 7822239234749645635624) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361344659) (lf 1157560355171254308) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775440087) (lf 7305658328797149446158) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269787) (lf 6420241640352802766872) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1126034058066739316) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 137447141163030) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 7748524313849688014884) (lf 4764803079)) (node (lf 12080971941) (lf 9150341751067296202780) (lf 12080971941) (lf 12080971941)) (node (lf 1646665) (lf 909815644542287880) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 9002956938666584981512) (lf 1827033) (lf 1827033))) (node (node (lf 15944059559941) (lf 3457393) (lf 1126034055449444402) (lf 15944059559941)) (node (lf 61026184060967) (lf 7896026205547059920926) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300615) (lf 17247387670) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712428351662) (lf 9002902897670079692812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7674638256168252850316) (lf 8043708236831480463376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 9298059825442386935848) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 1157560355305472038) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 8781541969884674048014) (lf 16712130805) (lf 16712130805))) (node (node (lf 102815008792731) (lf 6715425574329711493144) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 9298239977124063477814) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 6051171642093026263048) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 1108016358136594454) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293829) (lf 3506497) (lf 9224480012531250675748) (lf 22541129293829)) (node (lf 1035927981531652230) (lf 9297978754052024352796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399305) (lf 1157515273583230988) (lf 14027399305) (lf 14027399305)) (node (lf 1958119) (lf 9002650696090946486284) (lf 1958119) (lf 1958119))) (node (node (lf 112711552966797) (lf 3195259) (lf 8781596046065551425610) (lf 112711552966797)) (node (lf 16040452239) (lf 8043699237328807100446) (lf 16040452239) (lf 16040452239)) (node (lf 8191291231262545068174) (lf 738675009941438490) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9224470992137856385036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147990675) (lf 9371648634557661675544) (lf 12147990675) (lf 12147990675)) (node (lf 3825639449) (lf 9298140892434703007788) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 945864784204152902) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578857179) (lf 9076897040647423164430) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8043618172539877081226) (lf 7896044216647034552344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 945830694041600008) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 7748380193164053757978) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 9002920926362240368678) (lf 110511187370119)) (node (lf 11342749833) (lf 8855419025868775440412) (lf 11342749833) (lf 11342749833)) (node (lf 119860593516682) (lf 1157560353560641548) (lf 119860593516682) (lf 119860593516682)) (node (lf 136355549855944) (lf 7453178237092054122508) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 81605370723237347941498886) (lf 6715299469142098378768) (lf 9224471046013926146158) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 6641611585233067819048) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1107974029354909722) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 7453178238191565750286) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 47832447000599) (lf 9371657641756916432920) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232307) (lf 9371927869829187059758) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401625) (lf 1107996569813041226) (lf 5973401625) (lf 5973401625)) (node (lf 16980599029) (lf 1098968476816801814) (lf 16980599029) (lf 16980599029))) (node (node (lf 17044242358287) (lf 9371873814539030609944) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 9372062995410194464846) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 7305649318299359805448) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 9076689881661633511450) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1161938600137375748) (lf 3211559) (lf 7748380198661611896868) (lf 1161938600137375748)) (node (lf 1319065) (lf 9150296715071022415900) (lf 1319065) (lf 1319065)) (node (lf 1468216364308684806) (lf 725156514947497992) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 14967038111) (lf 7453376393276635529224) (lf 14967038111) (lf 14967038111))) (node (node (lf 10403029131) (lf 3473761) (lf 1071967769371164722) (lf 10403029131)) (node (lf 12684992677) (lf 7379472335485979164702) (lf 12684992677) (lf 12684992677)) (node (lf 44535523139655) (lf 1157559254183215118) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 9076545758776975998988) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 9346855575561) (lf 8043591143241168617488) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 9371765736944066543656) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970819895442) (lf 141298384650278) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372063017957968363734) (lf 9002758783581515202574) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50031738724379) (lf 6641611576436974796824) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 9298086854736732602422) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 630578716099051528) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881518900173848766) (lf 1098987168514752534) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 9224263839749136498724) (lf 2617434119)) (node (lf 1324083581899038726) (lf 7600833263271384809500) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1477229061658451976) (lf 1098966828892192776) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1810649) (lf 9224443968341068857352) (lf 1810649) (lf 1810649))) (node (node (lf 42334217707533) (lf 3211639) (lf 9076707920249398837318) (lf 42334217707533)) (node (lf 11142328850567662002214) (lf 7822257243650597011486) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912858267791) (lf 141300800765974) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974511) (lf 8781559983183671934988) (lf 1974511) (lf 1974511))) (node (node (lf 1812127763) (lf 9372026932528314974224) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8043744278822639026216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810645) (lf 111061479538738) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 7748542316153569624078) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603019) (lf 6863008534118911098904) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341791) (lf 9372080996614564446262) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 7453124191697502322696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 6125057707475405668378) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 3227975) (lf 1071947978161668134) (lf 40134925950981)) (node (lf 31338833174537) (lf 8043618171436002656284) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081278475) (lf 76974471397388) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577847527) (lf 747674506507763724) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3309947) (lf 9003083075740035301450) (lf 918828892453707914)) (node (lf 131404458745999) (lf 9150512888952648220702) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 88521021210650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 78068681195534) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295474329) (lf 6641539518842936737816) (lf 14295474329) (lf 14295474329)) (node (lf 8120639513) (lf 7600878309163263246382) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 1157555959406379078) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513306) (lf 747682203089190934) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 51131384569883) (lf 7896107267041817853976) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 9372081006510169096264) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1125974681820774408) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 9224119719063502241818) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 9002956955159259398182) (lf 110512261177481)) (node (lf 11745468555) (lf 9372026939125384740892) (lf 11745468555) (lf 11745468555)) (node (lf 1495245659191222284) (lf 725164211931660302) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136355549610152) (lf 9076491715581447454732) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 96216999387271) (lf 6862891436130552741904) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686353) (lf 7895990182247599030312) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 90170758414372) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 9076491716680959082510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84023517438318590189256710) (lf 6715371531134182948888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751533025091634) (lf 9371765743541136310324) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901705) (lf 1157555960211685458) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 891803990382395414) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 9150548914451132366872) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 9371927890719907987540) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 9076536749378697986056) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 9002920919765170602010) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9799024774) (lf 3326247) (lf 9224119724561060380708) (lf 9799024774)) (node (lf 29139809902597) (lf 6420223628153316507676) (lf 29139809902597) (lf 29139809902597)) (node (lf 113812943986823) (lf 141296371154952) (lf 113812943986823) (lf 113812943986823)) (node (lf 9371950412022486253726) (lf 9076689871766028861448) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1171595) (lf 3211631) (lf 1071972167417741362) (lf 1171595)) (node (lf 1548461) (lf 8043564129339985739806) (lf 1548461) (lf 1548461)) (node (lf 52232104534087) (lf 1157562552718147598) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191861423) (lf 945832893065084940) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82208726765350394861289480) (lf 8043600150440423374864) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 7896044225443127574568) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531274456747122770) (lf 1157536166049300518) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9372058511608756486326) (lf 909805195020877838) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738740763) (lf 7527055291976643887128) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 7305541231908302716936) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056889) (lf 1071967769371164694) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 9076707901557701165092) (lf 11208302727)) (node (lf 96218610196615) (lf 6862999529118679597084) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512009) (lf 725157614727577612) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 5682236762817187397644) (lf 2105561) (lf 2105561))) (node (node (lf 81000834017446539126980612) (lf 3342711) (lf 9076743949046417866822) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 9297996769550045495326) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491851) (lf 141303216979990) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846332147) (lf 8781596011980690964492) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 6198808653873847435288) (lf 5570256915) (lf 5570256915)) (node (lf 135252682408119) (lf 9372080988917983051816) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587159) (lf 141303216980018) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 9224281842053018107918) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407194820747) (lf 7822239225953552613400) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 8043708259921224646714) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 9076437670186895654920) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 7748371185964799000602) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 7453376409769309945894) (lf 40134926082057)) (node (lf 101716168335525) (lf 9371783744745506291740) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486237360156401674) (lf 909815644810723340) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781927) (lf 945832893064855564) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3441021) (lf 9224471026222716846154) (lf 43432789811215)) (node (lf 7583703087) (lf 9150566932148176764958) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 909815645750247450) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 1071934784021905422) (lf 7852433461) (lf 7852433461))) (node (node (lf 116558702772370) (lf 7526983234382605828120) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622839) (lf 7896134300734210031662) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 1157560357452955718) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052310303523002) (lf 1098962979258581014) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10478164998020239958028) (lf 9298059816646293913624) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 466993) (lf 9150548944137946316878) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 7305604282303086018568) (lf 8389369933) (lf 8389369933)) (node (lf 3293455) (lf 1071941381091901466) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294115631238) (lf 3342675) (lf 9076870032243798425638) (lf 900812294115631238)) (node (lf 12483674284) (lf 6641584558137745408030) (lf 12483674284) (lf 12483674284)) (node (lf 14832738507) (lf 747686058359308302) (lf 14832738507) (lf 14832738507)) (node (lf 16980222125) (lf 7453223273088327909388) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198713999) (lf 6715326490739862650896) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378131176279400466) (lf 7600869298665473605672) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 50033618231379) (lf 909817289648668705) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923154006) (lf 7305649321597894688782) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 31337759301641) (lf 7600815246673852039192) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 9372026952319524274228) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1157560358258262098) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 1107976775717404694) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 855771900802187406) (lf 9372080980121890029592) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105505) (lf 9150666042126304673878) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 7453232278088559411208) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 9002956948562189631514) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1105927) (lf 3391789) (lf 1071946878650040356) (lf 1105927)) (node (lf 10773132750418941878276) (lf 7379454319987958022172) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035945575865450695) (lf 1157516372826439688) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761937) (lf 9002920909869565952008) (lf 761937) (lf 761937))) (node (node (lf 1663115) (lf 3342703) (lf 1099009158747635762) (lf 1663115)) (node (lf 12684992677) (lf 7379508364282998194206) (lf 12684992677) (lf 12684992677)) (node (lf 61029271330887) (lf 141298250317846) (lf 61029271330887) (lf 61029271330887)) (node (lf 1144046262788341966) (lf 1125976880844259340) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 82209907429036952849055752) (lf 9297996761853464100880) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 7822320299542938452008) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368595) (lf 1157555957258895398) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259515448) (lf 1107963581577969678) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 8043564126041450856472) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685058221) (lf 9150566945342316298294) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 9002641686692668473352) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 1071972167417741334) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9076743930354720194596) (lf 13356032135)) (node (lf 127005338427527) (lf 7896026204447548293148) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399305) (lf 693631317086257164) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 7305550241306580729868) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479093899) (lf 3449251) (lf 9224444002425929318470) (lf 112710479093899)) (node (lf 11745419407) (lf 7896107270340352737310) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 141303753916438) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315731) (lf 9003083041655174840332) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 7379400274593406222360) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 141303753916466) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 9224317870850037137422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8043492070650799079562) (lf 9297978751853001097240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 8043744288718243676218) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 747672307484508168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 9224110711864247484442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 9076689888258703278118) (lf 79791760605869319544422404)) (node (lf 12416524455) (lf 9371873816738053865500) (lf 12416524455) (lf 12416524455)) (node (lf 120410416439435) (lf 1071945231396356108) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081609) (lf 6051225687487578062860) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863536651) (lf 3383707) (lf 9224444009022999085138) (lf 43433863536651)) (node (lf 7583703057) (lf 9372062969021915398174) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 1071945232335880218) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 6051225688587089690638) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044108140563) (lf 8043492068447412797464) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416524441) (lf 9371873826633658515502) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 1071967772794011722) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619388) (lf 891802890870751254) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861581) (lf 7896134288639582126104) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 9150566958536455831630) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 9076491713382424199176) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3359063) (lf 9224480013630762303526) (lf 1006739467)) (node (lf 1417261) (lf 7527028273677414498334) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 891801246435426318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16913105068) (lf 9076536751577721241612) (lf 16913105068) (lf 16913105068))) (node (node (lf 113811198697607) (lf 7895918111459421437968) (lf 113811198697607) (lf 113811198697607)) (node (lf 31339638579237) (lf 9150395800859894513704) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846519826) (lf 1071946878649925665) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 140204444672243) (lf 9002749776382260445198) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 84628054252200188107210760) (lf 8855193843688383250456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 9371783759039157452854) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 1157560360137310318) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824415) (lf 115454224252950) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581619609742) (lf 6715326497336932417564) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14228750536) (lf 9372026973210245202010) (lf 14228750536) (lf 14228750536)) (node (lf 6375989279) (lf 9076545756577952743432) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 9076870025646728658970) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 747687701452734500) (lf 90119)) (node (lf 270353) (lf 7895918118056491204636) (lf 270353) (lf 270353)) (node (lf 47834057990151) (lf 10805583894) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967070879) (lf 1071931485487251464) (lf 14967070879) (lf 14967070879))) (node (node (lf 5033385995) (lf 3375457) (lf 1107994367903711282) (lf 5033385995)) (node (lf 11879686309) (lf 9150341752166807830558) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 945844441963970574) (lf 14832738445) (lf 14832738445)) (node (lf 62129856700463) (lf 7748380185467472363532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174406) (lf 8043564121643404345360) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363464596172608782372) (lf 7896026211044618059816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089990970954121427) (lf 1125990077601628196) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310421719) (lf 7453232281387094294542) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044376608779) (lf 7379472332187444281368) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107771) (lf 8043708257722201391158) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1157562559563251828) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 909835981346619414) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 8781541981979301953572) (lf 1543626759)) (node (lf 12081004709) (lf 9297915703657241051164) (lf 12081004709) (lf 12081004709)) (node (lf 44535120453641) (lf 945844441561317384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827025) (lf 9076743914961557405704) (lf 1827025) (lf 1827025))) (node (node (lf 24740152582149) (lf 3482023) (lf 7748542346939895201862) (lf 24740152582149)) (node (lf 34637770711055) (lf 8043600158137004769310) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 108862456250390) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 9076689873965052117004) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850312) (lf 9150512881256066826256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 7822347321140702724136) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449557) (lf 1157562554328760358) (lf 16443449557) (lf 16443449557)) (node (lf 16712130745) (lf 9002902898769591320590) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 7379508360984463310872) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 9372026953419035902006) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 6124958618387998687240) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 1126030756914511894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133315338245) (lf 3522881) (lf 891803990382493734) (lf 40133315338245)) (node (lf 1384489) (lf 9371765730346996776988) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 747686058225090572) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 9076437672385918910476) (lf 2023655) (lf 2023655))) (node (node (lf 774704907479523466) (lf 3219847) (lf 9002956974950468698186) (lf 774704907479523466)) (node (lf 105015105872015) (lf 7896134291938117009438) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1157515274522755098) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727597867061) (lf 693632409685639182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295474323) (lf 6198817661073102192664) (lf 14295474323) (lf 14295474323)) (node (lf 8120639541) (lf 9372026947921477763116) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 1157540566243360838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204578857147) (lf 9224470993237368012814) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 9372026955618059157562) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1071931485487022088) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 8781397861293667696666) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 9076707902657212792870) (lf 110512261111943)) (node (lf 12416524425) (lf 9150566931048665137180) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 1125988426924900364) (lf 1679437) (lf 1679437)) (node (lf 136355549855912) (lf 7748326142271943819276) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 81605370723245044522893318) (lf 7895891089861657165840) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686289) (lf 6715398561528040243240) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1157560354500165658) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 7748326143371455447054) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 30238650327059) (lf 6346436649659320827928) (lf 30238650327059) (lf 30238650327059)) (node (lf 67624059232283) (lf 9372026949020989390894) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 1157560357721391178) (lf 5973385289) (lf 5973385289)) (node (lf 16980549821) (lf 1107975676205760534) (lf 16980549821) (lf 16980549821))) (node (node (lf 52228882915351) (lf 7896161310237346398232) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 9372081009808703979598) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 7453223270889304653832) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 9224263834251578359834) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 8781397866791225835556) (lf 1138823)) (node (lf 1319057) (lf 9297870667660967264284) (lf 1319057) (lf 1319057)) (node (lf 1468220762355195910) (lf 725157614459142152) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17114587343) (lf 7748524298456525225992) (lf 17114587343) (lf 17114587343))) (node (node (lf 1155211) (lf 3490145) (lf 1098989367538040882) (lf 1155211)) (node (lf 11611185293) (lf 8043555122140730982430) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139599) (lf 1107974028549603342) (lf 44535523139599) (lf 44535523139599)) (node (lf 13503584177088541343790) (lf 9224119711366920847372) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 44531361898509) (lf 6863008529720864587792) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187381) (lf 7379535391378320605224) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954113170) (lf 891803996489564198) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957968363702) (lf 9076545759876487626766) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859659795) (lf 6715398552731947221016) (lf 50029859659795) (lf 50029859659795)) (node (lf 4094009373) (lf 9371873831031705026614) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 5682227753418909384712) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105473) (lf 1107994367903711254) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 7748542328248197529636) (lf 4764917767)) (node (lf 1324087979945549830) (lf 8043555121041219354652) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027399367) (lf 1157559253780561928) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 9076897037348888281096) (lf 2105565) (lf 2105565))) (node (node (lf 24740957888517) (lf 3252619) (lf 9224281872839343685702) (lf 24740957888517)) (node (lf 11142328850567662002190) (lf 8043618172535514284062) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439695047) (lf 115459526115350) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974481) (lf 9002920912068589207564) (lf 1974481) (lf 1974481))) (node (node (lf 3422740499) (lf 9372062961325334003728) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 9150548923247225389096) (lf 135802505322663) (lf 135802505322663)) (node (lf 2007253) (lf 141300800766002) (lf 2007253) (lf 2007253)) (node (lf 69827377979483) (lf 8781559984283183562766) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 7379517368183718068248) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 8043681238323460374586) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 7748272096877392019464) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 738675004639838234) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 1098969576328544294) (lf 22541666230281)) (node (lf 10920724719606218145800) (lf 8855274910680699322396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486237360290627659) (lf 891801246301208588) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 76969169567756) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453732493) (lf 3375485) (lf 9076870052035007725642) (lf 918828892453732493)) (node (lf 8781505959783715618958) (lf 9371873817837565493278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 141297579343898) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 891790796242731022) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670937) (lf 6715326495137909162008) (lf 14295670937) (lf 14295670937)) (node (lf 12416639157) (lf 7896026214343152943150) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1098987171535028294) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513274) (lf 84665750994966) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10478020867438799962124) (lf 8043681219631762702360) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9371806279240076607646) (lf 8043708269816829296716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 6051225685288554807304) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 891797393312727066) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 9076743931454231822374) (lf 110512261243017)) (node (lf 12550774923) (lf 9372062967922403770396) (lf 12550774923) (lf 12550774923)) (node (lf 14027432139) (lf 1157509776159227918) (lf 14027432139) (lf 14027432139)) (node (lf 16980517069) (lf 6125057699778824273932) (lf 16980517069) (lf 16980517069))) (node (node (lf 113809185431687) (lf 7600761199080276983824) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 9150368779262130241576) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 891802890870751265) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 9224065669270903930894) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84023517546404981246148614) (lf 6862945483724127797272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 8043618184630142189620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 1098993768604794962) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728959) (lf 909818389160312854) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 86441664369572614550798358) (lf 9371909843336049639448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 9372026969911710318676) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 9224110701968642834440) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 9076707896060143026202) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 872488965) (lf 3424553) (lf 891802890870865956) (lf 872488965)) (node (lf 3557105701) (lf 6641584557038233780252) (lf 3557105701) (lf 3557105701)) (node (lf 118210990497927) (lf 725164211529007112) (lf 118210990497927) (lf 118210990497927)) (node (lf 778333) (lf 9224263824355973709832) (lf 778333) (lf 778333))) (node (node (lf 13624270987) (lf 3244399) (lf 1098993765584617522) (lf 13624270987)) (node (lf 1417357) (lf 8855220868584682405918) (lf 1417357) (lf 1417357)) (node (lf 61028197556295) (lf 88521021014038) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452495) (lf 1071933684510507020) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82209907356971112272592904) (lf 9371765723749927010320) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 945847192018108454) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 945833992576712718) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707979) (lf 7600842268271616311320) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 9150548930943806783542) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 7453115184498247565320) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 1098989367538040854) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 9224281854147646013476) (lf 13355786375)) (node (lf 100616656707719) (lf 8043591149838238384156) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270279) (lf 1157503178955145228) (lf 14564270279) (lf 14564270279)) (node (lf 1777825) (lf 6051171644292049518604) (lf 1777825) (lf 1777825))) (node (node (lf 95117487743115) (lf 3375481) (lf 9224317901636362715206) (lf 95117487743115)) (node (lf 131403519221927) (lf 9371783745845017919518) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 134151224066070) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 9002956940865608237068) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 6420169582758764707864) (lf 5570453523) (lf 5570453523)) (node (lf 135252279746726) (lf 7600842279266732589100) (lf 135252279746726) (lf 135252279746726)) (node (lf 52232641470535) (lf 134151224066098) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936701104218) (lf 8781596013080202592270) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 120409073901723) (lf 7896026202248525037592) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 9298086856935755857978) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 9224011622776840503304) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 8781388854094412939290) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 7748524314949199642662) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 8043699236229295472668) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290619402) (lf 909804099200434188) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15503777959) (lf 1098955282677153804) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3473789) (lf 9224480033421971603530) (lf 43433863553039)) (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 1157536165243994138) (lf 7583965257) (lf 7583965257)) (node (lf 136905641320661) (lf 1098956382188781582) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116560313385106) (lf 7600770210677578252312) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416622761) (lf 8043708253324154880046) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 1157562556476244038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 1107970178647539734) (lf 2072701) (lf 2072701))) (node (node (lf 10537361549) (lf 9371846792941266337816) (lf 10537361549) (lf 10537361549)) (node (lf 96718788214909369626001440) (lf 9298122896727891165262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 7453178234893030866952) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 1098962979258777626) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652502150) (lf 3391829) (lf 9224443984833743274022) (lf 900812294652502150)) (node (lf 11678351498) (lf 6715371534432717832222) (lf 11678351498) (lf 11678351498)) (node (lf 1679563) (lf 1157516373229092878) (lf 1679563) (lf 1679563)) (node (lf 16913400012) (lf 7748371178268217606156) (lf 16913400012) (lf 16913400012))) (node (node (lf 113810124955787) (lf 6862900443329807499280) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378133375302656018) (lf 7822230227550390878248) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 12470404365078758055954) (lf 909817293339967524) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1684415537923153974) (lf 7453223274187839537166) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 48929945346057) (lf 7822176175558769311768) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325083) (lf 7896044233139708969014) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 1157562557281550418) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 1125991174495322134) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 999887088878043278) (lf 6198817663272125448220) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9445588753034933305504) (lf 9372026971011221946454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 7748380183268449107976) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 9076743924857162055706) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1006706695) (lf 3440941) (lf 1107975676205875236) (lf 1006706695)) (node (lf 99517413531813) (lf 7600815248872875294748) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 88519813251080) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1056861) (lf 9076707886164538376200) (lf 1056861) (lf 1056861))) (node (node (lf 1155085) (lf 3375473) (lf 1108016358136594482) (lf 1155085)) (node (lf 11611185293) (lf 8043591150937750011934) (lf 11611185293) (lf 11611185293)) (node (lf 52232104501263) (lf 91270269943830) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144046262788341934) (lf 7453376395475658784780) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 79724190736521) (lf 9371783738148436525072) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680279) (lf 7896107275837910876200) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804051) (lf 1098969579348983846) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 1125977980355887118) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85232590957989897410068490) (lf 9150368770466037219352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 9298140897932261146678) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 9076428662987640897544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 1098993765584617494) (lf 2105585) (lf 2105585)))) (node (node (node (lf 891803995215036551) (lf 3408193) (lf 9224317882944665042980) (lf 891803995215036551)) (node (lf 1035927981531660455) (lf 8043600157037493141532) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1777865) (lf 1157509776025010188) (lf 1777865) (lf 1777865)) (node (lf 1990887) (lf 7453124193896525578252) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3473785) (lf 9076897071433748742214) (lf 112711552835723)) (node (lf 16040452263) (lf 9150485867354883948574) (lf 16040452263) (lf 16040452263)) (node (lf 131405532684431) (lf 137449758998550) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126035163149394130) (lf 9076870017950147264524) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10537345171) (lf 7600761203478323494936) (lf 10537345171) (lf 10537345171)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 141304022384690) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140443) (lf 9003083042754686468110) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8043618172539944263826) (lf 9371765728147973521432) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 74770146312200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 747682203894595610) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 9224263840848648126502) (lf 92918464454791)) (node (lf 11342766217) (lf 8043735265026314502172) (lf 11342766217) (lf 11342766217)) (node (lf 119860593524939) (lf 1157555955514064908) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712081577) (lf 6125012663782550487052) (lf 16712081577) (lf 16712081577))) (node (node (lf 43433863667727) (lf 3408255) (lf 9076897078030818508882) (lf 43433863667727)) (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 1157555956453589018) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 6125012664882062114830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 17044108140551) (lf 8855148807692109463576) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1157555959674814538) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 909817289648668694) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 8043708241229526974488) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 9298140911126400680014) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 9224065665972369047560) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 7748524308352129875994) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3424599) (lf 909835981346619442) (lf 1812045835)) (node (lf 11068316686594672459788) (lf 7600815249972386922526) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 1157533965415399438) (lf 13758980237) (lf 13758980237)) (node (lf 138554572898476) (lf 9224110704167666089996) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 6420178585566483398790) (lf 8043492064049366286352) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 9371756729744811786280) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953392339) (lf 1071946879925600292) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 9076536752677232869390) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573028833030774792) (lf 9150341748868272947224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548349) (lf 7896107283534492270646) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1157562559160598638) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 130849266090006) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1318945) (lf 6862900449926877265948) (lf 1318945) (lf 1318945)) (node (lf 1671368) (lf 9372063002007264231514) (lf 1671368) (lf 1671368)) (node (lf 8523603999) (lf 9224119709167897591816) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 9224443978236673507354) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb4258846508c217742de854f233d47260028003000208b440687a50fde067c1b1829104f146ce00180012365471643e8045008607943ef8047002e471446280170006000474d86412367194c3268e911d2e12848d982ab238f039c8dc884ca38b07943ef88c51d361ae474e48c5800a000446251c3a1e6216a8e0d16509f946fe3278640a34b0e4c8d251bd81ce46ee40791b9915e1f4a29ac53b0a6a18828dbc64d0c8146d642587a510b6114a8d9c00108191f7e002800106561f7a8d8c489019146be09d861aa35b19143bd8714a3571f4c3d4880f04591de63c885fb0ef146a63c88778a34b1e4c2ec83d703aa20fc46987f8a3471e5c354919387ae22944538842918b0c843ef487d838e042c8d1461b8a46143230bc0050006067c3f987ad10be115a2a3c8d311410db600b832b233620f441f87c10f6e20dc43e88db0ff2075430b861b0b9a174c2ec8779000a000c00091a5081a151c1b6819f0fde1fc43d287a90fb621bc8c9816c8a8f001400091a90a8e05b43ed87a5118a1cda8d4c00509f61cdc8d3c86f119322bc46451a5800a000c42587a50fde23140cf873706d9468e14b91a18912033a8cfc43308394676047828f018d1f7e0b587df0f5a2044117519b86360c9c1eb519983aa465e3fe87bb10420a128cac313044d464e27d85468c3f20cc41a87b70f7220fc3fd83d70c3e07528c8c005000208ac0b5918f9022463644c87de836718a41fa83e1036607e28c5c59b22d144ee35d913aa27344e42065189910a21428c3c0330201461688e87f0a30718d431485230ab2142a8bfc00d0f5f1ec43d7517ba20610323dac7b5102945b640a84111ac71ed44294b8f971e08a46b186b90c9a44ea89bc8c70fa1445689b82309ac72e3c3cf879922da2e3c3cf879b0f3244546b1517980621e7c3ce86650cce1094123840d045a44e6428888510254456245911504520f841f78333171e1e7c3ce858722f216c422e84b9096211648759139006245ec6ba917f0f4a212c206842523031914332517f90da13ec8bec511080545ee018879f0f3a1e6c3cc832322f61e9441482f906c61d3c31f869f054208c440987b110a243d687a840ca2f700c43cf879d101a212c117840d048e10943365139a1d62e3c3cf879d1a8e355463f8323005244e45ce88290f4a1914333880d048e08ba89cc79b0f320d8c3a786b504f63544150913904621eb44085179971e18bc314916f0b7545de206917590961e9442d8456a2e713f48b8d165082144565c791151a6645be35e916b8c8a190288acd3d171e45bc88a84f3199e18bc314858722d616ea8b7c79f0f3245b6322869ca2d7122c25c84b118f634ac01491698a7a10448769165909644a6463886ca22b2e3c3cf879b0f32358e3a8874d0c7e455434f4cfb915e21725c7c79b0f3244a43a8874d0c7e1ad435c86bd171e35c48b0864319f52e3e5c78137026a333a5c7c363171e21bc43987a90f6221744178d6322ca2e74667879f0f3619dc8a4846722d6445469751659a7a44ac8b08d049ac734e46c18b9d86460be25c7c363171e2e7469c83231b052e765ce832319ce358c8a48d669ac7021c2cc84fb0a22100c233845510ba1ea48b0882b225634125cec79d0f3234f4667914922d643b437886f317fd2e3e1b1916507c208a41f78333173a2e3c27e84f9229245ac8b48d630b32338a8b5cd2f0b32333a8b4c2f910521e9445686c90df12e763ce879b1a7a360c67391491ace16645ce915b173d2e3e8a4879f0f361e648b4914f0dda2e9c5c7868722aa2d4a8b4c5310c7218a426184c90076459a8b2c22907c20fbc1998cdf1a6a35b46bd8d7d02660c8c17c8829105e1e943d888ad10e645942a08cb4a2cf10cc21051659ada35f43cf879d0f3618d431486f909f21b145cc866508661542894c62f0c5244a48a485baa2c711e420151618f3e1e6c8a84b898d121a145c4515f8c7e1e743cd915f09fa13ec28886e30c8e360c29e86491aa1457e31f879d0f3621cc3d8882f05f20bdc19182fb0dca191c6c1515d864614f48a2515b8d8e1b148acc2f7228613ea8abc88510e545561358678a2a722644385151852219e28a7c79f0f3a1e645d58ba30d062e2a8a6c4330cc9452e018822ea2731e743cd882d10e20bd489c84faa2931e7c3cd914788ee19da875c13721d5451627e82f9228721cc442882ea28300a41558230a27f231c414513d9afa125c6aa513b8f3a1e641f783e106621c3a894c6bd225144e636686d3175144de40687a510520be289ac829118e00b4406822ea26743cc4145131805200c463f512f864232f2893c13b224d44b62338676a2531e7c3cd862f07ea0fbc1f4813b224a44a2895c30505ed1f2e46187caa25319e41488297062a0784893c52302b144963ce879b0a4a1b8a891c8991059448622a911f801a217488ec8af0f4d446e0308126a233191c6be4b698de62da288bc6f117c944560438454a227022c885511188ae443e4428860a21b021c22b510b80760052884c497220f115c882c411220743ec42d4b638f3e1e645b18b650d06115a880c08b21ff00cc00a50fd8116005287dc8c7109543e666f8d5f0b3235b287bc02d006232a287ac4250cc943ce463880ca1e3125c20850ef8f3e1e6415f869ea1db04d427e50eb8266336a874c0310461439e09b812f1961) (ReplayFast.packedGroup 6 0xe343638347061620cc3db883f07ae0ebc1da819902d61fbc8efc8c70fb547663c787990f361e744b2896312c20edc621c38d068e2af63638c4283eb010400c8017040e044c08880450086011c0c281e5054e21f4068820903ea07dc1df83c507920f348ec83a907b2188c308893703c22a3454e879114f228048d08abd12d2035c4ba51a19326035c4e44abd82a20f740208abd04d2196c122800f080603141394ac18dde1bcc4f64abfa07e166481b4abd82a205140208abb864e02f42014a7987020cfc17783d714f20c1a55cc8d310652a764d180d713c92a364c780d713650c9e12c8433064d28064c680d7135124de49b80d7127d21f6068820d118a1574312862d0c6a15fc2c185850af207dc53d8abd15762afc500879502962a74366834710fa150c2e785d115722b041d383f703c20ea40628a8d0712310e18583d714f320cc469883e8a871e5428d88770f6e222445c86210a861c7a43ec2e5151a0e2418588350f72207c13f42a783ca061402180450222081c0688017003221f439682a7067a0f6c1f191dd14f2251c1ab8351129a253c30f837d23a929e61f183db06ba479c1be8a78854f21f415381e5008e010c02281110226081c02091df23ea251c8d089530e5a005c00c91fb07b2483c8f68c4323d6198c4ac8961242647fe3608314a3db483c39681c7043e25248f69204a3f7005c00c91fb188a47fa8fdc1c7002e0064002800302a6056c09d851123f648347388e7706d6166c27d9215833e21bc3f8c8af0fe148361468226a3f7071c8fd91fea343010402191df03ca011c00b810b040e044c022887d23ea254c4a391a1038e483c330866312be25843cb920d002605244ac9213018e1b048f752138ad2174c28d887710f21edc3dc88b90ff61c8c1e881d4a41b1cb40e3920582aa47ae1f083d90a5a14bc90687690726258a8d0c0410086477c0238953038e042c8f581c7240a0e748d052058e5a071c0c2921302aa458c201813b090e0df49025213838e48461fc920b811e0322902c5c112a206344ae51eb8086011c4a9810b23c7054c0ad9199802634261fc80c890fb0a9c0f28185008e010c02281110226081c0688017003221f468483db23ba46648f1894712a60d5c90751e380220d641ae835323ce29e453b9205044239bc73891e3048546660e391eb038e0d641ae835323ce29e453d8a7714ea0e2c0ac920514e20fe48cc8a7ca40b0894737826b1ce208fc8f1c3250caa39f2684c87d054e071c0f28047008601140888113040e005c00c804123be478c9028d09128e254c9088949241647b61c7814923da2562908c0132426087c73f92111cdd484e0f28d09241e254a908c379057609ea907c94d0716071c0ad920d87f225542eb81d524131ff43dd886708d9481602080450086011c8ef81e523ea251c4a99205038e48240aa5201871e48028ccc5d723314816021804123be079402291f5128e071c90281550a5e47ba902c04123ea071c0a951e383ca478c6848947240a47fe8ff8948a417056c904c3f9240f198433d51ff871e254c13f88210f761ff40ea85d30bae47fc4ac52059a12254c0e38c45129a0e2c8fd83a512c61e4c2ec81d50ffe1ef446c875f0d8e480e3318960a3f731148fd82e507ee311c12c8c40a3f725343cd879d12c625840ad86c70a5e31828f1c1c723c6251c8fd8949071e254c0e38155240309fc41087bb0ffa07542eb91ff87f225528fdc153188b0b941ce821f188a31041fb51e3838e23148f1855d0afe160c2c28579151a2af455d8abf071e174c3ca81d50ff21fec3db87b9111221e429a85148c3f0e2c30f4d09918a47ec0a0858307162a72683cd071a120fda8fec20d118a18d41fb51fb918a05040a185830b0a2a7455d8abf068e174c36681d506161fec45e8834a3f31ae432051f78d6a19028efc18501a208240fa818523b206348ef51f5918a15fc8ed51f3a3de47c61fc80cea3df087c1ce8314a3db174c8cc51eb928e47a61ab8152a3cf0e1419e835906ba0d4c53a8a770c3f0bbc1d5861f060d47962978314a3c7083446286350afe160c0ac8a7b23c30e7417283f6a3bf0f7c06881f7079218943038611118a267406b89dea3bb08240fa51db8b0610028ecc3df01a207dc1df83c90c4a184446291d79386035c4c851d594f20d744a851d18ffe0f5c3de8844a39f26046268b248eff1dfc34f51cb8c9619028e4c15323920562548ca91189a252a894d1290fb547262bf88c4a38b194432051b3821646c28cdc651047d313610685830305231610681828fa31f44463885a8fbf19543298327807e0052153c1e5008e010c022801700321f7c43e91c5118a3a6c73891b3054e004c19382a106db0a4413b4327802e23143ef91c91d350c6e894880c854f471443e8017008a010c0f288c50fbe3a6c02391b30c821aec74a859b189a08a4088820701a20014001800106360a8415582a701ae3a5c193809d1d26115c30b885b070a1e943ed836d02d50c9e00b86410d763a542cd81850082005413d803f06c6472c30b8e928637005c46287df1d36190435d8e950b363134002800323220c6c19391a523a2027474991cf070a466c41f87b70ff207542e985d709f611548e9ccfb10dd474600b91c9803239c432086bb1d2a166c8e451cf800a000c0cf87390fea473644288cca397)) (q (ReplayFast.packedGroup 6 0x17142f085e712ba2564153c5f1245107d6103811302220114021804703ca0a9c0fa80d1030a0f6c8ee8329128e0d7c4b08001000a000c00c8357129a0d444a78795075606643f787a50fb605b42b1895312660fb41f1833d021611a415686cd12b2179c0f0808f052e0fe406543ab875629e2234c207022604440228043008e079415381f501a206141ed91dd0652251c1af896106ae25344a9893307da0f8c19e8041000a000c0008389071a0e044a4896323aa066428c85ed0fde25540f087a501761f6c0b6856307a6256436685cf0a850f4e0688147002a09ac4a580d712ae097490b432987c60cf40c28019000a000c000835906ba0d4c1b089f714ee29d4543814d15021b342b482ad07120e0453881990a321fbc53e87a50b9e1f6c2a1816c855b1e5418588330f6e20fc45c83d706521c7a0fac4691cf60f640f280430082006400b8207022604440228047030a0a9c43e81f51266082c0a88959241a2524156895508da0e441e989630bda07821e9c10b055a010400c80170086011c1038113022201140c281e5054e21f40fa89331cf60f64234920d019602440ef815112b225542e78949000a000c00083d307060e444a8819912c60f041de87ef12ca2a443d280d70fb6255c0b685f92452257430187430b7d0ab60f280430082006400b8207022604440228047030a0a9c43e81f51266251c73d83d908d248344a4815112b205141d4820b12a603442f584e503c202f400a92132346255c20a9217045208e411b82351522487c1b183cf04fe183c40d84cb0f821a0441282aca43f0014001800112a206641e087ef12ca1e943c887db02da17e490f84e509964886330869ea3470ea44a9820701ae2a441e183cb129e2594330866312be258434183412345484e0208019002e081c0898111008a010c023818503ca0a9c43e81f5126611a40a28e7b07b2082c2f581e1017a0054906894902a225644a980d1000a000c00083d3070625440cc83c1077a1fbc4b28a910f4a035c3ed895702da10542fc9213243f180c4ae85c72451484e272847f098948360a8818510cf100c28cc20b0bd603140f044698082006400b8207022604440228043008e06140f282a710fa07d44a98e7b129a487454880d712ae0f841ec89330416251c085846912920e24330895f241a47ac0f085e70bd62564236895488d339ec1ec81e50086010400c8017040e044c0888045008e0614153887d03ea24cc105921312b2488c0f085c50bc217ac2f6895d12aa258c90f87930da64884399875f11aa235c3dc87bb10f2219c28c859908d1488e0f2804303ea010400c8017040e044c0888045008e0614153887d242625644a98e7b243a2a4406b895709be0f84499820b000a000c00081df018a25542e7921f24420d8c9118965079e1e4418b816b0fb61e943f7819b0bea48a44ad85750c1218f2914c55f09ea188428a9227911248964698876a447137c1f083a9078e183c4a7863d14f216043ca8960a4430ea40028003000225440cc83bb07821fbc4a789650f4a0cfc3c887db07ae05b4422855f0bf2223e3de888f0c4148761de921d12a1487e2e78e7b075207d40208019002e081c0898111008a010c023818503ca0a9c43e8005000600041e9838112a206641dd83c1077a1fbc4a7896515221e9406b87db02da157c2fc86f30c42221c44487c10f6e236c432877508d2167430b52139cf60f841ec81e50086010400c8017040e044c0888045008e0614153887d03ea24cc1058953128e03442f3857b028e078405d801524260d8c90e8a9101ae255c26f92170c7a08dc30783cea43b0ea41e183cb129e259490dc79114f1484e0208019002e081c0898111008a010c023818503ca0a9c43e81f512a639ec4a380d1000a000c000895103320eec1e083bd0fde253c4b28a910f4a035c3ed895702da105490b85310de608e433182590a461c4c815853f207939ee0f280430082006400b8207022604440228047030a0a9c43e81f5126639ec1cf820b12a6251c068814502a225648f38949103e0fdc1708a9101ae255c909846d12aa17ac90d81e088db173c236521b817a005412d9216a43318942625217882a00fa909c043008a251c499839f04160fdc1708019002e05448f38949030a0e444b185ed03c2483e0478276903f1e6c3ce896312c217441c886c50ad2146c1428879117a207a8f3cc45018a100a73dc1e50086010400c8017040e044c0888045008e0614153887d03ea25344a989471266479c1bf83a3074e07744a48963104625541fc8959044e1b4c73d86630dd121a62ae85750b0215ec4ad896112b20d1c36685d10a85208e2ea846d850a11b4411889110d1479e10381110086079415380410032005c0898045008e061443e81f5129a479c499820b12a6251c08583f705ca0bac170894912be2a441c4879701ae255c90691eb03c217142f385ed12b2258c36982850ec6208445388d6a3d7082c0ef91eaa41b1e5c1c480170032001400180010bde180c307860912ba25944ad83b70d0a48340b587db0f4a1fbc0cc873504fe1ddc8f6881aa41b0cfc379920587ae46a48fdc83d23db237446d51eb89be253431e855d0aea16042bd895b12c2055c4ac8347002604ec36685430196171c4ae84590b75479e00c8005000600043c787990f361e744b2896312c2) (q (ReplayFast.packedGroup 6 0x18f22cfc10b02aa167c61d8c3f1cba094e18883f71cc20b841298e5f06620c844c7c94f01a6263a2cfc9c10b3e331a4e0c46d23e122de06a89968b3f087c8f8446d843e330c8f043198a12142c35e85be847301048fa41f3843e031a0ecc64b0489068e06382271cb906860fa8047008601140888113040e034400b80190082082423681d9067a0f6c8ee81fd0bde181c30686110c2607cc0d281a1034608e44c1897b12f225bc3c883af0e6a0c641aa834f12fe25ac376838109c31dd420cd1fb07ad0c664c1879112f20a9c4bb896d075605444b5423987d60f6c10380d106ae0d441af8a19112608e400a8235007e0b3c20c86610d3908e61038a01151a0eac8eb41f381a208241ed81fd0c26183430386230bde0fbc1f1820703e624d44c1897b12f21e442e682a703a225dc3fb87f90f821edc44088890c4214d42b1859f12fe1cb43978a21130107ce06883db23ba04e48f441d988da08240238043008a034402081d9078a0f2418c81f312e225a406b89750c22137c0fb81a103462bf400a84cb233600fa0f9c31903b20f341e483c5077e0f841d4846d0412011c02181110226081c0688019008207cc30881f70342068c0d3823913ae27044c989af1432273c3c887350bea076c270863d0aba28944e986ef06821dd446d87c1107a22dc1eb871f07061b048f78986944b15f42bb89cb054e2732270c5f50f2213844e886850eee0dbe46d87c1113e1aa211cc4df15fa132c00a9217047248820f9c31903b20f341e483c5077e0f64236820903ea011c0218111040e034400c8041151a468454e91d70f220eac500836f0c4618340f9866315821c440f0814502a220de55d8fba86df010c23681d9079200641038111077e475c1e28a8d079a2a743c883ab1402011c8d0831907c20824068801703ee068c1b785750b022b0438881d71cfa087c139436f86de139430f47df8e221f7c38786bb002a105c2a9461f82a2100a1b7c1db0c790c660ec83cd07920f141df83e1075211b410481f5008e010c0228111040e005c30f8971126a260c4b7896d12d21e441c280d7039e25d43fb87f90c22137c3e087b7106e20fc1eb8341063225fc1b785810e6a1cc431e897b0bbe260230fc1d9079a0f141df83e107b20ea4236820903ea011c0218111040e034400b861f1cf62ccc3088a2503ed2cce1e683c9078a0efc1d48b329cf724f44eb89c1135e1e441c281cf0fee1fe43e087b7106e20fc1eb83410632274c1b7872d0e6a1cc44e789d50dba177c3b44a25944a04e473d513f8a820c944db4e7b8af60552512c4df0c7a289409c8e7a944b137c04d8a249cf7070c2ed81549667081c54691a1153a475c49b8791070a073c3fc87b7107e0f5c1a08b158cc6278406b899e8c3f07641e483c5077e11b4021811101a2005c00c861f0c222c5250cca1913ad2c561048afb03ed2c4e21884c495fb105400a4afb8272054a57bc69f0995289621984c48c3f081c54691d7126e280419f861e83b311b41048047008601140888113040e034400b801923ba07f431486070c1a18443098a250342068c0d281d915ee260c4bd89790f220a9c0a8897695ef0e7c1fb82e123422bdc1708a9d151a198c56081d715f61c46388863f0e252bee74d8e7d0642094c74641d9840e07644b5898312ea25bc00a879101ae0eac4b4896d04760cc20eccafb040e07641708a0123ae0eac5468af7866208dc00a41d983b20fda512c0d1041207f4309860d0c0e18a431185ef08da07d402180450226081c00b8a2515ee24d44c1897b12f21e442e682a703a225dc3fb87f90f821edc44088890c4214d42b1859f12fe1cb439a872f0dbe25bc4c083950ed12bde068820903fa184c236804700862bdc57dc7911126198c4eb4af781a208240fe8a250c26184430686070bde11b40fa804700860444103801700322bec57b91a1142e2bf257bc019002e044402181f508da289457d810b01a2477410481fd0c52478457f86110c1a181c1038af7002e00641fb8b130026026c0aa83111cea10cc2918e731cee14fc24c89dc962704e40e14aff811a031a57ec9cd127a273c4eb89c1135e1bcc2e683af0e6a07443ba91ed0fed2bee068820903fa18443148207072a0fdc1728af785c224dc5138a7d871e465c0e74a27930a035c4c44a2581a2477409c8a2491271e443ca89f28f7f1efc4494a2588da054a510c6db0ed128663c88742942f08cc1984743935e269c1d589c088db08240f180450222044c10380d1003201048fa833d07b60f8c1f7835906ba0d4c1b091dd03fa17bc31186070c1a184430981390e8611b40d2814d10fa284c1d58b09160e0a9c5824a13962a2c5c1538b1290fb2bec57b82a715f111b60228743013211b40e147438f221e54599446d86c607d402180450222044c1038017003211b43a1887d039e288450b8a19144a158c15686c70d82289c1bd876890fb006400280010ff21fec3db87b9107e20d41eb887d060e0c7c0b582f9227e1f6a43ecaff076a2bc23a1c743142e0e241358a1290371c843f7c7b911751d0e1c58afb15fa2be42e685630bf3074431087f911a62222236c20708da17e41c581cf0ff21fec3db87b9107e20d41eb8307063e2c341db8ae68bf3287c06b8a1488db2b9406b8af4854f171c1534469a3a2073a13fc3d704fe20fc469881c8653) (ReplayFast.packedGroup 6 0x47ac2e783198a322552175c20b129a476433189610f2a137c1d8895b06320bac194863c85d70d1c3ca85ef0c06183c4ae89650dda0edc175846912a211b61c0873509c111a6105839907760fda175c3b7068e1e5417282eb1292257c1c4868524090ec626f820b0c1218f42f383278bd6100a18cc94d0416476433189610f2a253c1d58951068e137c4ad8563063225643668543054e17143d2895c863325844a7895b0de2137c10585e70c7a183c388814707320c6418fc1d703560c9c73e43198bce082c0f08fbb064e02ec1134307989a053420041a38786285a0b5c3190b7502fe0d081f5008e010c0228111040e005c05f833d02d6068c4b88a7b143a0d641b081eb15e611b459141a3867a0d5c1ae835f134e254c49e853513a505ae05f833d034207d402180450222044c1038017003205ac0d18947126a034c0f58969039e11a41c2838f12de09ac4b341cf8f2a1e5c4bf865d12f9068e1f783ed067a081c08580d10b060d641a983610762073c0f580d5060e068c09c809904a606f20d1c1a3044a39720d1c3ef07da068c90584df07f2121c112825302b218f4662813b0c1e18247da8711142621f47dd8a790a822c1a0d1c08f04d6068a183caf5165211b450f41cf93ee29d45438a7707161e540e787f90ff61edc3dc883f106a0f5c18f83068763081c1d880d303d62b9450a846d15dd0ec64fb8a75150e29dc539838b0f2a0ec4234453583d611b61c5879508d108e606b80d5129505ae05f835d06ae07d4085801700322bec0a9815b0026068c1fc80c90522397205fc1a103ea011c02180450226081c00b804102d602fc4b88a7b143a23140f6855d0afe161458e8b230ba61e542fc40bf82d606840fa8043008a044408982070216034400b8019008231344a380d303d607b406a8969017e25d20e8c3bd07ed02fe6268935128e02fc11c813902aa0fe44b985d72412074211ccc3b187e397461e82250446094c18882df12f60fdc73085cd07960ef41e181d1130625bc4b687f70e6a0c943e088db0ee902fe6268239017e04e40468d0902a908e626f83df07c20f0c4b6816912f215d430484130c7a13142969162817f137c626893523c608e44b78385039e1fdc3fc87fd0f821edc3dd88db107e222441080bf002604ec06380c905be0e742438479116e16ec264897b0d021a5434d897d13061e5c39a8776817f313449a91e3047225bc1c281551a1214d405f846d0a5e25cc3c7879d19c6175c1eb897f0e36188229ac28512cd11b604884df05be0e7405f88b707ee148c4b984c519b230242eb84130a6a25e211cc23900260f6613580c6847348440aa416b834207d402380430222081c0858017003208e40b5846d12a6034c0f58993127a04e457d899713820f641f083cb077a0f0c73d49c194fa31144c34997811a2bfc13581ba8fb7212c20747a58c0618f2236c23902d6068402087a5013204e40aa80d10fb606ea0e0c46d060506fe0e08013037d094e26f860304a6273c31e84590af6100a4a2c6010c7924de1708327002a08d413448b78c5218ac1fb47db872a14bc19383148f4b05ac11c8afa8b3f180c26f83e107be177422c89c088db035c06a8a9084a7176c2ee840283e71164262416b847206840fa804700860444103810b002e00642cf816b12a6034c0f5899303e6052420041f38026068c11589a703e624f2115c3cb077a0f0c50c41f38716073c3fc87b7107e285c4d7833f234a0f5c4ea87970ce227420b5c25305f607cc2cf8013002208e40d081f5008601140858017027611b48d88e611cce05ac3d283cb1cce198c21f8433045618242a947a58f4a263a236c59f0276094c17d81f30026004411c81f50086011400b8019236639747308e6702d61f6c150846c8fb72a343d2c321064a397c736865504890c0e4ab80d3132d0bfe41f83d684a707cc1f083df0752167c11c81f5008601140888207002e04ec0ad857b04a630f47308e670a5a14bc73586630f4a137c31e85ef0c06183c304822b077605ac17f830307ae20f441f87c10f6e236c3fc81cf128225144a1893b0a821cd43ba47a583ea005c12982391cc230f400c8e5d03e6010c022811113ae0a841e1846d8fb6096472f42538472056c2cf810b233107ce2cf8013047206840fa80430216005c00c87a503e611b40638e5d1876094a0f9ccc703e630fa3d2c019002e07d4085859f0026068c172823902b60fe40648c3b187e397414683f68b3f08e40d081f5008e010c0888207002e00642cf83a907b20f843d2895301a6264c1e583bd078639ec50c47db8642464406a89b28f4b288417d859f07c20f7c11c81f500860114085801702aa15ec45b84df126e14b429186631cc218f4733860f0c1205ac115c711227e39b20b5c00500020c5c17a88290f4a1f6c406816f02d615040698e6d04560cbc72f4937944a055245bc23902aa28842cf81a103ea010c08880d1002e00640208a9d1cba087c73088b7064e02741e18e6505760b0c72f8e690642126c4d948b7840e24dc513920101a622da54ec1550216289629791f2944308e40a94a0182d226ca4ebc3a9040e24dc500838b039e1fe43db883f07ae0d1c58a459f847207d402380430222081c00b80190b3e24f40a98a7d130e087c663846c8b3f08e40d081f50086005c00c859f02a5273e26f89c19626)))) (q (q (ReplayFast.packedGroup 6 0x5a41838aec8383137c1758a8715022a141838795054e2a0a0d1c1a301a6035457541a394e6035c53f416b817e06840fa8047008601140888113040e042c0688017003201040d181d1128e25c406981eb03da03544b48975038205ac3c7879b0f3a473c4bf8151075225da0b5c39f0416073c0a8897706161894316857512f205a4153896d12f60f0c0a283f705be05ac0d68015044308ec90b416b841605ac0f0845d08b2032a0e0c96b03821e3c3cd879d239e310c4bf41c192d625c426f820b039e08844bb830b0aba18942ba858112f225fc0b482a7068e1b344b6897b0a860f0c2e885cf130207044b9430b92ee137c175830712f60a9c4bc422192e215ec110430789be082c30483270c7908864b884df0416179c31e860912f205a44b683c3060e0fdc16f82210616075c2918e77086614fc739430b8a463ed429f84331f610c1e4b8837f07460e9c4b391cf10460fe44b941d18416081c06888c5189a052c0a6855d0c4a18cc31a85850af229ec5798b1d16462c7c06980d50d9a1e541a38169054e2ba458d854316022c842e885cf07862c9458c81c1874e11641fb84c9056e0cc20d1c0bf0342011c0218111040e006402083070382254c06981eb132607440d14237883608ae11a803e83a3054420041a385c2082c4d3822b03460fdc3c7879b0f3a275462189d283470e641d389d50f26068c3a141c18082006400b81130222010c02381a1017e0c1c10581f5040e03440e8839f061607ac0f680d5067e1574312862d0c6a15d42c0857b03820b842f783f707960ef41e185eb08d226dc4f789c515821f7411b89ea88d30f2c1e18893076a08de2cf861e8383034c10380d10382266c4cf899902d21e544c782a7133a051411b433f81aa07b40f5820701a20cfc234878f0f361e740a885f9082627844f189db075315a41d445f983461e743cc87110bf226dc4f78ac10ef117e63ce87990c5e05a44df89bb028a1bb438d85f88bd726d40b489e688d30b841cf820b07ee0f2c1de83c30cc6224c234841313ca270c4d989e10dde0d040a889db0ad21f744ef85e10c0218f427289d90b9e188440d888a88d30e7c10582e107ee0f2c1de83c30cc6224c2f784df05d605441da89b713da27bc4e289e713d615a456087dc876b05a44da82a713710cfe0f680d3040e03440e08329133605444cc855f067e1e3c3cd879d1342267c1d4c6c50ba20dbe31092270a350cfe26f82eb133a0a9c3ca8663133d0c2e1cf820701a211a418586250c5a15d42c0857b12b625844ac8795054e25740a2869b041607840b58091126d0c2e0d1894f06de255c209895b0cc62584378833f0616256a1b7c1a3129e0ea43c787990f3a1e7c4b2896112be17ec1da86ef0d060dbc8d443a98346253c170839f04160fdc1d483cb077a25944a885fb0f4a198c4b086ef02a225642b485eb0fba25742f089448fbb1e442e3873509c3188427087748f4b0e7c10582e107ee0f2c4b287910346253c4ad86f30cc61c440a88959054e25742f081450bf21a6e0d689368bf30e7c105883703c117ae2fd879109ca13ac4aa895f0b9e1a0c31091a909c347b44434469840e03440e084690c6a15d42c0857b12b625844ac8795054e13844ae4237846e06b422e816a89c3082c129446989be0ca44ad866312c21e540a88959054e257417583e1103e479c4a4423795fa005411b803e867f1e643888778861725843ca84df05d62574153815112b10bae10585f883a3010400c8017022604440218047034202fc18381f5040e034417581eb03da035423484e10aba18d42ba85810af617ac2f781a305c2082c18589b713da279c19f87950d9a0eac15689c506fe0742185c2e1041605a44dd89b50f2a0d1c18586cd054e0fdc2a189b90b9e167c4d845ef93ba068c50044e185c217bc27084df0cc6104c0d1820b0d3626dc4f68795075627141cc83bd07ee1e6438889ef0dde1de234dc16913760c2c34d8799137e1c44376877999ce1c6e0eb8c648d37082c1fb83cb077a26fc4d686ed083226e42fcc5e10f490c2e1a3879506fe0e9c1eb89bd107e1b1c3db883306151386170820b034626cc19f85f90cc627843ca83ab13860e641fb879b09c2278a2fcc3cb077a279490d89c28bdf26a420985eb935605a40d189a48827182420985530ab215fe35d85358c8e1902234c0d30416081c06881c1131a11a42ae86250c5a18d42ba85810af6266c4cf89990f2a0d1c36682a70a8626742e7899508db11644e7446989be034c0f681eb040e0344331899f0f2a0d1c194899b02d2263c23684690f362684270c38d157911a610584690c7911b62f085e7133a0a9c4cc44698ac60d1c3ca86030c1e26744d186ed0832264423482e5130a0e241eb881b108110661a3879508d90ca626f8609082615641d884cb0c8e1e643cf869e85d7010400c8017022604440218047034202fc18381f5040e253417582a105c2487450b894f240602fc10581a1008604441038019000a000c0008795068e0eac194895101ce0e643e983f70f521e6c3ee896302da0e34363856305590ca61a3879504160eac4a8839907ee1e643cd879f12ca258c4af83b50dde0e3434184190ef10bae103810b01a20704548894d23b2082c3318961068e0bac2ae86250c5a15d42bd886912b6055c4ac896302721b341d381e10a86) (q (ReplayFast.packedGroup 6 0x2eac1a682050f1e18d431487e710aa22e40bd84290e4215143758555173501be3cc879d17561e7c5d3879b175a1e3c31c83f507e611a452382030bb20e4c22e876307aa0d2c1a688d111b22c344df87b70f7a22843ff86ab03aa135c26d809f1702245c037812888d31e7c3cd86770cf21e643ce8bab174e1e3c2348723117222ec46087b70f721ef446888a30fda150c4df820502fe010420989170abb0b7426d86aa8a871e6c3cc8bad0f1e05340a58b9116da1744236c38d0ec511a61a68347137e052c5b6445d87261764391876311720f4e46988d086a71e643ce8bab06a62c341a584f30f362eb43c783d30a462e42209c63907ea0fcc209441987f22e02209c0c302510f4e36285690ba21c8c28b922511710d4e1a983618d6e44921a9c79906a61e7c3cd867907de0d848f78b6c86c31e643ce8bab170215b43cf8ba709ae1e6c33b8679175a1e3c1f983e10d8e0e341a387230cca192c32288b9117634846bd87b70f72234445187630d56176415282dd148e2d4c48b80c5059e03b41b043538f3e1e6c33c87990f3a2eac5d683ef07a647bc5b686c70f3e1e6c33c83f307de458414b836118c2019c1a9803904d10f4e35b83b58cb619021bfc8bd11a90d861bf83610712338c1bf83610f3218a41fa83e1197207e455481e5191a0ec604a801486c304ec1b043ab8c5e0fd41f483b086ff1e6431783f507d20dfc1d58a47076304e40f043ab8f3218a41fa83e107562df409c8ce3031207e455443ab8f3218a41fa83e10272338c19f8cb903f23484554865703ca091415e8c8c86ff31843cc86390c5e0fd41f983e906fe338c0f08a47002a02546468111024a2aa448b81890152034c5be8b3f04d62d4a1bfc1850f321e6c5d68c0b0f1e0dfc52385d907260ea60e987ff0f7a23643b1437f83ae31841bf8389813200521bfc03700760d4a1b0ccb91ae21e6431a86291aa2154c29f8b9a86a732343cc863907ea0fcc6178127021a245a19fc3e907c22e3c1be42398d7a08e219ec08508a50ca66ab84971afd0c9e09b9144863f024c0e2431989fa0c2e006887111321eaa183c64d0d390c0e327842285d704e400a4255801a017412a87a0855b016c405825591861f0a11cc79b0f321d342da8b8e846f2054115cd63081d0886190911483eb04f40f6c093002907462cb84fa839f1e7c3cd8676835b1e64307863c835717840d681e083470b9410f8268834306841c3838314610686515839114a505ae3ca85630be21882089c6290f322bda088c3e10c5207ea05fc047008601140888113040e034400b8019008207d40d080bf041605ac19e83ef034606ac4a3897101a607ac0f680d512d225d40e781d112ee0c2c2ae86250c5a15d42c0897912fe05a4153896d12f60d3c4b586cd0a86173c236897283a3137c1f7820b0bce15ec31e82eb0c1e18244bd898312f205a44b68355069e25fc4b586ed083225bc11081a90bce0f8c10581e1028e070604780148357068c1f1833d040e042c068835706a20d7c0e0830303d607b406a822b135e27244d389d302d21e544e68743046e06a40d589cb0ad21b341568389071a261c4ea85190bda07420d5c60907de082c2f3857303a2137431e41a9835606a400a41d187c6082c0e881e084570d7c1a8835707de0cf4115823904aa0c1c2f589b7135627b42b486cd055a0e244c5838104d62712183c575082509561af835106ae0cf44d489b313c2276c3ca85690d9a0eac15689c3071209ac4c44239841614c40b485eb136626944dd85690d9a150c3ca85c50b9e0ed44d8860308d908ae1af835106ae0fbc10585e70af60c1c11584df082618f44db89ab13da183c3ca871113de0eac3778255138908ae1af835106ae26a44d989e113ba1e541d589c3028e08e40d5822b00290c1e2bd85e706be0d441ab83ef041614c40b489b3134a26ec26f82eb0c7a26e43078711137e1bb420c89ad04ab051c11c81d7035639f457e801504aa00fa181c35f06a20d5c19e820712a625344a789610f2a0eac8ea830312b215a436682ad071209ac4a4430386be2584068810b028e08e418181ab0ac600544ad822b882e08aa181c5e706be25841a8894f06ae25341f783e3067a081c085823903560f4c4a4838906f60ab436086c70ed2258a11cc5e707c6082c0f083f903a309c413580ca83830d440d180d10472263c18181c101a605a44c9899b0aea0ca20e0c1a304720c0c1a8898f06be0d5c1f783e3067a081c4a9894d12c21e541d591d5038225642b486cd055a0e244a481d10aea256c153854312ba173c0d7831883a3137c1d882eb12b60a9c4ae41c184720c0c26f8351131e0d7c1f7820b01a2179c2bd863d0762183c4ad89650e221bcc0a3831f0bce0d5c1f1820b03c23eec11380bb07a5068e1f7833d040e0d641ae835306c2068c0e081ed01aa07445798b0116461e541d58b0f029a2c742b486cd055a0e241358ae083a30d841a9835d06b20fbc19e8583029a074426f82eb064e0c1c57c8b2f16562cb43ca85690d9a171c1b7432782d22c245788b051616171c2b486cd0a85074619e8b2915ea2c0c59387950ad21b341d582ad16220e241358ae283830d841a9835d06b20cf453a8a77150e1e541d5814d23aa2a042b486cd055a0e241358a708347068c53d80d315d1068e0d182070b0605340e080d315ce) (ReplayFast.packedGroup 6 0x18e41fa83f3083600dc20b8be3024e2f2c496805101aa304209fc7990f3e18a41f083f503fa2b6c00780bd13e217e42c8816317ee1184007841b027e118a2c8c7990f3a1e7c60080bd13e20d342b88205013e1e6c6018cb902f61b1436387e717de05065ba87b702a21fe40d28a6c827f1e643cf862907c20fd40fe8adb0f36300c3ce8c010c6a154c27f85b317de1b146718c8d03ca32e2075c79b0f321e7c601879d18021b143638bef029e2dd205ec3f307de0fa41f080bd23f902ee3cd879f017502f604f879f0f3a023c05e80eb002902f61fa879b0f321e7c601879d18021e3c317862907c204e409d8143028204fc0fc8bef16ea1ba45368adb0ba21b141c68c0b034a338c3ff818b0f7a2ff446c85bd0e5a1d7a05dc0bd017619fa2a3cd5119721e7c3cc86350c5235c42a985158a7e2fda236c34d0e3e05fc209c8c107a322443f6437f812e06d20b5c79f0f3a0fcc1f7816b0cca19b4325916104d105ae035879d0f3205ac1538bf0836b00e400a416b80d61e7c3cc878f0c7218d41fa83f307de05ac0e7848907f204a45f78beb1256136c16e86ab11461ee445d837f07a20d340da43d18f1e18d431487210dd615621bfc7990c6a0fbc2b881b5918a27a20d2c39303a905ae03581a5036a05ac153c3f9039d05ae298879f0f361e643c786390c5e18a41fa83f317de100c23b8489025224ac10384db05ba1aac45088a50f6e1eec3fc888d02d62fb415385b90b761d3c0c281af14c217641c981d2854f04ec28541b58f3e1e743cd87990f1e18fc33386770cf20fe42098bef1256136c16e86ab1142228c3db87b911a222ec15381b517d50a9e3cc878f0c6a18a41f782a70aa21bac38591ef00de2dc41a086c70e390a9e3cc878f07de140c5f691ef0b962dc40dcc6c708d906d63cc878f07de158c8f78b710d8e0d1c391416b8b9605aa0d2c06b0f3e1e743cd87990f1e18e431a862f0c520fd41f985f90a5e11dc2448bef17e21b8c09486b30d6a1adc49585510b72081c26d82dd0d562fac5f688a50b961eec446816a81f734e469083ef07c232e4198854681ef1e7c3cd867881d70194031866c80d745f4288879d0f3218e41fa83f3091210041e880eb040a081c4f9892f00d604a2075c79d0f320f44288840122fa122423b85d10c7218d431483f507de0fa407586190abe15ac5fc89f301e603dc0c285590aa6231435d806500d6143400a892f01f606ac0dc809315ba29bc5e484c5075a0e4c0e98be50fee03543e0880103e103de3cc83d10f3a03ac2af8bf901e614448be84770c5e18a407b85bb0b7e140c5c7864123061e743cc86390c52193432a84c31a3a344468a849717c903de07986350c5215642a986bb0a1903d646e880081e718d4314813b0aa503ae3ce879907a21e7c600917d091211dc2e8878f0c7218d43178629054e206c0d28bc901ee188426784db10162f9449784c3098a03d407580f30d3e005456e864d027204ec1d585bb0aa229bc5ff8bf9031213d466d40f7a2fa11dc1e882a70a2210041bf879d0f321e7c31c8629027203dc5ff80fb15ba17f45f284c3098a024c00a80fd034f191434f40fb827218d41f781b5034e00540aa8065118903de3ce87990c7218a42f985f717ca2b7426280fb01ee00520d2d17d08ee0f44153881b091217443ce87990f1e18bc31481a514de207c310837f030a074c3fd87ff0f721ef443c88d90a2a1d84279872d0b2216e45ff437f8ba21e743cc878f0c5e18a44118bff0b7616fc279872d0a2a1d841bf887890471e743cc862907ea0f842fb81f915b9207e3ce87990f3e30043cd86390c5e18a41f483e1099e136c4058be5125e130c26280f501d61a7c00a863f027204ec1be85bb0e9906963ce87990f1e18bc1fa83e903c206bc0d281a917fe2b7440585f70c41206e2e8879d0f321e3c31a862f0c5222243db887711a214543b084f30e5a16e45ff84f50aa62fe2153c79d0f3217443c786350c520fa41c98387072229bc5e48b490a3206bc0d281a917fe2b742fb880b0c420a9c4448bf90f6e21dc28a84f30aa5202e3cc879d0f3e300431c8629099e136c5f2892f01de13121e8c5d10f1e1b142b4851b10ee21e43db87b9117223543b183d10e451ff637d88290fbb231c45647c389f2450c17a47a5811a04420a6c81122460bd20a5c79d0f3605340a586e88ef31bc45fb47438f3a1e6c3cc8c050de22fea38dc6210e461fbc445469b80220c4c0a980630449187e1f983ef07d20f8401a91fc8bf734f48978d2488331e7c3ce866c828b1e743cd8147028a1ba216cc79f0f3a1e6c20c866502a20b622fcc52f080517c61f783e1066917be1be827a8bdb0fbc1f491e48bd7110c1ff45c58f3e1e74325825f0ccd151e190806e85b318fc372428585b20e4414286ab0a8e20722cfc3d710821ee445d87228b0b1e3c2c1c8b90e4501b631c83f507e601b409445798f3e1e7432582590ccd150e191806e88d31fe446987e688531eec45244198f3e1e743cd86e30c7e19921eac09b00290d4e2a28b9a80df1e643ce8bab0f3e1e6c33b806f0ad215b420c8b9080df0d4c3cf879b0cee1e643ce8bab175a1e3c317862900de1b143638b9116da053c0a8847707f226fc5238b81040a17641c983d50f6e1fe446881d30ec206142dd8ba10b3616746ad43d58f321e7c5d384d70f3a))) (q (ReplayFast.packedGroup 6 0x5840a08bf700de06e632381458e16190208bc01d0f321e7c1f08629017a0fd40fc8adb030e04b40f381e5017618e41f983ef07d2045c46788d111aa1f043db87b910d622240a28033007204a48fe8269125a27c459881eb083105163cd87990f3e300c2ec820301761e74600878f0c720fd41f98125186e31cc496801b09a2003431084a30f66158c2b6822a822f1e6c3cc879f18060e4c2ec879d18021e3c1f783e903721d8c8ff8b74817b1e6c3cc879f1806176405e87b7028a1e3c3ce8c0111a206e45ba83930ec61b0408b42a580660ec20a2c79b0f3e19dc3cf87990f36300c3ce8c01072602f43db88d10bb21e3c3b186c517de0fe40a241a5813a00520a2c14504ca10620a2c0bd0f6e1fe43cd87990f3e300c2ec820301761e74600863907ea0fcc094892d028a1b1c5ba81a501522d1c10f84190f321e7c05e87b7022a0a9c5f741458f3e1e6405e87b711a21e6c60183930bb21e3c3b141158f321e7c468879b18060e4c2ec879d18021e3c36287628183080c0ea40bd8f321e7c101879d18021f9c05e89f10ae20d340bd40bd8f321e7c05e8b7511721e74600879b07de0f84075814f19722fbc2b480c1068201bc19a86b30dc503061f780eb19720f843cc879d0f3e30043c7871f0dd60cd403783610c3902f63cd87990f3e300c3ce8c010d8e02f42b48bef0a5e32e205ec7990f3e1e7460083470f36300c363858481771e6c3cc879f18061e74600809f017a27c41028571069a0a942c182a50f361e643cf8c030f3a300408a8b750d8e030405d8015028a32e2152c79b0f321e7c601879d180204545ba86c7054a2b6c05e89f1069a15c404f878f07de0f840b0806f066a1bac38f88b90f6e1fe42e88a6d03ae0e322e8c2050bb206921c6c7990f3a1e7c60080bd13e20d342b8878f0f36300c08a8b750d8e0a9456d816100de0fbc1f083350dd61c7c45c87b711a220cc1c680c107d20c2405d8015028a051c6718bef0ba21d7c396836b050517b64538818822b0fbc2f6811507d215e418a45ed86261e643cf82a515b602f44f8879d0f360fbc1f085ed06c21b8c359833500de058430ec7990f3a1e7c60086350c5232f42aa87788b23023400a42d3917a1fa2152c2d30182005409c82a48b0729b42ec81a508d205ea1c8c84107ad0b4e1fa808b0f490a9631483f507c207e2141c37d178d09fe3db8582822b03043cc879f017a27c408a808f002a1e7c3cc862907ea0fbc1f081390e39045e1f783e9062904563cc879f017a27c43ce8c01022a1644141881d11a609fa08ac11507e60f8415282cf022e1e7c327879d08721992141c09f0f3e1e643cd8c0304220a3c5a3839105050a960608117017a0a9408f82a9887201ca152d1610b2109fe1a68571040a1f9c0bd4115822e32843cc879d0f3e300405e89f1069a081404f879b18061e3c5b382d3196a0aac15482a518d604542c88211051e2d1c1c8827e85a71e7c3cc864f0d3d045e06087990f3a1e7c60080bd13e20d342b882050f36300c3c7808f022e01040be80150fda1ef446087230d8a1b1c5f7814916e9045e04787990f3e18a41f083f5022e07f456d8c6b1952328431c83f3024e187449682a1059e03543229178822f328465490f705a60a8408b8591051e0b141118cb5048e08b440787a9112e1a2a08bc0d101821e643ce879f180202f44f8834d0ae2081404f8041023e05f4496807100e61fa412384250f7208b43eb8813022e1ec4268885108190b4e04587990f3e2d9c30e811581a21e643ce879f180202f44f8834d0ae2081404f8041023e05f449687e905a61ee43eb81148c3b164414782768b233054650879f0f320fcc1f78269193a0924598405f8f3a1e7c31c83f507e6049c030805f0cd9105e3cf879d23010b663cf879907e60f8411a869d059d093e008800f0f3e1e643ce862907ea0f8401d81fd15b6192420b866517ee2bf40b18be301aa31aa0f5c2db009e1e643ce879f18020d342b882050f1e1fa440b88bb02fa07ac127872104521bac0a041eb8022003c3cf87990c520fd41f08afd00762f8c60881fd01aa2b6a09fc6450ccd03063cc879f0f36300c1f480c107260e341c88a6d16ea2d1c0eb815110cd03063cc879d0f3e300405e89f1069a15c404f879b18061e3c1fa813f0c3a17642e88a6d17de073c0eb8151018a03045ba8b47125a1b1c16b82d902222b6c3918205117623043dc87bd0fae21043f6811907ae07ac0bd42d98f361e643cf8c030f3a30040a88b750d8e27c401983f917960b640288c2e827f1e643ce879f180202f44f8834d0ae21e3c09f803b00721eec39087230dd61b040a085908f771e643ce879f180202f44f8834d0ae2081404f879b180618a41fa83ef07c222e446087b70f7a1fe43f681a502f629b40eb871d83f22b6c0b0833100dd11b65f7815116e905063cf87990c6a18a41f783e10ab20ce45fb816500dd04fe3cc879f017a27c431a862907ea0f840fe8adb027e11b40b18bf7082e156437587990f3a1e7c60080bd13e20d342b88205013e1e6c601878f02d601ac020814117dd11b63cc879d0f3e300405e89f1069a15c4102809f0f36300c3c7862f0c5232b40bd85910fce1b043db87f911a206943af8a6d0e5a075c2df8c990b3a2ff220dc7bd10f504fe23f813e828305fc23687e70d8e050220bc79f0f32) (q (ReplayFast.packedGroup 6 0x44e3cd879917ce01ac5b5868705b1019e3cf879b0f3218e4314823b126205ac2458415098a0ea403386450826044a033c16b07521a0420a806b0f321e6c11d893109b60b74103879d180a1e3c1fa86350c520f84020806700ca07f459a89f515be0d2c2b886a9114a229c45f87eb0e4205f4375834688270a8411d879f0f3a0fcc1f78667046a09a4209841908b645e460e810d1891116e611810d18a11066007828f08f2032a209cc7f22f231da16cc79b0f322f9c3cf8b6b0d46035c645416b8f361e645f3841302d608ec498879f07ea18d431483ef07c2060c0fe89f515be03546088c8b009e1a8c59a865b05b1104e0b5806b099e1e643cd823b12620b74103878f07ea18a41f0804103fa2b7c06a86a9023622a41d5c8910fb108ee1fa863907e6446a0b5c011001e1e6c3cc806b0f3a18d431483f307c21a043438b6b059e187c11d8035007a27d45d687df02d50ea631c8629082a132a08cc2dd09b604621c6c3f50c720fcc094803302490d1e0b183418ab22fea178c79d0f32191c386427f8f361e641f783e104fd05ae2ac816a84ff0cd413f42a98a5e0a9e2218400850716e42de845b05d509fe0b58bac849f1acc29a41eb8f361e643ce8c050c6a18a41f783e10aaa0cd45fd806f0de205a465e41cf886a0ffa0b5c79b0f321d0c0b58bfa837308141a6857102f6104c39141b391221ffa0d5c6b30c8105ae0b28cbc82bb052400a40fb81f629ac52a8195142103ee07d8ab703162f120a5c79b0f321ad43a741458c92190208bc34b022b464c35540fb831a062456c40bd8c9210cc20f40bb88661002035c79f0f3218e431783f507e60fa405d80bd14da0eac0f0811701f6052c0358037002a024c09282a880d71e643cf80fb0f36300c297806b17dd03ee08b8115028a00d407d414587d202ec31783f50f321e7c05e8a6d022a07841d5879b180600540d481ab178e2ff439987511b0d045e08a80bb028a045c63041458f321e7c05e8a6d07d202ec31783f5029607841d5814507121e643cf89f10c720fcc1fa80bb0252093c49641458f3e1e643cd816b1805045e3cc879f0c720fcc1fa80bb025224b408a8c2f021a32343cc879f07ea02ec08a862f07d202f453681e101260eac00a803901f504563cc879f017a29b43cd8c030f3a300436286c708d902f60e787990f3a1e7c60083f307c20fa41f7811523fa27c41a685710c720fd405d8129125a1e6c60183930bb2045c3628bef017a0fe45e580eb80a203aa08bc7990f3a1e7c60083f307c20fa41f7811523fa27c41a685710f36300c3c7845c822b1e643cf8041022e2fbc0a289f10f36300c2ec8393017a1e746008571022903ae10180ea828b02f43cd87990f3e300c1c985d904061e3c0dc40bd817a1e7c3cc862f0c520fd41f0818503f22b6c0c58bfd0a4616ea08bc0bd0f361e643cf8c03072617643ce8c010f1e18bc31483f507c21b142b48117030a07e456d818b17fa16fc2dd872d09e61d7c46a87b903d5045e3cc879d0f3e30043cd8c030d8a0e4c2ec82030f1e0ea205ec117027202f208ac203069a03ae0bf846903a502f63cc879d0f3e300405e8bef0ad21e6c60186c5022a045c04d81850726176410181c70f1e074c00a81550ff2018c3db8b3111720d2c39140bd822a045c3cf879905062ff42d9809b017a04e43cf87990c6a18a41fa83e1002a00cc01b81fd0aa62b6c5fb816313e203ac2978546822b1e7c3cc828317fa02f41f983ef07d20f848fe89f1022a06cc56d816102c601bc5fb833502ba051208ac79f0f3204541538bee822b1e643ce879f18020fcc1f083e907de47f44f8834d0ae21e6c601878f0d8a09fc08a42a78f321e7c05e811705062ff42d9809b002a0a9c3cc879f07e60f841f483ef23fa27c431c83f5017604a449686350c522f2c028824f1852154c28a8c228507161c08b809b045711dc231415d87de0f8419886550669045e224879f0f32045c5fe87990f3e0f8431483f503f22b6c2fb818b0f36300c1c985d904060fa40e987f70f8222042d0872d0e660a0a08bc79b0f321e7c60183930bb2080c3c7811702ba27c40dcc0eb0751057608b87990f3e0f8431480bd07ea07e456d879b18061e7460086350c5e058c0b08bf700de05740dc8bef09fe16f42aa870b0e9d06e61a6857107261764101878f07de0f8436281d30ff208ac19a415d817a1e643cf83e10c520fd40fc8adb02c2058c0ae879d180215c408b85870f36300c1c985d904060d8c0dc8bef0d8a074c3fd8ccf0f7245140f5c8790a2d045e0f5809d022e00520dcc7990f3e0f8431480bd07ea07e456d863502c605845fb806f09fe06e42aa41eb8f321e7c1f08629017a0fd40fc8adb03122f1c3cd8c03072617643ce8c010f1e18d41f4837d0e5a16c40f58bef0292050c5ba89f10d8e0d1c2b881630ebe2fdc468855504571edc37588b90e3d07ae3cd87990f3e300c1c985d90f3a30043c786c50ad21d7c46a81418f7221e428d41178f321e7c1f0862907ea07e456d8141039e11243cf879908b2045c5f14141817a07940e3863507de05040f588c501d61a6c64641eb803a1e7c3cc80bd025a061c31c83f307ea02ec092892d03ca30dc052800d0f561eb441680110312071c4f8815302c20bec1788c7a82831e7c3cc83f307de0fa41f08033007600e48fe89f102c6) (ReplayFast.packedGroup 6 0x1bc3b68d271a7e33ac018823102662034463882905ea0bec3728d87060a458468347b98bf60e323dbc3e107de0ccc6a68d571aaa34442a18d2a8f6321343a1c76d115e225c348438d9b12349469e8ce700620e3230fcd7f1a3a35f469a8cdf0062133e191838d82660dac88a411787c20fbc19981110c7e18e431a862907e60fa413b827b06fa04f42ac85fb0d8e143c26181b7035e0414084838d00660a3c1348117099e0edc6a644cf8c7218a4261806f0f3e453c5c486ed0c3d0ede6be85451969045e037879f0f3a1e6c3c78b99170a2d3c5cb8b95154a28f458384cf076e0b541008393022d1c8638e87431aa91c76390871c8f53191c3d447ad8f3e1eb22c2c79f0f3216145aa47ada22a2e2403747a9992a191436247a5854244523bccb850dde2f523afc79f0f3a2fd43778b948e87351c2a08ca88e4314f42a28cb08e3f14fc017868a8c3f2d3489e8d668bf7187c65085fb064a343238ecd750a7e32f2385c73b234e13f2378c88510e613f2363c63f0b66143a362c3e107de0ccc6458c77192231ec2a1c76d0a851aae6c48d570f3e18d43148559198215141928b948d47456c8af469b805e1514345c4110d0f003442588c70f45196e46387da8c3f17ec191832b194918766b38d430f3218d43148cad0ab215145b045d78eda1a422e8c3291a7e355c31a86290ab233042a2832517090ea63ce8799075116165ec868517a50ea61d485850dde1bb45a745858f321e741d4806f0de22d822c1c8c7112915a68b682308ac7156428745478a62104228bc79b00de2de43978b7a80c71cd4399806289af13445f0873117bd13463cd8799176a2ee43978bb688db231c212884b081909c63978735176509be5a08731168901ae344868700d504463cc863f0f3604443a7826f01ed0446322809d0c5e026431485bf07ea025408883e9011e07841f98639024a1e641f084c908da335c6b58c831abe134413882cf01f619543b68d6689a31e7c3cc84d109ae34541558909120a1a0c48544d78f32195c32a8d431ace12843b6892889a31e7c3cc84d101aa035c54b8683153111b604e862f013218a42df83f5012a044404783f30c7204941f0846d09ae126c24c8cdf1afe35342ce8657059e13fc28ac8ff01be241a27fc0d501ae2a5226bc79907e60f846458c6f192a125c2ce8c7f0cae194c1678c910eda128e035868716c911b604e8629012a18e4264862f013216fc1fa811107d2023c0f083f3024a1e6c3cc846d19be317c6458d7f0b3a2f7c52d8be1124a2b2439880a901a62ed45a1826b16ad11b604e862f013218a42df83f5012a04441f4808f03c20fcc31c812508da325467580f704da09bc25184d11232062447744d18946034c519818b16ad128e3cf8799159e2b2c3428a9288db0264009863f08da16742cb861b19b511b63cf879b0f322f6c5ef8be10d0a1cc45ab8271176911a63ce879900c61b0c5f2442b826a13ea20cc12d03ca009c073800d223a1f4a20bc2e7024910563468453221e226a209c6050f190ea65a88b6916bd0d2e27782ed024d07ce26e81f2868f13942ee863c86831e5c35441a98dc217943b440ed81da06a2178c3930ec10b6635c853484ff15d430484df0c7908ee1018385031a074a0eac2070156175c0ea423584060e3c05481d483d700348c2819882271adc09d85250a1903ce3ce879f0ccd018e031809501e6044c00a417d846e08ba089c7990f360fd41f780630c6a00cc0c189f5007201a43ce8c050c520f841988bad022605945fd85530ab204fe323913a822715c41a682050f1e05ec6528ca10fda0c8c44888c10e4103ce034879b0f321e7c3ce83f50c520fbc1f483e1027604e407981f915be07ac32382f10e22199c35c8a170bdd02de15e827a80cf19248a6406380c6019c219806280d310cc033c79f0f3a19243324063827e1e7c3cc879b0c720fcc1fa8069024e24c4033879d016e192c33386350c520fbc26581130466018c07981830e2209fc4fa406387e61e643cd863907ea01a409389310c52132c08980630f3e00541368678827f019c05b864b21dd02de3cc879b0c720fcc1fa8069024e24c43cf879d07de02dc134813e80cf1e643cd863907e60fd403481271262018c3cf862907c215e405b86450d3a131404e801505d607ec033416b88f20244064411b827a1642034c44300d102de31c862907e60f8411a406980d2018c3cf879d0cda097c08d8073016e005208dc79b0f3218a41f083f503fa019e0338ade816f18e41f983f5024a02dc07b40698f361e6431483e107ea07f456f820100d62f3426b804100c61e7c3ce878f0cda097c034893105ba019c00a816b02361f6444888a90ab905ae3cd87990c7218a406a8be7013a1312033c79d0f320fbc1f0813b01e60cc438881ea80c71e6c3cc862907c20fd40b581fd15be080401a8037008201ac3ce8067179a135c3cf878f0c720fcc02f866d1262018c16e89f502fa1aa4340823589960b3c089417d8f361e643ce8c05069a15b403584d70f1e18d431488a51152229c44888bf0fd62164390817d08561bac2a2834082d71e6c3cc8067179a0fd431c86350c520fcc1f783e1024e24c40b5803d030607f44fa8adf00a230440698417059e2daa0b5c7990f3618e41f983f5024e24c4033879f0f3a18a41f0866d082e132c0898235059d))))) (q (q (q (ReplayFast.packedGroup 6 0xa8413581c50386078c0628c4900fa039a089c05f21de03cc68887990f3e1a7c1628c7700560cfc34e848b0f36346440084111096231c414886d1a1a04dc27e84f90b0e144408986e986f61d42089cd191a1a04dc02f879d0f36349c03182f705f61ba435f864081e70cfc31c879900be1e7c34e86290d3e0b14262809d0542122c87783ef07c244c4199881d103631fc6aa8d571a560c8c1188813101a221446387d510e620a441a813d0b66145c1b1911505e6002c07380e503c6044c07981bd1aa2075c182845b04ca33ca41ac32300de1e743cd8d47026e2e74031873109fa1bb45d4481d8f361e641bd87eb0ea1133e8b0864319e50cfe3cc805f0f3e1a74314869f0542122c877879d0f3618bc1f483e1099e44ec127833f1a1a332c68c8d2121d61bbc35c837d1a4e16f41b5881c867f1e743cd862f0c522e3c19f85bd1036355c6958cd31aa2351c1b590eb103b166c5e0915b1785206e02f9178899f017c3cc879f0d3e0b1434e82a1091643bc3ce84cf18ee3444665802b01061994212840d109a22bc3e980e703ca3282267c05f0f321e7c34f82c505421a74245913122f22e3c26748158b3613ea3fcc59b09f91bbe02f8640899f35546ab8d2b099e334a1d4d1bd046108e644287d4822f151420840f380be03ca088c59b21d9017e324864b0752045c06881110c7218a41f983e10c8a132c167827b00be1f6c3fc881f067d017e088811701a20f841f98645059e09ec314863909960ea41fa8647103604f440f837b0f6e00ac11c81fd00bd08e6323811701a20f841f982cf0472091c3cd8799105a34946b38d8916ba2d6c11680850e5e205422b883b10c5017e08b802b07c20fbc32383330fda1044428888510260f841f786470666045c06883f3059e1b1c11c82470f3e1e743cc805f104620743778b89045e347202fc11701a2044402f801490370f841f786470666044408b80d107e61914167827b0c5218e4265833f1a223494015881b0fda4412419caa501aa244a416cd25055635f2411cacf01a624a240ecacd01a6249a3f6c79d0f321fb488b806e8fdb1bb43798b8a8473192c11c47a78f4e003211cc11701a20fcc1f087ed04710d8640e8568847319241b0882d10460d84088827b0752045c068879f0f3a1e6c3cc86390c5200a411c833f0c8a132c40f87db16ba2d6c323866d1aaa36246b384250e5e02148bb482386c2208c416c6471a49208e1b081170556191488c43618c920d84375811701a218e431483ef07c2208c32284cb0ff20ccc363482386c21bac088827b0752045c06886390c520fbc1f08333067e191426586c70fb6207e2d984648d8f2d343ce879916ba1bbc5ac4361822209ec1d4811701a21e7c3ce86390c521914324866d099610943638d111a3a1fe4015840d1096231c42d881b06f6349c3b6846906c2348240dc1170c7e1e6c3cc83e907c20df4665874d1036020c2c384571a291b1e37583e107de0ccc3ce879f0cda1094324864506c60ea408b863f0f3600a411c82ab067e1edc69a83230d8e14c4207884b118e20a417982fb0dca08946bd83051a011b1e03783a9027a18a431c811701a2132c3ce86c70fb62e1440ec6ed1715206e1d4863f0f361e642d8874c9033104437c884f102f226445847ff9132232a1d4c64907511fae2db8b8e8753192c1d447798ef22f62351c0d701be23f21d4c647022e03441f083f30c8a0b3c314863909960fbc19986350aa204443ce879b0f3209ec1b187ff0f6e202c2e888010fd6128415583a916ba2d645ad8d3d1aea1cbc09b86a28fff044408b80d107c20fcc32282cf04f60dec3ff833f0ff1202e06883e107e60b3c3148639099618d42a887b70ba212842c247eb9aae1fac6c44801900234923ffc1170c7e1e6c3cc874d06f6161c19f8d110ffe34923fccd11094234723edc7f90fb63532400cd110a7a34623ffcd19199600ac8b447f9893612846a147ed8c8a0b3a3f5c53d1aed1fa6314863901a2132c6bf8d4d1abe1f7c3f3c4990fb11f7e6a6853d1ad91f6e24c8d5e822f192c32481168d8b1b1464a45178a2e018c3cd806f0a2e1cc45cf4117822e191c3cc863f0f361d3c1bd8b8f1a1a332c688874d0b0e0d8c69286450fb6347468681331a22345424b808708ae2174457882b0bf60be23edc5b11a3214f42fd83268d0b1a1434185688fb31e6c3cc8bd717b21cbc5e847d7806244e487447c19ada14fc65a47b18f6210423dec8af112d1ee688f84568f5f021c3d4c59d08ad045e32381168e3b08c430fc00d0f5e204a08bc7a90f3e1e6c31a862907de0f8419986450f6e045c2a885d10bf61c740378b99172a187c3b686830d0a349c2b4c0310ad1187e1f083ef066601bc3db86350c5215442e88d891a4a34f46ba8031026e1ee4037813702221e7c3ce879b05421a1413d8ba517460d8c39786a28ba30f841f783330f3635fc68e8d7d1a6a35b4191853d00de2e64398872f064d045e3db83e107de0ccc31c86350c52045c150861f027a15642fd86c700de130c3d687bb0eda17446b547bb87c20fbc19985fb00de1e6c6bf8d1d1a6a32d41db8031025e2e643dcc73122291eb61f083ef066617ec037879b1b1235f46928d3d197a359c018812f092e1eb43988b8c8c3f045c15087b707c20fbc199861f0f7217ec31f879d0f360fcc1f783e907c2) (ReplayFast.packedGroup 6 0x165c062800b22e5031629e8597220d01be09b915c80d7133431384c680c7020c20c405f80c601ac02f806d8d761902035c06300be1f54062879f0f361e641fa86390c520fcc035806d099601bc63f8d4d1aae35543b685c5024e19dc8a484890fb6116c494406f80de02743148639018a01b4342406f87de0f8419a806b0c5218e4062806d0996017c3cf879d07ea18d41f0855903fa20d403786ab0ef236246488d67197a187404280f30b0e115c42d88c7109643d2079c3f50c6a0fbc079816502d217140c1895680df18a431c84cb1afa322c3ed877880db17c4035c0c50f6e018c06286390c520fcc1f483e100d6027403684cb059e207c2f7406d80d60274031805f02961194281806300d60274036814b103e0fa41f0837d04f60a842fd83e107de0ccc037914f071a1bb43bc86830ebd052e1f0806b013a018c1f4814b0b660df413d80fd0a0a00520a5c6350c521564035809d00c6118c02f879f0f3a0fa41f0814b06fa04f428483f90cc9052e03683e107de0ccc2fd85171a7e0d84693406d818a3474018814b00be1e7c3ce86650cce109412383b702f901ae31c80c50c52130c031805f07e60f8403582cf0d8a1f6c03683290a06031431c862909860f841f7806b06661b143ed8232865300ac1f083ef06661e6c3cc80f3029608cc29884111096231c42d83291ace20b40428b5d16c61cbc5ad432980be1b1c3b682ab08d2348416ac6b70c8108ce02f87791a4a20b48bc414b867e3472079c79b00de2e343978b8680db0f841f78333065101ae31c80c50c52130c31a855900d6357c6be8d7f07c20fbc1998d1d067e01bc3b780d10f1e1de43dd83b7091a1d7c16a86a9055e227c46e882480d70f841f783330f5a17ec3bc806f092e1db46b5406380c601ac35c86ee80d7018c035805f099e47dc6a8406b818a18e4314806d013a1a14036809d00c601ac02f80b7101a08aa036c06b0af218d4314855100c6031402f879f0f3a18e431784c30be201b435584a30b7602641bd814b04f6199c119877901e5128e062806b00c617c403686ab0c7218a4261879b0f321d441bd87de81e7360c3218d0480db01ac374806280d718d4314855100c6031431c83ef07c20ccc0358d4d1a5635546888323171e01bc40e84c30ef2453c34186ed0ebd01ae035806307c20fbc19986350c521544062879f0f3a1e6c39085fb00de2e5c5cc8b9500da161c3f585b71a3a349468c8ca1199600bc341916880db1e6c3cc87510e9a0dec35a8b8f0d863482035c0630e5a017c3cf879d0fda00c43328667084a091c39085fb02f9018e06286390c5201b403184cb0fd1018e035806d18fe351c2518d2b026e355c062879d0f3618e431786290986350c2dc85970fb6018c5ee8bdf06c6456c1278d5080db01b407984a3818a18e43148585094602742f88684894716140358d57018a35346aa876d1a8e1e6431c862f0c52130c6a185b9107e165c63f8be1057a128a2c2c06b018a1eda2a1c03102f901ae06286390c52150c03684cb0fd218bc31485b90c720314035854300da132c02f879f0f3a1e6431a83ef07c2154c38886650cce109450b85d11afe35dc66086ab0a7e16122e8c79d0f3218d431485530e2220d431c84cb0f821aac2c28063081a0d8c42588c710521744699853f19491f066af8c8b0f821f9a036c0c500be1e7c3ce86390c520fa41f080b706fa19940369149098501b602f8039057a090404a8837020606c487e806c901704dc27c45d1862e439c17c454381e601ae2a185d100d6031404e86290c721a1626587d880d718a431c80c5099618d42a883ef07c21a14355806b1b120cd43bc406b818a1a1431786290b7218d42a8872100d5200626d8621111a229c452855c8fd302743ecc47708c11a1631786290b7218d42a88d7d0fd2322a2e8c629018a150c31a85510ba21b1440584a110020aac40d4543a29217c431786290b7218e406284c30c6a15441f783e10ba20ccc2a183299a4e34fc6c483230651150e1f083ef06661a143ec84971ace150c69747d98c6a18a42a887210fb120fe6ab8d470f3218bc3148d430b721f6c2cb8be0906f025415e8039021120d6017802b18d502de04a80b6901b1d2c32047df8c5218bc2dd86350aa20fbc1f083350e421de45e88d751ace166467346e9818a35f469a879b0f321f7c6b681370be2322c01587db22e6161c37490f88fdb18e406286290986017c31a83ef07c234746928d151a4e125c19987790aa21f5635e86408ef31fb43ce87990ef1141602f85050c811f4e01591068f571cec8e688608c3b1e645ec876d1ace3244042802b0c391c4e14b82788d571f6c24b8c828a07140c320461d8fb210442c391748be3017c2f884d080d718e4062862909861f643ed806b092e320c6b382bd0eda1872342c62f0c521cb42dc86350aa2200468a84970fb1135e3d5800c89a30af401c824486c301bc6c48cc10d561514342432980de35fc3cf879d0c7218a42618d6b17120ca41b0406389a2018c3cd879909ad0cfe69a83231af904fe04a8108818b017c87780c5027e03ca089c10d01c903de87d882881e7017c3ce87990c6a18a41f783e10662154c38940c5867e18e43cc805f0f3e1a74314869f058a131404e848b21de1e740798c771a2200ac089813d0b66118c3328425081a213445787d301ee)) (q (ReplayFast.packedGroup 6 0xbec0a949478412083487d90f3082222040b28169128d270e1078209041a277447380d512b5270633c867b074217a62f483e8937f00940188df4937b0afc328827b001e09124dac171082226be31a8852935b15cc304863c935719343bd870c935316c423141b7877e181c0db81f8934f0c84097861f045d25ae094812305c625aa4d2c64523ed0bb6176812893471a0c447810f03e1268635c91b6933f12241ff499d811e09dc1de827893371ab4322899907961a724ccc6450d5a1a824cbc5dd0bc614324cac0cd01920b9c093499382b20554462c3591189224e356867a80bf017c44947cd80be1f321a3c05f068d09fe02f827e84a7017c129463d80be18f21fbc05f07ed26461458276931f017c13b8241048a0a2c1a883f6931b0d8c88a46f38de61a424c5c02b081926262c3848b08c925b64b68ad6930f062c52944e18bfe0ee42704941940e05844a0498593fa058c49c4983a3da1b1a4c0c53109f925fe52b8ac503122ec24bec13d0b6a06f24bdc9f9151e0634545497786f609e24b9c59d22e925c62a2832b0a8525be097832105e920ee1b1883a92db2f0c0c48a688197023c065496b812a09da4b4c1372255259e04681d7019925968a984fa92c7075c09c815892c3078c4afc2a1021125663b6870a92ab00cc0fa4953806a00524a6c09b0b66118a4a5c09d04f1252604e827a928b109449ec499005645ec19e4937807a108249ac0870f1124be1478222925b0c8c2b4492b84ae088a493c13722b124661bd83e0910b091c442491783ca039a485c82f05f1242615580290459241e01b842091bb00dc00a48db852e483a034c3d30a05017e034805e91a702641bd827a8eef01f43bb48d1812211fc23048cb806a0902463c1e1073e055a461c687081922f621286689177042408088b185c604a2457c023005a3702456c49708a5229e07b82f48d131a2437d4887826e221a452c5230805228e2da813d108d227e1928899825e0be244bc4d70af2066a44ac3130449224e1ce82df07ed224609782f4911b193c20f488b98b631641fb488999b633641fb477f85921dfa443c32305e9221617d822490fb192c43e48838fde1bb219dc02b06752206016822e904b04c42a0832b104921fe29e87de90fb0964120487b8a2213ea43cc4e9082d21de09c8fc690e7119c2014871807a00ec778486b884a1002434c649083d219e24b8116908700944214865a246135a430c12d098d1d8e1aa8418867712643b1433786760f6c19b47638ec6103242ec19501cd216621983fe90af161c298884690ab0d7c20c485184ce1062425c42507fd21262908402908f1af4287484584ba0902421c01f1de9210621283fa907f115c41ed1d309f520ee89182f8906b009420742b78c960adc12d82408f0f16643c34831826e209a416c30b09f1209e0988f78904b00b40b84821865600b4118481f886a100240ec42f083d206e21983fa901b19248b34807804a36f2204c49708111fd619582308fe721b43f6d1df02e11fae23387ba8fd304c47b547e783ae06ea3f1c58708ad1c4640b87108f1b122c3c647e18d0620e23efc031081d1f6e29784008f9b10041ff85730bc618f23e4c3d311411f1e18282f48f8b13e43e0c4250a2210023dfc02b0932441422947bb87fe100c2128511081e459440547b7803e45fa3d9d17f105e0bd23d6c51110151e8e1a883348f4313a4093479f8622089a3cec73d0c811e6e17d8226890f121c2014799805e103a3c7c53d0a823d723c6c76b0d491e2e298848b08451e262cc841f0842122c298878788ae474c3904779859609023bbc01f021a005c3d3855d01691dd61b187108c3b1874266476f8ed61bda3b4c0f7081d1d8e2298761884a1d7e23383fe8cb7196c251471380561c4a3aec08d0272075c0e1475b886a00dc039472b85f21c8e31c88628deb1dac37a47218b3243b2389c4990821145e1a084290a2d1c4637d84fd0ed6161c3aa42838bba0a0a22ec79308b9045e0178116850b1e4c14241b98f2a06e2178c79305e11bbe04682ea8ddb1e5439141d38406074a374c7910ee91b1e3c887768d8b1e4c3ae411d840e04720bfc20502fd05e6102817882f708140bd46ab8f261d8a354c7930eb51a163c987608d07224440344c79076131a31cc83b106118d641d87e28c5f22143fa4629910a1f82310c8850f8d187645388268bf7229c41045f1917a21fa2f7c8bd10f1174645e88568113234c04445c591a6220a2c2c8d310c915e644c87f28abb22bc3e64519918e1f1228bc88d0c41141644586208a07222431044cf910e18821ebc84507ad133642183d681131f24044400d8f420032263c7b30019128e3d1800c83df08040f741f1840207c20f9c60303e5104e3cc841283531e6c0d44417841e105a08cc207023108ee2e6823a891b1e5c2ae41a386ae068a234c35723dd04a610781288247083c0914127841e049a092c20f0249078610581e083fb08240fe41f9841207e222dc7990f1910663ce872a83ef08240fb41fb841207ea1fac7990f150fce3cc878887df1e643c343e98f361da21f0c08f0e250d2e107834a876f0e8c28c438d813a11921b0c3d70c421efc423433f907a0f5a194c3d71092211a119c4fb0307119c8be417d8a2203162c384fa801314f42cb80c5000e00240a5c45701e7474c27e40c58a7a) (q (ReplayFast.packedGroup 6 0xf6408d862b07da083c10483e707e20f7c03d8947010601fc61a888b14d620242d88c6707e60d4c62e82c5097204121a9cc47189e318c31b862b07da0f7c3b68c39067215641958352928f0f6408d820f041201ec10e807d105629ac40489d70b6633246688ce50c6e18ac1f6820f04160f7c19c8559192e0cac4a349d79a8a34c46b983ed07be345c199832313ad29ae1078209007612cc08049d79ae618dc315820f041610142a88caf128f151448980a1147920ae64385b318d91fde2d98cd087b3298408d421d87da0f9c1f883df111616cc61d411b8236083c1ec8c8100fa087462a43d9823602040428c350443083c10ec48913ad046e1f6820f0412082c1f383f107be002c03d858702360884162827b01fe041413b8363007200ec24580c907b202046278c39188e222c10e832105f220a446490fb022e318a1ecc07b041e082407f827b06c6356453888d31055088608d862b041e0824105863b0016001c03d83d90986041408088370542004406487f71a263154655807f044233523fbc209041601ec0408087187629ac0dd43d982360fb4107820904160f9c1f883df0016001c03d803b01fe271415083d90102021c1358c47111630ec09e8c3903760d8c3fb426b841e082c064411b841e01ec104826b0202122c07f82a108ce161c4e283d9010e251c08d862b0c62336448c85b88237083c043807b04122714080848b08ce161c227885b21e629b408d8cc894db083c03d820901fe0a8410580070462005409e80c7043a0c8464b49478102001c6238c39089e216c62590f3064208c21ecc2a10412082c005800700f635646898cab07b2315403f8cd5027a08860dd8363044234b21ecc20f041601ec1ec83e084d7119c03d8587007200cc01d8a6d04d609e413d82c5128e335403f829718a9251e1f6820f04160fc40038081010e325c61d8cc9182e334466e919d092e09a4661844f0492251c42d426b87da083c104820b07e2001c03d8a710102021c64b8c3b1992305c66880c7233a09ac1348cc3020a0924245894710b6113a538c20f041601ec66a807f23623152536c46714d929be39286e494db01ec008820b041206ec1b1803b007218ac107863b0c62002c2c3837b0b7220ac0408a6b020a122c261844f10be09dc4649123043a29b417c8a6f0642343a535c363041e082c150826b15fe29aa537c62b0c76002c24584c3089e216c42f90fb22460be44648a6d0642045c6914a6d993e2e7465d48c98c9a01b2415c3df07da00e4198803b0c56083c104863b0016001c6898d41195635a46968321222a0be415088291056041487d88c90916130c20881170e7614c46b2876b0c9a1aec38a4a6b8016001c61c8c470fef088462541d383a607bc07a87f687230b4c1c84a61841e11fc4eb4a558e4a19aa529c86505f1041e14f8226820b04140078106887310e401b841e882f01c403b84ed082d239e47e816111cd156e01584990d15155e2ad86250aad291e26a85cf0a0928c6014801f1be5205609a8814874311e41ff429d8af615cc2104299853a0a641fb41a9874206a2515c097096611823bcc0390ca21de2513c65523f1289629f84f8925714440aa43c389da049a12bc257006a192c43e822512560d3e12183c3069e017a510c08f051e09e250eca1d143f287c24d84a120fd287e84684992105287678c8f13092e3c524f8c28f13e128661328a178522088a1aac35507ed27c613b8279133a27c24fcc09d06ae089c1118279072a27e21e3c3c707e528563078a1387820fca508c40308c60ffc2bd86030bb6137c31e49f393d20e3420f84230aeb18042ba49f1851e24bc4f889f3044d20fe2cb883e9403003c4fac27904ee088c1138357072a27d24f9c39513e527e64a5827713eb0ef44f9c2e107ed0d5e113835704451f3e3e587ce93e30a3c4978357044d27be00888470a1a15cc2ac49ed80721944165824493d3027423049e78b2e13f20a5c59702950d4604a82bd007219441a880b693cb14f43c349e38b62211a1cbc27b072e09da4f0c6510d4915d62ba834693bf126c22b49dd81320dec09c81c493b70afc46949d9852a0dd61ba827893af0a5c06549d588ea10c431e4351848209dc1dd8351139d274e13d89cf04ed274630681fc83f70afc32889d103f60f161df81fc83f70afc32889d1137a09ec1e281fa93a3184430986a483f702640fd49cf85ca0e5c1fb49cd84b2192c3354809807220224e5cc9b18262726107820d006a095c03849c5841e0824404c2bd01fd087610e8c7900fa271210ec00b000e083c104820b101203fc082821d002200ec2458ca3233a34a4625807f0102333469681bd0b0e16cc4e48d309013083c104820b04d6272c080801103762024666919d00fe312a4e5c26b0016001c10782090416122c404919d189601fc0408ccd1a5a06fc2d984b30b0e34c46948ca3139314fc8b9421d84fa083c104810509160872404c20f0412082c404848b020a040413580110376333403f89c4901309f4676821d05420af41078209101234a401d8101096634b404089c5852e312a404cd0b041e083440482470492307c22180789013342c003822d1026190c8c48d370822093c69d854519450876676800700060fb4107820904160fc410680ff002200ec0198039194634a460f82691a1609244a38809043a) (ReplayFast.packedGroup 6 0x82410581bf0a1e3354234862b07be0fcc30d848b0936337435dc6ad0d39186e104820b037e0f8461d850f19aa00a403e846919ca115c42d90f30fea325a234c209041606fc67484690c361aec2878cd48d7719341f683e707e20f7c2cb86410d76222230dc209041606fc30d8469057e33241628c6d00520f844c6864d18760fb41f3863107e20f7c2878cd503560fa432086bb1112333409b890d052219e434a8730921b333467083ed041e082410583e719860c5400d83050f4e2a7c4868a3719f60354055833c8e63325c66483ed041e08241ef8ccd06620c8448a8b8701aa2a9a287c09d045511a6104820b037e18ac1ef8cdd07ea11a41ec8a2b0a1e15361158cd48a1f082410581bf19ba18ac1ef83f508d20f6451582790522330c31d84490986194c0d5864319c10f66104820b037e0f8461d8ce9041e0e3466a850f0936125c6368cd1012a0f62287c20f041624945f08bb514b61cc405480ab17be2d0c33a8bce88d318ac1ef83f50412082c0df8cdd0c360a8467483ed041e0f9c1f8820d08d231b404a80b704f233241488cc3123e33542cb88890d76153408089d7002200ec60b82690a1e325c66882490a62125c4ba8a7f02c215a22a6c6bb0c560fb431d83df0986194c2a683310e29247e04a822a88d3082410581bf19d218ac1ef83f50c360f8461d820f07ce18c41f880d1059e19540d583e919c211a40868c1713921cba30dc209041606fc67483ed07ce0fc41ef894904f63354009809518da247c66e8a2b0936268c2cb88890d76186a4d1c20f04122b2449280d316ad24c601387b8923f082410581bf19d209ec32681ab04ea0a4404a8c6d129233541f683e707e20f7c48f85971192222248fc209041606fc6708cc307da083c1f38ccd062a0c1454f890d01a62d2a48ec3f3034f1ab40d347638c9a06aa397c6431985145e16e84db0a2d0bce3b686fa83a7339444f83ed0412082c1ef8cc906660c8c5508b7d05e628e42fb83b9071617340e94703864a325a234c4690e661cbc48f4469923a1cd449843d7825e45fa1e8c265044503ce079845484770eb411d4361875a0e1438c823b934620e41b841e98a7a24b20f3c1b3047505ee23486668233079c26d82dd06c20f5c0e583ab07a204640f2817a83cf0b740f481e707ae0f440bd43b384122abc10583b9076603ec3818b7882ff0d240bf47038c6e18ac1ef870314f61d8a547c6c10dd917c629f90ec87231b7436d815a82ff013c16d839102fd152628285f10a912946104820b032a06343998a0e930f08241058ab3031629424a8c2090416261a49dc2090416083449d818b12a1299e533818915a92a360c485d915ad2576104820b041a25740c489429517082410587350e6225b2543c20904161cbc4c3c987156909c6104820b04e225fa515c62b0c76025404e84c88f1300f421987888f5711e446884631456094c1ff47a9810e0dac2ce87a90eda1eaa541ca730062214c2064409892e1004201842508ce46d4204429d853a18f2540c2bd048129f6096816c94f70fcc4d2845a85cf0b9c0944a79810604cc263452b8a4e14ac31e4a77858a09ea53ac137063129ce01884c694e300942084787810e1e1a536c6b90ea91fe63fc859b242926c635a87650ea526b60c682f6920f10d44834997803e126c3dc498590c6115a4b9c61307e50ace16082b307ed03b614b88db07c2122406580ed01992596043849712e643c2218c4310801244626e86bd132e1af442389ad0a191f8628e84008f9f01f400b810d01ca1f3c05846998fb2180c23144138d6a1d943a9874f0c820f2c34c841287b300ec08040fd875a0dc43f081f0814701ec318820b041218ac07e84f3014616ec2dc837b07b109ae32484330cd10876425840c8147028c07e8587043a122c135851108b2002c00383ff084a10344b2884e84d7087422c84028147028c13588f900f626343fb803d05d523e6107820900f620221a9c54112b109ae10e84591221028e10e8459041e082c03d826b1456028c63a807d0192311a051c21d08b228ac1f883df09620b3c07e83ed041e0824105820d0b0e24444a4835306c60cc45368c3518d20c8419389b1130a058c05180a111f126c6105820d1362028c49c4a6d80fa29b462e4911841e082c03d80c884d7087422c807b04d6343c10e845901fa0fb4107820904160f7c106807b0b0e313c03f8cd11a5229c40dd8363066224446534a71989e01fc09c8cd092230c841938985014602844884a6d8016001c03e82ab222a0c8461c498d931a01f40418c3a931b30d403f8c6c860f1dec18349578ca20afc35049478a820c9a0b2c209041a255c0b28ac6905714f429f8cba8237083c104820b041a046a3fbcc4f00fa31f21ecc13903750db629f8321064d0d4e625807d18f1087603d87d88237250405088e681fb18ac1078209041618c4005800700f60d4c323821d101203f408281010542004432086b90d7634c468b85bd195e0c844c681ba81fb0d4c32383d907da0f9c1f883df01fa01b444540fd82361164245821d00f6083c104880914d6251c03f87f71056345c6b78d3107fe1094536864301fa0db467c4a6d841e082407f82a10fae0c84657482b8afe0d4a10ec11b043a01fc03e882a843b0f6408d8c35010608724ebc20f0412461a4a3c24f06a51fde3fb8d4486a7)))) (q (q (ReplayFast.packedGroup 6 0x79e0d9864307ce18c40bd83e901d618dc31583ed0412082c1f883df03ce29440c681951a0e283c1c385cb0d861a1450688cf083247b4375823507ea03ec2fa83af0dd1079e0d9864307ce18c40bd83e901d618dc1f683f107be254436189870832079c68383410cbe197411183718ce60ffa1a0c3e70c620fa48a842718a46100211ac6ad22a1079e32380eb0412082c54380fb03ab1bf432041b382f636141f3863107d203ac69b836b03661a04356867703aa167423b8d6083ab083c1058a4d12362f0c5df83930bb21aac16e84db0f920d020d9cd8501d634dc1b583e70c620fa4315820f0412082c1ef83f501f62a1c526891b17860e4c2ec86ab11ae236421481b3091a2efc11a81d5168219cc138417b82f618ac16c83df0d7a17ca0bdc17b1a6e0b640758d6f06e2340c22f81e70aa216642878d6083cf10cc0f345519ade360407586370c5608241058d4f0aa214f45318bbd03122b4222fc17b1ade0b646c083ed0c6e1064075845f0c8a1ab4332867b088610cc23b8c2d1a9e358400c8563804a14f4234c0870b3229d222fc17b1ade0b646c080eb0c560f7c22d8d790eaa18fc22f8d61010e1c0c3c48d4f092e279222fc47710b2117a1b8c0eb02f634dc09982d91b020fb431b841906e218fc23486ad0cce091c1328259185a347c0118323045e204489182910f360bd2234c3ed0c6e10641b8863f0c560f7c22d875108d209643338671044511a6148870286e318ac1ef85f282f70b641f68637083211a42b1862b0c7605ec8b586450d5a199c332821f086619e433d873d08ee0dc40d382c5098905ee16c83ed0c6e106423485630c560f7c22d87550ea218fc0bd822304b21c0a0bdc67102f51c0e1f883df04f209d404a82ce8d2f21ec0aa461b852209d22f9c75522d6116a2b1c3ed07ce0c52234c0eb0412082c2348563031a06544fd86cb1419158e104820b0a9a1b2c54f8189146d1536104820b14cd11a6075846917821b2c5b744698412082c4c386cb1536062c51a445f8c5618ec1158477012e132c22f41d38a7e1e1a075c1d31362082410581bf01d630ec670820f0a9a11a4067454d8412082c0df80eb091230ea234c29f0e5d0f66048846283cf0fb431b89b1083218ac1ef86490cca1ab4338845b0ea103ae0e986370c56079c1ec86bd0d721554104820b037e325c104820b037e074c4d88ce103ce11a41ec8ccd07be0f9c1f683f10d7a222435c8ce50c6e10642f9854d041e08341928335172e2ddc51e8913136e2e4c5bf834d0e320e142e680ea8a9b0fe42a6813704160834414815b05f61c0c17a454d884a43ec21984430a9911a6104820b037e074c1f683e707e20f7c23486bd0d7233344448ce507fe45f42b185f38a82325a2b1c425101621b487d84330bd615366688835182d145e29e87ba88d3074c3aa81e70c560f7c234833303cd11a68e2845a87b31d4c3aa862b07be1e7432a865108b50dc63a8866f0d390cce32a864083cf079c104820b037e074c4d88ce108ee0cca1b0c6ad22d6069c39e867683cf079c104820b037e074c4d88ce108ce0cce3218cc304770a44111920707fd079e0e982d907da18dc0e989b10832082410581bf19ca0f6466a8cc90e5a302431581ff07be083466683330646079c22d868104760d8449c8a4313fa15c42fb86ad22d6290439e85170b9629121b0c62b07be116c39683ed04120f9c1f885cd06c217dc2f9858f1546222434b87d486c30fb431b841919ca0d84670423b841e0824105890f11ea23ac1c285f7075a0dc441c86ad0c8a199c3328683048e109421981ef12e233420f3c3ed0c6e074c4d884190412082c0df8ce519c21cb410783e707e20f7c3aa87510d7a22242c4858f0476243c47a88eb070a0eb41b881e7107108ee604820903fe082c10683611272290c51d89fd147215c433a823b070628a21b0cc0906c20a443974361815208240ff8b3d15120d8459c43d98412082c0df8cc903a60fb410783df07b21d445368ce5199a0ccc1918915170628fc33a80a916750f66104820b037e074c4d88ce10c560f7c16c845b0c86330c14886ad0c8a1e7433c41d38412082c0df83d903a633221ecc209041606fc674846919ca18ac1ef83f3041e18ec05b8c6d0a9a0a844a481a719ba13243b683d91045153605b862b07be11a41f9854d057e069a2a6c209041606fc636862b07be11a41f98ce507c230ec674820f0c7633743b683d90bae226c887850f19aa132419e8929015629721ecc48b09360e3466a41d38c560f7c23483f30412082c0df8ce90c6e0fb410783e707e2186c636809514ee09ec66e82a10a9a122c1c683d9020233542cb801d002200ec44481d30ac51536104820b037e025413c8291198633a42348ce514ee337413d82a107c230ec2a685d71136443c1f683e707e20f7c040845708a6165c321846711122124670461b845218ac1ef846907e6082410581bf19d2143c30d87310c7e0aac8b58cdc8e6318fc672916b19aa0344315863b07e20f7c66e82cf09921db424d8b5c8c37082410581bf19d2143c66a802908d218ac1ef83f307da0f9c1f8861b0b2e2224398864103a733941148ce90c560f7c1f983ed07ce18c435b83e9199a0ccc19182311022448c0e987350e662eb230dc209041606fc234862b07be0fcc30d873185420aac0d38cdc8c37) (q (ReplayFast.packedGroup 6 0x2644bb41a1813a118a0c6c6ad0ccd062e15f8f3e82ff137c1ff417b8a42100208ec4a1055615a208cc5c30c46170207dc545081d03ae3de880e819f177c1f440ad87361d041f4406981d6083c10481ff041608340bd86c11362047405681d50f2a05fc0c58aaf138e246c067857101f617fc034838f071607341c98b4116de2f0c370867517762ec40a08a4680d302b4104818b155e082c075817b1362033c07d83b9023a075410689c7069a15c4107891b0f2a1b040ff806916820b5c2cf4069815a062c0ff80eb04122abc107891b02fe08344e3811d03aa1e541a6820b02f626c406780fb077215c408c8bbf0bfe1b04338867305e22ec42ec86ab09aa01a20c5c17f023a02b40ea817b0d8203ac4ae8571069a062c22e82f0831703ac05681ff023a07540bf838512ba0d341078209031223fc105817b1362033c07d83af0316079c3ca866f0ce22b144bd80ab05ae13342fd828083171e5408ac2dd09b604520bfc11d015a07543ca817b13621b04075820f041207fc105820d149a23cc4a18a090ae20d3406780fb0bfe05fc1c18387070228bc5348a370cea1b8452b8a5f1106291a0bfc18b0412082c0568a0901d605ec4d880cf01f617fc52683ad023a07541068943069a15c410788f30f2a1b040ff818d05ae0b740bf8a2f03ce0bc433986c514ae0f4c26a85d50a0506363ca81ff0b3d062e104820b01d605ec4d880ad019e03ec5268a09075a04740ea820d12860d342b887950d8207fc1b38a8b0b3e05fe105820f11e6293407582d705ba28bc33881e6819f18ac1ef817e815b05ec4d880eb0c56082410583df015a033c39a80fb02ff0fd43b183f2819f03ac056818d04120834105819512660474506834d0ae21e5410788e902f626c4360862b03fe0f7c0678a0309aa172437688bf118210a4447848d0bea282c07d86ad07e9033e104820d041624cc506834d0ae21b04376820b041e082447488b9117e0f4c214818b141e19bc2468a0a815b04740bd86c101d6083c105893b130e15c41a680ad11da033c0bf8a490dda22e445f83d308521234527866f12a2062e2e586a882ff082410589ff0bee083c476893b069a15c43ca81ff09aa172438d40cf8412082c05689ff0bee083c47680eb127604744c3834d0ae21e540bd86c103fe16340678a4909aa1c6a067c0eb0b1a082410580ad13fe17dc10788ed127604744c385710f2a05ec36081ff019e22e446083d3111e136c527866f0ce625440d086aa819f03ac49d811d130e0d342b88a8f02f502b6075893b023a261c1a685710f2a083c10481ff0316173447b817f12a202b42ce8595019e2aac33788011561033e26a80ab0a06161423540ad8412083c47b817b13621b04075820b0dda22fc214848d156219bc33880cf155625ec0568c6682ff03ac49d811d130e0d342b8817b0d82117208ec17b13621b040758209041604740e4893b046a062c2e681b301f605fc4a88a870d5223542f7852f155a15ac28d423581d607244d886c10412082c10681b301f60e44104820b13fe0ee42fb820f11da24ec1068951150e172c35488cf11ae47b421486e90d8e1bac340848d149e197c32e8235143507264d886c101d6083c104820b041a06340ca88e9126606cc07d87350bea0ebc0bf8a0f070e1b1446788d723da10a437486c70dd61a042468a0b0cbe197411a89f682ff08341058390823b05ec4d880eb0c56083c104820b07be04744ae81c903ce1e5c0bf83f301f60ebc16d88f305ba123412888ab11420f4c1428387070209bc53442db8f2e03ac4ae86c1041e08240ff8189070a23fc16e848d1156228419483d3068a2a7c36e82f1151a1aaa142c6c103fe082c362832914d20d14137c6dd146d0946104820b01d626c40d980fb14120eb44ae86c103fe0d9c545836b0dba28dc1a282ff15720c220e4c11d02f626c439281c883cf08241058a6503122b4a0e4c209041603ac31583df07e603ec4ae820f041a1ab432f865d00f207240f3804f00aa24820e4c2090416288c0c48a84823b05ec4d880eb0412082c0d980fb023a2efc3928250823b0824557820b01d605ec4d881b301f617fc3c883b3041e246c10689c7149a07fc16e84db091a22a445583ab03922c5c3318baf00a215bc08e81cb111d07260278349023a07241944251841e246c10689c70d5a197c32e8b17046b01e402781e7986630c43b68c2a836718ac1ef83f30e0206aa0bfc72502f70fb41f3863107e20f7c0bd83e90366190c0f382f10d861b440ea817f1a0e08d418a8b6e846b03ac1b58cec83ab03ac2a68bc082ff06cc1f3863102f60fa40f382f10da21e4c32180eb041e08240ff820b041a075407d817f149a271c48d83b316de0e4c1288b170cc6099411a8baf00a230ca128c2db009e0d2426685ed04a108d6107891b0416293417886630cbe087c5d78bbf04de1364054828482ff082410580eb02f60f9c31883e903aa03ec545817e83ab0fb431b84190c8e07520bfc3ed0c6e106437583e70c6205ec1f481e705e21e4c075862b0412082c1ef823507ea05fc07d42f181d60824105896c82ff0ebc075895d041e08240ff83870682062454682f111fe233c46b91ed08521ba4246861915a605fc32f8a84868303ac1078209041623cc50485ff0dd2237c47083d308521a1424685d514ca25fc32f86730445) (ReplayFast.packedGroup 6 0x29de09c8fe294df021c185889092b314f44ac4a6d8d6629ba1a7c64b069d29ae00880130baa0afc328827b14d60912199c6b30665251e192894694d70eec1be4a69864a15044f04a678b3642ba532c813121129160168a4522fd0bce2a082f294c70a541b9827894bf091c52a4a578b324432529c2e9024d294630583ee85e70cac1794a4fa25213e2526c76b034d23de47b8278949321945ce48bd848e22f2523c107125e0bec123913505e929162a0862922ae20940c984fc9487004c209827a9483150419284d714ea46348918171032a227a23fc29708fe19ea3e1c3250a821f0a51fc029010628ee30f914094730c8c8a048858a82221440548ed85422662442c32111090bce2cb82f311da13f251bc7410cf919fe330867e946b0a448ca4a31810e020c7964a2f8c863892515c13919b1067e0f2819e907b166441e85cc945300b41908a5293eb004c14889f4944b007c6ff443987be18c41f3837d0871288e14882269437165c4cbc085132d28462cc9068941f27041134a0d902608ba1fac60b07e9282e190832520dd282609c8ee0897b04ec25e49ff827604e47fb49fb82763e824f0c083004e07944f084d693ef04e47fd49f18b360dac486c083004e079448684d693df04e47e649ed9a2627c4742488590da21d487986391102221444349e582723f524f0d18d02e125ae2c3896a93af205c179479f82723972146c28d0f3d275609c8fbe938f020472f49c58a8217b444f49b5810a020471c49aba0261acc80849a99e0247e477f46e78d661b9a4d3c36b05f11b9e39286e693470be44c4c2a106c625224c3c07f1c75261609c8fb68e1b1c94386497f82723eba43ec59d08a90d3e43e8259044a0d3c111497b865608ba4bbc021005a37d24bac3c108b511ce4f8828f08e525ce00f8a788e3b00b4190871c92df04ec7c4496d82723d2a4b5c467034125761b182f892a3062417b4943a2fe237a49dc3210f6523ce46d88f307c112f609c8ff28847153c25e8422926f126c858479d8f3a0be2499c59910ea218c39085310846122c88648df805a237a490c5b708c51a3e3b5868e923f0bec0e384f502b605cc53e491b80fe38fa20ac49b0829245609c8fce9223047c064490f82d20be2486c579033d23fe09c8fb091ef09dc479c3630f4923b68ab88b291d312cc12889f291bf0c8446f48e18642450246fc12b0026235e409882f0e6b1cd411848d588d608c2467c32505e5230621b854b0841173604385cc917f021c24c8701130922e609d8f7c8fa712643e948b782723f42455c37904f522a609c8f4c9143122c08447318e620be2448c53f0e41223e09d81391f89200609d8800880f101c390488982763d82441c2c511b521ee01786870cdd21868bd8452907300ac53c849910c60cf241ac8631159208e0e3819a90130b14352477f83ca1dfa400c1391ea51ff609d8e548ff318440fc47f58916151a3f6c1391fa51f863bd87548f9f01f476e47c98cde45942e5447d902620bc095801308f91efe03e917e8f57053411747a1a26e038a3cec19f0c5e20ba3cdc02b238e10323ccc545064a0e6a3c9c4a10556018a3c4c02f1eb11dfe2a281708ea30a8411646c3804a1b0a39ac46b05f11cce015808322fd1cc63f688288e5f19d40b880df21d11c6e1b583828e0300ac38047198b0e249a381d17109f11c0604184c68dd30cb412245c190a621d42e046e18646150a36ec53f238219ba362c53d081d1b0e0178dbe8d531dac142469990da0c9c8ef819102e11a1619287fc8ce300bc338433b8b32021c19d46758a7e00bc20846718a7e45c42e544f78b3215c443a84f68cdf14fc3cc4663857e091232fc53d0821188e311862d0aa5195e1fb88b70c6e154a30cc1d702a9031e06387a1019911ce105820f018d0e7e0e3819c873b0e7c1ce847307ca0e7c1ce8127018d17fe09885fb8a7e00bc8b943d7805e0f5a2fac4610c0616f22f9c25d047d17be12d83f68bdb450c27c44db805e136a239c0cd09d2031a22ec47308b907de30381f68bbf3b9477484971dc507f61e481fc8bb30834105815286eb023c1ba45d5857e0e5a215c599085517362cc84548b9704c451245c984be01da2e1d10f2219170687689890821167e2ed85e308c516560c080768b1b0c1419288908b0b0c144b74571810e21822b7c305110d15ae04884a708e611822adc4110aa3262427e454d8b6226a4488846486ab023c16d837506aa0b5a287c599010e4482277c86308a9138609d81c089b7021c096865a89ab1dac39d447d88fa0be2266c2470501123629882da88fb43a4235c363054209ea1bac29306e9117e1b5859b064d117623e863c887316f4034442986d6166c493428985120ad413b433b861613ea103c08506750456103811487a702142ad43b3807627ba1d5c02d134d0e6e01789b487270804270439181221eaa1c7c08713c90e2e00f87ce870704d43fc4367885e27521a8ca1108c10d3604287be831b19140c6417f89ba05fa1a4c4770d3103b604980ec868b0b9c4b5434180722a02194c02b14610c2621f87e085ff0a4450042f186a227b2176c09513890b7604a880885b71ae48d642d78d7226aa142c2bf13c10a06018822c84df19443bf4257812a29da128c09714d508d6324843883cf0f344b941d58cae24da0e6c9c904ad072627782ec8367))) (q (ReplayFast.packedGroup 6 0x150487645c38146329c107820905ba343c6948321025e0fb41ef8331005a0b646a985c3045e20bc024917e8b872a9c41045479826082410589b912fa305c10782dd183600b431583ed0c760f7c1988c1f0642151c2c385b1184a1e9461085c3020a122c2618b050822213467d910c960b304c298854505b630c22e1c20f04120b7460d82a1058a43a46158813092e170a423c62b041e082431d8101165603fa3d2cc13005a083c104803b020203fc24582a10462470c88645479826083c10482dd1836307c190820b137225f460b812d005a01a41b182f9105243ec8798547184200ec3d280fe8a8f083c10490e9054203fc08280110916151c42349b99826083c10482dd183600b41f683df041a309c0988b0500d20d8c1bd8331183e305c19082f90c7226e46128251184214fc41e49b982620be44179157010e1664390879d02c626e2582c20f04120b7460d8c130b0e028c58985b711a6307c6128b03058a00446158b052222237a589c587184e083c10482dd1836304c3158631182e16ec1288c2116260d8c1b68c1e9627304c1288c210a7e083c10482dd1836161c016827b05422c4c59482309627304c1908c1e80b72c4c02d4b33855a08ba598cc4f003633c211bd0e9006208da597c0310c3e0a02596c49b14ad2cae16284c2962b08241058b1496530c6c876486b90d6103a593c3150bb12c96104820b013206f2591c20b041a148c0aa4b2188ee0ffa58fd1ab01c924ae105820d05f624ac4934b1da3f210e258dc49710c11c661b1871890cb219417b4b19813210e63158438962f083c106844300e52c5604981bc958f14fc2a28d72938718ac31d84c504122c1c4e18b8502c22b1a589c51909452c46190832b1a750126107820d009201144724b0f80e6304a583cb0f1a822c1c6a44b0f893212846ae4b0d864234ea585c1390379034e104820b1466034c5024aa39976327c1918ca282cb08240b28aa29613110c4cf4b07892e126c63e4b05841e0824245849b0202303a581c62b0412082c31881bd03760dec2dc4b018052009c64f4aff8942104257cc53f14e92436096890c95ef04b457ac133194529a664f8cc9025a31d464f8cc91a16345c5348d2295e7099403c47058d6e18dc31586e30a161c142ac4af18b0e0d8c0344aef8c56082410586310b7616e43a581ba95db2bac24384310c792bae294852d0c792ba612182e104890ba6174812894cf3c1c78584971e0917162d08fdd14ce429a2d0c5a1216e16747ef45a18b32165c7f345038a0617142d04ae78d5a19143344ae5812200521d1c139063d066e2cc819a84e70e8c1394a0d805228343dfc0290f7d2b8e28882a695c3150427c4adf8b961f043374add884a1f6a56dc13522fd2b663b289b10e9e18142ed85ba8f57089c11182fb048e1eaa370c53d0dc1067e041812d033d26b64d684fa95af3b9c796859d1e790ad616182b495ab2afc7de8fb50b2e3eca55fcabf0b3a166c8174ad3a0863edc2ce9030959f1e3c29f902a853b0a742654a11942241c47e2859d20c12846508859b0b2e3f0a508ca111f992b3604e82769597216c2c185d68ff3122c3ec434381fe1fe4081433f87020d0c19f4ac98d6e004455b850a958b1adc2864ac185ea20a487d80fa81df032427180ef13291796356867b0cee0e942f283e8957b1adc290850a9577176c2b986010c792ade55b84008e6f165c39b4ab98e42474c2e645758aea11d413f8464956f100c2ba850c947701f451d4aad85be2ab2089d1b902252ad617d8926956714fc08e4ab183ae031a4d1c813105e268c118483d90a621d42ad47d3826a20f23cbc0850fa504563cb811487671af41d943938f220e4a547c095151d172601a85c88dd3025437444238076108a331c6510cc5230632488c08513023c144492181362482531c09914c50bc6324890685db0bc401c82ec955f047c0198074955b07141e482ce95570b144cc4347886e0d1a54ec35906292a260f181c4948f161c0e2491f82de247c17a498980720ec23d1c32111e50d062688341016e1ba41dd87a2856b0ad41fb474d8eca1d32374c65500720af417686e9153907ae09b80270106135c891918d0a2207940f5430389620c0a398c36b128d1a661908a468bdf00b430f83211452262411842c78c960d0401c82ed058e09742f74193805e14fc09b832115121a640cb81930e612a26190802f0a7e04dc26b8a75151228a248fc2fb02e6055a0f5c90d03d6247c17b49f1826e27c2554c64b23ed2a3e3258a8e88e7023c2394aa18a8204dc0168a45148220bc44f8aa1032e477c43690ec954f11ac44f4aa1826e00b44128191148124ee016893a953f025413c4a9d86820af416389d29537099411248e9807623a254cc6ad0cc92a5e04385990a7a1f4a54ac765052e19f2549c497071d2a46245870285df213c42991230f6a221c1778b9c917b00c487d90f3081a22f4140474588ca1d1434e4a878a7a00ac0418a86951f0bb415e80b7068209dc1bc825d139d2a36245867095170a440d94a89a31a06540b84a6f805e29ba543c12b00261546263868b10ea154234cc02f0a7e1a648764a858a7a17b427c886d10ea43cc31c82ef110d2a0619082f505f20bbe17d82ef044a091c8a545ed8a7a17b45ce4a7f80fa392a163c32f058e09122fdc597092e17ea53dc1391cbd) (q (ReplayFast.packedGroup 6 0x268465d40a7814e01f421082fb0416083428880af0f4a0554651812b0272100c23380b5002e151a05ac62b0c6200348bf87cb105e02d417b827d06c601a44a585ba815f04ec59140a983aa08440548511014e10841078209041608340a48ca3015e001400b8c131396148c3ad8c9f195e329c5428cbb018a268458c843901a706ec0de83630b0e24aa062cc9f01a218ac107863b07e20f7c65982cf09960aac48240af81aa32ac65180d3192e04cc05484210292144403e82fb034a007429180af195e20bc17b8a7906c621d4062806881ab328c0698c97026602a428887a50a460cec65740d3994602a421081490412082c59280990b0e06ec1b1892b05a502be3d2852315b632ba054c1d501a2027c210820b041a02a413e821f02aa04ac0088417182621cc3bb40a9814e02a403e820f041608340aa812b0f4a1d6c2008c13084a088c00b824700b502a605380d10c5618ec65380a9099602bc65383ed041e082c1f383f107be08340aa8139027632bc21c8657134220ac47840af81a218ac31d84cb194e029c1f6820f04160f9c1f883df041a02bc0aa8139027632bc21c8657134220ac48140af8c76034431584cb098a329c057820b041a055409c813b192e32bc21c89a1150e32ea054c02b014e01f421082fb041e0824105820d120223bc47d80af19460554095813922fe325c4178950814f034421086c10c560fb4107820b07ce18ec1f883df041a043460980a702aa04ac00881390276328c18a80710872272410f8b01193e1d6c3d58ca71546268465984cb059e12841558b37015228ca053c0a70aca034c24580d508ce27a206ac56501a6035405382090416035c23b8a0281af141464b80d70036159403e817881af159465380d3094232cc06b80d50916029c21082fb091a043c64b448d87da04344e583df066201f4104820b030a123405289fd0a462a8c4d08438891b328c09983ed13960f7c1988c9f0056304c107820d11ea1ecc8bf8b2f10a62a8c417824705ee01e41b58425197e12343ef4565821a304c107820d0eb5034e29185650a0a325c6538511021a0344315863b07e20f7c65781350c86326c4e58c9f194610e45428cbb1342132c16780d28a0b029c21081490412082c2824565814e10840a4807d0412082c0528179192e14162ec809b195e06ec0de83630b0e0eb64958ca282f3329c015851102f20b4e2918cae82f3108417d813515b6131c4178875135a328a087c09b0fb1029e21081490a220434609810f00fa034431583ed041e0f9c31d83f107be083465587a50eb6148c65384c5195e195c24c8939030a029c0bc80ab11d6218c26381ff826e328a0bcccaf1956301c315820903fe082c318820d140a24fc52c85370aca05e43f282d301ea14140f7858907720eb452d8a5d14961d242dc40a78416029400d80a719360a445164939995e32ac315820b0c62325c2dd81350b320cec0528a5a91eb272c5808a79194523ae22888e58b0e2c922ecc20904161762335c209041619aa44cc13d0b662c523d2c20f041a007c0158c130eb6329a335c0930375011e04a80468bb316cc04d81bc8a8f0a9c6094421841608340ad85d915f6144429180130256004464b8439195e328c0ea8211044e09f42108c390a8e01fc3d284fb0b0e16646558463008e19ac63447a590ea131c3d2804718d11e964b989cb160119ae107820d08ce0fe43bb8b0e8a8f07542108c39002e2a6c6094421841e082c8ce43b39376058c5cb41d58c86326a0d1cc69010a32aa027c64923ee18dc1f682d90832192402784210022107417881d5008e0fb410583f107be199433591c9034609dc34a82ce809f192431b862b009d0ce600b83aa83132c8c0b3818795ea325a0b3c131025a3362050c031005a329a023c04700662c5a029cca71546170c2b44047808e00ec028c6490c6e18ac406804f85b21f542aa40498ca606aa023c2d90a8e0124107820905ba18dc3158559008e204c41788b300a2013c5888d0b064a348a027c0510e5a083c10482dd07da0f7c19c802501a2082c027836304f6095c15082311a16348c68d812f0a8a1bec17a8aa5147a1dcc1c0818901f9013e1f683df0672013c44c8d3a809f0094107820d0a8a227c48989b71a16013c1174051841e082416e8cbb193e014487482a104f6234c6518363192e04cc5ce4051841e082416e8aa2808f083c10482dd0a8e00948c483b30f4a1044207848b02020044551802507da083c104820b07e208344738941008e0144029895b12f2059c134917f233a028c0508187164a30ea3d2caa30a8a2c3469143b3a312083c10482dd07da0f7c19c820b0f4a170c1d9897d15ee16da3d2c025041e083448989b700a2103a1d9d189041e082416e83ed07be0ce4012820b0b8625f42db83b3081a122c08080111645170e4158ac7195d16de64b854519c90ece012820f0412082c10683b311ca24e44a78047030e45fa1d9c025041e0824105804b00a245fc475818711e901262a3820f04120b7431583ed07be343c653802d066234a409783210b6e01a41b1837b19a20b646a9889f222a20a441782a121e603fc11783b3009229146a245b78b6e0b646a945b78a8e170c40891231026455c653820f04120b746878d29064204bc1f6820b05ea0bec2db8847002247222dbc587194e16c42db8d4519a2) (ReplayFast.packedGroup 6 0x1440b5842102ca18dc315804f0ab2010c1048d5318c606640578ac711fa02ac23b8ac282bf027402840d39a8a290469440a5809204b4105820f00a205ac21081650c6e18ac0278559008631f4647802f0a8a128c26b868b21f6454c24580a5190e13e428880490a8a1162052c9e30b62004c232405184420142034c49906790146057842100a2144402781650c6e18ac2ac804300920824318820d02ce16ec0348d531a8a33446a0854109ee16644f5815f15a101a60b28049158e00bc0b380430946135c87d915300d213e43898047190d01a627c8d5880a3013c0b286370c561564021804907da18ec1ef805100d20d8c0698167014a18fc3a38335008e13144c681eb005e2b1c0c4917f1386204c35282bf054229a4588823088b300bc43540a58092059431b862b009e156402880d302ce01a41b1804307da083c10483df008e190419a898d03d600bc563868b0946062441990fb014a1c4c58886511a2507ae0248167009e05940218d531a5235146688c7d03d62712069c6bd0a0d014631580d2809f0f9c1ef845900d20df42198051001e013a0c4c18902ca010c0248c79191e31b45208c8688b318ac31884590b7e16ec259c6bd0289116632484390c5618dc0b285b10aaa107621983ff08b2107221cc0af0871123601d84c88843011c4c643ad892e1eba0c4c12b0311059605782d90871058e024802f00423082052cb070c5618ec2648049041a05944e181690149034e31880af0b7502960b189b2808708841f683e70086029400d801718322c5c15380110a5e2c9a052c043009218dc31583ed041e08241f383f107be08346208019181a02bc3ad8b17054e00d4221888b1662154c0198511188e01e429f8c35048e19c42e586a310da43cc140404387da082410583e707e20f7c10680af014a312c44580430fb60eb43238b1d23f204e457d8b1901a50eb62008511009218dc1f68c63083222144e68c46808702bc05280490866010c1d68c3b087207940238c34875b0f7c1f680af07ce0fc4052888b009210cc62784250416083409c842102a9029629280af009218dc3158017184e151c323848d163a10cc2828c210aa60eb429f84b30149151e00b8c27183e012431b862b07da0f7c19a85551862150419280a4891b100428880af0a4a0824105820d0c8e2c748fc813915f62c6417d81bd0376161c1b1848c8a4b083c106844315e51416106820b027205542888afb05f602bc00283ed07be0c5c19889c9184e307c17a882f22ae239427d40a5841e082c51e80a5122512ce024820f0412082c106816912820294473448d984e249c60f44218a221f221d6c0490c6e18ac202853f0aa60eb2021c3df07da0f9c1f8888b009218dc3158553189e14fc02483ed041e08241ef820d11fa256c0218c0d1392312c1988c4706422a9220bc13903d90eb61078209041623f40528a0686270cac8a542d38092083c104802d004207fc16e8c1a83ff07fc02441998092009c26b85790331094629f868a80c724342358062843f0bec3d9419983ca066457880a683ff00840138c0e83ab167448641498a7e0c62089c5410631035e2c385fe81ab0124016802f1a1d029e01381e5112d028608987a68093029c65b852f10e60122029c4fb081a14444204049814e32dc10782090416012465580d51872028403d80a300fa01fc1c68c69192e0b7424584b3113206f464f801101fe0a8412780528143012465580a10256035a050c1491966012465580a104fa11dc04e827713d21a5433d40a1814231a406a8c39014e32dc3bb82a91825068e09e85d8830f0afc13b41798f8a1b120a4c0a1009232ac340809d0c5618ec23b83ff0fb210cc265410f805645fa050c20f04120b740248cab04a2327c0508ca701aa30e408780a7196e082c106801b19360c4c297815a821f45fc4098c9f014e32dc1078209021e122c08282a121d2093c551410f814e32dc541868b084a093c0bd85c281af061c2ec81ff195d03560248a61195502d632891f6815319248fb40498892029c65b862b0c6202a465f80b501aa31a402480110076035c05185bf0b72115433586b710be0d8c32087ff0e721d5c2928704809303546348095015232fc05a8449014e32dc1078209020203fc423848b05420b142278cb310b6160c2eb80491975035e03483e707be004458a837c81ab0f7c1f380a9010a32fc05a845510be1ffc06a84490c5618c42df837d00d1035665f8139013202d40538cb70892082410581bb16060d8c35b873b0c821914659876d049e32ea05ac5870b3a165c64b8caf027a2c92054c449008e068c63480a7196e1ad40548cb30936114c42d90f323960b6464f8aa3228102a605389a5196d029e1f6820f04160f9c3608421014e30e48ce8314814f0f9c1ef80a718d202a402380b506fa029c63480a9012a031609c8b23160502d6315863100d216fc09c866a815302a40538c69015e011c21c40a9814e31a42108139162a19ac44c858706c60eb465740a7814e04ac105820d1946055409b82d2814f02a4053807d08420bec3d280af195e131c8bf8875105e13ec2c3806906c60bdc65140a9814e02a4245842105f6083c104820b041a001400b801b1826272c64d875b193e329c6518499094232ac65980af195e02d409c809b08ca1c640dd40b59946329c6578439150a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297a3d6c53d09f10e7609b853d1032104438186cd114d0c561ce831486230c440f547a584c2088a3d0c6332431097e8c4910f040d01d612f80748eb702144ef4757864a04cc2a087f321d91d2603e801f021a1e8425145738c0613740ff43ef87de1814305850885e3160420c423585e20a9c0e782350ae6178c304817f03fd1c36097918d2246247a198c6470e1904961c080fc81d3144423387d2818b119c55c40b986620fe42d5846280eb192c465803508860a9c2f580c500ea13a44a980e90172049238fc49913150e5640680bd0866116207bc11701ee227a1b3c011001e148c231836708010e0e04181e50a7e0e0a1b3c3f906ce1422110c64f096208821abc09905c30a4450b827904ee089c1ab82e107291c661ff840109ba0fb21aac09d06a90f1604681d70eba444c1e281bc87cb0f941f583148e0b0dec12b4155918e055236fc13500fe005c26b46db83e6100a309c1170a8a213c40b88ce879b04c438f43c385c60f0a093c3cd0c2501862768061024d049617181248da70df41de82768d63126c04289308d470f2c1f946978a3e100a34ac64321090eee19187b285bb0eec16e46878c0a16e2342c00b08a919fe1af81ea8cdb10fc200466b8db61062309c61303f101960328c4c815f13a40574395872a0ef40f54657826e448c8a987ff05ee13ec36987388c7b04dc09a8fd0841f0afc13d86510cc60eec107463b826e04d47eb46378fb208ac1048b208c6311e410f462b8a3a476a271c32b0a8a05ba1efc52107bd0ba627182e88bdf04d418c45d980fe1f3a2e4c685113d170e25082ab163d16ee6f88dfb060a37822d2cdeb0b4a381a2dbcf971ebe0c147bd45a5860a38a22c4cf790a7a3df22bacf831ece0c147d445659eda3dd429e8f708aab190c7a244ab895607fa2a8c24900322cba2a6c13705ed151e358867882833fb47fa85972005030606081410ff5010e09d85230085149601685248a5700b409783210a4b08c48c781708a0f126c56584568a0b0d6c0d241798a7a04ac414882f21f6455c0bc4501a2c623442888a9089931ae43f0448d812a023c6c5445d88760ffa22cc60907fe137410644398d6e14840214421826e021424c814a8087010c285441d88061004233894487ef45b414043f18ad616940ff404380862ada15ac04305690fb60218aea87cf010c57643df80862b221c8c04315750d9e0218574853b010c14e434780860d1a1a7c043069d0d6e02189f486ab010c2a643518086117219ac04306a90cc6021852a8637010c1c8429980860a6217fc04305fd0ace02182b285cf010c4e942dd8086273a169c043140109fe02189f884a7010c1b34221808627ca10fc04306a1083e021898e80bf010c02f420d80861f32105c04304fd08260218252835b010c0d641ff808618f20f5c04307ed066602181a3017a059c0078198834710bc23783fe83332aec232416588ee003c00887d915fa0ffa0b1c4771035046e2cb80f281ab04c4410831b09f1034e4128961104103160a185c8815f030c17340a5844608941ff84010ce619a433686470afa1b7c1ad8418814706a433f4051810a1264027c02b0d0e262a024c53d0699010e0278099034611dc0214047891619d2021c04f00a2010c069858702362c52021c20f0412014416e80d5008e02bc0b280a3008601243158631080a058c2c385b9014a03142f78d1682c7013c04c8b150342004442340c5809214fc051804314ea0292028c0af0146010c024816300a231e46438199009e08241058587037e06841bd8c810b2e324a028c04f015e026402884490189066657c80d280a3013c04c8209041601440698587161501460b181650146010c024810f098e20bc43a80510b0e06846ac8d2d080614fc3d64051880a058c315863b00a227a424584cb0332029605180491a6214fc052419980860594051868b009e0124105820d0a7e066417d8afa83330594051804300920bdc3d9893b06c60c5c4de8d1682c70124107820d005e058a06ac049004200b4107820d01aa1d6c60d4165809204c40978d30823704e402740d38146046c024816501a604c40f540d381a6010c263819883d702bc6a241998236059443a804f0416083405781390d2e35120b2c1650a62003c40641658a6218ac31d81650332203424681668347031402741658a6205920ccc04f0412082c4068011017606f48b5850115dd062629881678c92467a0b2c80d009e082c2988209002206f4324841c82bf00ec40640d3823614c400e880d01a5046e02780510346082c0218049041a059405180a5025e046c10f8afa814b010c02480a51a61046e02780510346046c0b280a30086012453a83211a2e00f4028804f0136068c0c2820b041a28ac57d815d02a9028e02780a302722c9208dc05102ca013c0d1820b041e05ac02483ed07ce0fc41ef8657189e057c08d80a30fee23e41988b9282cb083c10682d30eb6034a0b1c02703fe1d6c63e415f8086351453a8d28814b04c418c4051809e0264062404f887202bc028809d02ca02940278cd10b6e0124017820b041e05ac210804302ce154466c40a5808e0292069c01d162e058a055c5870455029602780510416083c0b58421014a057c05581890092009c0968043015e034a0c4c049004e04b402185450ff21a2a055c049014a0794096820b041e) (ReplayFast.packedGroup 6 0x155c43a812b098e14fc43687dd23be43ec0fb81710df21bec06d85fd0f2a0ee40db81f11006201407a868301121fbc26788e321e2113437685130d8e1cb43ac86cb02322fcc5b981a917d106de31c812b0ae2064417c81b683ef21b487d887502560c5c19281f70ae21c040dbd049106e3c52093c139004a21d4095804b10da43ec29f91df03c605c418b812706560c940db81f70ae21c0482483831e2907de0088fd113aa43c433189e4836f04e4009838d0c0e07dc0db81f9058209ea141c65509a1049e012812b0a7e21b48ef81e302e20c5c09c804b00220efc093864b03b20f2426891dc824f04ac29f886d23be078c0b88317027221d426381271f963a342b888d120cd049e09c8127080a13cc32384b90d7213cc141840a89731c5438786230c4e18342bb81fe881747e409c88750c7221b487d86b30816021c04290f11dbe20247e3440b8272004c7e1904920d227b4832836b12d2402a141c01105050efe012812b0a7e21b48ef81e302e204e487990fb0fbe0c842128055045a0a84205899f077d0a0e1c689e90c0e0a0a1dfc0130d5e47e413d8397077e0df2205c6450c8e427c74d90f107424242081c0110fbe0c842128a0902060ffa1c1c64b09a1048e276812285bb004400987f31175090600880130cc60afc0c38241108a0b7413d42e981b619d2171d0f323be036c06e816d00aa08b2165d0f323be05bc02a8880809b0ffc0088013141222dc0848101074211bc458404b90da477c09580250a7e43ec026860b0cde012c0b681e3084a104425090f1002e006402082cb10e604a6250848b0022004c1ff82e90212040417184e9133e04a2174c01105d20e8471c834f1c6d0ba677b834f1e0d0b2e00b8019084a01040aec48b080a0044009840107fe05741658109020213a445880c30742089c80c42cb943a0e8471d404d802e21b487d80250a7e43cc8ef80110026217416582e907061f7c2088425009a012c245822d14fa0a840f181e5021210041ff851108ce38ec31887d31e290e0e29f886f19f621b487d80131d0218c4824840f084a1f92174c40b0596217400b800310da14fc020812b111621cc25c836b05d20e0c2398e3885d321d431c836b0a9a0bec11282270e36078c0088013058a042407f828f05d112e62398e8d05b23a3a205c2cb10ba0064001853f10da04ac205888b10e6404c4d0901506d61c6c0f183831de20b14008812b0026042424584b90296402a439d1df21f600943ef83211109102e00c90f323be43ec01280110026401c3ef8411009a012c245822d14fa0a8406f81e302123bca165c85d003221b487d80250a7e477c89b80110256004c328886b10e60b2c122831702de05c402581e303ca102c4508ef28597006400182a1059621dc779487390d621744368651057e21ca43bc1e5017e0382439c12b0a7e222c00c91df21f600940088013048a0c5c0b7817108be012c0f181e50816122c08489a890bb04e4436853f00322174095886b1f5e222c7dd89a114d521ae008834e90bb21b429f886b02722172435d0f323be43ec01280110256004c3ef8411009a012c245822f045a05b419082a103c6037c0848a0890bb005c00c8a7b08e63eb2305c01910da21d431c90f3002204ac30589e5130a0d3c54088768c1721b4012853f002e21ac305885c90d70044436853f0032005c439886f19f60104095834f203a21ac445d1df21f600942078325110b012c0b74873869e39e2435c01110d6119c23c85cd069e40c2435c01100260ffc2018147019203342768995069e410414982c690bb413474487bb08ce11e455c90628c1743cc8ef90fb004a004400987df08220134025848b045e08b453e83210542078c0f281091e311826304860b0d490ef63b283bc8d3b1824305869c908f190c85547cd8c8641921fbc03107ed152e2a581fe8c0318046d846af9cb20c8474d44f18f9a1abc0bf843b090213c21f2c3e5239115962b2884720ba14fc83748478a82151482b458986460cac2c448419f420c8c7be47538c863e02371c643209d19662c391088c5b190c869460184923c2a2dfc5af03fd0ef61e583bd0e9d0cbe3058974865b1ad43b286e30c8219643ed429d8ea618143a7407988860a9c54d826500f1088630085590c5a16fa10fc1350b32265a0d1c32f065a07aa0b2c49b10ba1d6a0b1c477043d044e0988112829f23a404e8165034608ac1a487d902c608842ed829c80f3053c03c483386f61322081c2c5012a09dc0578102905700ec446482589da0ffa40dc025002e45fa3dec323045d12be32484330cca15f405d44a589422424155880f0f7a1a32129c4af094a0fb438c825308051ede29e91728f23004c21c463380321eda1d7c09906f6234c00a81c501f20f244e8433f8f220ebc4c1833e8c4f189c3198552843b119c10e47ff88de07fa05cc8d10742458c26f80b88e9b1ad43a645fb826217ea1eac13d06ce0f523fdc52115891aee32286ba81f700bc07d47f783ae054a06ac54101a91fce26f84ed02011f963af85cc8d0b213c8a9884d19f61a1427e47e1895211823e8c5230175139e01e8394841b139c10647cf8d7a010a101c5230403122420140e38fa2038a0cdc2030402066a3e6c4ed097713a41ff44ab897612aa22cc1310a82293c412441f806e241c22c841e8f93178c0ff47c58c8e)) (q (ReplayFast.packedGroup 6 0x128415583f68e0f20b43e0865a8ddb375c7d98fc30492008c3638fef1fa21ef44089123110e0c147f687db084a1b842198fdc87c70f8c8e446c78e0e1bb450c8fd11fde1b1c7ee8fe91bae00947a88545064a04ec29182710e3b1c34212884f01f50ee6192812f07711bb67d986ed0da51c2631f80428e0f15fc7f446f5884a09c2376cfe90dbb1adc02146d38c863fb2363c7d11fd11abe14887aa8883064435d87170de910f6220843c81af122c06b46a188ce109458d4699884a03ea343c78b06311a0e26e87c88cff0c8c1908f988cd70c84333c03122da452a32fceed09323fba318c1311e9d189e3218fd68c47008c14943c78c1e0f1a306c65105a9104601885410022004c87d91df21e6104424580d28c17165c21983ff017617f6233851108aa474c0e845ed8056197a275c10d016101561488054896f13ac59044a986d60bda067d1470456033c33d43a5895212da067c3a5019d177604886368a9718fc35045098bba178c284420b8a4604ec28440898c4611e446883d9041602241fe451f89060ffa243c51f090d0e7e2a7854a82b30e7c0ac443d887a07fa2f0c0970fc1171e240843d07fd140e2e3850289631484196447b82b6089a238c53f0f2d07760ee86d2878f1c241e344378c0a1aea1a3c47b0ffd0c0e3218f5484ab007c12a42e3896219244cc86bb0d5a178418186a3237e1cf41718677001e11c423d8869086e07fa181c4b10d760d1c1818707237d0d1e32484b10d761ab42f0800f08ca11848df83470dfa06422f0c4b10d3a1814181800f08c905862198160867701f4086833a85cb0b9433f45c3909a21bc56f45c18646268a2d9c7010b8115ee29e871287e7021c0428e348687183c1f9412183d60acc019809502420d0a2b9c99103d515c6150884f107609ea292c08522fd146607d832b135e0eba289c4990011143e09b85078a7a20f2282c523083912e615588e1237612e2053c12d014d030e061887880bf0d6402f40dd811a1f9a06dc02701b614940b8839b231a037426b40db8a0a214c20880df01b6187c87445058f6a29cc06c90e889db079c0dd81c50bc21a1a271c02500623782268c1e508b1133e0099163074223442cf857b096f12dc0ff44bf919a1ce225dc321064a404a25cc083004e245a211c0190036364a20fc423005a107a211c4231d96008c6d144238052009c21144358b32166c84944278a821c82211c01f1b79107e01380211b4d10560f28756876f1504192817082b7055c0ad8139076d103e32791f688170214155841487eb202c8a18222878b04e404681d7078a06f4308816687e304dc3e143c582720f121eac0231665029e04180a6877f2b6419643b9805e2b021d7c02f0efd0e46097871c870700a451d43538b6a0eba05cc09101710d0600b8748867700c42e14335810a141a198c02d09c503be00780ee85d304c41a942e38c7e1d1216ec09506810b2e09689e0857704c443d42b182621b72156c1350a1d0a4e09a833a85070a2419a405580aa089a12ec435083d066e043819a848b021c43e420f8baa083a121c5ab07e1090609889c4844704dc17a420582721fda0fdc5b307a907e6016897a83ef1acc19841f18afa19aa0d4c2ff0a0906463228a9882eb00e4547416d8ca209020b0c4bf105505762ee85728253194c211412785da07ea085c13715090426099879c820704bc34c40a3826e17b204fc12f14510166158899080af192c12e87290ccd0156111840301460ffa026c025055a0a02025c0110729011e43690fb008e06dc43691df0256009429f809f00aa05b40f1816f062e012c87d90f310ea01040088013009a15c438080571e2a05d4084816120920a843ef822d08221094124815c80af21b48ef812b004a14fc04f805502da21d402584c7009a0644380857103c605bc18b90fb0c72146402080110026064c2a681751e0e04040b0810b20c6016402b84250822085c094404d90da477c09580250a7e027c02a816d03c605bc09c88750096131c87d8041024e0134190808521e2040c4f2412783c621d409584c70a7e21b487d81f70351027e09c802510ea04ac02584c710da14fc8ef91530082027c36f807d010206dc7e88ee5024e078c0b88317064a0c847f782831f85049e0088013024d015602a81b78026058a026d0fb004a010409587df02ee1044212832105c60132093c10902020b7425d88b08113189c1c84055824e04e401288750256012c263886d21f614fc8ef808900aa05c40bb81a90e0206da0d4c53f035220dc1748ee51dda43c432382411dd106a600880131f8602148788edf03e23f1a0bbd0fb004a0b2c3ef41618022004c0f84055824e04e401288750256012c263886d21f614fc020801100260c5c02a8161010a43c40bb81a902063b7c0f8c2c5021106a67ea83211f8d05de41b86631dd1058618b8139004a01040088fd106423f0c331817515fe3faa02ac0250a7e21b487d804b10ea04ac263808902c20c5c09390f30082004400985710e0205d40bb87df0642015478a895f045905de09c84f30022004c78390670212191c8fc82c1058a284408c8ad107ea102c29a41758022004c3258837048a2ba41218e3f057609740f5829303ba031a07ac4890f750226093817502ee081409c8025009621b487d853f21e6103c538842700aa0c4c27984050dd6) (q (ReplayFast.packedGroup 6 0x144c7da476785ba01b20bac06d144e142c3b3806d0faa05d402b47dd8a7a0f4a0bad1f700ea05d432190011fea18ec7f18eeb1bb614f400c83d28ecf01b451380571f763ebc8fb8fb900da01d40ba8dcf0faa3b747da801f1e960c942738fb109320e72361c52f0fb6100c212846710c1196629886588443125c3818511081105ee7e98fcf0d863d3c6e985450032189c35b852102f60884212812b0cb511067f38ddf0ece14f400c8025084a128c34587dd0916125c2208ffe8ecf3f9c7ed8ddf0a7a04dc00c80250cb51d8601c90fc8cbf1d8415845fd8a82279a286c0210225142e273806c89ab14fc210443d8b2e1ee215bc0571dda197c042802b0f7101be0378640852b04c42cb86b084eb1a2c42b87b884431434110850a84df0c943d9406f8d5a0adc15f86d304de211413a829503d501b6037806d1f5a093c21e4149805e052216dd0f321f61dec018914b05020c5c15082db0fea1a92243c36309a90c0e15385fd0bd501b6036806f00ae47e4243824f06061d9c02b85970c863f8c41585ff1ea920ae24c84971dd63fec04a882a860708d421983030c4e190c6ed824900320eac040899f1cd521462f28402890f01b402b806f23f23ef47d788511f6200c47d88faf026e015c7de84f315aa2154243846d00f602144158edc890f122c24c848690ab3ec402b8fb70bf63d2a236c83f08ae144442d846d0801214609b8f4b005a0c844798e5d10770204305483588ce17e23c5c03b072901b6037806d0afe06ac3c5406d80da3ed2415c257058a0e5c0d3878506f9202653988348c6304dc31847f38c7216123e4c26700e101be0378fcb1f5a015c3e48fc50fe63f343218fc90fde3f0400485130fce122c76f8aab1f8d1fce7d6864323ee3f223e4c06f1f5a190c36e8fc8887b190c7e4406f887a01bc7dd90051fb2015c4048ff70b2e04dc3e48ddd046a0a9c2f58fe50a22119c27d886f19f613bc00184548f933f647fb90050b2e1fcc7f287c9101f006409b85f909df119c2448e6d010229cc27748098dba1f223f9c3951eae00ec0988eed0f2b0214305406f887a01bc3ca87f300ae1fbc3bcc8090d0b1de42cb87db0a5e109422184031baa119c34247798b2e1f6c29784250806119c00c824900461de4342c53d0d0a21fa3bccfcf026e1ef424488130ef2398a404cfe710120aa46ef48099fb6092456e86e09007020453a47ff88020644573852910a91fde0988ae08fe713cc02b8643200605043f98fe30012144c3f3848b1dd62aac7fd47f3846a10cc6ed899f00460064735808102263d523cac06f0fe61fdc3c587ff0c861e546ed47ff827609c42918403084a006412480230c863f5c24484850f7a055440981730c4201723fbc6dd1fbe3f4c3fb82a91bb11fde018824900321ef440986210fb614bc2018425090a12244b8805d100205cc0aa47f388661fbc138878a8fc3190c7f147678c86400a037c43d0fc23ef402b85970ece3ebc3f78fb10a2601bc3f38edd06c6095c7db47ef88661f6a3b3cfbd0b2e1d9c3f38fb1046a10cc6e7899f00463974040801702263d2a3b3cfb71f7a1ab42578fb10012144c3b344af84d6453425788548fcf125c00447e58bf63ec23f0c0571f6a1b7432080ad1cba1f8404080230a4609c420180bb084a119c7d88861163624f43b3448795563b72056c489090e0a5c1f080ad0cf91f866e78795888609c221ec43d0f2a47dc3e4c64320011e7624486c68f2b10f402b879d0f290fde29e83f68f3b47dc3ce87aa8f872b9c42881908f57190c7f18fd70c7600c429e80f51cd6006c04087068f3b08d4219899f0c863f5c31d8ddb1cd6008c30fc2490032020430f87bc8f2b1f3c8fb878b8c863fd221ecfbb00ae1f547da8faf026e0c8c8fb8fb90f163ec4018853d073a03d424584971cba3edc04086bb0e0e1eec3be8017090a12041f68dcf087a10023c5cfb9064604dc11a84331b9e008c4cf8e5d0102005c3d984d70daa454c5708f4a8eff085c3d94779810245fa3b3cedd1f6e1d662458aaa8e9302041eb4717a1d2452c1508247034e06343b587170ded1d0e3a1880e814713cc35a832d077e14441b180a28da71ab4369470d80521492369c7470e8245540d346c7852e28dc1f043c7834e0f1c4cc40d98a221c34427405780ae036412c8a1700ad1166288870c80af3ecc02b86d286731ab415f895705931cf412dc17f0989015e02b833301b1015e7d986d308b23f7406c80751bae00947d980190672192c7f786c70a7a3f448fb80f51cca1d247f586ad0c82015c3ac825b0ece07ac164899b034e0f1c1e089bc8ecf1d9c14a86788eb303643bc8ae71dca109403e865a8e93036403a8dd7004a1d241928f508e931b1c29e87db0a5e109419686c51fe21bb64eb884e88b3139c06c43398c7a1b1a081c09505c103660818a1901b1040e06c8fc31bae3f4422c8f510206399437683388e8b288c50b82910cc2270239ec783034d1bb606c854380f60b8222cc0d9048e285a177c53f06420fd2085c53f0a8503667d980d9049e1b4a06cc0d905de1b1c7e18fef1fa218f408582351fb90bbe7d980d9054e14bc36940d98d8e3fbc7e18dd70dda3f4431e810b01b23f72085c2ef021503667e180230d8e02ec1ca851100763d4406a84591dca150409880d9105a11cc00b8e648217042c3e0887e8e73) (ReplayFast.packedGroup 6 0x19142028ae703221ab41af8419117a1e8447643938062128c87984d722460f4c0c2872d07261624155909506461f1c86c86b50cb50e4e1e980510ac200c4251913714e62274431849921b60aac404875b01ce1a44269858b0725196e2c482ab212a0c8c5ce87c706c60efc86c4589880a162487445838556126487d90f30b061c4c379914085b7214c4318206809f28c4018908b0266135c251912321e6196c86486b90c8e190c863868f218a013c3e282da8cbb191c52a465b82660c8c51c87c7218a269486345ef828a17bc40782d90cb6021c01885990bc20a4c2888643065a3d1232dc65b05b23cca32dcf1500620c8c09a88f3116e29cc429887510b917be40781450c4617ba027c425009e196c2458531060e197416b45ef82ea0b642f747418c864332347c6470e66226c0188083094612841558a3f0d1622f418b85310d4e1a3c38a45ef826a1c0443a88530e6620bc3a088e70f2618b445988130bdd1e4e42e90908e8304d4380885309421e4c2f68f988c4704d42cc88be8a8f429c05483838c86431a0a2c623070608a43a0854702891d0632190b309122a52311c7410706203c42288fd108a122458484031b561444311484591f63c823d9c2930a22100c23382ac8ebf0c8c46a8b9c8e830e0c4078135010600a456d882f0ebe23c44724547852e0f8446d899d0da61d042a382ce8ebf020c0148adb0912232c45d84028707238c1c18f2301521de21c1c8e3101e22dc0c2802911ea094c1c18eb91d2a0c8c09987b322fe28fc182882f12063ada1c1c80f0152094c11a84330c9212bc35386ad07061d7c84a90db108a388a3afc75f08150e0e84590c90706431247ac1750cb1238e40788b711c623d471e88fd1c7d23d609a802915b6131c417886311ea23c448049038d6a0efc20783631d2e2e7475f490180522b6c417813511c923d60148e9f165a3a8c4d08ea7052614441968ea50ade3a42471c80f11c623d447d88fd8c9210cc49a801d11e123ee05488f98c863cc247ac8e302ea23ae3218f2691c7203c45b802911c623ac478c29311df144405d48eb826a1efc41788e491d3190c84748e5846a192405482d9095e1ab4472871111cf4234867856f219923967018e1d0ade387a471c8e3026a00a43df881305b20a4c28882a7065a190c2d0d085217e168470948e3826a1efc465c82f026a061416c90ad20fe15bc5ce90ab06c6231e35a83be9177144414942e595ce0b940c848b7810e020c48d48b181523aba38cc43f0e31229e097879887430b6475c425182620942104c209074120161b1831e8ba304dc0988f5a885b10b42e88804914304dc7d7489981b219c2397c53f064220f44d186350f6a46243974897864214fc2b4488d88ee24822e0c9d903d60acc4c844d18a321f04268405390a6014a2adc55b0b81222e0078394910b01fc0418e36910300dc7ae487d85b2407a2add157231214f42ad487b802e39f243cc2d9205521de16c904090e700a46d244f59f3e093c7d04159826a144427a815880a711dc11587d90b0e122c0294869a312455c42e45b18b621af48d7484582660924422485d90fe215e3e087ac908b0c8c50647178722208484c45ef86461c5a2f0c53d0bdd094e32991f8833302ec1298198899f11e42f084ce9057008c6d5480f813a058a3fdc6470c8a42ea3fac01d0349044e01681128fcb025c0b147e1813a18da090c121056622aa3d5d17f0b810e0e099832307051de63218f388eeb04b47be47678c86425a388c2490c662992384d1330f8d1a1632190d88cb3190c8594277812a0b1413b463b8102006c3dc433585560cd22ebc08100362022285c32b10422044277c63f22a61c4215bc24903f105064ff8867100101b6004863f00ae192c32386450c92050403684ef1f963f1c7e08fc50fce0adc7e644ef80ae002431f864b0c8e1914324814100da142c2eb863b200a3ff47fb8fd9092e04dc2cb80310c8640044078ddd0bd611b400184ee8c77192431d87790f5518ee2eb86451fe63f4c7fc849710ad175e32386491fca3f9c7ef86430d0a3f8a285c6470a16190c0ba90008a17015c32186490a1605d43d545a184921ef2285c1751fe901b67d68fbb1f6a3ec47db806d0a7a00c4878884f2246454c40b8faf064604dc3ba8b9c89ab0aac2eb42ed957a19643fd42b78c863f240bac52f06590506384800880db3ef47dd8fb51f621f9c7db4009801205d40368057056e2114273850b05da093c26a81410fc10ce617683388283015c3218f551fea05042388eea89ab3ef47da8f4b1f62135476e450b82ea2114036800909ce01d402b82dd0b4206ac28545a19f7a3ed47a587e51f6d142e02b86430a163fd40a08ddb1ff618ec00c89968a1706ac77542b780123ebc127862682f7021424d843c801305ec0ba806d00ae01d42858767108a1fd415b800908830f1c8b540098b4220ac0428499088200247f988578c263d4a15bc0571fca40147fb8ddd026e165c00c82b690ab021424c802b0d8511067fc8137088120ae7778ee90fce3b9a2d0cdd51fc216847ef8ee3003220aa422c8450ece142c02b864305aa3f8c2828eea908b1d9c28580571f62141476e482b826e265a0bdc06d02ea139c03a80570ece3ebc7ed8fd91f9e3b84289808502f50f1e15f83c71332069c50a89bc8feb3ef47dd8fb11dba)))) (q (q (ReplayFast.packedGroup 6 0x1b411482d9028a432206dc0290646036c292881303dd036e19180db03df103c87440db8646204c40887bf22461f1c17a82fb0f9e3aac26f90c680a300a409b84c501b6196c042849900a214941e984a3102614cc29b9137081e00a42a8823101ce039418e81ef09b210b2262c13710d2116e19180291026116a183c4dd023a203c027806d060e13142c584b30c9247e48fb868e8b1713141a982d92169131604284c50966192446991f705420e442c544c58dd60dec469835308261962183c029101e013c03681370e1a204c26285af046a1924321830723f247dc71745af810a00a426388630e1a204c321830705b2385485f85eb23ee119c3ce87fa898b00a426244df8a5e258a26ec80f009e01b408e84dd00fa002c26f87cf03fa3aaa26fc029101e137c3c9864904a647dc31644df898a204c40891572246221c2b78b9d05f60d8c26f817d1161137e0be8e9e89bb137426f812f0f9e3e4a26fc02922fe204c26282d9219212cc85644dd805204dc8bf882f102613144728792898b0c8c22dc231081f0a8446943bda3f23cea1afc0a91c89017e3ae80dd02fa161c1e484fb00be144430c417d92c605f43ae432f83c6291a06dc32101b50c1e124875111a505162da916f0715047608e801b0032051471d8b091b510516407804f00da051408e42df8c863822167c48910b1051600d82cf1232006c211809911ba3a447278499054e1f3c288867102890b3e74981fd86f6234c3ae80dd0b5e07f208ec307101e013c036811d059e0b6420286ad01320dec46981b314c60a8416182e5084a0cbc16f86bb04a21ab404284990f360d7c0f1885b038a161c39f912d08a10b3e16c82ce865f0cb43b283f90ced0b7e26f84c50b5e18444ee42cf901e013c0368307023a1ab432282cf081e12ba167c64523ee1a5208ec11d05b2190c14e8f1a84a3190c78d411d859e094416c811d212a16d4451832f05bd0476114811d071702641bd88d3155a06ca08ec5870b6a1d6c08e909884a30b640148085093209443a9829d8eca1ad41bd88d3053a1d3c1de845a865f26c4197874c85bf190c84e42cf845202641bd88d303662464150827d05be0b3c1e481bb038e0ef434a88dd0c8642747048e9909360e2a1dec6b507790c1e407804f00da0c1c1a9c35311450c1e4078f150cf6203c027806d2116137448c86ad1d2601f418344dd91a606cc16f837b013200c42028229059e28741e481bb03ae3a4c03e82511ef50c1e7bd803101b60944195848b060e42421b0c1a713320d843be84dd0989036e098853f01b519ee407907f0c9247dc47441cf8912236c14b86c70c821a4c33d40e981d2073a455c8112246086c111489d892e295a425c4970f71211626382da903f131c4318a56901338042c490808f8b20bc409812b00260b643d0c75f21691e7624d833c8f270b648564275892e09d23bfc133025a3b32027c7cf009d1c2619187090f791c7e3da86390ebd17be25190f306461dfc3de4583826617ba25cc49b097115862c38062823b160c42d40698a8a0cac1cd404f809e006c00c8069023a39045848dae89a70b6479d411d80d2013c00c880f0ac204746d684d31b561bcc16c8db48de714f410a87208ac301a402780191b520476034880f0bd60a9c23385110fa6110c3ed88f881d303a440f4069809e006400d8005000201a42b0811d1b320b6432ec5491c4d0ebe0548a2e823b1584034804f000a203c08e844305b21f6c1d7865d0d1f190c86f465d8932162c2f7c1e50f31162e3218f9e875f431c864830506460bd47c9882923be0eba08ec64302391586034804f00323814034814489a3097c409414588861f6c3b3411d846a110c3ed90b280d3013c00c800100d2047424c8599028a45a423884d1134215844d286431c5d158600d8b091cb1134600084990b3245a416c8fa4823b203c02780690032134408e858b0bde006400d85611b2d162e0278069101e134408e858b22d60a9c4d286b90a22434c7cc85a5860a0bba2c5c04f00d21694268411d901e047400d80050002162c047865b03ca14fc190852b02e20a848ef827b1052257232dc2d91f31162e7568e53094212e208ec019000a14f41918215023a13e45718e1a89a3203c2c5880f009e01a400284d11ef517be4d08e1e8b4b001429e821515c613e22c5c2d921210e4e3218f9680d301a426980690726162c0274593856a22ac0f5458b8032006c8b585890f3a36522c4c5eb01d20a9a10ac8750c7221b487980010f7a08544434561800a00042a4c32311e5134e42c80e9017501a602780190036203c0344393809e006400d880f09a6051416c8393046a02ec0548e2b1c0e14446e385a507e1134e00c801b00d301a442c82350912365a1c9ce1116123a8a0a2cb2d10b643cc10c890880d33a7c5848e0c809f06144078145006217bc518804f1e5a3c5c09984d7224601a479d86b9072645ac79b43939e7600c409984d7224629cc4298c851912125c40490f115061ee42b0842509a6164c2c5854907561614123865d1e7101a65ce83230f8e0d8c4638f38809f0b641c981330bde05144078a31009e4264034909522d61ad43b3435f893243ec1af818f884a1c7a034c4990556160c42d845700d2063c233884b0f350e4e0a2880f0bde013c518839300a210945188031094612648b586b506bf) (q (ReplayFast.packedGroup 6 0x18a41c98545022e03ec1988171091610940b981e307fe04fc08080af058201dc13385c08147150405140f1827201b2051c2a10a1501c602780a301260dec469835304ae0a840788071063a06040ed801505b203e406e83130712092400c82810c86204c75b87491f3d0e267118e271b8a125c1de4313826e190c189855101023b0c0f48ebc83b7060418e804f014601c407888d306f60d4c049878b002a0b6400e80f901ba196409b8643042a42fc30f8ea4837702042f74181863a013c05180f111a60a841a9837b0126203c0c0801505b203e433f831f21d2161c40988112312455c89181bb218e16147c941bb826e13f4111885d0a7e15d20c0c04f101e1e2c0fc407191a60b041bd809300e21702078c0a311a6013c1bd825706a6024c407831d01e2005407c80dd063e161c47487670062190c84e8e991f02125c098863a81e3013c18e878b0d2901c6019809304ce06041c48071088e111407881bb063e076c2df438984ce165218ec0a3009e234c160837b04ae024c3b285c1053a0c3c53643139c5e38a40f4c49703d10c1e3218e09213a428c124849707ed08de09b8706842b190c0ba8e1283f3190c0ba90aa82bf04c429f87068227203c3218175211d028e02780a302261f3c04a80190036001400090ff05b2366432e8e0482271f3c027809521fe028c407806d0226057c01882d9012a07e4043917f102620bc10a86430ebe389c27a82490755085670290991efa092418941f9a116432470c82490e1205d48634113809e025487f80a3101e01b42a38087042a044c0fc4215809e028c04a90ff00460ebc70741f985b202548bf8813105e07e40548a2f0492190c11790970646437a0fcc7a12101057e0998774822704cc3c5908081b3190c6e440a3901e01b4027811301460004001801901b216640af86f30b120b646e5853f06da44241b182571c55057e3c580190b1237041838121842a109a06cc0a30226203c0368135009e006400d812100020a9416c8e1f1b860854191853d0f5a036442e411f8066047a051c113101e01b405181f90b32021c09a804f02be00c453985e110c6227411b8193832645aa11bc2d90c86438a0afc04f02be00741d8804e82bf021c149846915b614442988813054e057c32182d90b4107e6407806d014616640898237009d0476324811c8147044c407806d014607e20c9c6d304ad028e05181930725028e35a81930a6a028c7cc41f98712013c407831d00fe211c01d90fd0c8607e21c4c6c1009e203c18e807f03f2444c3c98aa11f0d0c760278389026a0c721c4c01d07610c76027880f0bde1e2c3c942378d6a13cc19683bf046e14441b18ab4846f1ad404a8765077e1b941bc87290b8107e64588e9e82431e2c70691011d3d04762198934822713cc407806d009e08a408980010006006c00c811d0b321e2c15282d9101236fc19b85571c1614fc19591091726381c12b874b22d5047674991011c05044e407806d026a013c09080870b32051408e8112828b0254885411385b2044a090c1351ef6025487f82d91c0642441248a45102607e208fc375012a047c09081810f91047601885e105b229bc7c141139ef2044c8434051a246088a027c80f009e01b409c880f009e01b40fe811d00a2006400d8d8b054e14bc3218e44823b014408e880f009e01b40a282370036000c0fe838906a60c741d043bd8a8a24b21c4c3531d5508de48c801b046e12641c488d305b20a8444b8e58871317b48c4845a846f006c3968c5718a6234c16c82a11d62001410a83230a7a07a43d684fd046e124c24f85670a0505160a2838887531f3c707438980a2006400d880f009e01b41c483a9096607f46cc43a986a6383a1c4c0510036203c027806d046a07f40f7c7cf1d41051602880190036203c027806d028a07bc183864903fa47e46cf430785b238520f7c23503fa0b647534145823a014400c801b000a203c027806d042a05140f780bb0a2213e427d8ae10a62161c1e28d8c83df36541bd88d300be06ca0a2c005054e08d42888ae103fa3942028c051023a051409b86430f9e05d479c4145828a014408e880f009e01b40f7830706a6134a183c307006217bc040835312323902183c3531e5907be407804f00da07bc183838901020b6448c8e46871300c4383853f05b23b62183c031064614f42f7808106be092410b830715c60fd21afd14b0cce204c22686f0860f24646c541ef86f6234c16c82a11e660c8c29e90e90c86204479884ef23ed05f601185ee828b014408e880f009e01b40a28137025e05f42598ed2828b014408e880f009e01b40a2817d096608d43248daf23ee092479c83bd03de1c220bec3531e450516407811d00a20514027806d02fa0c1c32491f923ee1552183c2d91e5105f60f785ef0102103c0be41ef803a0e220bec32304624454409881106c6455c891856f110e0bec0be835f1c790516790823501520b646d68f311e66008c124870881b70234244899f03ae10ec4ca4051860e00a408e880f009e01b402880db001607bc0a2849905b21f3c32186c321bd07be37581ef063b103c24c8323005243a41d4881303c6443c04c837b0fc607120f7c7cf06f6234c3218413218d036e407804f00da047418380510052036c0a280850a4a0f4c409853111460b6446982a10e2e3e820a2c80f009e) (ReplayFast.packedGroup 6 0x14ce02582350a6602140408db52226367a299c04f046a38cc229c1370c1502f61f8804f085a04dc22980bd0492008c3de881322ae0e5401d80bb0a221fdc0e88eda817b10b41f88453046a02f40408395007621642448d8a817b10b41f8804f026e08d40a6801d005a203405e85310916052c6e64453826e0214014814c87e30fc411a84e71bfa00642168395026e007401d885901763c3c2338511010a131c43a88630313202c0c4845287e30fc41ca801d007a00ec00c842d0176144442c8467086604dc29986430fb63c32299c085098e20b44318531067a122c0b343f1885a08d41ca803d1b7a10cc05d87db0a2216ec1f845258a5e0802290c085003e146634387b889f321d44f3442d8fa207b428581ed0fa210b43c58ef8885b146427c87d103da148481e8f610642112432991f9207e222c21982351bd2008c042842d098e027c036886306c60ffc13c846704fa11543bb85870eba39da290c7d1046a07b46f484f90046012c28c888b0a423be401d90fd1cee020426f4521810a137a28cc7d103da08d46f48433002e267c73b44f98fa207b428c44f7803e14920f6c1ed0fa213e20f6c4330a421f440f6816122d613dc29987630ef114ce027853289ef07b429087d1010a13dc00c82490c8614d43b183ab1f3d14d68b584330a42013c3e885338fb61afa27bc029010a08d429941ed8fa214d40f6824f0c861e2c79c41ed8a6a1f440f6878b1e7507b6290853509ee008c3e8804b08920534043808100da07b401d88590912137227bc2350fa213da29ac7d10a4208d404280290a6a092431986430e22204c86c87bd0a6f093c86d4535805214ce3e8814d1c4e093c517414d829a17ba290c7d10866139c32187db20d9147e04c82ea8a33139c806450b825e3d8227cc12f0c8610cc3ed8f9e89ef1e2c6d741ed8b2207b472044f5826e0c942a0802709ae116441644ef9472470c3ce44dfa2fe204c417875e89bb02140408e4089b70d6c15244d9941621047b844d3810e0c84216433f810e0c9421642d185a20cfa084c087021112a609984a8898b020420744bd82760052259c9990d461aea0a0c03b028112be3b685c88313122c0c444ad8052292224fd0192016238481844939e0e013c77b447d9ebe013c7b7442f885e147a235c0192029116e22d80190036362a22dcda5002e38da226cdbd002e3932223cdff002e3a3a10dcdd1002e397a0a6c00500020c8c10c821b029a1ef2222c6431bf510b60f2810986d61674084442788ce2292186c30d0449104e0408e368823126c155874314710a6e14d8060881f027c235839086230c4411342cb864a0b2a1fbc2ff072907f609c81fc80df192c03742f382620bca1fac7db0ffd022618d8088819f11dc06743b782620eda1f9c08d15610efe0968518829304c40a443bd8c9212ba1d8c1390c310ebe2378402875304d431843a18c921fea1c4c4750d2d0d4e04083f281bb04e406e419b826a066a027c211009d0596042816486630c5c18ec36b0e561eba106c433041a2162189c59d0f710c3e1f08e80860f021c09a881e858337a400b8e76855f0cfc37b421d91be07be8c4915715bd0506256881c8243102408fc5110ce1040609d90fe80cb0c3c03240f1812a09ea028c53f064200b424b90f10cd6213c10b8050814704c4537407786f601b2038c09321fd013e027807100ee028c16c81010002000c00d801901e2050409c8121027607bc0c98e23023e3ad20f7c8df2312443c06941418036000409587fd0a9227ea090c13900960ea408f81ee81e3028c03b8071101e04840a088df22ae224407841418242028c080807105b201dc40780f100321bcc2c48dca8243028c080800100ee01c440781410642048403688d3054222ac118412180320b640258589024238520a0c10100ee01c440780f10032012c2c48dc0820301c40518077043a04040a082af10010506080821d00e20b640518077009e203c19082c100da0dec4698257054243a44099189028212f2160c0310256021c4a142af80620b640958013010e128c8bf90f3105e1d7c4fd4101843a01c40518077101e0abc09c806d010e00b402582d902560eac321917f0bde09243e28e15020242fa157c04b12dd08760388077101e0abc10e80f0855f01c440780f100ee01c402587b30b1222ba10ec0310f65076e30e82ae8203148415340a3814601c4080813b0ecd0406080880f00e201dc05188b903b601b409e87ec83b72694016813b010e4254089c4970d8504060388101014601c402584b12101034e24b821d1159028e03b80710256013c40782d90146044c01680d30a7e076c036837b11a6095c1508307054e144438180d5092e427a0edc2d90b32076c32282c504ae19043a386a5091617fa069c11300e201dc02780d300962452069c2d90096034a089c753014701c416c8077009e203c4d28113014603c40edc53f005a16640439109213e0606208886d1121028e0898071015247dc16c80770256013c40780d300da421c1bd80a311a5034e008801301a6421a089c0a9134a0b6403b880f1ef200c4089813f853a01b2089c9a50b323e0c7bf849722d10406025869481a71504390878710da122c8ef90f301a502be29f812b09b61f0427b407780e2013c407817505b2044c31680110256004c191804b108e00c423e88f72312))) (q (ReplayFast.packedGroup 6 0x151419586ed022d04864078f5b204217ec80c406980d205a40da812105b206547b04121836a070c01785c30a7e03d467d821d092e048444e80810f3d087616c802f025640d4192817905f20d8c5219033073a13b405b821d2015070e0da82d90d1625b20dac12b038600bc0da903f205e125c09c806d15aa44341b5808712ca1ee442f86172246243a0dac1c3005e04ac29f80f504e640dc09c806d15aa117c2ff81b5064213b4374900a84e700bc2fd85c9010239fa0e1c8890b6a070c0188f590dd218aa0e1c12b03862afc7b48f5f092e16fa0e1c12b1ed201b47af84970b2e11b404080851c9603b476441b5a06a1b1c81b4169836e01a60da849100d2070c40782d9205e3be40b4900d09a223820b4cef9205e1284097802f00ea097c6f4882f019639dc19783c3002e0d0456a82a109aa05a404c895d04f5070e0da8491025e01a405584ed0cea17fc42788530b0e454c3da81c3144e0e2c0368891093e3bda0e1c4ed0cea214c3da82731dee127c13984ed0bfe2b5404c853f005e254c0e14273805e17ec2e480851e01070e6f380cb09aa03e600b8e748157027407c80aa836b124403482d9036a40fc3f2902f025e191c16e900d0642070c036836b0e560eb20e1c1b5012a43fc6f487e5205e191c16e900d012a03b473b8081002e103a0dac09521fe12740da85ff157e2b5433a884f224617fc2c3853f01a204bc0e182730bf6163c80a832107360be4092822284e7379c139900a836b125c04a90ff1bce09cc0da900a84e714fc097832102ee20a443682230b960bec36a85110dce40ca0e1c095057a0b1c1b982730385127604a849d091602ae05585fe893b02543ec4491901e01a416c849109da3d842858f691d923d7c04284168787021401585ba819712244cf829711b60f0c0654491812a43fc7b0850b0a8e3da47af84970b2e170404a90ff0a8e36ec24b8f690b2e0cbc0768e4a865f020400b87b8838b1f641a480cf096e132a0b5c07d014103e604e87f880d305ac407806901f20656396812f005e40f481783250a8a125c4338819073603dc426884f06c633ec891881705ea1bec36583810ed61dcc81d86b50eaa161c886875b01f903e6097802f0a7e065481a84970b921e1c2ff807b0102021403685871cfa3bfc1bd88d3038a03e42c841958a7e1cb4097802f064a0cbc24b849d092213b467b8cf5012a43fc4c48de720161c7c0bb885310ea22d4414866f0b16172c27e86f9113e15b429581950a050cbe09785ff0f3203dc0ca836300da026419744ed892e128477b432f825e17fc197879880d301a481f903d205e125c3094069880a155c29f86a1064a14d42b3866b066e02540348ad502322e4a034c3370d4214fc09784ed206e405424b85ff00d203dc2c381e3100913b619284050aae1db42578b9b06c613b2350d0450bf640d22b3c5350cd602dc1b184af01ee125c81b4535825e00bc2508613206e02142e441e98c960b720b5c16b0a6a159c0f4806d0d163d820f4c5351ec23d9c46982a11eb207a47af456782d63d8429a856700da1a2e7b38a931ebd159e29a809906f602dc7b089530c3a04dc2b380031ece08847af45679ece3d7c3ee8ec889ab159c26a84131ded159e347868b092e3bda29ac535013a16144a98567034a00e47b08f671b763b2429e80830d1e005c2ee8e4a8b7b0a8413e8acc8acf22347a5455b8062156a0b5c5b502d6159c29a41df81de180c0ef85bc8a6b3d8429a86a08acf069400e80391ec23d9c7b485671d911b4e2cd86c786d625620b5c16b0b69105e41f837f8a2210720b5c4171e960274000816b0d423d820b5c95306fe36ec00b816b1c95105e20b85b58b6a3d8211bc53d046d16d67b385b51ed119ae3358ef689ab0f4c03e8e74882f1fd47b084d51e96027420b86a08ab704dc04e855a8d473bc403e8e6e882f254c20b8ec902d629fa350c137013a3d9c2ad8f5889ab04dc04e84c7107a14f47b344af8a8a12ba075ca3901d6135234bcec91e023bcc3098efe8d2b00bc2a287b08d2704b40978fae81cf2a24073468f805612843454689826a2282285c5d10a16406a324c0170c9239e2238c59908e1197e29f81310b2e197c08d4687802e1eca33dc08706b119de01583588cd71f9c780466790f637b2110c53d044119761c7806c8cb73d6c2e885c881a7131c429886301a51926184852312c623141d84633804a0d62318c08106b118b629a83588c5700ac0178ec88c3f00ac0188ef08c3b00ac0128da48c331af48e543598a46100c3508400862b0f7c291896307620d6418a41f5807207d2050c017014117b62c4806c8067024c01982ea8b9314fc11045c180da16fe043846c8b77043407291b9226e213442d820683b30a840ec44178072105a090c53f024116d63f38f5e8b5f11dc45245a1887e0fea2cac53d08ee1eea185c30b1029162e29e868914e1161609781371ec115d601280170e0d15ce29e87068adf11dc2fc45678942462a2aac09b02c5154601285e08a8f00940178dba89ab128426a453580621e22299c4a10bd905ae04d847903ae05ac412899488c311dc42443f1856a15ca0aac9e902aa18ac1a343a58942020c4614097812e0e941a38460817b02f41f8842d0a6600640118189010a02041ca803b10b212247234189826e131c43a886310b202ec23385110311) (q (ReplayFast.packedGroup 6 0x82423140e780ea186403181b70096066c0658413144e05b409586430c9647dc07390ab1c2642cc85f90b91f1a20bc10f83c281cf42ac27b8e1281431504165406380c6139c05086192049028627380a100ea04dc8118ef5036a003c7ae80e7204e0afc469827b1f620d8c2cc8947134240aa073cef52046379442181b51eba003c042849b01ce005c05f8e7303fa3ec452b81e501c5039e10f806d11a60dec15080e6836b37940e0851f1ce63ec400b821f00de409a050c4e71dea0d5404e8585111a40944a98fb11bca210c05085871eba07943ab8a272055039e00f80850f4e46e44cb849b0b0e039a07cc0f91bcd066e55488ea818347dc3288333053902e63ce90b0814f24dc791406389ce018c3e780750336003c00e8643014e3c8c71e8dab1e4e07f400c80b91dc61ecc79040a780ea029c44681b50172030400c8e12836b2aa475240c18172234423c8fe31f1a122c2b081a0814f01d406080a700320852060c085010606d474f40a780ea072c0fc823d03fa01b414984690b32157c0538f8d016a1272053c0a7121a174c1c280c0847b394475284f506663a9a0e5c0cb1d41069609781371f11066e0e0851f034a104c7508e3d1b2a01b474f8643043e3a9405a8ea280c7139c3e788f500c6190c0cd8aa91e4d066e00d819b001e072c321816303f33e1c85584f5066642b20e5c07d00fe1244790419b834a07e2031c7cf11ea01d400d84af0c8612ec00e800f089204dc031806d11a60a8415f823d23ee384c85c849b02d5018e04081370f4e33ec3f8829308d2066c596849f0abe166403180a7121a14ec24781cb06c60dbc13d82bf1a9512be3e78643095e12ee0ba8f26895f112428f806d11ea01d400d864b23ee384c10f806f2171127e7c689a5093b370410f8f8a8923223477140398072409a241c097204511b604b86510fa9024e04981392215117600d80191b2d104e00d80191b29101e00d80191b310fee7cc889d1f4908ce09585cd0b3208ca1e1c58d14ed0eb67148fa300320522069c12b01a502be01780ae873714f429f8e5884df00bc1374391805e057a1c4c64321810e0629f853d1f31092e125901a80d301a481243738c8643521b4c087221e455c56d84070f5d0d9e21a90910aa2380a1b2c52707f50d7e24d8029060d093612688728683008c0168dba86570d8c12042c789be40aa15ec549205509ce36486f6849b007c0118ef0849710b481741f5810206220edc01f02d50676127902a82ef23440bf84ca814306841c6846708f2122c739807d0eee16f4050409f8a8a05da04bc0690f9e00e6034813b013e00140018097203a410c407903100d2076c7db8ad306d600e477d84990f5e067442f4039812e407404f80050002025415280151bd600e400b827283b7025c4079031013e07d40ed8efa83eb01a415286491bd5027e034813b012e027c77d880f2062076e2828068813f025c80e9043101e40c4034809521fe37ac012809f1f6e2b4c043836b0266135c0cec5792246067425481c705f6449a04fc097012a43fc6f580d1203a410c407903119fa33fc0fa900f1ec6027c04080ed1cf1027e1c8809f07560d941b4824b049a076a0fac1f500d109ce73c900f0f463d8a10ec64b05a907160408b1a816f1514467409780d21f3c05b8069012e00040018358816f02dc3e78068816f02dc2bf80688303120c22e40b7812e125c2248069016e060403680870cee3bcc77f87a91e0106060e2861f0302002c1ac4181838a125c0c0861f01a5071609e809912a618741ac84970303021434b4169810a104a05bc44900d202dc036808703d218b205bc49700d207a40b4895509c6025424b80ed043a04bc25d80b70302103c2a281c4843b18c47254169a00e408480f81691eb507160408e7c816f40543099012812f01a42bf8097016e40640e1c12f1ebd02de05b806882ab0274291801507120d9c36d85a911a2055205bc1fb0d263d6c0998f4a812f025c80c9037206a02dc27686131ebd02de81a9019012a3d7c01784af0a8a0d8c46780b7116a1c7c805409780d2101404e809708c2071204bc069013a08ac1a484770b46025c28e85a0836b07f40364195910a176472e4181892e43c42b8856882ef1bb487840fd826e1b4a034c0fd00d240e480e880f20623d8c29f81771df61264210904310ee160c4c2417780d240747b1880f206240e407e8177201e0c840c0904105b214fc818812b2086197c2cb89e701020d7c15880471cf2091c2128aaf1bd506060c0898482ef01a481c901d1ec614fc40780fd032a289c0bb8984832b3d8c017901d02564104192817905f20d8c05b4177a0621c844378cfb0b32021c82184570e36122c0f1883681fb01a481c901d032a40c47b1802f0a7e03f477d84990842410c0bb9041144e403c19088990e2505de24c853f005e0c9444c857a81fb3d8c29f901d026e034404a90ff1bd62624807832102ee20a443682f905ea22444f384fd07023edc821858f01fa234c150852a832b01a481c80ab1ec504862878635076d014e263915300a501a60348121203606dc80c84971eb619d44268cfb113a25fa090c069203601a4407901902423bcc01580850cb50486090880f2032125c04a90ff1bc600947ad865b0cea021c040885300da39c43da88d30ec20a84803882110f90486090901a82d3) (ReplayFast.packedGroup 6 0x55e00681330e6620bc031801d14f2214c04180fd0022076410287db0a5e109420e8aa903aa0dac25482fb042e055c0d7817304aa3862102c01d14f2218c42980830c86081c86383911f2d07660df806281fb018c006800f01fa071e0b1806c81fb007409983a5084a1f6c13881bf003a29e443188530266020c34784a10c8603f410390c6837f003c0b1419f9daa3cdc0518f2e82b33cc479c80a31dad03f6340819f079a14f419983fa80c70034031801b003203f40ac8db1091a083a0acc00d00c603f4407806d0032006c002815909c21f3c6cb8d9b1b421264198866282b3006400d80050002056404784071b2e366c2cc84990cc645a418b8d9f063a26846d04159841e386c71184711b8d03f6407806d101e006400d8003000203f403781538196116a07ec4e106b2365a037c0cb0032006c2038d9708e23632031c063101e01b2031c063014e018c03d816280c704cc006806306d6203c03780fd02b2003425e8791037e20bc1eb815322fd06fe17c912b062e198c79f4159837e00940ac41bf86d604cc6d88daf1b5a198c1b48317121505661b5813309ae131c2bc912322a6218c25482f905f60c5c3318f2f1e6e0a4c234823302b103f6037864301fa12f43c88f310c6636ca07ec1bf038e00946d780fd049e36d20e3c52f0806119c3ed842516363cb412780fd1e6501be1b58133021e1c04417886309520be4895811505fa0c0418b866300de43340e386dd2189071e4f88f9481c304ec0aa406f8056128c89b810f11360764070406382660034407806f038e018c79a84d72246081479e83591e86198c30683170f8e3d1a102c0a31db5071e037880f001a1f3c0e38aa911f208144d086431b663ce42b18f44840b36c479b802508d214f45138f40838f2aa40dfc13311f2190c6d98f39004a0162037c80f001a01bc0df81c7097a148c3c8841d06e5071e099870110a600ac0e387db0a5e109420184671072075686890cb0ec61b1486b41c78c86435431190e0837f04cc01583a5084a09c40158133074a10943ed86431c62435410f90e080df1f3c00681bf1552190c09981c70c4601bc86c41c78056433486389a10ae6434a0dfc00d02661c04431885300560e942128271144e190c21287db040e434c29990c6833f22741e68f9682a700946d1411589321eba070c02b09421a3434880e50ee20452053c0cb116d018e01580251b6d016604385991095003603a800c8073023c107400d814e139c6f280e10132147c02c9025001a005c18a8e72801b029c273901700c63bd46f288430fc2408c070851f1eba04bc0088099010a13dc006882f0f96067c01c8651057e061c13d827d06c60ddc17c82f7062e0bec11f82e706ba08140a98e73038e13aa0cfc0a709ce405c6f28ef510861f848118059204a3d7409780850f4e33ec213879c80b3029c273901700c63bd46f288430fc2408c0708f5d025e0264816819f002e01620cfc597010a07043dc84f7059600e2070c0a700c6139c81687e12046405c77a8fb106d616747ae81e503aa067c30b862f0916126c46680390d521cea02cc0591ce502ce2c3801f001a1f2c2519137021a076c070844b03c602cc0e381be814f139c053833d04110b9621282e4867b190c36e90848617071c0de423d87622a744b1420989ce029c84088270411077643a886303b9082627380a700c608f403a907f21023c4c8448e0100320c2c04c8fcf02320822185c597010a007c50d84f70f72420c165c8cd09160afc142848704f508f627380a700c6190c0fc90848413166c7898e01003e286c18390830916049c15f895709fe0d2c28a40a789ce029c10482158c861b74793420980ea139c0538dab00323c8c0318f2b04123c842cb86431e4e093c02c8f291c7a02042868ece80cb14bc3ed896300ca0ec2104c4e7014e018c32181f91e4d029e03a80a683bf1b7485541a58dde023418a40a7814e139c0d2812f0c861b747c641a5814e082427380630c86069404281df003e00642638863043a190c2bf80430a46100c1e384670f3a42e20efc21d1c25069610e90aa814f139c0d280a683bb07440c18454814f01d410484e700c6077c32181dd0196021420980a7042a007c27b88cd047a084c859423d898e218c43a859713ce07443dc84550abe122c2e782850a361dac20d87370e7623641c386aa842b384c109c24f0881029e0428213003e131c4318215014e42cc41a833c842b021400f84c710c6165c50d8455106a42e2109ce0f1c22165c3588dc083bb190c70690ab019600643ed85f91d3e1094233805b04261dda02cc08f00b20a5c1f083f303ba031a0efd0af1c2e021400c801f098e218c32190c10c9617e4320833308ce0f1c3ce90bc835f020c3d387f10b36072c0ac831882ef0fac1f240ef88f2066c077894d02a903be048847911a2066c4a98ae503be0f640778603035e05dc15f894883bf024423c88d10336254c57281df07b1082604e84e700c6033c0fcc24f013a192c32083c706921f6426583af087612dc36b8664819f033c1a487d9096e1ab426541cb81060c2a0e0c137143506d62a088ce80b7007c03e805a81cf032c756405b821a016a031c06309ce039c554908481cf190c80b406380c6004c073804b1dea289c815813b11fe3d74812802703ca1d5c2cc86372045066e00988d108f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40368587061503660068059012e044c331806d062e269a067c4b5068d026e006802b00b2025c3f0902f1cea01f411b89a12069024619685110e05018e048824308c6119425a835080c30274107405980ea0164031809b00c2116a04dc06300b2026c03084228137016404d8063001a14140d281fb08b9026e031801900360164006809b0932190c030800300021b0c6ce40c183ae02340b6820f024e175403281bd047a176c2dc86050c060a12030c489133e023409c852503ae1bbc0bb80610191026e031801900020164006809b08ba386407a85250a7e036204dc09b0c6d02d6244885080c7030403180cf016a1944320864302aa3c6a05ac0b504a1033e02c80cf027a0304031843904a1033e06080631e2e033c78c800d01ce3c7c2fd8ecc81cf018c060864315523c6a067c0c100c63c54073805901360034202811502a6033a08ac88d1e29039e0608063001a016432180e71e35035e0468651057e1754144827b06ee035a089c099041d018e006811310aa018a089c0630dba018c199800d00b203040318175022a194408985f8822b05d420287db0bf2149409184771d26380c8458a1f211a01ac8489093021a14f43b6892314a224a2073c40501360d243ec84cb075e12dc8a386d9239501be429887500dd018e00680630a0a039a089c099030e0afc339827b0d3e255c1bb834281cf0164031800d0182101430c811511d1036e35688930cf227042f483a707c5018e0608767001a018c24c80850182190c1e68f8080c7030402c800d080a190c031908e81af068c2f981ea8183036c36e80c101ae036c00680e7022505ae7a185c91db5044e109811282ab1d8c1e3411382aa0094065833302263cec7a48f411c8e04dc2cb8159892e0cba089c16b022605620b5cf371e86390c29e8597100505660ac808109ba1f9c7244159892e088434d8ed282ab36bc32591f71b6e19040d58db5078e1f9c6d840c181b61b7406b80db0182044e09781371da5030602c800d0182044c6d68f2d1e6a009432581ab0c823ccc1e38ed11e5e06d4459918922ae01ba089c1130019035e06d86dd01ad039e0ba80da81af036c02c800d01ce002c09781370056101406080d703f23e4a0a9c09b0fb211dc1158349094e169c0ff843f06c9039e00680db10aa039c06d800d00b2030410980c10226432c862864b0356128486486131f25039e00680db10aa039a090c0850d85039e006805901b603041098113049e048403e80e702a6032c7294153894219d4427881701963ac405b8eb2824300ac25190fb07223e542998f98822710140fc40db801a044c06d81210c863cc430c8f470c9636cc0a980cb0c8215fc72283c71e8a020440d8ed71e7e22cc05b4153825e3b5a090c0db001a141400680db0226190c30c864b0afe032c32090d31d5e0f1c03e8f97024204bc34d40db82260164006815311f2190c79c80db1c8a02041c88ed682a7190c02c80db00b2054c006802b022605540ac80851089056620290c71d5e01f48e586bf1f2e0ce409083cc82af021424c843c82ab054c0aa8a270056234c15082bf024205ac7578eb707360f4a0aace1d1c4a0f4c513853d1c5d054e09781371f3d048625084992199018e04d8062822700340898058822b026c067411381361014031c88d019d0166031805908461494031805900320b7a06bc4990d85034e84585f11ef50166031805901a6035c10e8fd281af034c0318059001a01b404e8ee100560ccc1d48fd90a7a141c28084c700fa3982069c0630c4e0166031800d00b236a401280d702263c5404381151e2e0f7c3c8820f1e32034c1764115810e36a401285990bc20ccc78e411381ae00340318461013a36a40128f17026a0ccc78e853d0a0e14044c384c681af018c128405980c6003440780590dba035c09a88552115035e380886301ae045455486232135035e04184052116035c50f80b50ec60d9a06bd08b01060f347bd4059901e016403180d7025a1d4a06bc00d01ae190c3808863211e427408a916f2149035e00686430e02218c041802b211e045406b90a480b3018c02c81350ecd01660318767001a018c3808863010601640898121134210d40a48f7b022a3e12090c863001a423408a8a272141044e041870110a621d408988630056424424c85990526060c2284113805601ba02cc02b00b223a207ec09d005604d429e85b281af034c13a40a7801e18da037c8570d89018e053815300c6029c00c86dd01b2003405380630032006c36e8523019610046ce857f084a0c141dc8d9e80c70034031806d00de029a031c063002200342028155014e006400d8063001a03f46ec8db901ae363a07ec01900360074007800d0226079407e852f0666458c20381211b3d03f632180fc822717746c640d788f2234406b81a081fb17746ce40a780c6029c0df806c814f03f4031800d014e044c00e800f02ae190c36e81331e623b5c0c5808704f6135c1b19123113e15fc7a241578dba007433d88f88227029c0318011001a10140aa40a781fa003405381d9033e194432181590ec6055c32040a781fa018c00681d9003a04cc0d7864302b21f6c21280a71e5a28c408940a7814e0aea0d7ced300b23b420abd1f7078d03f6031800f038e03f40318011001a10140ab81550a461b74321841d0afe1f3c02183c72199) (ReplayFast.packedGroup 6 0x32c0774075806a003403a8091201a406c01580c1205e126409040c1812e030409981531f69030604b8763207a0c8c01589a323121f6c21280fb1ec1024600680c1200e035c24c8109018201d4015800d026e047c809853d0121047e03a810901ae025c3bd8137093200ac1968511023e1c0a084c0c1001a405406b800d0182144c809824f00e9035e060800d200e0034060807501ae404c805802b026e14f400685011cde1a8c2b980170552378206bc763012d030603a803501ae0424060411f8a6207da060c11f0182047c81080850932025c2cb845710b61c9487d818f0321047e09b824f023e021424c84172089047e09b8499089200ac2bd83230f6e462446b809915a9044e042811481af035c03a81098d6a018a070c6ad08fd035e03a824f01ae406480f80750bba39c403e810909160e344f481130d1216b407041138a7a15d41548de282131774738807d0a7a00ac2e887030aea14441538de281af01d4127802b026e035c81b90350a7a0c8c22f806d0132039e38f806e81af156c06b8f6680ef161c2cc8077099101d603a80e7006a0034806880f205e025c80d82d9207a0c8c24c810900da160c7b041098366234c53182a105860b943eb40e7801a039c803800d01ce04dc0849013022602c4805411380561652084c097134201d2073c075101e039c80c80971342407c03a880f0a7a15ec427885322a61ed4390806d11a60a844108f5a81cf025c03a81cf012e01d44d0880f0056042424c841d0a2219c407341098056025c73a903500fa0fd411b844301f1039e7b380e71ec9035e09b809d00561cba03ac0d700ea025a077ce7501f21efa06cc1ef11ad0336047848907c20a5c20180cd0cfa179c1cc83e881af03640778137012e003401a80d70c9a1904084900b016a39d403e810f01f2171c15383ed0a221e0c7af8a8d0d75043e015810f102603f424586bb13321bf415084cd031903f625186ad0c9a03f4461410981b204dc04281150932107408f8f6881fb109445e819105421bf40d340ef806a40bc0068035201a40fc06c802b01de0c8409784d304be3ed4409882f01321cd2077c0351ec1035e06b809681cf0c8c1ce40d981b2003407780e7012d03be01a901a81cf401c07380752031039e81080970c9a1264042859708ae216c35688bd0542107439e89990a521a0c2f240e188de11d406fc3ed0cda07fa06cc097006a035e35f916a81834084289901e806b1f3c3e8809b0afe00d43e8902d20460034804902b0fa213cc80b85230802080473980c1025e0182060c323010a00a40448fb10132137c053c01708863792044c02906d60c7408480df222900d601a85b10111026e0fd80e08113025c01a846100eb11dc4284035801a025c46480350056141480590350a46100421280750132070c38f885301f63d7a03ac06d077e3d7a031d16b012d01867b087d11eb90166518812d062500e609885fc801f1ecc036400d80b200e4053800d1de6003c01ac5052031003e01c80592036018401a8de31eb63bcc0068097001e005c73880632032026c23889db1f5d018e02c80392036018401a8de3001e005c738850b001a3bcc015840500c603ba007c00d00b200e480d8f5b0a7e142c779800f07a64062007c00d00b200e40308f5b0a7e025c007818704fa00d46f18ef30056101403a80ef1ce201f43bb896b063101d604b888d01ce3ebc07e901e80c3003402c80391de6025c0308113203201b42388f5a807301d404480390182080c22d40398182000c0448059014e3bdc0068ef91d9200e432f8f00807303040448039006a116c02c8ef90002003451384890a2e3bfa01cc0750182022402c800d012e00e422d40c181120164060800f1d9200d406b80a71dee003404b82bf04f60d8c06c808702d20c5403640d9812e0f5c417889f02ad035e02c80891df2016405380891dee0034051806d012e0afc4ed827b1e020d8c2cb8149128e05a406b8efe818301d402c808902da3be404480591b4a003405380970072044c71b819500da04cc060881b1e0220bc06c416d80b202240538ef7001a025c089806d01463b220abc8c91dfd029e0538059001a018404b4155a06a3d7c093c5450ed2227a091c02b02ad022603a8088822b126420b40e78ca247e2044c0e70112003402c8097238a23241e340e781120306006805908d902c624c802b01cd026e04b8471018201b2044c0cb0135018e0068059012e11e42b5806311a20f64312848b0b0e0fb43db83fd0112160416b85ff1ecd026e006805901360b04058811501f2048c00b8e7f084214fc72541239bde108429f8dba822b003402c809708ee17e442840b18136003401580b1001a016407c8499000a00ac04b89a10cce039e29e837f0e0502c60068059012e16544d086668137016404d80b101ce37a473b850b001a12642248059012e10140ed82a11332069c307825a81cf003424c8085089200ac02c8097080a04dc25190fb0af610f473f8def208a076c15082c9133102c6006809b0892016404b80b10266276c03640b1801a026c24c844900b2025c20280b11bd239dc0ed82a106c102c604d800d00b2025c22489db0c4601b204dc00d00b2026c3f09037205e39d46f3813700fa206c086882f001a00ac09b807d0f4e157402c809702da049c06c800f030e3d7c13e89f10292)) (q (ReplayFast.packedGroup 6 0x64406f86fd0e4e1cf435d82b50916298c338806d1ef616dc214417fa1263e6c2d290d481fb45ac0be8847006208a4048815709e202d401f80df01c2147c3c1806d0c7a1aec45b80fc80e345ac03486bf00e205fc153852d0886162403684f10322298c06f8727056a1cf20bfc03122d605f4114817f02ae02d401f851f00da0ea43d9811308b505fe0ab916b0c8642947a38e31026e021400c810e80e345ac03486bf02fa05fc034858900da04e40388389030f20c4153851101de074404288751e263b3c3f98f2682ff08a40ab80b5083e003e01f84130a3e003a0bec0bb0a5214b425581670a9e1bfc106806681cf00a4073417b803600646ce411b810214f408d4177810205f20b6d0c3217a3cac277908882833a640618e44825304a401d8653118205040ff416984921b8208ac13101dd03f624580fc8143381c74b908d0d0e3f52034c0350fca04540b48035014203340ab809720463d74739802d00d2020409880e501de005c6f24169806a0454816809702af0b140aac0911332069c260817f0e3206b20a9c0810721054636884be825b020475e41278f163cc478d8e450102114a074c0811035039e018882a814300d428587db084a14bc12782a70682028403490251ec2406c81e825706c603a2050c03501ce049c04b825706c602840aa9018814300d404a859705623d9c0508f5a824f00d404a90231eba405c060902a81cf00d404a902d2042039c82241218bfe1e3438541158f1600d2063c92f020e0a3c1308151018d030e0428137022901e62f583d1018601e2088c7d1042903ee3e881de80bf017c30040f9880e0b02074c02f024d016e00b805a81c3117407c408b81162442056c6b701590356267819a817b084405e40c9842207b2053c2dd0019022604b902680eb0114806406384c60c3202fc211001901160f4800c806b00d40228ef900be1af4031405f80be00d40228ef90d6e018e3e880631de9017e01a805f006a011477c87d11dea025c006861f019a229429188c9008605a423384010c7e1094430848b0d5a12cc35d869d0c0a082a022c035008a01d477a8097134a00d403a8ef5012e1a040068ef10c3e3bf4022880f09261cb463889a11dfe14f47798137064621a41ce8813105e22cc24a914b0462088c17c82d10df501d60228035001a3bc4407849300ea0074126851f01d23b7203ac00d006a01144078493024205a4779823508b60622022c075006a3c040448044814304dc29e871f09f1022604b800d0c3e00d477887db0ec6109477f853d10fe213c429915302223b7404c8ef3026e1c7a03ac0351dea1fbc022c035008a017e4078ef6808b017c0068035008a3bd430f80971e02165c77e8ef1019a38dc779813701de369422d832f103629cc24588cd10ea1aec0e8876b0d9e1cda022c0351e02011402fc0cd02d1011601a860b02623b2201ac035008a01d4812805f033240ba02fc03500ea011481284490495011603a800d008a40240448449008a003402f80752012401c11a8de1019201b40538e6f002e094c80980a11eb10326006804500ea402402f808503fa04e47378f59002e13d41299012814f01140068075059e402202fc00d008a01d4804805f01130664805405f801a011403a9009202a1e540988f58808b01d402f804502ea40b4044902701920354053902281ab40b480b84110339032680b8137005205ec81180c91ce6093c15e4089a05a405c044902301aa029e2fc87db08f2029c73940d58112408c09b80e11ce60326014807d0f560672044c1370b2e021401485f90ec6119c81584550646443c46b808901323ec2060c71f10ea00e202fc7ef008b01d440780c12046017c8139017008a3ec425c8f5c808b01d4060804500be409c80b80c9000a203c811800d0052026409c838b0b0e1d6c431871f10f10326060807500be01144079023204e126c0428029001a0d7c7d888ff0716405c2c381370f71017e03a80c10052011440790230192405c02f8fb10b32268481584151eb9017e002837b0366234c04c81390a3e2684150902b0e3e0c8c11888751022017c73980171bca22043c780d4819301d4060901700ea011440780c1204604dc38688b310261a04042902919de1cb401480c91f620a4c23489a1205612b419183bb0a721ef411886cd05460aba064c09913420b1a046c6ef133e12240eb808d01920a6c4b340c1808a03ec090880f1cea01f401480c1203208d407c888b05b2137c81a4121846a032a06ac45901a903ee1678085008a00a442c846701f6048420582530d4e0ef2090c2351cf240746f5811f802e062207dc43313420fd2077c5970605039626380ee812312142968402808b011404880fb01ca410c155849b023e08d46f781db019a39fa08fc1311ed103ee04880fb00890426098860a81f717443ca40e5801a00d4022864f04ba46fc35f864f0866012c35686690322036c393828b04d1011603a9017012201d48168085005204dc02280fb204d01162cb808500520aac24d875b107e10f442d8511226e43cc15380e5121201146f240fba05a033434081371ce603bc3da84c7002e37947ae85890d5a110c1908fb1045e0264123871f074219a2077c59703b9035e09a81ca8123024480c8199012201d480b40c182623d7a048c137101e01d481182350052222c7af832111ae) (q (ReplayFast.packedGroup 6 0x9c42128523054e1b7432180fb1c3a434c7cb824912e1008e00185230806119c2bf82a700861b743e8803501ce02b4011804d0c8601440b68111217242fc208908480a3148c201846704e2109436e85051c8a071479f404d84e210ec04880df008618fc29184030fa21ab434e820b03e610da011c0030fa2026c01a857f0dba008c1b9864301f63cc484780eb21a5008e01a800304e210ec04880df0fa2026c29182a70dba04ec1148741007e036c07e826d0979000e0018a350006040c407800300f2008c50b835714460bfc239829100aa091c1ca89c108ce039c35386ad009a0144853840b1e4501462528f2d15ae39046d78ee70efe0562026d0c51d6a388c86e801700b1008e0018079101e008c50b835714460bfc23982e10522015412382fb072a01ec4e0846701ce1a9c33084010a220ea402685c509f621b48798051121208bc78983211d9d01467f09083085242f2026c3a9009a01440b58f3480a3014432f87d31d8d014602b84291e290136028804d00ba102c7ff8e2d002e0a4a02ed0d106763882026c04d08163b02028c05100ae013421480d7002e380a028c113081604dc050404d894a3ab2011c003051a018c00781eb22d60ad435f8785034d003e14387a48007203c001805d0a5e003c0348023009a0a9c70c404d8fb610942978249049e02ec86480f9214d008e29782a70fde008c3ed85f9084a14bc127804d012a02d401883810fbe214c8c487b500a204dc33f88d680a33dec70182b721210136028805f016a080407080650492013437082ab1e6501966d680eb1c3d017e08790ae80a3380c83f8f152122092429e8738804714bc3f782a7215242343ed84251c360924370824f219d000e02e852f054e003c034805d000617e423387db084a14bc01180bb00a200c424b8b1b081a021c040884f00da205c28f80651d763a5472a824f016e3ae2028c52f2102383c7c48249003208041d580811d41008e3ed84251c4642547ce8249019242c44b88536800714bc153802300a21fbc00180950fde1f6c21285f908ce165c038805f106214bc1278201082601f4179840f01023a9a03ec4131ca237040bb8f8e80e300c4061405f9ef20bcc1279086800717e423387db084a08a420f803f00e201f428f8497163601b4001830680a3008c2fc84670fb610943f7805f00622c6c043808100da147c0328e9d00a2396a02fc52f1f22385c8448249003208041d580811d51008e3ed84250a5e03642cb87ef00be025401182b11b8e3dfc124824f0dc23e92011d0831c2220c47c58023049e030485d40d9a14238b47d38321049202ec08590bc8187125c2069103089d01f6073852f1b563c4c00c81370402093c71e81bb1e5101c62cb85f908ce1f6c212879d127a0cd442d90f3121209241278e1480bf1f6c212852f00e2107478c805f0dc2093c7a040719e4a420c70881370492016c1008ea280bb01740078069070601c411a807d0726030c152813900ae03642cd8643211e42ac1b5836c81b308d48578ae302fd030e321908f1e6242ac1908ab280fb08d48668f95211a42a41828ae305dd01c63a08393005a04c43218071211e1e2c04a832101b242aa038c6431c3a3cc4066871100fa3aba02ec00f00d2017403882350d0a190c84b8f9f216603342f5812f1d6e119c2eb40718c86425c7128f9f019a092400c8eb701020eaa02ccf371f3a42c47f9849900b10176007806900ba08d432180710212030c15281390bd9030e32180c30bf6061a061ced71f1a030c7c04109822a16244fb82a480e305a401890c080bb08a4321812d0b2e056c084805d0f1601c42fd8e13210a092400c80cd0756020475240718c8637247c68f81019a008c24b8137065e395a02ec1090c86107c038805d019a049a096c643028238c43c5802302d1045679f8fa3010a0452084c643021203340964169a1ca3eac86080cd026217240408ec482b7165c321808502121d6c43187b51212092410c82951b9104262cb8fa3075a042485c4141a1ca3d1c7188fab019a0aac24d813103b63b12038c6430b2e3c6c79f80cd026e125c31d814080bb384c793908500320702007c06900e214bc3ed824f01760a9c212800f00ba43248538e19049203e64b88f9280bb003c03887db084a14bc15380bb049e01a40ad8157019603e402e841d1b5d01763ed843b0122037c07e82a102ae14bc15380cb09ba093c05d842502b600c42fc84670d820924140841d102620444308f171e76188440b848b06460eac02e86bb03721dba0adce0f216a4204124801906460f540ab80cb1e460434750400f80e21f6c21d84250a5e0a9c05d824f0bf201a400780b5006202440ab80cb01be038407e82a1009a380c70f8dad1b2e04dc03e85ee809b0924140804d1026462443f8f33021a3ac2087d09321ae05a471040b59c1a42b483f80230492006419181370f7a204c408862122fe448c02e807b110e05cc47b82fb02b5003e038852f054e02ec114800f006210740ab80cb08b602d2007c0710a5e0a9c05d80690452055c06580e7001d02d63d9806d007e147a038c06900e202d41c140fd9332183c0d340b580e245ac03480fd0d7e190c84b8f9f02ae02d40978f3909ba3adc00d810e81fb01c48b580690d7e05f432c4071a2d601a435f817d00e2211c07e8443054e1444296817f09e2) (ReplayFast.packedGroup 6 0x3a64978e44807b00340018f0d04b2089417d834f007a3c9c00e8ed702be3ce42bf8f4504de3c6a006c00d01d102ae79880ab0b5e3ce2055ced70156066479340e980063c32028c12f1e35008e02880350352008a028c0230c861184786402380a23c340118edf06ae0222028c0231dbe04f421c40239e063c1c3e8857f1e1e1f3c78880f10f9e3c443e88f050afe191416a8f0d0046190c71c80510069008e099836b0b3a021c7868643006a018c0118da7004a005c074815110c903c67838f0b14ce1ea2075c0250ae5039e064809081c316ac25a846481a7009406940098c8a002206bc1a707820fc4133818d0e4e035a06fc09101bb04dc82440db8266412206cc2a7088606442be87c281af03f448e40d3803e3c12064c0c9026604dc7e240c99f7e04d482540c7849e02f2025c04b1ed9030e1f380dd0c0e1d72025c04b028a08d44458433018e06640618f6e818f36f400c844d0802031c7ac40c3846a107c76587d11ee202140c48f6a814f00ac0138f6c814b17d42314091814a024432a8211014d02460528091049e1b8a048c0a5016a1f44329824f012241ac0a7906304a641dc066883b1d11024610880b50192030411a80a5049e094c0488129088a006432180c31e19032605280b50ca6053a061d065143641ea060c7d1085a418205cc01912e502d605480a5101e093c3e640a9814a0b6405280a90c86093c83940a9814a190c05680a9049e416a056c24f20f502a624b86430152165c12780cd1d16020431d80ef004a37ea054c57f049e41b2052c211008a203c052904920a2413405687d1046a412c6f88f6b015200642cb82e90a1a0d8c040830e8153414c32180a9209d02b61088045101e0294824904d20a2411c24b8f6b015a190c827829d09623efc1c7904a815b08440229051005e151424b90530fce1a544b2864320960a847df904f11b604f417680811d0102964078211008a029405e86430fde4192052c80f0422011432180a520ce41d482e90790dba41bc0ba907d0bf63dd2052c643101e084402280a520aa416c36e852f0a4a415c05082a71d06165c2098df3010214347b640a58c86203c1088045014a418c83986dd0bf205d4292906b08ce41dc08d8e88814b190c4078211008a029483286dd0a5e1f6c0ba9061054e109483489bf0d8a213c40b81b51edd0296321880f0422011424b80a501a20cdc05c8565015a20bc05a8f7320da0c9430988a701ee17fc0e982f50bee049205ac5570aca125c2fc852f0fb602d420484e505f22e140438363098601b43088603074502e636e87cf1ee6184c83d40a5892e02dc0528085005602c4361906c816f1b742828f0c816b125c19284d90fce0e3c09f8f76815b125c8c4915710ce29c47b88dbd15c61eb2052cf0d092e0294784829d0cb9029678887e71e11028682d832d20bd027e8368f710d321f6a04dca251e210226321803480fb1adc8b54071892e227442d885f21f6454c20687c1085501a601888ae80c31fc42bc886f10be01c2011c265004501760f381c9020901663568a0e80a30a7c08386ad1381008e57382f10319003e03182cd05720a64188400380061f3c001804f001e00d4011878b204a405c001880f009e00d43c59023026e025416c8f5d205600b41908acf0e3e235c43a86290e4213f40b8806d11fe161c0f1837b063d003e0d4800300c20a34001847300a20174011806305b201e4007806903d6420483f8f131c023a441bc801700fa0d7c02c908280fb0d5c7e740658a5210c2028c00300ba0144034806480e317340c1842a80d30ef442c83950ce60b4a032c0510006008c031828d001e01840f5807901ce06a41bc83571446285c30d82fb048e0a8415a823b045a119c40988110472443c8918065214e02e47914065910e15348568f291fca059485d40238046000c02780648047040c0114065812e064c0114061851a018c00782b303d60de407840238006013c01a83570045017e20e8a570a22217c8a9842a8047000c027803508e6008a02cc2b50c35014616c80028047000c027803500f2008c11d843f051a0fe402840238006013c01a828d00c6017400781eb06f2008c1a982d90352101420083ff0a22119c24080a507ea186c1f6824700d60f241e580590aae204c30a910f22ae161c22888ad0932177c2158f3680bb1ad43ed83b51129008e2788003009e00d4011823a80b300c48a5822d062e0a841e740238006013c01a828d0352015c03c802307f210fc028c09106b607844c940238006013c01a828d00c6003c0f5837905b206a420284010a520fb420c87810322029430d806b048e0a841e482810aae204c30a91570b0e034c018867f02661aba001c0030a46008c20086dd0e89013612287230951008e00186dd0a4604ec3e884f3045215fc0118095097a0cdc00e805107de013404b8089205a405c814902b00c21db4191812f17221c7c45a8272809b000c3e8857f004601440268095097a0074291840308ce010c1388425054e1b74056864302f601648428f8d098a3a9202cc05d00be25c41248e0900b238c202fcfa3038a395a02ed0e3038a3b0a02cce2f1b9238a4191809e80a3010c31f857f04e210ec2918403061204ec3e882c500a2142410580df02ba181435240518c121562026c0030046203c3e8804d02ae120a026c0030afe)))) (q (q (ReplayFast.packedGroup 6 0x2dc0228f59036e3dbc09586451ee2034c8fb80ef1eed034e022806e818706dc7b780c311923dc43d988a8818704ac7ba8573016e3dc2060c34f008902f6435804481771f44216904a809b02ec14881a9044e015c17d804c81771cb402ac46700a9008e3568022817311cc80484890bf201ba05bc6dd00dd02ce00f84730163190c80440ab80ea1f4480440938126190c1ab8045000602c2049c00301560d5c022803501264022055c00306ae011405580b182ea007a055c64306ae01142028035032600b2034c06901550136823804d1f8102ae0178806815311cc74340a3826611cc743807f0f4e131c67d88530522089c13f82fb00ae21941b182d3153e0e54006820720ad023e108904b01ce0b8c060408d8006411a03dc0ed011901de001816300ad01c6321802c80df190c00f4067810e271a01ec5eb08ee015a00fd04f007a007c82d87d1046a41b46fd813701224044037803d209e007c82d87d120da04dc0489011101e015c11a8dfb00ce0034839849b011d007e01e9073003e203c02b8067001a02148278071026e0d648364071807a41cc202801f101e015c033800d0152404403b906d022601c483d8a8b1f9100f601e906d0fa2416c03bc80f00ae019c05b403d803e203c02b8067001a021482781370c8a00f403b84c700f6416c11a8dfb01463f24545907b0b2e0bfc29040a3901e015c17f8932811f413c09b801f101e015c033800d010a1ee4183843d1f9241ec1bd88d314420a840598e8a80f7007c8278137101e015c033800d010a01dc26388530932048c2bd86230f7241ec83c8fc90b0e20ca03bc80f00ae00f40378dfb046a416c03b9079209e04dc033800d1342044c83d401f80ce0034015801f20b608d46fd4077807a01dc82d82351bf601be00b806e80ef413c09b880f00ae019c058800c807b413c407805700ce0034808803d20f202f482d802b009214f43f5403d80ee02ac745808f00f641ec01e83db2022413c033800d101e015c48c82831f9214c43c3849920b608d405c8dfa80ef02ac745808f00f641ec01e83db2022413c09b880f00ae214c43a80a300ee260414140ab80f641ec808904f026e203c02b8067001a021400d80ab1bf608d482d802b0932131c31d885300ee028a055d0110036191403d907b209e04dc407805700ce0034042801f098e214c8fc80a380ce0034827880f00ae41e405e857b20b501ee808904f101e015c033800d010a01ec82d82351bf6007c00c818880f7203c02b904f00ce0034210853f1ee5019e7b9806700f6095a033c0670186203c02b809501520b84808407b80ce416c01780ab1f92030c407805700f63a2c0408095209e028c6fd810120da166429f87eb01e5028e1b180ab1f92030c407805700f63a2c040806720b6413c00b881b014620bc05d906c8157030c407805700f63a2c040806720b602ac8368f73005e1724839825706f6197c83d40c3a09e04bc7b940ab80f63a2c4aa8dfb00ce416c827880f00ae020440d882f0156095c1b18f730177227c46490788157019c407805701520d5c808407ba09e11cc8088f73025e220c0484067812a413c3e88161007641b409b809120223dcc033806f88e63a2a033c80f00ae08d46fd80210fa241b4040801700ce41e4286859905d63f22033c80f00ae020482787d120da04dc11a8dfb002e194c28c859704a641ea031c64300e9015e03d80570176418202bc05b20161f34031806700ad018e02d900b01be018c8b5406780b6402c06f824f20ce45ac154904900ce01bc7b7406794c60264356806704d61ca413483dd07e101ee805805b80b60fdc82a405b88e63a1450c8df5002e016c83080dd05c201ec075906701563dba02dc4731d0a28646fa82e106ae285c04a8057048e003406d86f500b502ae3238a350c824194055904881771b743e64063830a41240318f6e8157018c04c864305c2402a031c0ab00c64192055c05709e61ad4359906914221cc4833406380ae018c82a86c101560d8c1b590690d7210cc44583bd06e209e2055c6c100ae018c82a823512ee37d427980ab20d2284432b86df019a3a12055c06320aa1ae483388ef0481018e20280bb042202ac03140bb880a402c037906701571acc832853f005e04dc321900b01ea28647428df5002e150c383406fa0aa14fc01783250c86419435a906908be015c09c852f0e3a1f6a031d05520ce3dbc19284f30aae0cdc29f802f0262402c055906500c601bc3dd86350c720edc0b7822302e60bec36586d108f60ecc0f88b98815728d4805408982ae0032032c06520aa126c82c406589421264831405181ce00b201ec3750512164a016c0972011009e013802d0019008e1488a0e801b00340118a350069008e01e80511b4e034c782800d1e06019478380231e1200640448f0f046e14944da4089849e0032032c56f001b01940064051854e0144297800c80cb203c78380511b4e00f406980231e12190c01a84731c72005c1ab87b31dbd00f678180bb0a2200f40cc8f0680a301e4044403d8866008c784839507fe007476584670fa63b7c0288181007a030c1958f0e80a308d46d380231e1238e44da811e807b10cc200852d07fe01940c0839f02ce05741e2400d801a014476b400d801a000c7868259039a36cc055803d002e03a2055c00d00063c3412c80ab0102) (q (ReplayFast.packedGroup 6 0x32027c01f009b0d5c05840238fa2013c36e802301663a0a011c04f0fa2008c021c0170036016a011c04f0fa2411c01181331f820d5c36e801f09e6014a011c7d1009e203c02b808100861af402684c710c602dc804802300ab040c0064023809e1f4440780570046416402a879c80471b74011404d809e1f4436e801d009a0034194806f00f24022029c6430155013e0328041009e232403480530c7e018413b82c500e20a5c2a5805d0d4901c6034804f1192095c16284c11426069a034d16f009d019602788c900c201f413b801f0c860a4406c8de080c3013c02986bd0d6e007c32180230069014e8b5804f809e1b7400f4051901e015c2398066809f1f44038880f00ae040c282800c809b025400a4009801243fa024c0092201011e00482a4802b002400a403d816a00b2018c00d0f9e11cc16c803108e600340158093007a37dc7438fc5002e028c825403d8a7a3f2c7468dfd002e188a018c0850056024c3cb871321f600c406484a28063086c2cc8df7002e3a1a017c07b1d0d00a60228050804f01945334021880a01a2009c029014d004643880d10069003e0078fcd0026015c0109071005e417c008801d02390046004802720ee00bc82f800f0026008450890711f9a015c04380111bfe05140068f77043e1d6c24d81e5017e038a013c02f20be0084838801300ae00446ff800f1f9a058404d8026805f00446ff8025001e004c01090711f9a015c013c027088e1eca013c47308d61eca010c0111bfe1f4482f80250026015c0078fcd0cf641dc28280888027004c2d790708027027400784f30042004c0134021a2c611e42cf80a4802700446ff8025001e3f3409a809d1d1e111c03f80530dbd004601e82a70022148c8384011801e16247e6400f8012026400990710aaa015c007905f002241f401090ff0bd6003423380488043004c838807b001e417c2aa80571eee111c0a98e8e80230044056400f8aaa015c0099071046a37fc7bb802120a6003c747844703e9009e0cc905e80271b7400f801186ae190c80a400f846a414c0049113001a01ec7e680831bfe1f448388137001e006401a842f0636015c5088061125e3ddc52981e510464672007c7b30636015a004c00f05b200bc0048003017a00c400883951be6008409c8fc1004e004c05c80770d0e3a0a017c02f004e002402385cb0a2213cc0018011072a02f42b28139006204ac009807704021c84033821b01d63f2a017c009005e009c279800300220e5405e8565027200c402780131bfa374428b8467157201da018c4430fb602f4001801f0c860a9c29485eb0bc6110c008814300e613a40ff81391432003c1ca8003017a009c009802d1f5a03842c48056801f00441ca8003017a00c4026800f00b7402450c8df2801f0024013853f009a016c0188003017a013c09c808b0bf61084006808d1bc237e40078154811b00c400180bd004e28642c48fac811702f40098076809b02f4095800300b6009c004804d0a7e011c4f381b700ad013604580bd0006016c008839502720132045c05b006200441ca8003017a009c0049009005a011c045405b8012009c05e8011072a000c82f8031202a004c4f78a191bfe011c44880768063000c05e805b006241f432180ac8063016c00180bd004e00240278031011a172c28882a71bfe0064095853f09fa00bc0bc8573113e065c4f7408d817a000c02d8031004e00240238dff0886190c3ed801e81170024013853f000602f409580130b96279c27e851100ae161c201866d019e119202dc009004e00c429f8003017a013c0db805708420034001812b02ae0242018c011072a000c05e8027001204ac82f81b70172015c7418597003602040778df30a1a190c018801e809f0d6c05e804f0006401a027c009004e016c29f81b7009e02f4095800300ae37c400c8047015e279c7df809320a5016e0088395017a0232027c011072a0d6c05e8027025606dc02d9047202e41fc027908901de02045848e9080b706dc15385110bd6119c008839500060024013853f06b602f40959007016a015c1a6800d0eb219c2013c13b004d00c6127905c804f000c01380bd00b601d40049057005e223c09580311d0e006c03f8643098e007c429824f013e41ba018c139004e02f402d80510062002406a808b134a093c08c8a11066e155c50585651725022e05e806f00e9016e0048027017a415c017888f0062028c50c808a804f00c405e800900b6000c03a888f004e028c0478e87002e08d46fb408f80b6000c2398074811737dc00b80a8804f009c01084db1bed016e09c80bd0006023a018c0bd0006412a004c08b001204ac1ad809700060242004c1b7001200c404989a10006022c3e7805b008a01b4060847c80b7022c00480310006268404981b700220d3c02d8f4d01833b2c7ba8a971ee1022e00180110182012a018c08b0dba06dc004835b008a1d8c001804b1ede3ddc0188eca811700241ad8035008a000c03740319ee2144c7ba400980260b8400480450006012a004c1b7080a011400484890402000c7ac8f6f028e22a404580871b7a01a400c80c2801301140db80110026034c7298e4b1c9a013c01880870012095c1628a630362035c278834501fd00c672780310256053472c86430ec6395a069c045080a06dc0018f591ede006c04080c300d2) (ReplayFast.packedGroup 5 0x393200dc5970a7e048200bc59700123dac29f8a4d0e15002609b87e8800f00440108011005600340198001802628d40098001001e008c0088405134a00a2000c023019200140098011080a203c02b872d0002048c004800d000e025400b80290c8a095c162839706fa0f04352848b0296093c2b240178002001401180c9101e015c008812300a900060098a35000100560028011101e005c02b4001802a001401180c900260044202880f00ae00a40368001002f011c089800c800300046f887631bfa14f40628516802b203c02b80050b2e004c0088405004600940048019001600a403690070ec60dac80989471eb1002e51a80128013008c06480050022203c02b8123001a0024043806700da0a3c13b8fc70bf63d32004c0050046032440780e500ad00160098a3500120014011904b00260044202880f00ae01d401e8019003619146fb8e87005e47dc3b180491ee23f14007906f067e0032004c0230022101440780570012002c0408087010a3a1c7e2800d06ae220c01e4009804600440048099012a0324006802b003d0026011904b002a00741708009002d007e008880f108a015a00bc013002210140118f71007e04bc1eb803d105e095c3b1836309b20be2004c01300221014011880f00ae00247b8800d025e126401e84c70ec6214c08b906e8027007c009802300c6005c50c803a802f004c011801706ae3f1200bc1850046004c407801120d611cc7438057092e101417084f1143202541a28df7001a01ac018810d142204644924013806a0044202806f005a040c2398035101e00442028027001a015c02f80110056004c01a840500de00b40288023101e015c72f803705b6005c06484c6806b004c0378039006a3eb413b8035012a00246f0801109c6203c02b82970d0e39ba01cc039008200ee008880f00ae0a4402c8277006100e60088013101e015c1488277001a126402f803794323742009c06f00260d5c407805701020044202802d006a00cc3828de1001e005c2cb81491eb1004e03783570126033473740118096004c026803b006e010c00880cb00a6004c0268043002201bc026801d101e015c009803b001a02140278131098e21d40218011049e031c0489051134a00e400740538032006c6c8404f901e015c02180bb002501361ca801280870fdc009c02320ae004c82381370bf2119c29786c1101e015c05c8a3501423a0c01e859701021d8c2b280f28027007c026802320ae3f0440780570086004c23387b3003a005404a800d0bd60ca2021c0b31d06004c233801b04764022009c0b31d06010c40780570046415c0278fc1055a007400a80950026))) (q (ReplayFast.packedGroup 2 0x400280130d8200442028023101e015c00b9007005a04dc322870504ae0b1400783630b2e3d6429f89470e160c9c80989ab0ed60c5c38a870f0c1215dc2a94017800e0004002801300221014011880f00ae002404886450e0a095c162800f06c6165c00b801b1b7a006400e808114ea1d8c2b2401d91b6) (q (ReplayFast.packedGroup 1 0x6005800500221014000802d00120242000c0010026001c4d28015001d001e004800480030004008880f00ae003424c8085000e1b0c00940018016) (ReplayFast.packedGroup 0 0xc00282ff000a0d3c0004005808a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39112 : (runProg 6 (evenMask 217) (s39112,get4 s39112 0) p39112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h50 h74 h75 h85 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7486,(R u1 Z3 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5063,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5870,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2428 112),(R Z6830 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R Z7698 u89 89),(R u1 Z201 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5201,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6138,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2787,(R Z6960 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z348,Z4805,Z348,Z348⟩,⟨Z1312,Z5353,Z1312,Z1312⟩,⟨Z2115,Z6388,Z2115,Z2115⟩,⟨Z3030,Z7094,Z3030,Z3030⟩⟩,⟨⟨(R u74 Z605 74),Z4950,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6702,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3253,(R (R Z7350 u75 75) u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R Z7521 u89 89),(R u1 Z90 1)⟩,⟨(R (R Z930 u66 66) u81 81),Z5082,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1815 u97 97),Z5994,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2471 48),Z6862,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z249,Z3827,(R Z7729 u89 89),Z249⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1996,(R Z6244 u75 75),Z1996,Z1996⟩,⟨(R Z2836 u117 117),Z7002,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z385,Z4863,Z385,Z385⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨(R u98 Z2170 98),Z6440,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3077 u52 52),Z7137,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z645,Z4977,Z645,Z645⟩,⟨(R u96 Z1558 96),Z5701,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z6730,Z2319,Z2319⟩,⟨Z3317,(R Z7381 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7562,Z141⟩,⟨(R Z985 u81 81),Z5134,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1859 98),Z6046,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6894,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z288,Z3863,Z7795,Z288⟩,⟨(R u85 Z1188 85),Z5275,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2023,(R Z6292 u75 75),Z2023,Z2023⟩,⟨Z2946,Z7033,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z488 74),Z4915,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1420 32),Z5459,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,⟨Z3138,Z7168,Z3138,Z3138⟩⟩,⟨⟨Z668,Z5002,Z668,Z668⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,(R Z6770 u75 75),Z2346,Z2346⟩,⟨Z3341,Z7414,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z7605,Z174⟩,⟨(R u116 Z1028 116),Z5177,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6092,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u116 Z2673 116),(R Z6935 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z321,Z3884,Z7831,Z321⟩,⟨(R u96 Z1232 96),Z5317,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z6338,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7071 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z518,Z4934,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5576,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6618,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3182 u54 54),(R Z7313 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z721,Z5033,Z721,Z721⟩,⟨(R u96 Z1647 96),Z5831,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z6793,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,Z7457,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7492,(R u1 Z9 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5068,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5895,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R Z6836 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z218 u21 21),Z3759,(R Z7704 u89 89),(R Z218 u21 21)⟩,⟨(R u85 Z1124 85),Z5210,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6143,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2807,Z6967,Z2807,Z2807⟩⟩,⟨⟨Z352,Z4822,Z352,Z352⟩,⟨(R Z1330 u10 10),Z5358,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2131 u97 97),Z6400,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3038,Z7100,Z3038,Z3038⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5683,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2300,Z6712,Z2300,Z2300⟩,⟨Z3260,(R Z7363 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7536,(R u1 Z100 1)⟩,⟨Z936,Z5090,Z936,Z936⟩,⟨(R (R Z1839 u34 34) u52 52),Z6004,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2475 112),Z6878,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z261,Z3831,Z7772,Z261⟩,⟨Z1166,Z5257,Z1166,Z1166⟩,⟨Z2007,(R Z6260 u75 75),Z2007,Z2007⟩,⟨(R Z2865 u52 52),Z7008,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z405,Z4882,Z405,Z405⟩,⟨Z1379,Z5394,Z1379,Z1379⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6498 u89 89),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R u116 Z3093 116),Z7143,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z650,Z4983,Z650,Z650⟩,⟨Z1572,Z5705,Z1572,Z1572⟩,⟨Z2332,(R Z6737 u89 89),Z2332,Z2332⟩,⟨Z3322,(R Z7395 u75 75),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z155,Z3620,(R Z7580 u89 89),Z155⟩,⟨Z992,Z5139,Z992,Z992⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6900,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z295 u66 66),Z3869,Z7801,(R Z295 u66 66)⟩,⟨Z1192,Z5287,Z1192,Z1192⟩,⟨Z2027,Z6298,Z2027,Z2027⟩,⟨(R u50 Z2960 50),(R Z7054 u75 75),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u74 Z495 74),Z4922,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1430 32),Z5507,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,Z6586,Z2212,Z2212⟩,⟨Z3147,Z7172,Z3147,Z3147⟩⟩,⟨⟨Z679,Z5013,Z679,Z679⟩,⟨(R u96 Z1606 96),Z5751,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6776 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3363,Z7420,Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z184,Z3677,Z7611,Z184⟩,⟨Z1036,Z5185,Z1036,Z1036⟩,⟨(R Z1946 u34 34),(R Z6106 u75 75),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6942,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z329,Z4751,Z329,Z329⟩,⟨(R u96 Z1244 96),Z5330,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6346,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2998 u114 114),Z7078,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z531,Z4938,Z531,Z531⟩,⟨Z1479,Z5585,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z6626,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R Z7319 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z740,Z5041,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5838,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z6799,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,Z7461,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7498,(R u65 Z25 65)⟩,⟨Z883,Z5072,Z883,Z883⟩,⟨(R (R Z1791 u33 33) u51 51),Z5960,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6852,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7710 u89 89),(R u65 Z227 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5225,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1983,Z6164,Z1983,Z1983⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6983 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4840,Z359,Z359⟩,⟨(R u74 Z1350 74),Z5365,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z3048,Z7106,Z3048,Z3048⟩⟩,⟨⟨Z632,Z4968,Z632,Z632⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,Z6718,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7369 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,Z7542,(R u1 Z104 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5100,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u98 Z1846 98),Z6022,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2480 112),Z6882,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z268,Z3855,Z7778,Z268⟩,⟨(R u85 Z1175 85),Z5264,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2015,(R Z6268 u75 75),Z2015,Z2015⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7014,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4903,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5414,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2189,(R Z6506 u89 89),Z2189,Z2189⟩,⟨Z3109,Z7149,Z3109,Z3109⟩⟩,⟨⟨Z656,Z4993,Z656,Z656⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6744,Z2338,Z2338⟩,⟨Z3326,Z7402,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3649,(R Z7586 u89 89),Z159⟩,⟨(R Z1015 u52 52),Z5145,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1893 u33 33),Z6068,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2614 113),(R Z6923 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3874,Z7814,Z300⟩,⟨(R u32 Z1206 32),Z5298,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2964 50),(R Z7060 u75 75),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u74 Z504 74),Z4926,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1444 96),Z5529,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6592,Z2236,Z2236⟩,⟨(R Z3155 u117 117),(R Z7299 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z693 u10 10),Z5017,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1632 32),Z5823,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z6780,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,(R Z7436 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3703,Z7617,(R Z188 u66 66)⟩,⟨(R u85 Z1082 85),Z5193,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u118 Z1953 118),Z6113,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2775 118),(R Z6948 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z334,Z4762,Z334,Z334⟩,⟨(R Z1275 u17 17),Z5340,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2079,Z6366,Z2079,Z2079⟩,⟨Z3009,Z7082,Z3009,Z3009⟩⟩,⟨⟨Z538,Z4942,Z538,Z538⟩,⟨(R Z1490 u21 21),Z5637,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z6644,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3226,(R Z7325 u75 75),Z3226,Z3226⟩⟩,⟨⟨Z748,Z5053,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5851,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R Z6807 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7467,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3512,(R Z7514 u89 89),(R u1 Z38 1)⟩,⟨(R u50 Z899 50),Z5076,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1801,Z5974,Z1801,Z1801⟩,⟨(R u48 Z2457 48),Z6856,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3823,(R Z7716 u89 89),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u118 Z1134 118),Z5234,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1990,(R Z6236 u75 75),Z1990,Z1990⟩,⟨Z2831,(R Z6989 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z377,Z4851,Z377,Z377⟩,⟨Z1363,Z5373,Z1363,Z1363⟩,⟨(R (R Z2161 u10 10) u34 34),Z6424,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3055,(R Z7124 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z639,Z4972,Z639,Z639⟩,⟨(R u96 Z1548 96),Z5696,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,Z6724,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7375 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7548,(R u65 Z126 65)⟩,⟨Z972,Z5127,Z972,Z972⟩,⟨(R u116 Z1854 116),(R Z6038 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2484 112),Z6888,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z277,Z3859,Z7791,Z277⟩,⟨Z1184,Z5268,Z1184,Z1184⟩,⟨Z2019,(R Z6284 u75 75),Z2019,Z2019⟩,⟨(R u113 Z2930 113),Z7020,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4909,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1411 u75 75),Z5443,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2201,(R Z6524 u89 89),Z2201,Z2201⟩,⟨(R (R Z3130 u53 53) u57 57),Z7155,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z664,Z4997,Z664,Z664⟩,⟨(R u32 Z1582 32),Z5731,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z6764 u75 75),Z2342,Z2342⟩,⟨Z3333,Z7408,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z163,Z3658,Z7601,Z163⟩,⟨(R u116 Z1019 116),Z5166,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1899,Z6074,Z1899,Z1899⟩,⟨(R u116 Z2662 116),(R Z6930 u75 75),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z314,Z3878,Z7827,Z314⟩,⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z6322,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R Z7066 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4930,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),Z6602,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3164,(R Z7307 u75 75),Z3164,Z3164⟩⟩,⟨⟨(R u74 Z703 74),Z5021,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1643 96),Z5827,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),Z6786,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7442 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3710,Z7630,(R Z193 u66 66)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5197,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u98 Z1957 98),(R Z6126 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6955,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z343,Z4775,Z343,Z343⟩,⟨(R (R Z1280 u17 17) u57 57),Z5346,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6374,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7088,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z587 u10 10),Z4946,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1507 85),Z5658,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6690,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R (R Z7344 u75 75) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z773 u75 75),Z5058,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u98 Z1749 98),Z5861,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2407 48),Z6814,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,Z7473,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7487,(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5064,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5871,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6831 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3735,(R Z7701 u89 89),(R u1 Z205 1)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5202,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u98 Z1963 98),Z6140,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2795,Z6962,Z2795,Z2795⟩⟩,⟨⟨Z349,Z4807,Z349,Z349⟩,⟨Z1314,Z5355,Z1314,Z1314⟩,⟨Z2121,Z6390,Z2121,Z2121⟩,⟨Z3032,(R Z7096 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R Z616 u75 75),Z4951,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1521 32),Z5675,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6704,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3254,(R (R Z7351 u75 75) u89 89),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,Z7531,(R u1 Z91 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5083,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1817 u97 97),Z5996,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2472 112),Z6865,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z256,Z3828,(R Z7730 u89 89),Z256⟩,⟨Z1154,Z5250,Z1154,Z1154⟩,⟨Z1999,(R (R Z6250 u75 75) u89 89),Z1999,Z1999⟩,⟨(R Z2837 u117 117),Z7005,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z401,Z4877,Z401,Z401⟩,⟨Z1375,Z5379,Z1375,Z1375⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6442,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R Z3078 u52 52),Z7138,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z646,Z4978,Z646,Z646⟩,⟨(R u96 Z1559 96),Z5702,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R Z6732 u75 75),Z2326,Z2326⟩,⟨Z3319,(R Z7392 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3617,Z7563,Z152⟩,⟨(R Z986 u81 81),Z5135,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6047,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6897,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z289,Z3866,Z7796,Z289⟩,⟨(R u85 Z1189 85),Z5279,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2024,Z6294,Z2024,Z2024⟩,⟨(R u50 Z2957 50),Z7034,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u74 Z489 74),Z4916,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1424 32),Z5483,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z6572,Z2208,Z2208⟩,⟨Z3141,Z7169,Z3141,Z3141⟩⟩,⟨⟨Z669,Z5004,Z669,Z669⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,(R Z6771 u75 75),Z2347,Z2347⟩,⟨Z3351,Z7415,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3670,Z7608,Z175⟩,⟨(R u116 Z1030 116),Z5178,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6094,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u116 Z2674 116),Z6937,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z322,Z3885,Z7849,Z322⟩,⟨(R u96 Z1235 96),Z5319,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6340,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),Z7073,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1466,Z5577,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6620,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3184 u54 54),(R Z7316 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z724,Z5034,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5834,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),(R Z6795 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7493,(R u1 Z12 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5069,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u33 33),Z5942,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2433 112),(R Z6837 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7705 u89 89),(R u65 Z221 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5211,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R (R Z2809 u51 51) u53 53),Z6968,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨(R Z1333 u10 10),Z5360,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2133 u97 97),(R Z6406 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3041,Z7103,Z3041,Z3041⟩⟩,⟨⟨Z622,Z4960,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5684,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z6713,Z2304,Z2304⟩,⟨Z3261,(R Z7366 u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3557,Z7537,(R u1 Z101 1)⟩,⟨(R Z957 u17 17),Z5091,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1843 u52 52),Z6014,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2476 112),Z6879,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z262,Z3832,Z7773,Z262⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z2009,(R Z6262 u75 75),Z2009,Z2009⟩,⟨(R (R Z2866 u52 52) u54 54),Z7009,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z406,Z4888,Z406,Z406⟩,⟨Z1380,Z5397,Z1380,Z1380⟩,⟨(R u98 Z2179 98),(R Z6500 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3101,Z7144,Z3101,Z3101⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u32 Z1573 32),Z5706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z6739,Z2335,Z2335⟩,⟨Z3323,(R Z7396 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3644,(R Z7581 u89 89),Z156⟩,⟨Z995,Z5140,Z995,Z995⟩,⟨Z1873,(R Z6058 u89 89),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6918 u75 75),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R Z296 u66 66),Z3870,Z7802,(R Z296 u66 66)⟩,⟨Z1193,Z5288,Z1193,Z1193⟩,⟨Z2028,Z6300,Z2028,Z2028⟩,⟨(R u50 Z2961 50),(R Z7055 u75 75),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u74 Z497 74),Z4923,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1431 32),Z5516,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z6587,Z2223,Z2223⟩,⟨Z3150,(R Z7293 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5785,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z6777 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,Z7421,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z185,Z3680,Z7614,Z185⟩,⟨(R u85 Z1070 85),Z5186,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1948 u54 54),(R Z6108 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6943,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z330,Z4756,Z330,Z330⟩,⟨(R u96 Z1245 96),Z5332,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6348,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7079,Z2999,Z2999⟩⟩,⟨⟨Z533,Z4939,Z533,Z533⟩,⟨Z1485,Z5586,Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z6628,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7321 u75 75) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z741,Z5042,Z741,Z741⟩,⟨(R u96 Z1652 96),Z5842,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z6802,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z7464,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,Z7499,(R u65 Z28 65)⟩,⟨(R u50 Z896 50),Z5073,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1796,(R Z5966 u75 75),Z1796,Z1796⟩,⟨(R u112 Z2437 112),Z6853,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R Z7711 u89 89),(R u65 Z231 65)⟩,⟨(R u85 Z1129 85),Z5227,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1984,Z6166,Z1984,Z1984⟩,⟨Z2820,(R Z6984 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z360,Z4843,Z360,Z360⟩,⟨(R u74 Z1353 74),Z5366,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2142,Z6418,Z2142,Z2142⟩,⟨Z3050,(R Z7119 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z633,Z4969,Z633,Z633⟩,⟨(R u32 Z1535 32),Z5693,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R Z6720 u89 89),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7370 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z7543,(R u65 Z115 65)⟩,⟨Z967,Z5107,Z967,Z967⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6026,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2481 112),Z6883,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z269,Z3856,Z7779,Z269⟩,⟨(R u85 Z1177 85),Z5265,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,(R Z6278 u75 75),Z2016,Z2016⟩,⟨(R u113 Z2921 113),Z7015,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4904,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1408 u89 89),Z5416,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,(R Z6508 u89 89),Z2191,Z2191⟩,⟨Z3115,Z7150,Z3115,Z3115⟩⟩,⟨⟨Z657,Z4994,Z657,Z657⟩,⟨(R u32 Z1578 32),Z5723,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3327,Z7403,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R Z7587 u89 89),Z160⟩,⟨Z1016,Z5146,Z1016,Z1016⟩,⟨(R (R Z1894 u33 33) u53 53),Z6069,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z6924 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3875,Z7815,Z308⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z6316,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7061 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4927,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z5531,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z6594,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3156 u117 117),(R Z7300 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z694 u10 10),Z5018,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1635 32),Z5824,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),(R Z6782 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,(R Z7437 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3704,Z7627,(R Z189 u66 66)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5194,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1954,Z6116,Z1954,Z1954⟩,⟨(R u118 Z2776 118),Z6950,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z4763,Z335,Z335⟩,⟨(R (R Z1276 u17 17) u57 57),Z5342,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨Z3018,(R Z7084 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4943,Z565,Z565⟩,⟨(R u85 Z1500 85),Z5638,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z6646,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3228,(R Z7329 u75 75),Z3228,Z3228⟩⟩,⟨⟨Z766,Z5055,Z766,Z766⟩,⟨(R u96 Z1656 96),Z5855,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z6809,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7470,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3527,(R Z7515 u89 89),(R u1 Z41 1)⟩,⟨(R u50 Z903 50),Z5077,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1809,Z5978,Z1809,Z1809⟩,⟨(R u48 Z2461 48),Z6859,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3824,(R Z7717 u89 89),(R u65 Z238 65)⟩,⟨(R u118 Z1137 118),Z5236,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1993,(R Z6238 u75 75),Z1993,Z1993⟩,⟨Z2833,(R Z6990 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z378,Z4854,Z378,Z378⟩,⟨Z1368,Z5374,Z1368,Z1368⟩,⟨(R (R Z2162 u10 10) u34 34),Z6434,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3068,(R Z7125 u89 89),Z3068,Z3068⟩⟩,⟨⟨Z640,Z4973,Z640,Z640⟩,⟨(R u96 Z1549 96),Z5697,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6727,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7376 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7549,(R u65 Z127 65)⟩,⟨Z979,Z5129,Z979,Z979⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6042,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2485 112),(R Z6890 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z281,Z3860,Z7792,Z281⟩,⟨(R u85 Z1185 85),Z5270,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2020,(R Z6286 u75 75),Z2020,Z2020⟩,⟨(R u113 Z2933 113),Z7021,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4910,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5449,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2202,(R Z6526 u89 89),Z2202,Z2202⟩,⟨(R (R Z3131 u53 53) u57 57),Z7156,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z665,Z4999,Z665,Z665⟩,⟨(R u96 Z1599 96),Z5733,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,(R Z6765 u75 75),Z2343,Z2343⟩,⟨Z3335,Z7409,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z164,Z3663,Z7602,Z164⟩,⟨(R u116 Z1022 116),Z5167,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1906,Z6076,Z1906,Z1906⟩,⟨(R u116 Z2664 116),(R Z6931 u75 75),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z315,Z3880,Z7828,Z315⟩,⟨(R u32 Z1218 32),Z5309,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z6324,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R Z7067 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4931,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),Z6604,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3179 u54 54),(R (R Z7309 u75 75) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u74 Z704 74),Z5029,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1644 96),Z5828,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),Z6790,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,(R Z7443 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3713,Z7631,Z194⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5198,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u118 Z1958 118),(R Z6128 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6956,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z344,Z4776,Z344,Z344⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,⟨(R (R Z2108 u33 33) u57 57),Z6376,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7091,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4947,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1512 85),Z5661,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z6692,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,(R (R Z7345 u75 75) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z774,Z5060,Z774,Z774⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5862,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),Z6815,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3454,Z7483,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7488,(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5065,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6832 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R Z7702 u89 89),(R u1 Z207 1)⟩,⟨(R Z1121 u54 54),Z5203,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6141,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2796,Z6963,Z2796,Z2796⟩⟩,⟨⟨Z350,Z4818,Z350,Z350⟩,⟨Z1316,Z5356,Z1316,Z1316⟩,⟨Z2128,Z6396,Z2128,Z2128⟩,⟨Z3033,Z7098,Z3033,Z3033⟩⟩,⟨⟨Z618,Z4952,Z618,Z618⟩,⟨(R u32 Z1522 32),Z5681,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6706,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3255,(R (R Z7352 u75 75) u89 89),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7532,(R u1 Z92 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5085,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6866,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z258,Z3829,(R Z7731 u89 89),Z258⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨Z2004,(R (R Z6252 u75 75) u89 89),Z2004,Z2004⟩,⟨(R Z2839 u117 117),Z7006,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z403,Z4878,Z403,Z403⟩,⟨Z1376,Z5380,Z1376,Z1376⟩,⟨(R u74 Z2172 74),Z6444,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u116 Z3080 116),Z7141,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z647,Z4979,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5703,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z6734,Z2329,Z2329⟩,⟨Z3320,(R Z7393 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z153,Z3618,Z7566,Z153⟩,⟨(R Z988 u81 81),Z5136,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1863 116),Z6048,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6898,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z293,Z3867,Z7799,Z293⟩,⟨(R u85 Z1190 85),Z5280,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2025,Z6295,Z2025,Z2025⟩,⟨Z2958,Z7035,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z491 74),Z4920,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1425 32),Z5501,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨Z3143,Z7170,Z3143,Z3143⟩⟩,⟨⟨Z670,Z5006,Z670,Z670⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R Z6772 u75 75),Z2348,Z2348⟩,⟨Z3352,Z7416,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3672,Z7609,Z176⟩,⟨(R u116 Z1031 116),Z5183,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6096,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6938,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z323,Z4739,Z7850,Z323⟩,⟨(R u96 Z1238 96),Z5327,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6342,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),Z7074,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z522,Z4936,Z522,Z522⟩,⟨Z1473,Z5580,Z1473,Z1473⟩,⟨(R u48 Z2249 48),Z6622,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3189 118),(R Z7317 u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z735,Z5035,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5836,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z6797,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,Z7459,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3500,Z7494,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5070,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5954,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6848,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R Z7708 u89 89),(R u65 Z225 65)⟩,⟨(R u85 Z1126 85),Z5212,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1978,Z6160,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),Z6969,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z4833,Z354,Z354⟩,⟨(R u74 Z1347 74),Z5362,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2134 u97 97),(R Z6408 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3046,Z7104,Z3046,Z3046⟩⟩,⟨⟨Z628,Z4966,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5685,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R Z6715 u75 75),Z2305,Z2305⟩,⟨Z3262,(R Z7367 u75 75),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,Z7538,(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5094,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6018,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2477 112),Z6880,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z263,Z3852,Z7774,Z263⟩,⟨(R Z1170 u21 21),Z5261,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2010,(R Z6264 u75 75),Z2010,Z2010⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7012,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u1 Z417 1),Z4900,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1395,Z5403,Z1395,Z1395⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6502 u89 89),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩,⟨⟨Z653,Z4991,Z653,Z653⟩,⟨(R u32 Z1575 32),Z5707,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z6740,Z2336,Z2336⟩,⟨Z3324,Z7398,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z157,Z3645,(R Z7584 u89 89),Z157⟩,⟨Z997,Z5143,Z997,Z997⟩,⟨Z1886,(R Z6059 u89 89),Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6919 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3871,Z7812,(R Z298 u66 66)⟩,⟨Z1194,Z5289,Z1194,Z1194⟩,⟨Z2029,(R Z6306 u89 89),Z2029,Z2029⟩,⟨Z2962,(R (R Z7057 u75 75) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z498 74),Z4924,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1432 32),Z5524,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6588,Z2229,Z2229⟩,⟨(R Z3152 u117 117),(R Z7294 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z681,Z5015,Z681,Z681⟩,⟨(R u96 Z1608 96),Z5788,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),(R Z6778 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3375,Z7422,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3699,Z7615,Z186⟩,⟨(R u85 Z1071 85),Z5189,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6110,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6944,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z332,Z4757,Z332,Z332⟩,⟨(R u96 Z1247 96),Z5334,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),(R Z6358 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z7080,Z3005,Z3005⟩⟩,⟨⟨Z534,Z4940,Z534,Z534⟩,⟨(R Z1488 u21 21),Z5597,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2259 48),Z6640,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,(R Z7323 u75 75),Z3222,Z3222⟩⟩,⟨⟨Z742,Z5044,Z742,Z742⟩,⟨(R u96 Z1653 96),Z5846,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z6804,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7465,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3506,Z7500,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z897,Z5074,Z897,Z897⟩,⟨Z1798,(R Z5968 u75 75),Z1798,Z1798⟩,⟨Z2453,Z6854,Z2453,Z2453⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3820,(R Z7714 u89 89),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5230,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1988,Z6168,Z1988,Z1988⟩,⟨Z2823,(R Z6985 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z374,Z4844,Z374,Z374⟩,⟨(R Z1355 u89 89),Z5367,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2158 u10 10) u34 34),Z6420,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3051,(R Z7120 u89 89),Z3051,Z3051⟩⟩,⟨⟨Z634,Z4970,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,Z6722,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7373 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7544,(R u65 Z117 65)⟩,⟨Z968,Z5116,Z968,Z968⟩,⟨(R u98 Z1848 98),Z6030,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2482 112),Z6886,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z270,Z3857,Z7780,Z270⟩,⟨(R u85 Z1178 85),Z5266,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2017,(R Z6280 u75 75),Z2017,Z2017⟩,⟨(R u113 Z2924 113),Z7018,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4905,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5417,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2193,(R Z6520 u89 89),Z2193,Z2193⟩,⟨Z3121,Z7151,Z3121,Z3121⟩⟩,⟨⟨Z659,Z4995,Z659,Z659⟩,⟨(R u32 Z1579 32),Z5727,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6746,Z2340,Z2340⟩,⟨Z3328,Z7404,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3653,Z7597,Z161⟩,⟨Z1017,Z5147,Z1017,Z1017⟩,⟨(R (R Z1896 u33 33) u53 53),Z6070,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),(R Z6925 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3876,Z7816,Z309⟩,⟨(R u32 Z1210 32),Z5304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6318,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u50 Z2966 50),(R Z7064 u75 75),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4928,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1446 96),Z5560,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z6596,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3157 u117 117),(R Z7304 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z697 u10 10),Z5019,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1636 32),Z5825,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6784,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3388,(R Z7440 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3706,Z7628,(R Z190 u66 66)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5195,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u98 Z1955 98),Z6118,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2780 118),Z6951,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z336,Z4772,Z336,Z336⟩,⟨(R (R Z1278 u17 17) u57 57),Z5344,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2084,Z6369,Z2084,Z2084⟩,⟨(R (R Z3020 u51 51) u57 57),Z7086,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4944,Z573,Z573⟩,⟨(R u85 Z1501 85),Z5649,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6648,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R Z7330 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R Z771 u75 75),Z5056,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1657 96),Z5857,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z6810,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7471,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3528,(R Z7518 u89 89),Z88⟩,⟨(R Z904 u17 17),Z5078,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1812 u97 97),Z5980,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2462 48),Z6860,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3825,(R Z7727 u89 89),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u118 Z1139 118),Z5237,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1994,(R Z6240 u75 75),Z1994,Z1994⟩,⟨(R Z2834 u117 117),(R Z6991 u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z379,Z4857,Z379,Z379⟩,⟨Z1371,Z5375,Z1371,Z1371⟩,⟨(R u98 Z2164 98),Z6436,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3074 u52 52),(R Z7126 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z643,Z4974,Z643,Z643⟩,⟨(R u96 Z1556 96),Z5699,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z6728,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7379 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7550,(R u65 Z130 65)⟩,⟨Z981,Z5132,Z981,Z981⟩,⟨(R u98 Z1857 98),Z6043,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2487 112),Z6892,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z282,Z3861,Z7793,Z282⟩,⟨(R u85 Z1186 85),Z5271,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2021,(R Z6288 u75 75),Z2021,Z2021⟩,⟨(R u113 Z2936 113),Z7031,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4911,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,Z5451,Z1413,Z1413⟩,⟨Z2203,(R Z6528 u89 89),Z2203,Z2203⟩,⟨Z3132,Z7157,Z3132,Z3132⟩⟩,⟨⟨Z666,Z5000,Z666,Z666⟩,⟨(R u96 Z1600 96),Z5738,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,(R Z6766 u75 75),Z2344,Z2344⟩,⟨Z3337,Z7410,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z165,Z3665,Z7603,Z165⟩,⟨(R u116 Z1024 116),Z5171,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1912,Z6086,Z1912,Z1912⟩,⟨(R u116 Z2671 116),Z6932,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z316,Z3881,Z7829,Z316⟩,⟨(R u32 Z1221 32),Z5311,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z6334,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z7068,Z2985,Z2985⟩⟩,⟨⟨Z513,Z4932,Z513,Z513⟩,⟨(R u96 Z1456 96),Z5565,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨(R Z3180 u54 54),(R Z7311 u75 75),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),Z5030,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z5829,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z6791,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3425,Z7453,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3716,Z7632,(R u1 Z195 1)⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z1959,Z6134,Z1959,Z1959⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6957,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z345,Z4778,Z345,Z345⟩,⟨Z1309,Z5349,Z1309,Z1309⟩,⟨(R (R Z2109 u33 33) u57 57),Z6385,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3026,Z7092,Z3026,Z3026⟩⟩,⟨⟨Z590,Z4948,Z590,Z590⟩,⟨(R Z1515 u89 89),Z5662,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),Z6696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3251,(R (R Z7346 u75 75) u89 89),Z3251,Z3251⟩⟩,⟨⟨(R Z775 u75 75),Z5061,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5865,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2410 48),Z6816,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,Z7484,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7490 u89 89),(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5067,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1783,(R Z5891 u75 75),Z1783,Z1783⟩,⟨(R u112 Z2431 112),(R Z6835 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,(R Z7703 u89 89),(R u1 Z212 1)⟩,⟨(R u85 Z1122 85),Z5205,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1968 98),Z6142,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2797,Z6964,Z2797,Z2797⟩⟩,⟨⟨Z351,Z4821,Z351,Z351⟩,⟨(R Z1328 u10 10),Z5357,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2130 u97 97),Z6398,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3037,Z7099,Z3037,Z3037⟩⟩,⟨⟨Z620,Z4956,Z620,Z620⟩,⟨(R u32 Z1523 32),Z5682,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,⟨Z3258,(R Z7362 u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7535,(R u1 Z99 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5086,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u112 Z2474 112),Z6867,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z259,Z3830,Z7769,Z259⟩,⟨Z1165,Z5253,Z1165,Z1165⟩,⟨Z2006,(R Z6258 u75 75),Z2006,Z2006⟩,⟨Z2840,Z7007,Z2840,Z2840⟩⟩,⟨⟨Z404,Z4880,Z404,Z404⟩,⟨Z1377,Z5390,Z1377,Z1377⟩,⟨(R u98 Z2176 98),Z6448,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u116 Z3087 116),Z7142,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z648,Z4981,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3321,(R Z7394 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z154,Z3619,(R Z7579 u89 89),Z154⟩,⟨Z989,Z5137,Z989,Z989⟩,⟨(R u116 Z1864 116),Z6050,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6899,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z294 u66 66),Z3868,Z7800,(R Z294 u66 66)⟩,⟨Z1191,Z5286,Z1191,Z1191⟩,⟨Z2026,Z6296,Z2026,Z2026⟩,⟨Z2959,(R Z7053 u75 75),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z492 74),Z4921,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1426 32),Z5505,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2210,Z6576,Z2210,Z2210⟩,⟨Z3144,Z7171,Z3144,Z3144⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5749,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R Z6775 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7419,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z177,Z3675,Z7610,Z177⟩,⟨(R u116 Z1035 116),Z5184,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1924,Z6098,Z1924,Z1924⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6939,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z326,Z4745,Z326,Z326⟩,⟨(R u96 Z1241 96),Z5328,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6344,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),Z7075,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z524,Z4937,Z524,Z524⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨(R u48 Z2253 48),Z6624,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3202 118),(R Z7318 u75 75),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z737,Z5036,Z737,Z737⟩,⟨(R u96 Z1650 96),Z5837,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z6798,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z7460,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7497,(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5071,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5958,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6849,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3762,(R Z7709 u89 89),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1127 85),Z5217,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1981,Z6162,Z1981,Z1981⟩,⟨(R Z2812 u51 51),Z6970,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z357,Z4838,Z357,Z357⟩,⟨(R u74 Z1349 74),Z5363,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2135 u97 97),Z6414,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3047,Z7105,Z3047,Z3047⟩⟩,⟨⟨Z631,Z4967,Z631,Z631⟩,⟨(R u32 Z1533 32),Z5686,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,Z6716,Z2306,Z2306⟩,⟨Z3264,(R Z7368 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z7539,(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5097,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1845 98),Z6020,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2479 112),Z6881,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z264,Z3854,Z7775,Z264⟩,⟨(R Z1172 u21 21),Z5263,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2014,(R Z6266 u75 75),Z2014,Z2014⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7013,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R u1 Z420 1),Z4902,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z5405,Z1404,Z1404⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z6504 u89 89),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3108,Z7148,Z3108,Z3108⟩⟩,⟨⟨Z654,Z4992,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6741,Z2337,Z2337⟩,⟨Z3325,(R Z7400 u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3647,(R Z7585 u89 89),Z158⟩,⟨(R Z1014 u52 52),Z5144,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6066,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R (R Z6921 u75 75) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3873,Z7813,(R Z299 u66 66)⟩,⟨Z1199,Z5291,Z1199,Z1199⟩,⟨(R u48 Z2038 48),(R Z6308 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2963 50),(R Z7059 u75 75),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u74 Z501 74),Z4925,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5526,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z6590,Z2232,Z2232⟩,⟨(R Z3153 u117 117),(R (R Z7296 u75 75) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z5016,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1624,Z5791,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6779,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3382,(R Z7435 u89 89),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z187,Z3701,Z7616,Z187⟩,⟨(R u85 Z1076 85),Z5191,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u98 Z1951 98),Z6112,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2774 118),Z6946,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z333,Z4760,Z333,Z333⟩,⟨Z1255,Z5337,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z6365,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z7081,Z3006,Z3006⟩⟩,⟨⟨Z536,Z4941,Z536,Z536⟩,⟨Z1489,Z5603,Z1489,Z1489⟩,⟨(R u48 Z2260 48),Z6642,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3224,(R Z7324 u75 75),Z3224,Z3224⟩⟩,⟨⟨Z747,Z5046,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5849,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6805,Z2401,Z2401⟩,⟨Z3443,Z7466,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3510,(R Z7513 u89 89),(R u1 Z36 1)⟩,⟨(R u50 Z898 50),Z5075,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1800,Z5970,Z1800,Z1800⟩,⟨(R u48 Z2456 48),Z6855,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R Z7715 u89 89),(R u65 Z233 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5231,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1989,(R Z6234 u75 75),Z1989,Z1989⟩,⟨Z2830,(R Z6988 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z375,Z4848,Z375,Z375⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z6422,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,(R Z7121 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z638,Z4971,Z638,Z638⟩,⟨(R u96 Z1547 96),Z5695,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6723,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7374 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7545,(R u65 Z118 65)⟩,⟨Z970,Z5122,Z970,Z970⟩,⟨(R u116 Z1852 116),Z6032,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2483 112),Z6887,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z276,Z3858,Z7781,Z276⟩,⟨Z1181,Z5267,Z1181,Z1181⟩,⟨Z2018,(R Z6282 u75 75),Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z7019,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4907,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5423,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2200,(R Z6522 u89 89),Z2200,Z2200⟩,⟨(R (R Z3126 u53 53) u57 57),Z7154,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z660,Z4996,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5730,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,⟨Z3331,Z7407,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z162,Z3654,Z7598,Z162⟩,⟨Z1018,Z5160,Z1018,Z1018⟩,⟨(R (R Z1897 u33 33) u53 53),Z6071,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),(R Z6929 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3877,Z7817,Z310⟩,⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z6320,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2975,(R Z7065 u75 75),Z2975,Z2975⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4929,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1450 96),Z5561,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),Z6600,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3158,(R Z7305 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z702 74),Z5020,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1642 32),Z5826,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),Z6785,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,(R Z7441 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3708,Z7629,(R Z191 u66 66)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5196,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6120,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6952,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z341,Z4773,Z341,Z341⟩,⟨(R (R Z1279 u17 17) u57 57),Z5345,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2105 u33 33),Z6371,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7087,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z574,Z4945,Z574,Z574⟩,⟨(R u85 Z1506 85),Z5657,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2274 112),Z6652,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z7331 u75 75),Z3235,Z3235⟩⟩,⟨⟨(R Z772 u75 75),Z5057,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1658 96),Z5859,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z6811,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,Z7472,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3530,(R Z7520 u89 89),(R u1 Z89 1)⟩,⟨Z920,Z5080,Z920,Z920⟩,⟨(R Z1814 u97 97),(R Z5986 u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2463 48),Z6861,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z247,Z3826,(R Z7728 u89 89),Z247⟩,⟨(R u118 Z1140 118),Z5242,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1995,(R Z6242 u75 75),Z1995,Z1995⟩,⟨(R Z2835 u117 117),Z7001,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z380,Z4858,Z380,Z380⟩,⟨Z1372,Z5376,Z1372,Z1372⟩,⟨(R u98 Z2167 98),Z6438,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3075,(R Z7127 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z644,Z4976,Z644,Z644⟩,⟨(R u96 Z1557 96),Z5700,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,Z6729,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7380 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3615,Z7551,(R Z139 u75 75)⟩,⟨(R Z984 u81 81),Z5133,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6044,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2512 113),Z6893,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3862,Z7794,Z283⟩,⟨(R u85 Z1187 85),Z5274,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2022,(R Z6290 u75 75),Z2022,Z2022⟩,⟨(R Z2942 u89 89),Z7032,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 Z486 74),Z4913,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1414 32),Z5453,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R Z6532 u89 89),Z2204,Z2204⟩,⟨Z3134,Z7167,Z3134,Z3134⟩⟩,⟨⟨Z667,Z5001,Z667,Z667⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,(R (R Z6768 u75 75) u89 89),Z2345,Z2345⟩,⟨Z3339,(R Z7412 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z173,Z3666,Z7604,Z173⟩,⟨(R u116 Z1025 116),Z5173,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6088,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u116 Z2672 116),Z6933,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z320,Z3882,Z7830,Z320⟩,⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z6336,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z7069,Z2988,Z2988⟩⟩,⟨⟨Z517,Z4933,Z517,Z517⟩,⟨(R u96 Z1457 96),Z5574,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z6616,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7312 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z715 74),Z5031,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),Z5830,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z6792,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3719,(R Z7697 u89 89),(R u1 Z199 1)⟩,⟨(R Z1116 u21 21),Z5200,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u118 Z1960 118),Z6136,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6958,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z347,Z4779,Z347,Z347⟩,⟨Z1311,Z5351,Z1311,Z1311⟩,⟨Z2110,Z6387,Z2110,Z2110⟩,⟨Z3028,Z7093,Z3028,Z3028⟩⟩,⟨⟨(R Z591 u10 10),Z4949,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1519,Z5666,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6700,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3252,(R (R Z7349 u75 75) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z777,Z5062,Z777,Z777⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5867,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),Z6817,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,Z7485,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39112 ok39112)
