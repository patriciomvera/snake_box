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
private def s23784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043708244528061857822) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 639585917232857096) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856315822162) (lf 9224471006431507546150) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 140204578824415)) (node (node (lf 1269899) (lf 9150666024534118629430) (lf 1269899) (lf 1269899)) (node (lf 67624059232283) (lf 6125012663782550487052) (lf 67624059232283) (lf 67624059232283)) (lf 8389369885) (lf 3457325)) (node (node (lf 14228553880) (lf 891801246301208588) (lf 14228553880) (lf 14228553880)) (node (lf 1736908) (lf 9002758783581515202574) (lf 1736908) (lf 1736908)) (lf 16711753897) (lf 3449251)) (node (node (lf 270361) (lf 891803996489564198) (lf 270361) (lf 270361)) (node (lf 131405666967751) (lf 8781596019677272358938) (lf 131405666967751) (lf 131405666967751)) (lf 1135043461982617780) (lf 6641539521041959993372))) (node (node (node (lf 2617368583) (lf 8043600165833586163756) (lf 2617368583) (lf 2617368583)) (node (lf 3288670225) (lf 6125057697579801018376) (lf 3288670225) (lf 3288670225)) (node (lf 8120901657) (lf 1126030756914511922) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 112711552966797) (lf 9371927876426256826426) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 7748380185467472363532) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3211591)) (node (node (lf 1261056277933719577) (lf 88520215904270) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 14564270279) (lf 8781559984283183562766) (lf 14564270279) (lf 14564270279)) (lf 69826572574799) (lf 3383707)) (node (node (lf 30239724216359) (lf 130852689133618) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 9224119724561060380708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372063017957968363734) (lf 6862999529118679597084))) (node (node (node (lf 40133852274697) (lf 9298086850338686091310) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 909801896485994504) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232909840411) (lf 9224471024023693590598) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 113809185431691) (lf 9371909876321398472788) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819325103) (lf 7748542315054057996300) (lf 12819325103) (lf 12819325103)) (lf 1827037) (lf 3342675)) (node (node (lf 120407194837147) (lf 1157516374034399258) (lf 120407194837147) (lf 120407194837147)) (node (lf 1486237360156401674) (lf 7305649328194964455450) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1144045712428351662) (lf 9371729694952907980816)) (node (node (lf 11879653543) (lf 1157540566511796298) (lf 11879653543) (lf 11879653543)) (node (lf 16174948497) (lf 9076707901557701165092) (lf 16174948497) (lf 16174948497)) (lf 69827377979483) (lf 8043708243428550230044))) (node (node (node (lf 900812294652502150) (lf 9297996782744185028662) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639543) (lf 8781596009781667708936) (lf 8120639543) (lf 8120639543)) (lf 138003407855771) (lf 3293467)) (node (node (lf 44531361898505) (lf 88519813251080) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564857) (lf 9076491716680959082510) (lf 1564857) (lf 1564857)) (lf 1958119) (lf 3309935)) (node (node (lf 10478164998020239958042) (lf 1157562553523453978) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1712333) (lf 909811792090644506) (lf 1712333) (lf 1712333)) (lf 68727597867093) (lf 9372062961325334003728)) (node (node (lf 1417261) (lf 1157560360539963508) (lf 1417261) (lf 1417261)) (node (lf 1531287651155116117) (lf 7748524314949199642662) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 1135045111048782010) (lf 8043564129339985739806)))) (node (node (node (node (lf 155655) (lf 9371900839435329765406) (lf 155655) (lf 155655)) (node (lf 131403519221927) (lf 8781289765007005958152) (lf 131403519221927) (lf 131403519221927)) (node (lf 16577650899) (lf 1098987168514752562) (lf 16577650899) (lf 16577650899)) (lf 9445881521099733975230)) (node (node (lf 15944059559941) (lf 9372080996614564446262) (lf 15944059559941) (lf 15944059559941)) (node (lf 16845873339) (lf 9076491715581447454732) (lf 16845873339) (lf 16845873339)) (lf 14832853149) (lf 3309875)) (node (node (lf 12282224793) (lf 909804099200434188) (lf 12282224793) (lf 12282224793)) (node (lf 1468220762757857351) (lf 909805195020877838) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136354878521512) (lf 3219847)) (node (node (lf 1319065) (lf 1157540564095877158) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 9003083049351756234778) (lf 113813078204559) (lf 113813078204559)) (lf 66528440148023) (lf 8043492070646436053020))) (node (node (node (lf 1122439) (lf 8043708252224643252268) (lf 1122439) (lf 1122439)) (node (lf 11879702673) (lf 7748371176069194350600) (lf 11879702673) (lf 11879702673)) (node (lf 14564368585) (lf 8781560015069509140550) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 918828892453707914) (lf 8043708269816829296716) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16980091067) (lf 9224119711366920847372) (lf 16980091067) (lf 16980091067)) (lf 14967070879) (lf 3342663)) (node (node (lf 1515673) (lf 909815644944941070) (lf 1515673) (lf 1515673)) (node (lf 13490512009) (lf 8781596013080202592270) (lf 13490512009) (lf 13490512009)) (lf 1648386740367253582) (lf 5829873768000938803216)) (node (node (lf 100617059377319) (lf 141303753916466) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448785) (lf 1071946878650040356) (lf 5436448785) (lf 5436448785)) (lf 9372063017957162926262) (lf 8043600157037493141532))) (node (node (node (lf 79791760605864921497911300) (lf 8855419035764380090414) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416622757) (lf 1107960283043086344) (lf 12416622757) (lf 12416622757)) (node (lf 67626072694811) (lf 9076743951245441122378) (lf 67626072694811) (lf 67626072694811)) (lf 3244301)) (node (node (lf 113810124955783) (lf 9150666042126304673878) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819292319) (lf 9076743917160580661260) (lf 12819292319) (lf 12819292319)) (lf 1826977) (lf 3424599)) (node (node (lf 102815008776331) (lf 1157533966220705818) (lf 102815008776331) (lf 102815008776331)) (node (lf 119860593524939) (lf 9002749782979330211866) (lf 119860593524939) (lf 119860593524939)) (lf 1974511) (lf 9371765723749927010320)) (node (node (lf 12416524453) (lf 1157560357721391178) (lf 12416524453) (lf 12416524453)) (node (lf 1522263958689046546) (lf 9224317882944665042980) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1702429936701104218) (lf 8043744272225569259548))) (node (node (node (lf 1812045835) (lf 7896134305132256542774) (lf 1812045835) (lf 1812045835)) (node (lf 3825541145) (lf 9076897037348888281096) (lf 3825541145) (lf 3825541145)) (lf 9224371956933029675162) (lf 3359007)) (node (node (lf 7674638256168252850316) (lf 1071945231127920648) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548449) (lf 7305649321597894688782) (lf 1548449) (lf 1548449)) (lf 16577847527) (lf 3441009)) (node (node (lf 8117414157133615939724) (lf 1157533966891794468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14832738445) (lf 1125984577425653786) (lf 14832738445) (lf 14832738445)) (lf 66528305913909) (lf 6862891440528599253016)) (node (node (lf 11879686285) (lf 5239505895649074839560) (lf 11879686285) (lf 11879686285)) (node (lf 1745107) (lf 9224263840848648126502) (lf 1745107) (lf 1745107)) (lf 14020102025499227619388) (lf 8043591150937750011934)))) (node (node (node (node (lf 1130630) (lf 9298140884738121613342) (lf 1130630) (lf 1130630)) (node (lf 16040583343) (lf 6051225685288554807304) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 1098989367538040882) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 80999653353768227677749252) (lf 8043708259921224646714) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124085) (lf 7453223273088327909388) (lf 4094124085) (lf 4094124085)) (lf 16980353229) (lf 3350935)) (node (node (lf 14429905049) (lf 1157555955514064908) (lf 14429905049) (lf 14429905049)) (node (lf 113812943986823) (lf 1107963581577969678) (lf 113812943986823) (lf 113812943986823)) (lf 16174915757) (lf 3342715)) (node (node (lf 29139809902597) (lf 1157560355305472038) (lf 29139809902597) (lf 29139809902597)) (node (lf 122609439662223) (lf 9224480007033692536858) (lf 122609439662223) (lf 122609439662223)) (lf 1684412239320891446) (lf 9371657643955939688476))) (node (node (node (lf 11208351879) (lf 8043591159733843034158) (lf 11208351879) (lf 11208351879)) (node (lf 16174686353) (lf 747672308289945608) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 8781596043866528170054) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 43432789811215) (lf 9298122896727891165262) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 1071933684510507020) (lf 12684992669) (lf 12684992669)) (lf 17114587343) (lf 3260747)) (node (node (lf 50029859676187) (lf 945833995731091470) (lf 50029859676187) (lf 50029859676187)) (node (lf 14564270217) (lf 9003083042754686468110) (lf 14564270217) (lf 14564270217)) (lf 132507192058031) (lf 8043483056850111528976)) (node (node (lf 1035927981128999046) (lf 1157540566243360838) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448525) (lf 7748524313849688014884) (lf 14027448525) (lf 14027448525)) (lf 66528305946681) (lf 9371765730346996776988))) (node (node (node (lf 110512261111943) (lf 9372080992216517935150) (lf 110512261111943) (lf 110512261111943)) (node (lf 1098981675520925860) (lf 9002902895471056437256) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510733373595) (lf 9224444004624952574026) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 7600842263877932630150) (lf 9372026973210245202010) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 17114325151) (lf 6051225688587089690638) (lf 17114325151) (lf 17114325151)) (lf 2105561) (lf 3408225)) (node (node (lf 981871590655615114) (lf 1157540563290570778) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1679437) (lf 7305658335394219212826) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 9371783738148436525072)) (node (node (lf 12550791341) (lf 1157559258746617938) (lf 12550791341) (lf 12550791341)) (node (lf 133605361377491) (lf 891803990382493734) (lf 133605361377491) (lf 133605361377491)) (lf 140204713140467) (lf 9371927859933582409756))) (node (node (node (lf 5033385995) (lf 9298086854736732602422) (lf 5033385995) (lf 5033385995)) (node (lf 12416639145) (lf 639588116256112652) (lf 12416639145) (lf 12416639145)) (lf 6241869909) (lf 3162407)) (node (node (lf 5570256915) (lf 1157560353292206088) (lf 5570256915) (lf 5570256915)) (node (lf 1450145) (lf 9002749776382260445198) (lf 1450145) (lf 1450145)) (lf 16577781927) (lf 3539313)) (node (node (lf 10551960982613844549646) (lf 1157540563961659428) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 61028197556295) (lf 9002902905366661087258) (lf 61028197556295) (lf 61028197556295)) (lf 7852433461) (lf 9371765728147973521432)) (node (node (lf 1417381) (lf 7453115184498247565320) (lf 1417381) (lf 1417381)) (node (lf 16443482325) (lf 9076707902657212792870) (lf 16443482325) (lf 16443482325)) (lf 16980549821) (lf 7527109338470707314718)))) (node (node (node (node (lf 1105927) (lf 9371765736944066543656) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 7748326140072920563720) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901717) (lf 1098993765584617522) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 112709673787531) (lf 8043744288718243676218) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094074909) (lf 9076536751577721241612) (lf 4094074909) (lf 4094074909)) (lf 8523604059) (lf 3473729)) (node (node (lf 117659959279768) (lf 725164211931660302) (lf 117659959279768) (lf 117659959279768)) (node (lf 1035945575865442438) (lf 9002902898769591320590) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16107798700) (lf 3441021)) (node (node (lf 11544101029) (lf 111061479538738) (lf 11544101029) (lf 11544101029)) (node (lf 8191291231262545068174) (lf 7748380198661611896868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672231) (lf 6862963500321660567580))) (node (node (node (lf 13356032135) (lf 9371765740242601426990) (lf 13356032135) (lf 13356032135)) (node (lf 1378131176279400466) (lf 9002758780282980319240) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 51133398212635) (lf 9003083073541012045894) (lf 51133398212635) (lf 51133398212635)) (lf 3449251)) (node (node (lf 81605370651179753903570950) (lf 9371927887421373104206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4228309023) (lf 7748524300655548481548) (lf 4228309023) (lf 4228309023)) (lf 778321) (lf 3195219)) (node (node (lf 85232590831888008332066826) (lf 1157560353694859278) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 50033081278475) (lf 9224470993237368012814) (lf 50033081278475) (lf 50033081278475)) (lf 1144046262788341966) (lf 8043492064049366286352)) (node (node (lf 10920724719606218129416) (lf 1157559257941311558) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 16174948557) (lf 9224263839749136498724) (lf 16174948557) (lf 16174948557)) (lf 16712130805) (lf 9150422815860589019164))) (node (node (node (lf 110512261243017) (lf 9371900851529957670964) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639143) (lf 8781559980984648679432) (lf 12416639143) (lf 12416639143)) (node (lf 122610245001371) (lf 9003083080138081812562) (lf 122610245001371) (lf 122610245001371)) (lf 3424537)) (node (node (lf 9346855575561) (lf 88521021857818) (lf 9346855575561) (lf 9346855575561)) (node (lf 499769) (lf 7453178238191565750286) (lf 499769) (lf 499769)) (lf 9445732885817342951584) (lf 3514795)) (node (node (lf 1286173) (lf 1157559254988521498) (lf 1286173) (lf 1286173)) (node (lf 1679563) (lf 9002758790178584969242) (lf 1679563) (lf 1679563)) (lf 16846315731) (lf 9150512881256066826256)) (node (node (lf 12483674284) (lf 1157559260625666158) (lf 12483674284) (lf 12483674284)) (node (lf 133055538446547) (lf 1098969576328544294) (lf 133055538446547) (lf 133055538446547)) (lf 138005018534075) (lf 6715389548831227346974))) (node (node (node (lf 13624254603) (lf 9298122883533751631926) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 9002650696090946486284) (lf 12416622745) (lf 12416622745)) (lf 6241820749) (lf 3309863)) (node (node (lf 14295670937) (lf 725164211797442572) (lf 14295670937) (lf 14295670937)) (node (lf 14295867593) (lf 7305658328797149446158) (lf 14295867593) (lf 14295867593)) (lf 15503794345) (lf 3309943)) (node (node (lf 8191210140627843104910) (lf 1125990077601628196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 61028197523471) (lf 8781559990880253329434) (lf 61028197523471) (lf 61028197523471)) (lf 139104664330421) (lf 9372062965723380514840)) (node (node (lf 11611185293) (lf 9076428662987640897544) (lf 11611185293) (lf 11611185293)) (node (lf 48934106587207) (lf 9224317884044176670758) (lf 48934106587207) (lf 48934106587207)) (lf 69827243663423) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 90117) (lf 8855364983772758523934) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 7305550239107557474312) (lf 11879702695) (lf 11879702695)) (node (lf 14564384967) (lf 909835981346619442) (lf 14564384967) (lf 14564384967)) (lf 140204578824383)) (node (node (lf 13624369291) (lf 9372026953419035902006) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949019) (lf 7305604284502109274124) (lf 67623924949019) (lf 67623924949019)) (lf 14832853205) (lf 3195187)) (node (node (lf 14228553884) (lf 1157533965281181708) (lf 14228553884) (lf 14228553884)) (node (lf 1630279) (lf 9076545759876487626766) (lf 1630279) (lf 1630279)) (lf 136355549855944) (lf 3473785)) (node (node (lf 270353) (lf 1157533967026012198) (lf 270353) (lf 270353)) (node (lf 114912858267791) (lf 9002956948562189631514) (lf 114912858267791) (lf 114912858267791)) (lf 2023543) (lf 6715326497336932417564))) (node (node (node (lf 4764852231) (lf 9150404810258172526636) (lf 4764852231) (lf 4764852231)) (node (lf 7583703057) (lf 738665109035188232) (lf 7583703057) (lf 7583703057)) (node (lf 14564384981) (lf 1108019656671526962) (lf 14564384981) (lf 14564384981)) (lf 3195139)) (node (node (lf 774704907479523466) (lf 9372026955618059157562) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685107381) (lf 8781397853597086302220) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3227975)) (node (node (lf 10330573028833030774792) (lf 141296774037518) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1646791) (lf 9002920913168100835342) (lf 1646791) (lf 1646791)) (lf 69826572574767) (lf 3408255)) (node (node (lf 1324083581899038726) (lf 141303216980018) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7583965263) (lf 891802890870865956) (lf 7583965263) (lf 7583965263)) (lf 9372063017957968363702) (lf 8043591149838238384156))) (node (node (node (lf 40134926082057) (lf 9371873826633658515502) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834789) (lf 945830694041829384) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626341195803) (lf 9224480031222948347974) (lf 67626341195803) (lf 67626341195803)) (lf 3211529)) (node (node (lf 96216999387271) (lf 9371927890719907987540) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819325087) (lf 9002920912068589207564) (lf 12819325087) (lf 12819325087)) (lf 1827033) (lf 3391829)) (node (node (lf 102814874558603) (lf 88521021210650) (lf 102814874558603) (lf 102814874558603)) (node (lf 1486237360290619402) (lf 7453223280784909303834) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1974385) (lf 8043591143241168617488)) (node (node (lf 12416524455) (lf 1157555959674814538) (lf 12416524455) (lf 12416524455)) (node (lf 8855378520966094717072) (lf 9224281854147646013476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69827377979451) (lf 9371873816738053865500))) (node (node (node (lf 900812294652559497) (lf 9371783759039157452854) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639465) (lf 9002956938666584981512) (lf 3825639465) (lf 3825639465)) (lf 138003407790235) (lf 3375389)) (node (node (lf 44533509398537) (lf 891801246032773128) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564849) (lf 9224065669270903930894) (lf 1564849) (lf 1564849)) (lf 2023655) (lf 3342703)) (node (node (lf 10478164998020239958028) (lf 1157516374705487908) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1810637) (lf 945840589646479386) (lf 1810637) (lf 1810637)) (lf 68727597867061) (lf 9372080975723843518480)) (node (node (lf 1351112876781576204) (lf 1126034058066739316) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564368595) (lf 8781541983078813581350) (lf 14564368595) (lf 14564368595)) (lf 1144052310303523002) (lf 8855220868584682405918)))) (node (node (node (node (lf 155659) (lf 8043744273325080887326) (lf 155659) (lf 155659)) (node (lf 11745419407) (lf 9002650693891923230728) (lf 11745419407) (lf 11745419407)) (node (lf 135804653068487) (lf 1126008766681628722) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099197104318)) (node (node (lf 24740957921293) (lf 8043681238323460374586) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845889723) (lf 6125057699778824273932) (lf 16845889723) (lf 16845889723)) (lf 14832804045) (lf 3326259)) (node (node (lf 14429708441) (lf 945844441829752844) (lf 14429708441) (lf 14429708441)) (node (lf 1468216364308684806) (lf 945833992576712718) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 136355549610152) (lf 3244411)) (node (node (lf 1319057) (lf 1157555957258895398) (lf 1319057) (lf 1319057)) (node (lf 131406606491851) (lf 9076870025646728658970) (lf 131406606491851) (lf 131406606491851)) (lf 69826975031351) (lf 8855148809891132719132))) (node (node (node (lf 11208302727) (lf 9298140892434703007788) (lf 11208302727) (lf 11208302727)) (node (lf 11879686313) (lf 8781388844198808289288) (lf 11879686313) (lf 11879686313)) (node (lf 16711885013) (lf 9002920943954426413126) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 918828892453732493) (lf 8043744299713359953998) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058221) (lf 891789696731332620) (lf 12685058221) (lf 12685058221)) (lf 14967038159) (lf 3424585)) (node (node (lf 14563877001) (lf 1157536164438687758) (lf 14563877001) (lf 14563877001)) (node (lf 1712329) (lf 9002956941965119864846) (lf 1712329) (lf 1712329)) (lf 1648379043718479918) (lf 6715317483540607893520)) (node (node (lf 96218610196615) (lf 141304022384690) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965257) (lf 1107975676205875236) (lf 7583965257) (lf 7583965257)) (lf 9372058511608756486326) (lf 8855256896282189807644))) (node (node (node (lf 79791760605869319544422404) (lf 9371927869829187059758) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443187381) (lf 7453376393276635529224) (lf 16443187381) (lf 16443187381)) (node (lf 67626072629275) (lf 9224317903835385970762) (lf 67626072629275) (lf 67626072629275)) (lf 3326221)) (node (node (lf 113811198697607) (lf 9372026971011221946454) (lf 113811198697607) (lf 113811198697607)) (node (lf 17114325175) (lf 9003083041655174840332) (lf 17114325175) (lf 17114325175)) (lf 2105565) (lf 3391835)) (node (node (lf 120407194820747) (lf 909815645750247450) (lf 120407194820747) (lf 120407194820747)) (node (lf 113263389532298) (lf 9076536759274302636058) (lf 113263389532298) (lf 113263389532298)) (lf 1974481) (lf 7600896307069098344464)) (node (node (lf 11342749833) (lf 1157562556744679498) (lf 11342749833) (lf 11342749833)) (node (lf 1522266157712302098) (lf 9076870031144286797860) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1702429936701104186) (lf 8855419025868775440412))) (node (node (node (lf 5033271307) (lf 8043708257722201391158) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 9224470989938833129480) (lf 8120639529) (lf 8120639529)) (lf 9224371956933029609626) (lf 3408159)) (node (node (lf 7674638256168252850312) (lf 1098966828892192776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105533) (lf 7453223274187839537166) (lf 2105533) (lf 2105533)) (lf 16040911047) (lf 3457393)) (node (node (lf 1302559) (lf 945846087204503585) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 7453376403172240179226) (lf 1695823) (lf 1695823)) (lf 8389566549) (lf 8043483061248158040088)) (node (node (lf 1450157) (lf 6124949611188743929864) (lf 1450157) (lf 1450157)) (node (lf 16443416787) (lf 7748542329347709157414) (lf 16443416787) (lf 16443416787)) (lf 14020102025499227422780) (lf 6863008537417445982238)))) (node (node (node (node (lf 872488965) (lf 9371927861033094037534) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 6125012661583527231496) (lf 16040452239) (lf 16040452239)) (node (lf 5973401673) (lf 1107996566926999602) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 81000833945388945089052676) (lf 9298086856935755857978) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094124077) (lf 7748371178268217606156) (lf 4094124077) (lf 4094124077)) (lf 14832738461) (lf 3375425)) (node (node (lf 14429708423) (lf 1157559254048997388) (lf 14429708423) (lf 14429708423)) (node (lf 1035945575865450695) (lf 7453376396575170412558) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16980222125) (lf 3375485)) (node (node (lf 3557105701) (lf 1157562554328760358) (lf 3557105701) (lf 3557105701)) (node (lf 131405532684431) (lf 747687701452734500) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537855774774) (lf 6862945485923151052828))) (node (node (node (lf 13355835527) (lf 7600878309163263246382) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 7305658325498614562824) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 9002956972751445442630) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 43433863553039) (lf 9371909873022863589454) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 1098955282677383180) (lf 16980091053) (lf 16980091053)) (lf 14966972575) (lf 3293515)) (node (node (lf 50031738724379) (lf 1157540562485264398) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646729) (lf 9076870019049658892302) (lf 1646729) (lf 1646729)) (lf 132507191861423) (lf 6715326490739862650896)) (node (node (lf 1035927981531652230) (lf 1071965573770756166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448521) (lf 8781541981979301953572) (lf 14027448521) (lf 14027448521)) (lf 13872528070710259515448) (lf 7527109337371195686940))) (node (node (node (lf 92919001391241) (lf 9371765743541136310324) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 9076689871766028861448) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 9076897073632771997770) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 7600842271574581174410) (lf 9372063002007264231514) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 516157) (lf 6125012664882062114830) (lf 516157) (lf 516157)) (lf 1777825) (lf 3440993)) (node (node (lf 981886983952629915) (lf 1071945232335880218) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12249052440094493458444) (lf 7453232287984164061210) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16443662547) (lf 8043681215233716191248)) (node (node (lf 11745468555) (lf 1157560358258262098) (lf 11745468555) (lf 11745468555)) (node (lf 119861130461395) (lf 909818389160411174) (lf 119861130461395) (lf 119861130461395)) (lf 140204713140443) (lf 9372026939125384740892))) (node (node (node (lf 9597722763) (lf 9371873831031705026614) (lf 9597722763) (lf 9597722763)) (node (lf 12416639129) (lf 7305550241306580729868) (lf 12416639129) (lf 12416639129)) (lf 6241869901) (lf 3211559)) (node (node (lf 5570453523) (lf 1125988426656464904) (lf 5570453523) (lf 5570453523)) (node (lf 2105521) (lf 9076536752677232869390) (lf 2105521) (lf 2105521)) (lf 15503777959) (lf 3211639)) (node (node (lf 10671579279) (lf 1157555957124677668) (lf 10671579279) (lf 10671579279)) (node (lf 43435743043599) (lf 9076689881661633511450) (lf 43435743043599) (lf 43435743043599)) (lf 136905641320661) (lf 8043618169236979400728)) (node (node (lf 12684992653) (lf 7748263089678137262088) (lf 12684992653) (lf 12684992653)) (node (lf 1810645) (lf 9224281855247157641254) (lf 1810645) (lf 1810645)) (lf 9445872513900345000124) (lf 7822257243650597011486)))) (node (node (node (node (lf 1006706695) (lf 8043618178033072422952) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 9002704737087451774984) (lf 3288719401) (lf 3288719401)) (node (lf 5973385241) (lf 1108000964973576242) (lf 5973385241) (lf 5973385241)) (lf 2105597)) (node (node (lf 95118293049483) (lf 8855419042361449857082) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107765) (lf 9224110704167666089996) (lf 8389107765) (lf 8389107765)) (lf 6376087583) (lf 3506497)) (node (node (lf 117659959230598) (lf 1157509776159227918) (lf 117659959230598) (lf 117659959230598)) (node (lf 1646665) (lf 9076689875064563744782) (lf 1646665) (lf 1646665)) (lf 16913105068) (lf 3473789)) (node (node (lf 12080971941) (lf 141300800766002) (lf 12080971941) (lf 12080971941)) (node (lf 8781587041621250719886) (lf 8781397866791225835556) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204444672183) (lf 8043555121041219354652))) (node (node (node (lf 1122313) (lf 7896134300734210031662) (lf 1122313) (lf 1122313)) (node (lf 1378133375302656018) (lf 9076545756577952743432) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 67626206978075) (lf 9076870049835984470086) (lf 67626206978075) (lf 67626206978075)) (lf 3482023)) (node (node (lf 81605370723237347941498886) (lf 9372026966613175435342) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228243487) (lf 8781541968785162420236) (lf 4228243487) (lf 4228243487)) (lf 761945) (lf 3227987)) (node (node (lf 85232590957988797898440714) (lf 1157562552718147598) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1486237360290627659) (lf 9224480000436622770190) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1144046262788341934) (lf 7600842263873569800208)) (node (node (lf 92919941079177) (lf 1157560357452955718) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432081) (lf 7748542328248197529636) (lf 14027432081) (lf 14027432081)) (lf 16712114361) (lf 9297996768450533867548))) (node (node (node (lf 756688309946753158) (lf 9372026952319524274228) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819292327) (lf 9002920909869565952008) (lf 12819292327) (lf 12819292327)) (node (lf 138003676356763) (lf 9076870056433054236754) (lf 138003676356763) (lf 138003676356763)) (lf 3490073)) (node (node (lf 26939175854093) (lf 1157502079175065608) (lf 26939175854093) (lf 26939175854093)) (node (lf 466993) (lf 7748326143371455447054) (lf 466993) (lf 466993)) (lf 1990887) (lf 3211631)) (node (node (lf 33537051025421) (lf 1107974029354909722) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758980237) (lf 9076545766473557393434) (lf 13758980237) (lf 13758980237)) (lf 1126035163149394130) (lf 9371873810140984098832)) (node (node (lf 11678351498) (lf 1157560360137310318) (lf 11678351498) (lf 11678351498)) (node (lf 1744981) (lf 1107976775717503014) (lf 1744981) (lf 1744981)) (lf 1144052860663513306) (lf 6862963501421172195358))) (node (node (node (lf 10403045515) (lf 9150566945342316298294) (lf 10403045515) (lf 10403045515)) (node (lf 16711622825) (lf 9076437672385918910476) (lf 16711622825) (lf 16711622825)) (lf 8389369941) (lf 3326247)) (node (node (lf 14295670941) (lf 747686058225090572) (lf 14295670941) (lf 14295670941)) (node (lf 14228750536) (lf 7453232281387094294542) (lf 14228750536) (lf 14228750536)) (lf 16712081609) (lf 3342711)) (node (node (lf 1318945) (lf 1157562554194542628) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 9002920919765170602010) (lf 114912858300615) (lf 114912858300615)) (lf 1135043461982863572) (lf 9372080980121890029592)) (node (node (lf 1433647) (lf 9224002615577585745928) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 9003083055948826001446) (lf 52232641470535) (lf 52232641470535)) (lf 115457138711704186634616894) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 155653) (lf 9150512888952648220702) (lf 155653) (lf 155653)) (node (lf 11879702671) (lf 7453124191697502322696) (lf 11879702671) (lf 11879702671)) (node (lf 14967038163) (lf 945864778902454322) (lf 14967038163) (lf 14967038163)) (lf 140204310388959)) (node (node (lf 1663115) (lf 9298276005921082507318) (lf 1663115) (lf 1663115)) (node (lf 11585104751533025091610) (lf 7453178237092054122508) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832853197) (lf 3227955)) (node (node (lf 116560313417880) (lf 909804095509110796) (lf 116560313417880) (lf 116560313417880)) (node (lf 47834058006599) (lf 9224119712466432475150) (lf 47834058006599) (lf 47834058006599)) (lf 136355549855912) (lf 3506553)) (node (node (lf 1319071) (lf 1157536166049300518) (lf 1319071) (lf 1319071)) (node (lf 122609439695047) (lf 9076743924857162055706) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511255) (lf 6862900449926877265948))) (node (node (node (lf 4765048839) (lf 9371765739143089799212) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 7305649318299359805448) (lf 11879702701) (lf 11879702701)) (node (lf 14564384969) (lf 1126034055449444402) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 918820095555379338) (lf 9372062984415078187066) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685107373) (lf 9002758782482003574796) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3260743)) (node (node (lf 10330573028833030774792) (lf 891801246435426318) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 13490512009) (lf 9076707889463073259534) (lf 13490512009) (lf 13490512009)) (lf 62129856700463) (lf 3473791)) (node (node (lf 1324087979945549830) (lf 134151224066098) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 5436465169) (lf 909817289648783396) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968232630) (lf 6863008536317934354460))) (node (node (node (lf 79790579942186610048679940) (lf 9150548926545760272430) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987412517) (lf 1071931485487251464) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 8781596046065551425610) (lf 67626072694859) (lf 67626072694859)) (lf 3293449)) (node (node (lf 113809185431687) (lf 9372026969911710318676) (lf 113809185431687) (lf 113809185431687)) (node (lf 17114325179) (lf 9076707888363561631756) (lf 17114325179) (lf 17114325179)) (lf 1827025) (lf 3424597)) (node (node (lf 120407060603019) (lf 141297579343898) (lf 120407060603019) (lf 120407060603019)) (node (lf 120410416455883) (lf 7748371185964799000602) (lf 120410416455883) (lf 120410416455883)) (lf 13577380161132323012656) (lf 6863008529720864587792)) (node (node (lf 11342766217) (lf 1098989370558283850) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 8781596025174830497828) (lf 1728595) (lf 1728595)) (lf 68727731871803) (lf 8043735265026314502172))) (node (node (node (lf 1138699) (lf 9371846809433940754486) (lf 1138699) (lf 1138699)) (node (lf 3825639449) (lf 9076743914961557405704) (lf 3825639449) (lf 3825639449)) (lf 9224371956933029675210) (lf 3391773)) (node (node (lf 82209907429036952849055752) (lf 1157533965012746248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564833) (lf 6125057700878335901710) (lf 1564833) (lf 1564833)) (lf 1892551) (lf 3375473)) (node (node (lf 10537361549) (lf 90170758414372) (lf 10537361549) (lf 10537361549)) (node (lf 14832738445) (lf 1098962979258777626) (lf 14832738445) (lf 14832738445)) (lf 8121131093) (lf 5829873772398985314328)) (node (node (lf 11068316686594672459788) (lf 1157562559563251828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832804051) (lf 9002902911963730853926) (lf 14832804051) (lf 14832804051)) (lf 2072701) (lf 9371729702649489375262)))) (node (node (node (node (lf 1161938600137375748) (lf 8855419026968287068190) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16040452263) (lf 9076437670186895654920) (lf 16040452263) (lf 16040452263)) (node (lf 16577650887) (lf 945866977925742642) (lf 16577650887) (lf 16577650887)) (lf 9445881518900173848766)) (node (node (lf 42333143965709) (lf 8043699252721969889338) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845856923) (lf 738667308058443788) (lf 16845856923) (lf 16845856923)) (lf 16980353237) (lf 3391797)) (node (node (lf 12282175623) (lf 1157540562351046668) (lf 12282175623) (lf 12282175623)) (node (lf 1468220762355195910) (lf 1071934784022134798) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16980517069) (lf 3277179)) (node (node (lf 1351717) (lf 1098969579348983846) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 9076897047244492931098) (lf 131405532717199) (lf 131405532717199)) (lf 1684415537923154006) (lf 9150296715071022415900))) (node (node (node (lf 13355786375) (lf 9372026947921477763116) (lf 13355786375) (lf 13355786375)) (node (lf 11879686289) (lf 9076536749378697986056) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 9076707920249398837318) (lf 16711885001) (lf 16711885001)) (lf 3285391)) (node (node (lf 1171471) (lf 8855401038958056620110) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 909804095509250060) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 3195211)) (node (node (lf 1269787) (lf 945833992576573454) (lf 1269787) (lf 1269787)) (node (lf 14027399305) (lf 9076743918260092289038) (lf 14027399305) (lf 14027399305)) (lf 13503584177088541343790) (lf 6862891436130552741904)) (node (node (lf 100617059360903) (lf 1157536168196784198) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416017) (lf 1125990074983792676) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 9150404801462079504412))) (node (node (node (lf 92918464454791) (lf 9372026949020989390894) (lf 92918464454791) (lf 92918464454791)) (node (lf 12685058213) (lf 7748524298456525225992) (lf 12685058213) (lf 12685058213)) (node (lf 104576584825608357357895706) (lf 9003083075740035301450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383)) (node (node (lf 6420178585566483398790) (lf 9372062999808240975958) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819226783) (lf 9076870017950147264524) (lf 12819226783) (lf 12819226783)) (lf 1810593) (lf 3318163)) (node (node (lf 120409073901723) (lf 1157536165243994138) (lf 120409073901723) (lf 120409073901723)) (node (lf 119860459298954) (lf 9224110711864247484442) (lf 119860459298954) (lf 119860459298954)) (lf 1974449) (lf 8043618164838932889616)) (node (node (lf 12416524425) (lf 1157555960211685458) (lf 12416524425) (lf 12416524425)) (node (lf 1522266157846519826) (lf 9224443983734231646244) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1702428837122097210) (lf 9150566931048665137180))) (node (node (node (lf 1812062219) (lf 8855364996966898057270) (lf 1812062219) (lf 1812062219)) (node (lf 8120639513) (lf 6051171644292049518604) (lf 8120639513) (lf 8120639513)) (lf 9224362949183415074970) (lf 3440927)) (node (node (lf 7674638256168252833928) (lf 1157559253780561928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515681) (lf 7748371179367729233934) (lf 1515681) (lf 1515681)) (lf 16040911015) (lf 3482023)) (node (node (lf 10551960982613844549658) (lf 945846092506480676) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 44535523106831) (lf 7748524308352129875994) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517) (lf 6862900447727854010392)) (node (node (lf 12684992677) (lf 630578717978099720) (lf 12684992677) (lf 12684992677)) (node (lf 16443449557) (lf 8781559997477323096102) (lf 16443449557) (lf 16443449557)) (lf 14020102025498824769596) (lf 7600878300367170224158)))) (node (node (node (node (lf 2483101701) (lf 9372026940224896368670) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 7305604282303086018568) (lf 131404458746023) (lf 131404458746023)) (node (lf 8120901719) (lf 1126010965704917042) (lf 8120901719) (lf 8120901719)) (lf 1056889)) (node (node (lf 81000834017446539126980612) (lf 9371873833230728282170) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094124061) (lf 8781388846397831544844) (lf 4094124061) (lf 4094124061)) (lf 6376087639) (lf 3408193)) (node (node (lf 100066162573446) (lf 1107974028415385612) (lf 100066162573446) (lf 100066162573446)) (node (lf 1035941177416278150) (lf 7748524301755060109326) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16913400012) (lf 3391869)) (node (node (lf 2751766533) (lf 108862456250418) (lf 2751766533) (lf 2751766533)) (node (lf 131406606491791) (lf 7305658340891777351716) (lf 131406606491791) (lf 131406606491791)) (lf 140204444672243) (lf 8043537106642709839900))) (node (node (node (lf 1368199) (lf 7896026214343152943150) (lf 1368199) (lf 1368199)) (node (lf 32439284424723) (lf 7453232278088559411208) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 9076743949046417866822) (lf 51133398278219) (lf 51133398278219)) (lf 3350935)) (node (node (lf 43433863667727) (lf 8855419053356566134862) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341791) (lf 1107962482066341900) (lf 4228341791) (lf 4228341791)) (lf 17114587295) (lf 3342667)) (node (node (lf 50029859659795) (lf 1157555955648282638) (lf 50029859659795) (lf 50029859659795)) (node (lf 1663051) (lf 9224443971639603740686) (lf 1663051) (lf 1663051)) (lf 140203773452495) (lf 6862900443329807499280)) (node (node (lf 1384489) (lf 1157555959406379078) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 9002902910864219226148) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445950812216) (lf 8043618171436002656284))) (node (node (node (lf 110511187435657) (lf 8043618184630142189620) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638307680295) (lf 9224263824355973709832) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003676356819) (lf 9224471026222716846154) (lf 138003676356819) (lf 138003676356819)) (lf 3490065)) (node (node (lf 7600842271574581174406) (lf 9372063014101892137072) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 516153) (lf 693632411296284686) (lf 516153) (lf 516153)) (lf 2105553) (lf 3473761)) (node (node (lf 981886983818403978) (lf 1157555956453589018) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14027432139) (lf 7748380193164053757978) (lf 14027432139) (lf 14027432139)) (lf 16846348531) (lf 7896134284241535614992)) (node (node (lf 12550774923) (lf 1157562557281550418) (lf 12550774923) (lf 12550774923)) (node (lf 133055269994707) (lf 945847186716246054) (lf 133055269994707) (lf 133055269994707)) (lf 139105067229371) (lf 9372062967922403770396))) (node (node (node (lf 10403029131) (lf 9371900852629469298742) (lf 10403029131) (lf 10403029131)) (node (lf 16711622839) (lf 7453124193896525578252) (lf 16711622839) (lf 16711622839)) (lf 8389369947) (lf 3227943)) (node (node (lf 12147990681) (lf 1157562552315494408) (lf 12147990681) (lf 12147990681)) (node (lf 2105505) (lf 9224110705267177717774) (lf 2105505) (lf 2105505)) (lf 16175128745) (lf 3252619)) (node (node (lf 14966579355) (lf 1098968479837356068) (lf 14966579355) (lf 14966579355)) (node (lf 61028197556239) (lf 9224263834251578359834) (lf 61028197556239) (lf 61028197556239)) (lf 139104933028053) (lf 9371900836136794882072)) (node (node (lf 1548461) (lf 8781280757807751200776) (lf 1548461) (lf 1548461)) (node (lf 2007253) (lf 8781596026274342125606) (lf 2007253) (lf 2007253)) (lf 2089087) (lf 8043618172535514284062)))) (node (node (node (node (lf 2617319431) (lf 9372026945722454507560) (lf 2617319431) (lf 2617319431)) (node (lf 3288702993) (lf 9076491713382424199176) (lf 3288702993) (lf 3288702993)) (node (lf 8120901705) (lf 1126015363751493682) (lf 8120901705) (lf 8120901705)) (lf 2105593)) (node (node (lf 112710479093899) (lf 9150566947541339553850) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094009373) (lf 7305658327697637818380) (lf 4094009373) (lf 4094009373)) (lf 6376054815) (lf 3522881)) (node (node (lf 117659959279750) (lf 738668406630522894) (lf 117659959279750) (lf 117659959279750)) (node (lf 1477229061658451976) (lf 9224263827654508593166) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 138554572898476) (lf 3506557)) (node (node (lf 12081004709) (lf 115459526115378) (lf 12081004709) (lf 12081004709)) (node (lf 8781650092566125297806) (lf 9002758795676143108132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204310421687) (lf 9297933718055750565916))) (node (node (node (lf 22541129293829) (lf 8043708253324154880046) (lf 22541129293829) (lf 22541129293829)) (node (lf 1378133375436873746) (lf 9224119709167897591816) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 52232909905995) (lf 9224444002425929318470) (lf 52232909905995) (lf 52232909905995)) (lf 3514795)) (node (node (lf 81605370723245044522893318) (lf 9372062995410194464846) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8523341855) (lf 9002902897670079692812) (lf 8523341855) (lf 8523341855)) (lf 729169) (lf 3277139)) (node (node (lf 85232590957989897410068490) (lf 738678859909857306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12175256455500821782538) (lf 6125057707475405668378) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1080995317645164718) (lf 8043564121643404345360)) (node (node (lf 11342766245) (lf 1157562556476244038) (lf 11342766245) (lf 11342766245)) (node (lf 16174948553) (lf 8781559996377811468324) (lf 16174948553) (lf 16174948553)) (lf 9445854497302812229816) (lf 9371783744745506291740))) (node (node (node (lf 900803498022609030) (lf 9372062981116543303732) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16577388711) (lf 9076707886164538376200) (lf 16577388711) (lf 16577388711)) (node (lf 138003407855819) (lf 9076897078030818508882) (lf 138003407855819) (lf 138003407855819)) (lf 3244315)) (node (node (lf 44531361898509) (lf 725164211529007112) (lf 44531361898509) (lf 44531361898509)) (node (lf 96718788214909369626001440) (lf 8781343811501069385742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1982694) (lf 3244399)) (node (node (lf 51129237069837) (lf 1157560354500165658) (lf 51129237069837) (lf 51129237069837)) (node (lf 14832738507) (lf 9224119719063502241818) (lf 14832738507) (lf 14832738507)) (lf 2007157) (lf 9371900831738748370960)) (node (node (lf 12483657866) (lf 1157562559160598638) (lf 12483657866) (lf 12483657866)) (node (lf 1531274456747122770) (lf 1125991174495420454) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 1144052860663513274) (lf 8043555122140730982430))) (node (node (node (lf 1171595) (lf 9298140897932261146678) (lf 1171595) (lf 1171595)) (node (lf 16711622809) (lf 9224011624975863758860) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3457321)) (node (node (lf 12080873624) (lf 1157516373094875148) (lf 12080873624) (lf 12080873624)) (node (lf 1671368) (lf 7748380186566983991310) (lf 1671368) (lf 1671368)) (lf 16712081577) (lf 3408249)) (node (node (lf 270367) (lf 91270270042150) (lf 270367) (lf 270367)) (node (lf 131405666967755) (lf 9076707896060143026202) (lf 131405666967755) (lf 131405666967755)) (lf 1135043461982863540) (lf 6198817663272125448220)) (node (node (lf 26941189316623) (lf 6051171642093026263048) (lf 26941189316623) (lf 26941189316623)) (node (lf 65427317907539) (lf 9224443984833743274022) (lf 65427317907539) (lf 65427317907539)) (lf 115457138711704186097745982) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 90119) (lf 9371873817837565493278) (lf 90119) (lf 90119)) (node (lf 16040468655) (lf 7748272096877392019464) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 1071965570347876402) (lf 14430134471) (lf 14430134471)) (lf 140204310388927)) (node (node (lf 1155085) (lf 9372062982216054931510) (lf 1155085) (lf 1155085)) (node (lf 12685107355) (lf 9002704739286475030540) (lf 12685107355) (lf 12685107355)) (lf 16980353243) (lf 3277107)) (node (node (lf 10671562887) (lf 909815644810723340) (lf 10671562887) (lf 10671562887)) (node (lf 47834057990151) (lf 891790796242960398) (lf 47834057990151) (lf 47834057990151)) (lf 131956832010408) (lf 3187075)) (node (node (lf 1319069) (lf 945847192018108454) (lf 1319069) (lf 1319069)) (node (lf 131405532717255) (lf 9224317877447106904090) (lf 131405532717255) (lf 131405532717255)) (lf 69827109511223) (lf 7526983236581629083676))) (node (node (node (lf 9597689991) (lf 8043618180232095678508) (lf 9597689991) (lf 9597689991)) (node (lf 11879702697) (lf 7453223270889304653832) (lf 11879702697) (lf 11879702697)) (node (lf 16711885015) (lf 7748542346939895201862) (lf 16711885015) (lf 16711885015)) (lf 3227907)) (node (node (lf 918828891648401546) (lf 9372026963314640552008) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685107357) (lf 9076545758776975998988) (lf 12685107357) (lf 12685107357)) (lf 17114587355) (lf 3293511)) (node (node (lf 1253513) (lf 1157533965415399438) (lf 1253513) (lf 1253513)) (node (lf 14564270279) (lf 9224281842053018107918) (lf 14564270279) (lf 14564270279)) (lf 69826438094895) (lf 7600743184681767469072)) (node (node (lf 1324087980348203014) (lf 141303619682354) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5436448841) (lf 945846087204618276) (lf 5436448841) (lf 5436448841)) (lf 9150697582724241866934) (lf 7527091322972686172188))) (node (node (node (lf 79791760533807327459983364) (lf 9371909855430677545006) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11363716799950966136882) (lf 1098953083654127624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033349713947) (lf 9002956974950468698186) (lf 50033349713947) (lf 50033349713947)) (lf 3178765)) (node (node (lf 113810124955787) (lf 9372062998708729348180) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292335) (lf 9002956940865608237068) (lf 12819292335) (lf 12819292335)) (lf 2105567) (lf 3490133)) (node (node (lf 120409073885339) (lf 891801247240732698) (lf 120409073885339) (lf 120409073885339)) (node (lf 120410416439435) (lf 8781388854094412939290) (lf 120410416439435) (lf 120410416439435)) (lf 1657395039200477232) (lf 8043600150440423374864)) (node (node (lf 11879653541) (lf 1157559258209747018) (lf 11879653541) (lf 11879653541)) (node (lf 50033618231379) (lf 9076743930354720194596) (lf 50033618231379) (lf 50033618231379)) (lf 69827243499579) (lf 9371900838335818137628))) (node (node (node (lf 1006739467) (lf 8043699250522946633782) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 9076870015751124008968) (lf 8120639541) (lf 8120639541)) (lf 8191345281055680184474) (lf 3490077)) (node (node (lf 7674566190327676371080) (lf 945844441561317384) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2105535) (lf 738668407570071566) (lf 2105535) (lf 2105535)) (lf 1892519) (lf 3408241)) (node (node (lf 12684861581) (lf 891802890870751265) (lf 12684861581) (lf 12684861581)) (node (lf 1679501) (lf 1107970178647736346) (lf 1679501) (lf 1679501)) (lf 8121131061) (lf 6715317487938654404632)) (node (node (lf 11879686309) (lf 1157562559697469558) (lf 11879686309) (lf 11879686309)) (node (lf 16443416787) (lf 9076689888258703278118) (lf 16443416787) (lf 16443416787)) (lf 14020102025499227619420) (lf 6862999530218191224862)))) (node (node (node (node (lf 1138823) (lf 9150566932148176764958) (lf 1138823) (lf 1138823)) (node (lf 12819226767) (lf 9224011622776840503304) (lf 12819226767) (lf 12819226767)) (node (lf 9076798002144061571270) (lf 1071967769371164722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105473)) (node (node (lf 42334217707533) (lf 9298077849736501100602) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261210) (lf 7305649320498383061004) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832803997) (lf 3506491)) (node (node (lf 14429659271) (lf 1071945231396356108) (lf 14429659271) (lf 14429659271)) (node (lf 1468220762757849094) (lf 1098956382189010958) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16980517037) (lf 3309947)) (node (node (lf 3020234789) (lf 1157559255793827878) (lf 3020234789) (lf 3020234789)) (node (lf 131406606491847) (lf 9224470999834437779482) (lf 131406606491847) (lf 131406606491847)) (lf 1684415537923153974) (lf 9297870667660967264284))) (node (node (node (lf 1171591) (lf 9372062976718496792620) (lf 1171591) (lf 1171591)) (node (lf 11879653521) (lf 9224110701968642834440) (lf 11879653521) (lf 11879653521)) (node (lf 14564270233) (lf 9224281872839343685702) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 25840603766799) (lf 9150548944137946316878) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 945832893065084940) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3244363)) (node (node (lf 32437673631771) (lf 945844441963970574) (lf 32437673631771) (lf 32437673631771)) (node (lf 1777865) (lf 9224317870850037137422) (lf 1777865) (lf 1777865)) (lf 1648386740299874350) (lf 7600761199080276983824)) (node (node (lf 1035923583082487942) (lf 945864784204152902) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965201) (lf 7453376408669798318116) (lf 7583965201) (lf 7583965201)) (lf 66528440393817) (lf 9297978754052024352796))) (node (node (node (lf 110510650499207) (lf 9372062977818008420398) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443154597) (lf 8781541966586139164680) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139091) (lf 9076870052035007725642) (lf 138003542139091) (lf 138003542139091)) (lf 3211535)) (node (node (lf 7600770206283894702214) (lf 9298239996915272777818) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325167) (lf 9076897039547911536652) (lf 17114325167) (lf 17114325167)) (lf 1777873) (lf 3375457)) (node (node (lf 837756402579759242) (lf 945844442769276954) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 119860593516682) (lf 747682203894595610) (lf 119860593516682) (lf 119860593516682)) (lf 16577896691) (lf 9297996761853464100880)) (node (node (lf 6789194545579406164104) (lf 1098993768604794962) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 133605092925651) (lf 9224480012531250675748) (lf 133605092925651) (lf 133605092925651)) (lf 1702429936633724986) (lf 9298140883638609985564))) (node (node (node (lf 5033287691) (lf 9150512902146787754038) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 6124958620587021942796) (lf 12416639157) (lf 12416639157)) (lf 9224371956382669815962) (lf 3490079)) (node (node (lf 3422773267) (lf 1107974028146950152) (lf 3422773267) (lf 3422773267)) (node (lf 2105529) (lf 8781388847497343172622) (lf 2105529) (lf 2105529)) (lf 16577781959) (lf 3506545)) (node (node (lf 86441664369572614550798350) (lf 945846090358997028) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 52232104534087) (lf 8781541976481743814682) (lf 52232104534087) (lf 52232104534087)) (lf 68727329169461) (lf 8043492068447412797464)) (node (node (lf 11611185293) (lf 7305541231908302716936) (lf 11611185293) (lf 11611185293)) (node (lf 1777877) (lf 9002920926362240368678) (lf 1777877) (lf 1777877)) (lf 16980599029) (lf 9371765731446508404766)))) (node (node (node (node (lf 2483134469) (lf 9372062969021915398174) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 7453178234893030866952) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385289) (lf 1071972167417741362) (lf 5973385289) (lf 5973385289)) (lf 1056881)) (node (node (lf 95117487743115) (lf 8043735281518988918842) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389107771) (lf 9002749775282748817420) (lf 8389107771) (lf 8389107771)) (lf 6376087631) (lf 3440961)) (node (node (lf 117658348617862) (lf 1125988426924900364) (lf 117658348617862) (lf 117658348617862)) (node (lf 1035945575462789254) (lf 8781541969884674048014) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16913399980) (lf 3416479)) (node (node (lf 99517413531813) (lf 141300532297778) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297862) (lf 7453232293481722200100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775538391) (lf 6715389547731715719196))) (node (node (node (lf 1630343) (lf 9150404811357684154414) (lf 1630343) (lf 1630343)) (node (lf 1378133375436881971) (lf 7748380183268449107976) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 67626206978123) (lf 9224317901636362715206) (lf 67626206978123) (lf 67626206978123)) (lf 3416479)) (node (node (lf 81604190059559036492267526) (lf 9298140911126400680014) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8523341883) (lf 7453376395475658784780) (lf 8523341883) (lf 8523341883)) (lf 778329) (lf 3391821)) (node (node (lf 50031738740763) (lf 1157559254183215118) (lf 50031738740763) (lf 50031738740763)) (node (lf 50033081294923) (lf 9076897040647423164430) (lf 50033081294923) (lf 50033081294923)) (lf 140203773452463) (lf 7600770206279531741200)) (node (node (lf 22542605918217) (lf 1098987171535028294) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 9076689887159191650340) (lf 14027432137) (lf 14027432137)) (lf 13872528070710125068344) (lf 8855274910680699322396))) (node (node (node (lf 110512261177481) (lf 8043708256622689763380) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258023) (lf 7748542312855034740744) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610245066907) (lf 9224480033421971603530) (lf 122610245066907) (lf 122610245066907)) (lf 3408153)) (node (node (lf 7600842271574514024582) (lf 9372081028500401651824) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516145) (lf 7305604285601620901902) (lf 516145) (lf 516145)) (lf 1712289) (lf 3490145)) (node (node (lf 981886983952621706) (lf 1098966830100152346) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14832738507) (lf 8781397861293667696666) (lf 14832738507) (lf 14832738507)) (lf 16577880275) (lf 8043708236831480463376)) (node (node (lf 12550791307) (lf 1099009161767583854) (lf 12550791307) (lf 12550791307)) (node (lf 133055538430163) (lf 1071947978161668134) (lf 133055538430163) (lf 133055538430163)) (lf 140204578857147) (lf 8043537107742221467678))) (node (node (node (lf 1155211) (lf 8855401025763917086774) (lf 1155211) (lf 1155211)) (node (lf 12416622761) (lf 7748272099076415275020) (lf 12416622761) (lf 12416622761)) (lf 6241869853) (lf 3260711)) (node (node (lf 14295474329) (lf 725157614727577612) (lf 14295474329) (lf 14295474329)) (node (lf 9445588753034933305504) (lf 747675606824828942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16711999689) (lf 3277175)) (node (node (lf 14966841503) (lf 1157560355171254308) (lf 14966841503) (lf 14966841503)) (node (lf 52232104501263) (lf 7748542322750639390746) (lf 52232104501263) (lf 52232104501263)) (lf 139104933028021) (lf 9372026936926361485336)) (node (node (lf 1417357) (lf 9002641686692668473352) (lf 1417357) (lf 1417357)) (node (lf 1761367) (lf 9002956955159259398182) (lf 1761367) (lf 1761367)) (lf 69827243729007) (lf 8855274911780210950174)))) (node (node (node (node (lf 4764803079) (lf 6863008545114027376684) (lf 4764803079) (lf 4764803079)) (node (lf 7583703085) (lf 9224065665972369047560) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 1099009158747635762) (lf 5973286937) (lf 5973286937)) (lf 2105585)) (node (node (lf 112711552868493) (lf 9298140900131284402234) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107757) (lf 7453232280287582666764) (lf 8389107757) (lf 8389107757)) (lf 6375989279) (lf 3547567)) (node (node (lf 1253401) (lf 1157516373229092878) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 7748542316153569624078) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 3359103)) (node (node (lf 1368103) (lf 141301337702450) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 9076545771971115532324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 135805995245751) (lf 7600842270470639566876))) (node (node (node (lf 22541666230281) (lf 9150512897748741242926) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 891787497708077064) (lf 1482805) (lf 1482805)) (node (lf 67626341195859) (lf 9076897071433748742214) (lf 67626341195859) (lf 67626341195859)) (lf 3383707)) (node (node (lf 96216999387275) (lf 9372081009808703979598) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819325111) (lf 9076689873965052117004) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3293523)) (node (node (lf 102815008792731) (lf 747686059164614682) (lf 102815008792731) (lf 102815008792731)) (node (lf 1486230763086635018) (lf 738675004639838234) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1144046262788145326) (lf 8855220860888101011472)) (node (node (lf 97318121824393) (lf 945866983227408458) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399313) (lf 9002920925262728740900) (lf 14027399313) (lf 14027399313)) (lf 2056315) (lf 8043699236229295472668))) (node (node (node (lf 900812294115631238) (lf 8043618185729653817398) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1107989974287311014) (lf 9224281838754483224584) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410684874907) (lf 9224471030620763357266) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 26939175854089) (lf 1157516372826439688) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564861) (lf 9002704740385986658318) (lf 1564861) (lf 1564861)) (lf 958501) (lf 3285391)) (node (node (lf 51131384569883) (lf 1125988427864424474) (lf 51131384569883) (lf 51131384569883)) (node (lf 13758980237) (lf 891797393312727066) (lf 13758980237) (lf 13758980237)) (lf 8389599349) (lf 9372026932528314974224)) (node (node (lf 12483674250) (lf 1108019659557224564) (lf 12483674250) (lf 12483674250)) (node (lf 12544308438262711230546) (lf 7453376409769309945894) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144052860663316666) (lf 7600842271570151194654))) (node (node (node (lf 13624270987) (lf 9371927874227233570870) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 6051225687487578062860) (lf 1531963) (lf 1531963)) (lf 6241755165) (lf 3391789)) (node (node (lf 14228357272) (lf 88520081686540) (lf 14228357272) (lf 14228357272)) (node (lf 1736904) (lf 8781397854696597929998) (lf 1736904) (lf 1736904)) (lf 16174882985) (lf 3424633)) (node (node (lf 270365) (lf 141298384650278) (lf 270365) (lf 270365)) (node (lf 114912858300559) (lf 9224281848650087874586) (lf 114912858300559) (lf 114912858300559)) (lf 1117027414004367540) (lf 6346391615862070296604)) (node (node (lf 61026184060967) (lf 6124958618387998687240) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003847) (lf 9076897053841562697766) (lf 65426781003847) (lf 65426781003847)) (lf 140204578889967) (lf 8043699237328807100446))))))
set_option maxRecDepth 524288 in
private def p23784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1a1c3c67b070e0c32699c407063134c603d80109a5f11141e5479d8c3e186c28a44898c3212c426c4145891205140b44149858605240bc47998f320a5c149879c8f331e6414f87ba9a5b185420a8495097d343668681629a27131c30c8d129a570b9c26381788287050c0084d29897e17ec38f86ce9a4f124c1804d259a32119a691c55109b93486350830c9a2b0ecc2528d1f1a2a13641a284290601347e2418485060134761a283989a371a5416e4d158766345426c4d1987a60f542ac846a9a2f153c2d14d1586420e62689c53b073d16962d284db0b51344603a80a29a1f18e437f4d0d897e199438b86d09a0f11c424a8d069a170d7c1cc4d09830e124c05081689a0f10441e384bf07ba1b44682c7170d851b5e31e86d7097d130e26183988e3f1c8438f4d03868a119a680cbc9088e2f0a346c7170d1925ee09e86bb0cbb1bd432e497992f225ec17b4cff8aaa137267ec19705560942217c42f05fd180e301853a99f7139c26e4cf989da137267bc64f0e121ab267ac6af0d7533ce366870e99e302f467586a299df31ac3564ce38542338a676c0bd0cea33ae37a865099d313a426e46258d421894673c6ad067d339627085ff0b5518a632886290cea068a671c61309020b740b186950e2e1992670c2dd0dd61bb434c4cdf87d20f5a316c005000604f432f862d0d620d0a66dc7170dcd335e35d870b8dea1c2a189c323062532a6127819c8813155c20446878d0e0c2a4cfc6cd0d4d25761f48945824e03fa318c00d0c5f18c4317493398fa0c2a31ac6350cf5159633d830f070f18d435443478aca187c30e861b0c32132c26383470aaa13a42ed85dd081214e429d85a10b4610cc13f846706d60fdc1298213070e2514631823d19621a0c49989b10c4a0084350830e928b2514491899f132e00844ae4c6d8e12193a379cca9034d0d1e2b2861f0c32322c2b2861f0c3618641a386f290e7009430f861d0a06141418d81b50616068c343c6a70d9a19e21a3c36b10e6067c17382ef04be159430f861d0866335c22e8347071a0e1c1a28c630d0e009463689d319b61894350830b06363376270850299b71ae41e58cd987b60c02636c0250c3e187430d861904ae33643128683047a09fc2ee84db0a7607ec0d386790c621a9c636830a99b3009430f861d0ce61a840d2830b036a0c6c285468798c6159430f861d136226ec493825700421a1c34286830c4a13842828673036a0692343c61b0c3209fc2ee855103be26e40fd8687034e18b433b4cd78aca132c2638c9f08cd33561858cd38d421894356834299a30f34666c87b061d21ce2b28873133e327e2ac89c789c21372439c9a90aca327c43983c5128a132c2638433138e119a64fc61f0c32322e2708538938f0dac1c683871246265c01089a787fe25761878c6510f71a8438486b890e7159430f861b0c321bce2ef85db09b632f429d46af8dea1aba2b2c61b0c32327c2ef85db09b615442aa85590aca274443684df12e115962b280f301e225122b2c27f0aca1aec35f86290c621abc344887310f61a144a2861f0c36145465a83510de6322c4cd487b93523284436897690e7269c4f0868584ae08f22b2c27f0aca1a144d3825713c11a16439825712ba1a1465a89c88d0b01c422383cb07b60c041a883410d5e18a44368685194225da439c61d0c3226a44a28cb50de631942c4858b11a5159613f8ccd05ce067c177825f10f621cc1e683c9196a1bcc2b289c7088e2562379c99b088e25122b2c23d0d06189437985650b2121ee30e861b135227844ae8cb51392111c43d8cc310f921ce65a861f0c36186466888810b0a220c4398525197a20e2668c3f709aa131c1cb839d0066333a666c19f05ce0bbc12f8955134627344ec89db01de095c11e86830d12189431886f30d7e33341fb83ff136a00dc667c323062d33364e689db0c3e187430d84d1098e16441e4856110f2140c191840e993f132c2638c9f196a119a665c35b060121b630f861b1971149e293852310d9332626d861d0c3633241e683cb07b615ec27189e107fe13944dc4cc989b6187430d86bf0c621a2411e823b04ae08fc2be84e313c1331e12b83ff1961331601480109987158c2b08cc1847632bc1e54cbf8d9a1afa65ec1d10a2d32ee36f86bc997307c428b48818c3e187430c8887110214844374cb78646140a655c02503491a1e30e861b0d0e1af411c8cab079532d630f861b19670d6428a4c6381e6318a658c3cd047a32be35f86cd0d1132b60108201034d102630e86190812168264fc559193d32ae2b4856f110932a633986250d0608f2653cc6b0d0532960108025124d328e1a88514993f187c30d84cb05ea0bbc1758c9b193d3286122823a8c8f1c1c3234c9f8a2e07c40fb825102d232761f481029937187430d83eb0af5326636f8686992f0d0464ac00d0d5e1bd43134c93809e03aa648c1e10a2d323e27189da909f162c4274c8d8b1222f2645c071068101ce0398c8499131b343594c8780e20d0a642c0330021320e1b88c81868631fe1878c7d98e61ab2424c61f0c3221244258521068531ee017801098f301cc63bc027002131d6039801098e71c243504c7192aa270c22389cc98df0c34636c31b0a0531ae384867298d30dc41874c678c3e1864106853a98cb03c41e64c6381de2542630c025034d) (ReplayFast.packedGroup 6 0x3d6060861f0c32183c26a82f505e604943ce836705f203b446288c10eba060c1d782230a8e1b9c37486eb0c6e18e431d87150cb21bfc34c814110b20a7c16c80f504da09843ba811100a103d630c860f024203d216cc6190c1e10842d880f58eea03d408581110f8e202402882a105720b7214fc6190c1e050442c83a30bda0b6415085b70f8e108414f43a38c32183c25d84810b6e1f1c136829f81ea1dd20a0c56304ce0a6c25d85b6827f0a840b14125818204940a0813f028f0be43ce413f87ee187c30d86190c1e135426584c705ea0bcc462830106b20d9c076875d03060ebc11185470dce1bac31b863b0cca1b5409f88c307aa119423385dd025a051c3e38481054205820a0c61f0c3a186c30c860f09b6141428a851705f20f7c462875d075e088c2a386e70dd218dc31c87150dfe0a7c0a088c0853f186430784d1098e0bbc14f840f0b06167c67e805110b209842b185b2853f186430782ef07a2230c67e847510b20a6e2b1829a8283186430782ef082a33f442c856304ce16da09fc4751a590496060861f0c3a186c30c860f09aa134426584c705ea0bcc43a83f506b20d9c46288c70af603b42a785510aa61d74207846503060ebc11185471182230c37584750c761b5469640c98c3e186c28b40c199b20f6c30e861909aa0bd4179836705fe1064060818103061de43b0805501d9030630e8619083233641b380c1096e12f4208841b119a1de4092812d0c32187430f88d50c1e135417a82f3024e044408580ed00a2205c3b082b90191049630c84190c3a030420888cd08361de425e84b70c3e235466c836706b211ec30784d50996131c17a82f305d605a43ea82a1027e119c23585bf0bd61c5431b86e712ba03b40928760827f187430c88d30c32187430f88d50c1e135417a82f3024e044408580ed00a2205c3b082b902620326111854702da1b94062c7210cd1030630e86190832187c46a8cd906b211ec30784d5098e0a7c09f80c5018212fa062ccd906b2106414f83db06ce132c17a82eb097203240b480c48193187430c861f09aa131c06488d30282205c24f88bd072e0e6403d801101960b4e270853a8283052c0a08011020e03fa064c61d0c3213542638497093622f440b83990192031c00840c588f6187430c860f0996131c06288d308ce11ac1e285bf07ba17ac4ac86c4818b0f6c30e86190c1e341c24d88cd102e042c07f40c187460ebc06288bd0ec20e640608010827f11ec30e86190c1e132c26386cf0da21b4c31f86370c7219a433286c30e2a19641f083dd0bd615bc1e285bf10ba119446985c50892111421f88a502c225343ea813f01ea205c3bc816d05aa048214fc61d0c3211ec30782eb05a60a8414b829f0faa22944178d09025a051c09f814311a6205c24d80c5097e1b3c31f866902d9031630c861d0c3e235426a84c707460ebc45e8761018a0e6220cc47b0c1e158420c83e10d861b1431b86390dfa1c642f682d90b6d27061e48caf047123b6093811a910f187430d80f701ea1602441c4bf0b6e343c369487f8c3e1874285487587ea0c02432c28f03bd19fe19982fc843f187c30e84e7038a14120f2c21f053e07942a38cdb0cfd214e16e86970c721bfc2db48398c1e1bf42db405789aa0bd4179805701d9206630f861d09ce06f428247b184ae01423b8c6650e2e195a3a4c63b0dd513e6041801084d710642db40518c321874443861f0c3614540288419083a13e443a41258446151a028c0510c3e186c28a86190c3a221c444860f0996131c09285610ac621d442980f901f60d643b887b103021204150826b0c6e199438a81610bd604b4233887f08920eae22589c084d7186430e888704da060432b8120824b186430e88870c3e220c30d88890c1e135417a82f3024a1ec40bf848105421fbc2f682db04d609b438a871d10321dc431b863d0dce199c2a3816307560ebc04388650e92016407641258c3e186c28a85170c32187444388830c1e20e42db86fd0dfe1c1431b86390c7a1c54374865b11da1dc40c0812500760f7c3a4891384460ebc2a348ed8c361864444860f01ee03d443a885308f60a6e14d85ec907309b4133877101ea214a3f7c2a1090216dc2f686fd03ff1c5c38a40518c3218744438051103209ac1e2861b1112183c0ff83e910e90f7e26a82f505e60f7a27cc2f910c90f7e04f80ec83ff158420c847b0b6e0f7c68286fc80a30144061c5531935014630c80510c3e186c28b82ef018633f442940c38c3218744438865083a187c44183ab0c36145428b88890c1e0bcc17385630536099c2db850309ce138437e86ff131e276431b86390e2a1ba42f68547090207fc11187b110721d24050821901861fba028c61f0c36145c30c861d110e222417784f919fa214c2b1861f0c36145c17982ef10da07dc3f7891300a223b401881ce89f3154c27c84dc92b31c0438c47ef8fde209604080108fdf0bd43f789371a551fbe4ac89130c32132c17582f502d21ec426a82f30fde0454097812710c603b4476874900fa022c06681d1104924de03e801091db24dc30c84d505ea0bcc47680eb01b21d2269ec2eb05ce0d1c1474d358ab234d269dc06f067d34e64de837113b932c60798cb09a6f0f3435ec00d0d7a1b7c315470789d214e2338c0490ce2190638386409a6b186c30c85db08c2)) (q (ReplayFast.packedGroup 6 0x12ac1d984d887bf00bc06643dd82fe0a54099816082c7060c046847f02c50e960bf829d0116058a188c55307d60f5a16bc61d0c3e1412029c05300fa0b5c00842db870e069216bc02f00a50aee27184088537082c0ef426b89ca32da07dc0770021014e02980fb0646014a0d5c32301f7187c30e84e50a05014e07d82f30c32186c26a82f500a603ac3b184c7073e0a6c0d5861f0022074c28b40fb857603ec2738c6681f7186430d84d505e60bd402980eb0ec6187c30e82ef04d6073c07d42bb8c32186c26a82f305ea014c07587630356187c263881904d6138429c80db0731025e1ad80790149014e19986190c36025c3bd861d0c3e142c0e280530ec63374135c4d5098e0bcc173826a812f06ac08f805d0022135417982f501d2025c06441ab805206aa135c39f04320a6a0d5c0370c32186c26a82f305ea03ac3b1826b0c3e187426382e70a160e941cf829b0356086214dc61b0c3222fc02788510a4a0b5a135c61f0c36186426a84c705761d8c14d836b06220e64135802909c2344c16cc1fb0576187c30e82f305de14140d581cf05b20b6c1d1887311be036447e43a391ca036448142db801e07bc1ad80a685b3249c439891e8537186430d82bb0ec6187c17982e7117e0a6c01a82d71916086216bc61b0c3222fc30f88510a7e02cc49a42d58db2195215dc2f509aa0bcc649429b8c36186402782f305ce147c2928851006a0862135c4d5098e0c441cf426787ea098619982fe82e3153c0a3c4e309b905161fa80fe8287101c08b413f864a0bf2087c18104da108409082d90b6d043636c86668217153c26e40c181821f443de81370f21030606087fd02622282084c61b0c3215442ee40f589ca1372071cce10a8d0306099812f1025026e27283230629015619182fe809f187c30c84d509960bd417982eb013601543e9816901ea038c44380c1005a004403d80e9009d030630c861f01c6186c46b83f501822312071c0f500520bac04d84cb05ea186430f80550fa6038c0b4861b11ae00440a18145114623442e285df13c903d630c861f00aa1f4c175809b09960bd40b480f5006e209207ac61f0c32186c07a88d681ef01ec63d40e38c32187c02a87d30c36235c30e88d50ac2158c08740e186b20d3202cc6390d8a0f8202ac61b0c32187c46b848100aa18dc02c860f0c3a235438a829b10b60a842f6855d07b9037e013893680b3186c30f85150c3e186430d88d70c3a235415080550c6e1c54240860f0bda158446282f900b1036e042801080b301640e5887e80b3015431b86650c36186430f88d7090205fc04d861d11aa135417a82f301da1d7c06d856310b604fc045882d032e21fc30c861f00aa18dc02c81471189036e30f861900aa18dc38a861b11ae0a84240860f0bd9016630c861f0e2a186c46b82a10902187446a860f0ac217b202ac6190c3e05fc30e88d50cae01543bb842104da048202ac09b0c32187430f84d505ea0bcc02c875f01da014c02a850a80b3186430e861f11aa016446584150da219ac30d88d7090205fc04d860f01b60b5413080510212049c40a849d097e05c407080dd11b5036e37e86190c3e187446a80591196105406d86950c36235c150817f0c1e0b741d185b50b120144084810d102a004415d82b5109a075c45140db85b6186430e861f11aa183c1d185b680b3186430f805910b61bf430e88d50c1e04440288261074603e413588c480b31a5433586570c36186430f88d7054205fc04d861d11aa183c26a82f505e6099c071877701ee12dc20a88cb0216044440a805105720b740b880ad01d21d7c02c861f0c320b5c06d81710216205202cc6190c3e187446a80f7083a229c20a88cb096e195c071877704ce1a54335861b11ae0a840bf809b0c1e042c088881500a20ae416e81710442037c40e805911b503de30c861f0c3a2354133861b11ae158c41c40e384ce05fc21081208137186c30c861f11ae187446a808701c61ddc0c0842104da0f7c07b809b002111ee376867c887f187430c8d16883301d4008412385ba048c34b87010cb10f7e3e98481027e1dc409043dd85de0bac128404f86520172026c61d0c3e135417a82f301d6013c026850a874b187c30e8cdc81f7138428240f78c32187430f88d501c61ddc13684210c36235c30780f7090211ec3e988c501f6216c2b185b703021c1431e865b0241043e46280fb10b5041e31e86c681ef186430e861f11aa038c3bb826d08420604043861b11ae183c26a84c705ea00a401780370242195c32c86370c721994369813f0fa60594695881501ee12fc24d849f11a222ec1cc83450f3903de30c861f09aa0bcc17a80eb0ebe131c1d288bb1a161e72071c0870c36186430f88d70c3a235430784d505ea0bcc1ee810700520434087802f01ee205402885a5119603ac3e9817d04c20ae420a849d0b121d7c24082a119c6343407188f087bb021c30f86190c36235c307801101361f4c0bf8481054204fc333863d0e3a17b41d1c61b0c32187c46b861d11aa15842b188c501f2216a07bc61b0c32187c46b861d11aa03dc44388c50ac2186430e861f11aa043408780510b4a232c2c489e08137186c30f809d0136147216cc705053f1b6432d40f58c3e187417982ef01ea140c28584e7028321b40e740f58182187430c80f5028e231a092c0310021) (q (ReplayFast.packedGroup 6 0x162405682e705e6086428581b50c3618643e889911392279c4218841034601bc2e085878cf60d0c34886b4809b162401182e705de138c12f877b061e1a9c366867905ce0bbc271825f0b1202b417982190f3a142c0da861f0c3a186402687bd0eb2161c29381a5131501362c480ad0166013400846c385ce0bbc271825f0166162405682f309c208640ef84c709aa0e7c69e89831322008c361877b18fd1f464c8820113b51ef640380af0eb51d6640280af0eb11dee30e86190ef63234028477b8b0a162c437450b89ce142a313c6270019142e2c480ad05e60b9c3bd850a8afb1ef432a450b89ca15f43e987d10afa02cc0ef84bb0b1202b430f861d0c36186426a84c7004234d469e84e1073e1f1c37f88431082138c28589bb13ce272418d85c100de33523e8c57d0fa21f4e27189908fa315f42c4820109c2323a2bec4e50afa160c2c480ad09aa131c17782e70fa213841cf879104be1e723e8c57d0b0602cc0ef84bb0b1202b426a84c705de0b9c12f8d3d09c20e7c3ce86ff0f8f117c1a7479d9066187430c88430b0e20fa2bec0b303be12ec2c480ad0c3e187426a84c709c21394285839f063615f44c1898b0f22008c18586a10e121ab4361828d132617dc2b080c3131d1b0e2c484db0c36186417582e7051e25042ed879d00da10cc1a189848afb160c17382ef04be187430f850b06361394270827f0976162426d861b004234d41008d3d0e7a268c12b86c307ee0c3435087090d0608dc11f857d0336276412289728d87014425d84c709aa1624056839f0c3a1b0c37f88690f7b1614437479d8976136c30d861908ba176a2c8c30f0b221a9437bc6df0ded1c3636f870c8977139425d46e588c60d1a25dc4e7097519ae37288b28977138c2c480ad05ce0bcc2708219098e13541cf82ef04be134420780b30c3a186c30c81df04fe1e7439e87b10e7e1e7c3bc8379040212ec421883f108226a44e985c101e619aa3cec0b30b1202b417382f309c208640ef828d0f3a34f43c847b1815a0b9c1798219098e13541cf84d1081e1cf439f83790a451de64de877913cd1e7e3cf89908f3b162426d861b0c32176c14684331a7a260c3ce89908f23260c1bc898a8dff1e4437f89b48f3f260c1ff89888f3b26244a08023134d1e461ba837913591dee27082188ef30ffc4ea4777898e1354056839f13ba26d44e1877506e61dc23bac9b507fe273237fc3731385162627385888cb7276c4da89a30cb627321d5c6ff0756254237fc449088a253234bc697127518ee31d80530c36014431d85c310f9013e30f861b009e233c2e1889a8b13136c30d86190dfe177414683470b12247a3b8c61b0c3222c445985c111551a1e012868718c11cee39d830e8dbb1bd436e4761888e22aa3aec75d1a72272a3afcc9506851d764c989e713aa25844e58025088e269a3a5c0710e83112c1a1462f801a18bc33c46ff8b121bfa32ac0250ca919f6017867c8e7f0b9c177825f0c3627744c589db1346273412b83ff00a221e42e185c119611cf617382ef04be26d44de89bb13061a544cb473b8d461c862fb86f50dba14ba38ac25701de0a0c37946ff89c61bfa291c61f0c32148c41d46ff9276138434b46e983f61bca372c8690b0e22ba36dc61f0c3a23242c388768d9f173c66b83cc8d8f1b3435f83cc8d87136c22f83d88d2f0b9c177825f126a247c49c89230d2b17dc3d8467d82e60472335ccc3199119a61878667801a1a8438486228ccb1c24690465b87fe32c22c4c02f0b1119662fb852e8b1302cc00844bb8c3a186425d45239166148c45644bb897616242c385851069162630c861d097601442c4884681af00bc0b980d68caf1c2436d46558aca069a31fc17302ad18f61fb830e8c77186c028885f0b822182029c5c70b8a014a31cc6371172170c45b46378c36186444888950b82224a2d9c70906361a8418545638b82171c44741d5904e170c41541d392aa112c4ee40b38c32136c30d80b30bba075406440b389c202142658081098e11ac17a807d1a560bac03b816905e61354074861905ce0e740e9894d139624ac4e180b303ae086406084f10bee2722059c61f0c3202cc2b1898504021cfc39d85210e81158e30c84f309e226b44e483790bee1d6a059c61f0c3216cc05880b30fc614843f241d3810a132c04084c708d60bd403e8d2b00ee0bcc26a80e905ce074c2b1837506e625544ee89b5089613cc10c860f8b6216d639c80b50e7916c605880b30fc1158e30c82f305ce24d448d893b06e2112c49384f309de086449c85f70a4b013c292884a83a70214263807d09aa0e74265808108d60bd469582eb00ee05a417980e90c3618640e98955122224d44ee844b116e1f0445c87571002170c04580af112220a40e8883c83a702142658081098e11ac17a807d1a560bac03b816905e6135407485631276258406481d303aa16c42d9874b025e1cba2d9c5b1015e1e7c098883c8b63187c30c88071006148c3ef45638102136c2b1844b088a337c4a845638c3e186c30c88b5116e22e429185c3107a075c44845618c3a1864029855f1179151e07883ca8a8b08b4074453f8a560cfc64486e0897b129c30644bb906e213c42244b9878208c4075449f8762347224ec3b7090a136223fc6170a8910762bc848d0be5105615085ea828f15540a343eb884a) (ReplayFast.packedGroup 6 0x137418d8551061a263c00f84df11be072c4b1414192fe0214026861f0c3a186c30c85df0bb60d3c13f855106d6140c4c7831b06121a843848683194221b44b14125809e0b9c177825f09a2131c20785bf01420bcc3ae853b01020a340ef867d0431013e092804f05b1049605084d5098e05040a68085024a196a0a6c141009e26f405089b5137617dc4d8861909aa132c2638397135a11943bd8445124e22e410585248283013c050873c80af009416d404f81421354263814100ae0e7c3c881ad0282015c40c80a1009a187430c82f305de0bac173825d006a16a40d883f7038a013c4ee89d51356272c4bc88f5127618fc079801b002a01bc334404f809a06b40a0825d103200d40d9843f0996131c23284d50142015c1cf814d009e075c008450b92e2137c4e8414d85d60bbc12889a3139a270c49a89d912e611141b980d1848a215a02bc0a1009a187c30e84d5098e140c02b8cb5072d015e0268031041606bc03e80d118ea015a0a0c50b010a053417982ef028115c601780da8a1702842d2857113ba264c49d863f0a1515c605082e705e6169410c81ad009a187c30e82ef05d615c43ba828f010214140a0ccc5028118ae07983c88b4b01f463d4571809a187c30e898b134627344e1802501e611142b883f7079a1ae438486a118dd15c6079804d0c3e187430c85a10b4a153c129850513b206d40d286790ce61b3438486bf0d060f2c2b88238835b18ac34a81ad0142021426384d50cb70e7c3bb41ad898e1354050839f09a2103c39f863f0fa6279c3bc865b0cd6148c04081ad00211f4e050873f0c7e132c263846509aa0e7c17582e700a60a3c3d8c03510491bae1d784bf0daa1bb437589128f2302143bbc35906951cfe26584c708ca134420789db0eee24d234ac4c7014218ac268840f0e7e1a5c3d883790f3e142e100850a8c5732d405084d5098e0bac17383970c560a6c31b828e8c57132c263846509aa02841cb84d1081e0bbc173873f04be18ac293c9931356279c12b85268c570b9c177825f0c561e441b889c90d2a266a3c8c4d1098e103c029867d1a791dee4de89b10c32132c26389ad08ca1bfc22288b8853701f414d4775809e1dc604281de8bb3176426e476180fa049232dc4d5098e0e5c4e58d39098e132c23384d1081e272c4ea87790ec22582329c0a113b6268c30d86190eea2734079865b126a008c37f8cd10866194c638465b89aa02842638397009a01f4105857d0c6e077c1298c7104fe196a3aec4d50142131c1cb804d09a20bbc173898b132226144c9837104be19ac20787598ab21372335c77b0c3a186433546c380463202359c5cf19e61aca327c1f703b918fe37f8371125518ee1e884dc8c73008c1bc8cd08c6f020410580d68c57132c26385bf08ca1344207879f130a0dc43b8459f8c5600322c0c035023915f610580310365149e02889dd0c3e187426a84c7072e272c2938d390af914ee0cf83470eb90eae08a859f022d013e26584c70b7e119426a80a1072e014c37f8371133624ac03e863f0996131c2df84650c320eac4a6804f0506148445040538c6e014c30d86190c7107464d1825713b50286026861f0c3a186426a84c705e60bbc63385390a760dac0fd82130732021405082bb02e2160448f8983131225fc4c7802301e6141431d81dd03a21c243278cc5039e237c0f788fd00ce194606c80ba83a3188c26f8963039607bc46f81d111f918ee02686190c3e14ec30d8cbc8b031864026861f0a720dac29d81fb0142142c16cc1710d850746033801300190326639868281430b6426a8619009a187c29c84c70a76084c1cc808506d6319c30e863b123e260c011858108be0d34281831b06161a8c37a8651019207ec0e8815702aa05ac05088fd00ce02f22c0c04d18ce18ec4c186190c3e14ec109891f00460b6429c836b0c3626243cf830f0d421c2434186b912fe03cc1e683c908660f6c2c08653851a177a2c0c98912fe03cc026861d0c36264c029823b047e16042ad84dc8c770b6426a8619009a187c29c84c70a76084c1cc808503f60dac63382ef05ce329412f87150a16249c4dd89bd132e095c0d386790ce61b3438486530d7e1a0c3ac845f0c7609fc3798237001602f405d816b062205340a889b902ca09141d181cb12d11d6612b80510c3a186c4d880f30d0a014c2e183cd0b0a221238ac61b0c320a3437285de8d8726e4204c86d09be25a216cc619009a187c29c84c70a7607ec1b58c670c3a186c26582eb05ce0b6420481710e2a25fc4a08989131e318c2c48555051e264c23482830d851c5630e861b0996131c1a38d3d08d2142c4de8997129226e44d8828318c61b0e224889d1986227a285c04d10e50b6602686190c3e14ec10984d50a72131c1cc808503f60dac633861d0a16247c4c18941004601b4281831b06161a8c37a865101760044026802905b1142e02686190c3e14ec10981fb0a720dac6528873068e142a353c449079519ee22483cc8b13013426e450b937626f44cb8715129112ee67681a685af1b34329414d809a0b5a059c44918c9013627284e70976162405680b309aa131c17982e709c20e7c10c81df009a1bfc3c887c71a7901360598589015a0b9c17984e10432077c26384d5073e12ec26d84e30d861f1c146873d0046142c026814d07b2044c008450b89c6)))) (q (q (ReplayFast.packedGroup 6 0x1f40ed47fd99760f2a3f7c16502051b3e2fb86ce804f009c69847e5805600423f1c08503b91f8618d87df86e6008c4998d3a8fab01c430d47d383de06623e8c2570ca91f1e1fb825306d619523cfc0f319811e7614682ba8f231a2411e477b840200840d14779805a0c5a3bac1f700ee076a3aec1ff087d06ae2af858e809b06ac026473f81020a340ef409580ce025225fc067097d1cf601a84188e2f01e41af834a8e2b00ac0d7422f801e03a4073822f00c11c260b482ad02011c0616681788dff199c18546f58636141a376c371067d032606482388d9b03cc366469984a61a62372c3e906011b7e280857e87b311841ec46db896605e236cc24f03350aae155822505ed1b5627583148da7243448582f68da325444a782f68c07085430146cd84ae08e2227c4e7089d1b2e687817e8bfb008c2fe46c987fe197a227c1bd035d101e1dd83a085eb101c17a83170766113a34bc01f0d2d113e18b83d9064e113a362cc990b3d1afe13a82ea8bfb0dcc2fe830a8d6f04dc05e46ab86460bf2350c27b05d51a7e0e682ea88ab0c6c17e444f889e115426c469d87ce0c021ecc55907b11a6e0e181ae8d3308fc11c469780362ba234ac3430d2733d41e54691803e0c32104c4e7041207040d74619888e1862345c6bd07911a0601c866e8ce70c9417f466f89ca333a184c371061119ae1a886428ccb05940a7466188660d0a2ecc6f70bb1197e012830c8cb70fd417f465385fe0bf4211848b09b1193e0ff86e68c97091411c464986360f6c17f464580460dcc63f833e8c870bf4180831b07b60c3443d862a8c7f006c318463b8c621a2411c463382e60f7a311c3bb01d50936126819c8c43174426e461f847e06721b2c3650601025606c80948c3b0fdc1b583188c37111c18a831706d60fdc30cc34319ea17a2306c217035d12fe00d80d90026189c25f80948c1709fc2ec46098bea163a2fec33f0bf70c6c2f9c35105f917b633283dc8bcf008c2f3415580ea05940aa45eb847a14ec35a458d8bea16322f4c44718c9179e1b9830e897311fc3a484b88bb3164c1e685f50866178a2dbc6130fdd079630981e4821f185408744158c2610520bfc6150b6d05860bf81608b7b18442fd45a98c2217f20c0c6130bd103960c180e48243060409045898c2617b22c2c6130bcd158630985ea8a8b1b6433744098d22102229dc6910d15149e348864a8a4b1b3433045238d9a1912290c6ed0d01142e38086c889ab1c0436244d18e021aaa265c7170d95131e38b86b6898b1b7c32f44bf8dea192225ec7090c8512e636a84be893f1b4c25f443f8da212fa16ec69b05b9107634c82dc801b188400644098c6600321eec623001905b60be816c82df05f40b743d1894a127a1e7c61909790e8e30d841c8743062c2a2439b88ee0f721a3c61712250bd601b8d32829306140a442f384ee33f2076c18b01d9039e0c580e681d7062c07540e9831603a20b4c18702d10bbe30c860c85d718742de4179830a05e2173c6190c150b6e30c860885b3186c2f942bb80ee193a10fc18b0971074e042834e83a300a447641ad8d260b720d4c2dd0d3e1a720a0c35119b104261ed84330795035e03d80d681430ffc22280a1000e00241a180c399ea0f32050c3ff088a02840058cd081430ffc2228c8080a703cc663404f874213141cd404d809e0aec02640518aae1372026c04f009a1d64050861f0c36186417a84d5098e0bcc0288109073e014c49389b5137a26ec2fb821f01d6145465a83670dfe0e8c3ad405380a6021426384d50142042432d405380a2131c26a80a102120e7c061863f02820fdc027804d0c3e187417582e70a061374092831b07a20f3c032808106120c0414786a106a2014c3848ce71395050602784cb098e049404083e91a31030e26384d501420e7c49a86ff014220644b989c31346013c26584c705de0bac061812504a22764040824508d6074c42b4125806a0042084c76100a3028439e804f0142135426382f305d60b9c028808502120e7c10c87c710c904262b8805189aa02842638397009e013417982e70b4a086434b86ff0212014431d80a109aa131c1cb82e705de169412f86970dfe0502028c02305ce0bbc12f861b0c320144092814107ee0c3c35087090d5a06a44e487d100de210c42485c1108106a6026879d0bee08042b0898f029b154c26e4141809a19ac4c887d110e504960e8898a80a3186c02888710b8221aa084c2e705de097c293404f809e04242aa85888213013c084804d0812348c4dc4109814213542638109010a196c0848085009e0494026829b0bb20382084c12510321344263840f009e0284026861f0c3a135426583970ec2050431f81ad08ce0204146810903be14140d4866b029906b60508125009e1d840a0863f09aa131c1cb881909a2103c026861f0c3a186c30c82f505ce177c2ed828d0aa205e42828035023a06a4291850b07fe05364f084df12ed05060928653009d049626884c7081e013c05084d505de0b9c12f8125136a265c4dd898304ae0d1c0288715072e19ac44085210b0a1b6a092c04f05ce0bbc12f84d1098e103c05084d5024a02140a0839f069e1b944c58991123e0de43354141824a013c17382ef04be1344263840f009a187c30e867d068e25043cf898901e205042198c650d721c2435085030a0a) (q (ReplayFast.packedGroup 6 0x217a091c2690245142e26984c905ca166c45386be893f15740bf41058aee15d40824123807e08840914401893e142c20047bb830a061c09b81330b8a1e3a3dcc185030e1fe409887b88edb06140c387ba8ed306140c381890ed204c43b647cd8f9a04bc4074811825e1204408476f830a061c0c4876f025e1daa456c185030e171c2e188048ff706140c385c10f771eec3fd4563830a061c2b187da8e83132426b807d010a0e7230dc0390646186a359c0710506112c3a085f70d65189640480250d520c2a184c37105fe0c0418d83510c4a0c22455c20b035d229e16d854505dd03b611680ec914b01b40778408912b084c0ef488781e634da404c0250811186603886188ffb15542f1467b8cf611244bd47798aa217bc2f04325864a1de2326c01b06ea1d7a25ac6b50685083e25a82da840b083c10282f68a6f01c41b8880918d111961f182fe8123019c00980d90176193404843cf8eee12941a640cf8aa217bc2f085dd09ba0b3c29b83ce819b00cc067400780ca13340c38185099203341e2800708ce0e26232828d029d0c8627283230a0d029622a830a800f0294066843306420dac1c483db068a002c00382fd06360c2c3fe86a487130c841a28300814b221c052889500ca0e2401c8010912b062c0c280651089029619083450149221e4038886814b062c0c380650149221e190834500ca221c4c08321031606140c38065071224040348947132a053c13f83df030a0624005800703f6032c45286f2900f0bb40c282e5031200dc08a8807022d2216442806700da23e2442c8f700d22462383c5ff0e0d1f1e276820d0a79198e08a8119006e103a1c6c185031200d412e8114871324040338924864301943bb40cd831606140328663111e0e34271888505da0ba417882e5019a014436940cd86420d141b5866300ca062c0c288450712225403487c7114e261c4e782fd0636033426f80cb12da07c40ed40cd831606140c480cd03f6229434348a7871a228627180508cc70c84331806900ce2282331c885064223dc0368662912b05c41c647c7912a26ba1c6c88506420bb40c5818505d20bc417280650f8e01b403488f70da60e24422845d122e229c4878213071a034a453c8fb12022454017818b030a062403280cd019e07ec1b586590dc618d463088a584a604523e3c8850642062c0c2818900ca198c03388a107122114452845f128e24fc01783df022a033c0fd87c7022d22964d782ed05ca097c4524389831606140198389019d229626984c9030a062418188a3881e0462450c92f08be246244ac45f128d221644283208cc70bb417482f105ca1b4c22f88f88643198c0c588951252019c1908906912b198c035806f11ee224e0c5832186ce0c82447c02f019d221e0c581870149198e0c58065030a00bc06780cd0992135c10983970cc601c44438143099213344a7879d08c9221e03582ed05d20bc417281430da5198e4df8143830a06240a1416189d20142062c16102da0314331488583160d7c19043298b72142206ac1f90339034e069800f01a90c56194802d06290e8602d8061077e0e82440c02306e619a243fc3a908f2127a43ec02902391a9e010801b14650e8e07886a6855f0abc1d1460d806213b4306487b89e233fa12dc03504b606ca075c3bf01d521e6252839e836306c4163826f009921de03b81ef03b921be437887390e60dd41bc8c0290e7303c1b98c0690e30b4425a8178876b0ed4076486f961a2c1c1b88b088fa707bc3e9486d839621ae0f8819884eb09d417b47d383b6077441987d28fc7021413b819d0332077415187e285970b2c16d48698962218616282da90a3128c428485d83e2146a380c4af0e011f4e0f787d310ba21840ce4695888a1a52432c00f03ba076c0cc819d04ee0a8c4324861854621823f1c7e303b621961608861844e0bda13bc19d04ee0662326c6470c9921760f787d304ee067210bc03109da085c0d9434b810a0d2a42dc445079909c603e820b006213b4138829a90b30ffc30c42a583be0a940ed485789da1502428c4250939213e1ba8342909b020414681569097083439f428985120772190c1f7014d0b0e1ab832109b109c60d781db057e09c4424425986ea0d0c67b80bc82930834276884d10960b0c0a481db006a06cc0d782591091212e10684ed109a20fc0ef82c91095213625984b50a81212e0408178909308ac15282f6908b00c442241bb8316062401581bb00b5211e0c58185108b082c066416f89de05ba248c5170a320abc24882d89083007c0128a34907f083427681df001e06ca20cc029083120ee27485ff0b41200e07680e70452200a2a2c4e11a4508c611880ec82df00dc206831881bb151436b80dd02dd20e6095833100b920de2aa8ce8906b0d9c17e483380ee076c16081dc905f13842a4853c86d302a4052822d01d50aae1b485490a31013602682aa85eb013417a4653809a194a24ec04d09390fae02683ea905b013468a44d9809a136217bc04d05ed07ae0f581da905701340ed81af036607ac13882f68b17162c297481d80460c2a40cc43306d60d3a402c80510211eee09887ba902f128415e8d28902b1c7c2d447dd87ee0f323edc7bf0ffe04bc446477f8efe1f7409987da90270a340ee48098896334a403c40d04bd201644f812f0f9d029e03b80a69007) (ReplayFast.packedGroup 6 0x942058c089030a061c0588349026604dc3c085670f190d260c28187050a159c3f4812f0f450a160c281870f9902c604480b1113a159c42a40b1830a061c3dc85670fce04c43d0407f8992135c070835900fe0e7c1a4408981121de40c2818702a602c447c895703160e7414280aa873b06140c3815301620d9c47c428583f21d3a11ac2ed09a61de417584c905ca139428185490a1e0bbc2ef40b1830a061c0a9808905da0ba417882e501620a1411a85590aaa250c368895b073a10f417f80f309a613240c2818703120f6c31586c10cc603f429d8698887b0be421ac187031203fa1cec3f707fe1a044a34285830a061c0a980b101120bb417482f105ca062414285590aaa250c368895b05fa33641ce843507ee045a21ac31b0c561ae463983230cfe251c34888dc873b006401c894705bb0ffc32142858112178c05884c905ca0a1406e80b0850b33e417742358bc2178c26482e50c4213c427682ee81bb13c426e40b1816206140c3815301121de44ab835901b906ee0cc84ff05f905be2a489c705a6174428a40b1816206140c3815301121de44ab835101bb137c49e80c583e2066417e84ff0a3102c6044814705da134c044877905d606140c3815312b602c44a5893f0b7e2364264817b05ca06244a1825f04ae0374177851f02de03143b387ad0f06108424d8549138e1eac2e884b908ea1eba062c4c905ca0bbc2df82ed030a0ba41788477018a126c24b843d0fda1b4429a8758818b0bb426982eb12b603144ab416f831606140c3816e81bb0bb426980890ef20bac0c2818702a6256c4ab85bf03160ba417882e50bc6177c2ac86d1086a10f406e816f8e8a1ccc3958295056a0a1416e868e81bb23640c2817b030e062406287670f5a1e9c3c187a50842144c06e82930f2d031646c80c503e21d3a062c08b030a05ec41187d90a16207a058c185030e054c49f808905da062c17280b10bbe1ff44ad894304be095c3a388670f52144c0458820816306140c3815301121de44ab84c905ca051c17784df127a07c42a484e10c42145a044c185030e054c04480b1127d02260c2818702a6257c044895b09920b9416d818b09ae0a6c48c816f03f61dc41698953073a17dc06287bc82df0a6c26482e501120b6c0b7820d05a505be0c2818702a6246426482e501120b6c4ad82bb11f2257c0c584d712a617dc06286590dc23224066894b073a34ec3ad808d0f8503161b5837503a6252a058c185030e054c0c580b1123201f4062836b111d03160c2818702a601f40ee81f1127a257c044895b112a254c0ef81fb057623e42e186590dc2322417682e905e20b940358343067e111426f83510da21a744ab40b1833e1324172808905b606140c3815312be033405880c509b608044e38952818b136c4ad89c7129602b426484d705e20b944a98219073a17dc1ba8842816306140c3815312be03344a580210112132417282db05da0ba417880b1088a1b440b784dd12b6067c4af84c905ca0b6c17682e9099a154c16c894304be095c0d38677193203142e385c5111105be0fd820105a6254a058c185030e054c066894b0112132417282db01620dac1ba89530197152429c40b1830a061c0a982bb11f2257c05680cd0112067c26482e505b6135c0dd8807073102260c2818702a6257c0658089016203344a540b189d20bb417482f105ca111426e85570da102260c2818702a61d8c065820d127e084c48c80210576221427488f905da0ba426682f105ca03344a5808902160b6426e85570da2250c07980b103e2145c299816e8163250c4ab82ed031606140c382e9127a094400b82450c4e1fa43a187a30d5e02c40468d3a811306140c38153019603344a58763041a24fc109891900420aec44281fb11f213240c584d7128e0e641b9875711221f041a180890d5a1ad44a18c6b081208d463040cd810a0382065c185030e054c26482e512a60b9c06580cd0e8216bc2e1c0e1129516be0c2818702a6254c26482e505ce032c066874103ba07c449e84d7066a0e5c277810b09be255a066c185030e054c15d88f912be062c0e9894b03760dd41b88919128e01f406641bb8316061c3ab88b911221f042e1808b011a22dc41485131151032e1728185030e054c3b1895f05da062c17482f10376246403e85af12961114368888f0992135c1cb80cb028516be03e80e0837706140c3815312be132417282e70ec60aec47c818b05d2133417880ad043213c408582d912ae16bc06c88dd03761d3a3b1c185030e054c4af82ed05d20bc4172877103be252c03e89190ec6254c3a08375015e1114368855719bd02be0c5818510021d5c057883c8ec706140c3815312be077c274810b03b207c403e89190ee2252c17682e905e20b943b1844502c21b423b1c185030e054c4ab893d05da062c174894304a209143f48743015e20c2169c54905a51d46274810a8e9f137c49e44b984460ebc25c42378bee164a062c95b05da06140c382e5127e097c12b87eb10c608dc06287a48b8301e41af834c818b126c23b82bd053203122d7c5af0b8a17043a845af8e9e171c3b1459b8396016a2bac1cb0331030e061834081bb0ad406e450b856a0a542d780dd81ba1a3c142439b87fe1f4216ec10d07350a7e17985048243088c16e829f02410ae60c287f5030e0af415c80c10a16))) (q (ReplayFast.packedGroup 6 0x1574264817b05ca022c3c383a908e605fc38187050e921b5c1a384990f1603042a482e6811706140c481870eca1e3413684210aba05fc0c3818b030a1ca437e870303fe1d24055878f0a1a0d1c3c54041807e01fc2ae80890316061c3b487b9084209b4020872d0116023c3d9817f0dfa1c0c0ff8749068e1edc286876d015711d42c2408f830a061c3c2849b03161cb43b4826d084218540bd83a908e6220a045c185030e01043c2849b03161cb40448769007e1ee413684210c2a01fc2ae817b0876022c3d983a91105022e044843b030a061c02087850936062c3968769007e1ee4210861500fe15740bd808b0dfa1c140ff86d7075e1edc28685110eda1e642c4408b81121da401f87b904da108424f807e808302243b4803f0f7209b42108615031606140bd813108ee1cd4020876d0116112c221808f0fe2143437587f6811f0ea4046843f098e0d4a045c18503161cd403f87790aba02240c3817f0e061d241a387f70a1a143c05587f10efe023c48b404181121da401f87b904da108403f855d0b6d00fe03f87790aba02240c28187007e022c3b48105026211dc05880c100821db43fd85850e3213541fa87f308360f82082c08901161de42ae8185030e062405880c1020a06140c38785057a126c0c5872d0ed206243b687fb08ea1614389871b0e3e1d242de85a90b06147c1a387b709fa13ec091879281171de42ae8089031606140c38189026604dc3948765016203042e38499056e01043c7829703021c4c38d871f0e9216f42d485830a3e0d1c3c584fd09f6048c3be40418312061c082403f80fe1de404484c9031606140c382e500821dbc01f80e50c2e022c16d80c1056e058c3988223068e043437886e703fe057414b829102b61f3a0b1c61701121dbc2ae818b030a05ec09782950e72088c1a386f10dce06a40ff82650fd215dc11a88110b1105762ae817b030e06040d487cf04ca056e2bb87a2821b06140c380890ef202c40608789056a1dbc2ae817b050222b414185770f46099468d868d048d00fe020807f0ef216e401f40e5830a061c3e5812f101900fe0c281870112132417282db01821dbc0c581890a9213f427d806301ca043401f80430ea503960c281870f2a04bc3eb404180fe1de40448185030e02c40608041113616e40b14041830a1fd40c3808900fe1de405880c10942184415c818b0e9a06243b987b502f6088c1d783470dde1bc416a815b103614044458041083e03940ae86d682b700fc13480e502b606a20b1c18b0e9a06243b9854909fa13ec40d812380c600fc086c8f311de17dc47440b189920b9416d85990215022e2dc807f85da0ba426682f105ca01fc16c80b109be043411a855f0ada033404589790246094442a412381120a0c4b240cd81120a1444e408b81620ba4266807f05b2043411a856d0c26137c044818b030a05ec0c38189019a030409187b50ee61d3415c88550542058c40d85010396022c445804111e5058e110803f04d2107423d81b88117062c3a681870f6a08d428084fd032e222c44d81d5075a022c0f24123830a061c044807f05d2133416c80cd018222b409140cd85da134c17584e30199048e17684d305d6160c17484cd00fe0b6408682350c2602242648185030e0b940b182e70246030211ac089030a061c4024123856e02243b7818b030a05ec14b8235025e204420a87390e261c6c38f87490b7a0d1c25b880d024613f43eb42358112062c0c281870e621e2425085bd0e461c940ff87490ac20d1c23e87cb0fb613f42888198821b02c426f82e9099a01fc16c808909a613241768185030e0bc4172810d0f7604cc09b89790f1e0a5c23a855f0ac21e3438982eb0e3e160c0b182e70182126415b85bc821b02c426f82e9099a01fc16c808909a60bb417882e50eda157c3dc82eb021a25e411a84fd09f6066428882fc846b0ba426682d9197106ee1f482fe82c7152465c410d89c602240c281870ff60304066c59509b902c603f89e305d2133416c8089134a0a0c058851f0a921454066844b06b22712066c18b030e1ed43a6889f11360a84240858904460ebc327847e8163278c04489a505060ba426682d90992062c0c2818705ca0b9c06087fb0f6a1d3444f82a10902162438d871d0e9204341a3889b074a058c41385110ac501fe03f84c9028e0b942ac839c80ff02c44d281470112273c0dd897500fe08d424b8447019a271211ac3230469125e4e789df0112134c2648185030e26dc20783ff0f922264097880a80ff02c44e7814713be0bb426982eb011201fc27085490a061464199832306b223ac4db89c5002a0d2600f83ff053f01c4223888680ff02c44e7814713be022426482e505de275c2f184db00fe271403884970c3626dc1b8885880ff0d64355807e8377022405889a501de051c4ef82ed09a60bac29984db0376152428281b5039606f4475898d003a095c0d28677193207c430f823883770bb426982eb0a66136c26482e505de177c0dd81bd0a0a143c0cc41bb83e2125a058c2ed09a6051c17584c905ca02c41a4853309b61564285854905de177c14f850d0375142e26984c905da061417281890a1514ce26482e50739142e2828503037a0c8c25cc25f11450a7e287829e892f0bc417281dd03b201f410c443d83e207621cec5e3138e0bba1a4c2ed05d2) (q (ReplayFast.packedGroup 6 0xa221f5c85106ae0fac1a743d7860221441eb452d80ce14b22e1c2250b85171e67586508b8b0594051447d8cf21a2423e81a689fb1aa4360827488ef03c427e446580de1192055c617015505f6308817c83ff00dc0ff419780fa065a16ac4ed05a907a603b81e8864b020c23b428781020a1a142c4e505090996272832482c713bc132415f82c600c40af45c382ae0b3410c45bd842620ba2dbc43302ad06be10684ed035d081e10382f68b5f17bc2ed419789ce065a0f7c07703dd16a603e81dc8b43072c0cd402d805a004229ac535053516662a485028b0b17bc0fb851a8aff047c08c457986e207922a3c36b064d08ce35286a9193218d436682330d090a6e0128c7318d60c2c2a38132832f057c105829b032e076c14581c3109115de0f880e285530ffc15483c90d721b04635853b0d9a08ce11f8233033606d465542a987fe0aa4342456787fe1b3a0d8c4e7036103762a780dc879f13b41e745638cf21dea2b0c5f70b910a1e0fa828703b90ca60da83288abf111c64345578d8a1a122a3c1b50de914fe0fb835f0a3114d62a1852a8a670084036852d8c5e32b2290c257195914760fd882e8a27175428d450f89fe1472286c1f119510aae0fb82aa8a1701c40368b1e8a03137c53144fd888e1a4c14444d596f601bc56f44c7803628f210ec2e5099a0ba4147821c898307c40ce44b7888a12d6037864c8943111c5f9449f8922067224dc679034912661298118849b1bdc11b41ed83da093224bc06b1501121e037806b14dd11fe2a7847e89030a0c11e447f8b7215fa23ec23d03f609fc3b8444f80d229c2162c5b90b4106c622781bd033606c40cc42b9858a0bba0f7c7d303de0ae2236c01b11490e463ba846d05750e0e1c8838309b111ee1ba8c3087530ea411e4319888e1b0435a85e907ee0c641b58c8688ef118c1a644758bea14b2239c06914e911be1ba853e88db09fc37443538cf21a241a981a6846308c40d3428980e20a22234c07106e60c5c25a446586e61b0a221c28b03bd0c1e18385e88877084c3ba442192660cfa20fc023114a0dcc35a8d3a883b1ad4376413982b204e220dc36b0c7910562ff85e28807019c56843cf84a60b521e0c0670c610ebe106807e817331b405c43a9827a149434443a5804633c4185439d83f6068a1a9c23104790d1e011806d0c610c5e0118316864f33341e4431780da102218ac25700ad0c361ff830c85eb082c03f42e7888e01c410b42d5841a06ca168c3ff061d0b0e0b280fe8147028c31180a8857b094415680fe8573061c0c580a2856b056409d42a9995e0f22150c3710d650a760c4818701f907ce03b81f285330b3c1734295841a0a92149c4470a8d0a262238340850b00dc1938403062d0a0612286cc84eb0c3c40c83cc84e301dc0ad81f304ea050a136c44700e2325a134c6b5068109962068037062d091e2fa85ce846b06d4099423184fe07ec0ef41f383e60a22111c1fb0a810886141844919610876234803e83d307a410381da842f1af41e5418380de17f2055c1830155083e037888082fb05f440b41ff89ca0bd20f2c07110b1024600d809083c703c433d41d5863e0b0a0dcc06f0c89030627080c081630ec405841a986b20f3a04ac013012903b60768802832f00c4455418180461a9a0bfc32f08c905ee0f8886482c709c410b415f80fa211a0a4c1850291057603e884482b7155467241438aaa20ea09bc20d10ad04ce01281a2825f13b4301407f806a01fa091c07d1129048601b8142821b139418a410585a2083a072c3c10461038e0408812819b02141a640c18a921412058c3b305f9023e1f382fe811b0de41008654811711bc260846c81131b7433a407f89e209740d94059890e0b62020c2a90baa0b6201fc089031606140bd8187031201fc2ae8779007e01040668615011e02343fa87730e9a022c21080c1094202c414e829902be0a844138855113e15e42898897111a016443f40b18082061404687f5030e022403f87790116030415e803f019a06243b9826d0842062c3a686150aba05ec0588827043a214a058c041011a05ec04481850fea062c3a6808f03121dcc01f80cd0c2a09b40c3807f0ef2022c06082bd0842048444d84a10aba143c2888235111a12042c483a90eb90236047803f0082033403f855d01121dbc210826d011a16dc11a408d811201040bd803f019a023c14a876f04da062c0c2812f0e72061c03f87790116030415b80b101ca1854286850f0ffe1dfc046821d083a14840f140b18c2a02ae11183af01c5023e01f8041019a185403f87790aba02240c5818502f6061c0c487b50e621dac3c4842104da022c06084a1011e0a4c14b82910f361f3c3d185130af21efc3e286cb10fd023e0558185030e01043c4808900fe1de404580c109421ed415a803f019a06243b5826d0842062c39886150aba05ec058821d0446023c3cd80e5046a14440c087bf03fe0ea423e843e816318540bd8852815706140c3808900fe1de4020808b01821ed43c482b5007e03340c4876b04da108430a855d02f60a044568853011f061c0c587310f6a022410e82230f36143c072408b89920b94047404180fe1de404484c9030a061c17280410116171c060808f85ce1d4416d408b8112010409981850312061c09b8765007e1e3413684210c2a062c394807f0ef2) (ReplayFast.packedGroup 6 0x12a40bc43b789160edc157427d886209f417542a385460b0414e44b981e6326465d870d04760f2c2b785cc895f03cc0788b60857f08340ef84ed05aa0afc179442f81e603c45b242e98eee0384174816287c70f8c21744a387fe18e2250c0f11a6d100e0348402893b0de41008628893312bc207448989be2cda235c0150811119e14d86ac884f109c2cc438187020aba231c1b7002a015a21ac0f3047510562a6851687d72dec5c18445171d001e1f48006822f00bc0b9811684c70dd4131834287cf049c08b43df99961c5c1ed854687af155420a43d580fa01dc4f4438d89560bf41d882f08713154c1f38007800e0f521c3c30105fe0d443f043838aca04ca003c00707ad081e0038206869f001c3224325800e0faa158c007056106c600381b0863f001c1c14271800e09c20bdc00702f5081600382048627001c43242f7800e1f8a0eac00703a90bce003882a809b001c02641ff800e07fa178c0070ca50bb6003849c85d3001c41642e5800e1222157c00709b10a7600382f68447001c14e809b0312003c111429d863e0d5417e422389460d3a061c44501850876157850e842f01bc1b981bd8046199c40e41b987fe06e20c5c3f703131394189418786e634ea02ec00f00b90616020851682a308fc20641458b8e189a098c0230c6104862768d22815f13946914043897a012201fc6710349001e17282e9000e054401f828f0086074c10e81bd0992135c06d8571006a0e7c41b84b8800f051410e899d015e0bc447081bd132a007c021818b030e06242198007012e23fc07f801307b6085a057c145015e05444a180f1024102be0a280af024308744ce40af828a010c0c3818901e2250c231829d01fe0abc0218189030e03fc14e82ed05d20fd4128835910b902b66308025070d015e012862f0265010e0a28043112623fa021c14503160614021892102ba201c1c6404380ae10cc0a2899900d613240c5818509ae062405680af128602041c48121132a0e64011837305e60d0c08c81170d5a094c01a802918e631ac4be88e1034a0364021830a815f02b402b8433028a266403584c9030a135c2668189025a119c2358121132a0e641b980af13420bcc1a18119022e1ab4129803518d632b44be40af828a04844ca843305da0614172818905e6046408b803512fa097c19285ff09d2088a02bc1451332062c0c2818902a2250c02b897d006a057408b892107ee04c4090899d088e17a435d86af072e268410680af06d6157a1cbc3750abd04c60c48185028a015c4be84a104ba08742844057828a05444a189990992061426b8189033e201c4ca838d12420e641b9813101b2238401484cb022e094c1fb80568263062c0c281870e5e1cdc0988756871b13240c5818509ae01f432783df04260e5a178c33305e1010e0218726864b001c21983730686126435642f387ee0514090865085e3062c0c48654828b08740a24151830a061c0408150843b061c0c483e901fd058e1ac82fc828b0bb40c2818705d208740a284d3086a0e344c3829d04a213cc473816301ee24bc17982f100ca001c0a842f385da0514174829d04a2134c0b18189030e03fc17c82f301020e22179c2e9099a0c9416c885c85e30bb41748251004a062c0c382f105ca0bf428381b505e6344436980d90c9a166c314464d83f602040ed46298c5202ea2cdc37306b226fa283c4e30332144428344f383160624014859a886b13cc00784d3030a061c0b1814f02a209fc219843482c7138c67f8162886b10d41ed864d0f3d198e1b88420828b06240c3814489a7087418184d3099206140c4840f0a12046225cc4d309920bb40c282e5031212e2284c4d309920bb40c282e50312103c12f8035022d13ce21a83db0c9a13ca10ec21d01e60bb40c2818705ca062407f829d07b608fc279800f003200d401b802f0052260449288e30a120fdc08c825304be08e4341868918d632fc65683cb136610cc41b815102c5142607984c9031606140c384cd07921b0429d823b04fe00fc0a78433000e119c443809700262402279c0f3030a062408a811704a60fdc4e0440d8d8a08ea10ec9af037b201c20684f309a60bb40c382e903120a7407f83f505d6094419181bd0a11058e264821c80b70c8c0b140578316062402d805d036a0c6c02b440d807206140c4840d022d12f625e83dc893300940c2818918e631ac1878c6107ee126232ac02900b9183e1998834815f062c0c2860f015d0e262648185030e13341c481508ca311944ca464f83160614447464d847e0a72322c3ef07e6136231ec42d0d7d06ce27381b28c472bec57f837115f1132e0148114889b113461b844b16d91136223844516e910fe21f84cb089918862a484e10a0d187e03c80108c2f0b1c15f81de8937008424d83c180420f02158c2b105ee08ac30b461b87b6098230bc22d00b5185618d865a8c2703c431844838bde1de42ee84a70906119a10ac21504b50e86014812707410c561ff8314840f084410346038bfa2d345a28445168517f6680844b08922eea2efcbcd168e112c5de44a1806a0452148c29117f22d542258bea85230a44224844516a50a462508b5c84c71ab432b8658835b0a4413181ac891b152428c85150566123416c45db8aa60f9c1ea44a38906108c25184d887af0f5c17f45c9888a17222e8c5e919ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa0afcb430c3a11fc5b5805700be285c00f8b43002a0aa45be819907fe2d841df8a85049a2de42a481c30916070428b815f0539145e2f881f50a2d122e02b860d0c422b6418d80670bd909360cc83ff00ae017c50b801f09ce348c5bf824d04a600d40d981fb0e760de41058ad8849b06641ff865b07ea0c6c27b830d16fe0934352447f8072015a156c36305f50aa625781988467188431e80c0842b01f40ee405780ae21b41194057842a08cc50b82a909c633fc156805705fb130443581f109fe124202bc4f316d62d4c0cc8215095e0bf417f883509160d841f78a85055e004c23f81d500ae19e40fd853916f21dec2d28ad88a731814169447f846601940ee42ad846606d443542a9849e0fd423f409d824e33141fa8301128a0404156809c84672d0c10a81710c39085610a82a903322d4c5be8b61095e08cc0868b6a85532d0c10a826107ea187210ac19916fa2d4c10a8b61095e08cc2798b6a846708cc15486490d9114161bc820107050bb634586490bd9085650b8b4316a606dc00e819916fa2d840df867719321b341228b7b0cb60c6c18a832316d506ae27880508333197c329886d03322d4c2c8865283332ddc3298a1716fa151c5b085db16f605fc12b859d16d6007c00386e507a606ec2e084db042a10cc1768b7f094e06640da84ff037e14e433a867716f21c2c37b85f7035615820ccc19b0332092417585110a09194e5a186530c39199626d80068cbf22845bb4655863606ea2a3cb7702fe0fa4180836306c2151a329c38916ed187626f8b7a8b3b0ee45bb458d832e032c2d6858c8663097416a432d86620cb22b7c3510636198a249c61d1a6d05a61d8856e813b124c04e81688acb267c1fb865e8a7b00942b28caa89b32b841b98b7c890b137c5b24431803a0afa165c4b10595052e164814b086111c6276814c877b0d441ed834119ea34ba168c02305a108760f8821c85670e9c2004163877a058a11dc2830475016665980e10a320acc02c407980f20ba221fc4db0a790f961e983e9090a129469243d387d20f4a1b2c3e506c9040e15a8102865b0cb4157431f86c20cb417e428588e210fa04dc03701360a1418f416782ce1362165c59d059518a625380ca86bb0d743144033864600ca25ec06705cf0364173427d84fa0462115c22b0979194612b847c8c9f0ffc2f345cd80da29ba0f5c1eb0539171e03786308b4f0dcc05044c387fe13f2203c3e9070d0c462ed831107ee130a04fc09f080d09e613c804c8b4301d43324599803e009451045818e1e1732296c015002e27b2275c44708923052237c4eb1a450d16037820108dd031e06386da842b129410a85a1090a0d1468c44cf8c5632bc214449d84ba160201fc01d007d120e24184f688bf0084296402b899e00aa05cc01301710966037825885cf009424e426380de098a136c0f104d90afe07882e684e307a4138421d843a067214ac295057d10a60798238884b138421243e788be171a162c54f05890ede0bd80da872700a41f3419789c21662018c031032d00ce1c98032842b10a41db415f89da08520a4c15f02910aa607982a8875303bc1d444ad8b4e12b42d14203840607aa0e1c4e7038616ec282421d83320c0410e82fc8c9b007c3388132877f0d9c32140e7877e039a322c2cd058e0452160c5ef058112ae25584ad0a71152e26f8c2a8787137c5f74383804a0e0a167c2cf14110eee1dd854b01620cac1b083c28c7f137c5ec457b89be314a167c1b715fd0b0616782c10bb90ae625682b889ef15442f7857b09ba13dc32d45e18bc2129c2ee45a1890a12946814063866609842d081cb00c518e60788447096918461ba86b706bd109e1ac877703520c0417e83b3069d018e07c8062870b0a341eb403380661b521bdc3bf05f9075600f80130c6106fe12b81a482571394191850308560152074c38506f60d3c2a681d506010176093805c80c30ffc668402b80560cc441c812b01d206fc03042b7802a18fa0d6c611056e20540d64425884a109a052c351014918a61aa82ae8b5f15442d745c784ee13e2065c4e1019513263528cbb0d461abc26483cc87730fa402a403980720a8a178c3b905e117062ac80068997049c265459b86ce0c021ddc3bf07760bf22c8c03503610e3e0178c7487030e3c1c0456f89160aba279c03705450ca62718328861f0ffc1e440c981e60ffc2c8830f064e15a406444c3886611920e3c1c7033110b612b808c8847133c261438d933e0716644818280bf071402f435f80de213a05cc0670036036405c83dc869b05ac1fb811c84cb10b4175410d84ca098409f810d0846122c25580b1055d0b1627182c4817f0f6c1a8847681330d442e8405f89ce1c5401583330cfe017c1dd87e5017e026427942df86e62072151c66f01360c8c1c64277801e0fa41a682ff05f20c941e9426f8b821c5c252835f02c602c418084291a3e0aba128c26f04be0b7c1284227810207760f8886b03ba076c0ce8277044e0a8a2a6c2fd05fe0ec41a742bd820209bc15e4547880a0aba15ec2bd0201044e08981568a1f331453145098e1203fa283c0f100d2004c2cf422987a20c02075c22901d505e620c817889e708a407444d9851e0b040ed42db859e0b6a26bc3e50601134e26f8c08899b095c31d44c980160d0225ec27b053912a619782fe8863) (q (ReplayFast.packedGroup 6 0x8be0db82b70ac507d6653864a83b7137c61941c580fa084c0ed419980d6005c3af40538402098a028c4db19761762018c03109b6015c27384e309c213940298051038a2d6c5ab8b5116aa17c40cc8b5c838b015c01884db09ce138c27084e500a601440fa822f038a2e445c58b8516ce0dc40798445004a137c5c685db143a19fc29a800304d1071627281c50992168a0e2c22f09c22e045b18b8709be2e0c30e81c51432037c56d422f89c613945b98b7516da137c1178b70838b0dc410086590dba1b8435181c483eb138c0fa84df02162e320fac05709be13940fa810b0b450bce0db81be83eb042c5c14051967a2d2c5a28b41168e01441ff802518d21a9464c8cbb0dee2cfc12b80f30c161a120d5c2010cb1066626f8b5902170fd427b40538cca00c2028cb4d16962d145a085f1168d00c6028805f00a600c401a825d03560cc42be82f303ea066402b84df02162e0c1f58a1b171210bc00a84b48333153c0cc410b82162b7a0fac05100a609742be8035066206ac01881f485e7014c59f81710909082e0378375041107d620d83091421014e188803100a2015c02f820b05e612b41b2805303e90cb608d89c683eb015c5b98b91170a28740798445002a07d2029c035065a014c4e3432d80be0cb41de844d09ab01bc1b98023054911365718add0be22b6a1deca1516de11345b68ad7002a0ef2256c4ad05e6082c02b84df029a2dc42038ade895b0bcc10580571682101c568441b80ae2d143018a11168e2b441dec0f309690c4602880310072015c1798b3f16d22d9c5af8ad50b4e2d8c18884848237083408d882f05a621a441f4365969a2d2c5a08ad10b4e2d12179c1d900a100c6028887b04160bcc028875900ae348c02f8031065b137c5c68b83085e2dc456f8a1b07fe005410742f380a221ec1794309802603ec53f42f380ae2d2c59f8759168a03cc028805f142200c4568801b00de348c5a4803500722d041ff837301920c9c12983db05aa0c245a341998b720662152c3f50cb60c0418d83510841096e1b8832707b60c22105c03900a10826222875e83eb015c57084d900de008c3af412f825e13720ecc035041601f412d82a505e5057e1b5831b0b1904be2a48209041a0a64097869b03b207d414e405382be0b52028c05300a22cf40b8832c82b731ac63985ff004a32ac099825303f6056c20d8540848f09fc123428f84c20ef433f405180a2014c67f836502e2016c2568057090a03cc26f8b71004a0a3c02b84450a6a019463d84d4851f0dcc1b88adf171201f41474547891a0c021b2c05100a633fc02d8b41004a2d0459f80f300ae2d341e286030a8e0d9429a806500de0a3c568436586d60dcc1b2454796822cfc0798057168e0dc429a806500de31ec56845358d2a0d0c1ed86ad0b660bfa28bc35110e9014602980511142042c28b405180a22d12147c12304260a941698607051d1076404841c8143195c29a405380a62d6c59e80570a8e2d542eb8b5d09be2d643068b510142169c2f8836b15a616f45ab45d7967a137c6918b588a8f014c59e84df07122d62196c4df16b1014e196805316962e445b380570a8e2e1422280f30bae287408682610cfe2dcc1ed835107961aec357826900060d022ebcb67170a2e4422284f316e6175c2edc01501e621d4134c35106ce2a24035880904d1151e1c485d680a70cb402985470bb6015c30684c98c2a08be11784450cb60fd418d8333060228541a884c8845f111432d83f506360c041a88015036e007411784c987fe1324364422f96be03cc0df83670cf208bc541461596ea18541338a1e8c2b2da40db8615062918be17f81970c420fbc35045db80ae137c5c784f316e202842d385f106d62b7c2de8b888a8f014c2ed862f0a2e18f426f8547143518f60dd83e906020c6c00a81b7003a137c5b2836706c606fc2848679023e148c025462f87122db45b1861d04ce286230ec025036e00540df86790a46196c1fa830106360d8c1b3804b023e14222edc3230c1a06ec28b44ad89be2e3a029c32d0bb62d3402b8445095a2cfc3068b410b4e014c2f88ad104fe048c5a3460d8646196a256cb4d095a17c42798b40895b2d1c5a6854902562d0405085a7095904ae1908cb702561a822f8c3710141176e02b8b45071213740208a7f0bb601ac00e83e903760c0402a831b06a22d0421086630fbe12b21b2c5bd15a101061b3836503ee0aec020851a8bb728442a3c33303750cb619685471a46175e26f8b8c8b3b0d9c1264547865a015c2a38d230b3a168a2d6c6210d3e065a2d1c4df16e22d94217802507fe0efc543801700d60bb22cec10d064620d426f8b65085e286c543801d036e0054035862f037d151e2e08d230a2f137c5c1432d9696015c3ac8b45167e03cc12b8d23169213cc5a0802507fe03241df836b06e229fc5a3806b01960bb4321860100260d8c1b0834f14220cb417f4513832618ea02ec0fb00ba3312117c06b0c610176093822f00b912b65688b4706d616f2245cc61195607ec0da82d3018217d42d6858e88ff1c8433a42cb87ee074214cc54905310aa601085c68533175c2ea8cbd05a509360fb85130575057e106811b85a60b2c4174115822a1c0408d405782be164402b415f9686057c30e41c38a720706058839882bf057c06e8056833313c42d184ad0532) (ReplayFast.packedGroup 6 0xffc0c885e88287023409a80151402031e04683eb0cfe09841a883db08ee0ccc32d861c817f02fc339408d826a005400b800500020234063814313e605f60a3826914c9050e0468135002a005c199865b095a01dc0a1414b89be31720a1c4df0a1d031e0468135002a290c04680c681a30e3433c40c78666196c131408d826a005400b8005000204b40cf8143011a0dcc223817d134e034466883f7029620dc063854509be29a2063c373002e331403b809d03a20e4c5678251018d052e0008373088e269c00a814b028e299a0a5c017025a331403b8acd013a07441c98555159621c40a5824504fe178a068c0d1032a20dc5244195998a01dc41b8ab481a3291401480fb1561031e164814b018e0342046c3eb026a050c00a8401011a06541c88015002e0bac4f84195826a050c1f58401011a005c0ca8cc500ee0ada0cac13502860654200408d802a005c1f5808d0792051c52e43c987d600a407d81471589023600a800507fe095c0c8808d0792186c52c440187d604d400b801514820fac01480fb15590e4641b8a5c832b00141ff81910c360f220a1c143037a050c0ca839102690e9e103844305390e4600a8017138e0ad42ce89ee856b19fc05f826083231b0429d86b918d600040df81910d9909161228005000632843cf868907b6149415a894485d70014000826984ae0e420dec6ab017e01520a1c135002a005c1f58142832b04d400a801707d606f40be84f3032906f600a80170287050c355810d06ce27c20caca4f0c1e2aea0bec3970d5a31ac0ca877a82872adc3078a4a826b04b41f58269004a06f42858135163e2c2c077859f1932050c596855502fa271c594417d804a03bc40486a9125a24c41b8841d18d218943af8413074e110421c840082871a1412b864b04fe16f45954135828e05f407781bd04d20fac2858143183604d460b89c70aa2098a13dc37318e609ec16fc31b05bd04d61b9820106521ab41a18187026a0d4422a83a482fb09a41f581bd0286142c0be82170636142c01283dd06e6271c2a8827b89c20c0c31081970a9209ec175829b084614720bec02507ba31ac636859f1932083c1b9812d0b7e05f42188201182e095c3258c590aa211320bec20f042e104c01283dd18da202437186b506e6316c100841d06be02f429783a7087205f2226c4310402305c12b86850c9609fc2418c5888630fdc012846318c202f4129825702d621f4521432984020dcc6398c6b0cae179c2c58cac82b71aa435a81828287142c0128c0d01de167c1ee8c9918d610c4624855509c6137c623844d188a050c194815a886303bc12b85210c9631142a28c46837b09a40de83eb028e10c40388025088e10bc15f83db09be13dc59b44318862051c59244319612009412b80f1072211cc40486a90d82122a0dec3eb04d20d142184143863606f42f6836b07ee1c1c27d81428863042c0a3843088bf137c626444d89c60d1c370802500da0f741bc82010a6619a414d825307ee150c23a85aa886303c418b86c10d520d1c34484310bb6117c2bd86f90cf2113222fc48b182510c6078802500da0f7463683170d520de4100822f0a6619a416880bd14ba094c1fb816b10f90d16078844708d102861bc820101410bce26f8c4684d30bcc134819f08620d1407a443189be30cc1b3858485e70bcc13483eb08be194422f83670c1e0c0450183db0861117e31e8b12882b0afc1ed830106a209b2118c25704621a12179c26907d603c403680210c261a2417986150bb10d160fb82bb0eea20cc14c85d5082a0862179c06d0042184c1b385d70b660c0215bc837158909a617982b7162a02bc13442b785e60fac239812d0042182c11182b715922abc12b80ef0c7618c429982450d12196456342b787d602bc111810d0646139409585430a920adc1a28c1718b6117c53043458be60d1215bcc0d18920adc622460b8216076a179c3eb08e60bcc3058a730ca229d2305c0f10042184c20486890d6a182c30a86528cb31544241846f04fe2ac43428acc8ca70084309868901e21762305c021156e0e5c55d8837157e0afc1ed84f7157a0a0455542f387d60bcc305863d0ca3139419187d50032185231ec0af0c3b137c591460b85e6042c26f8b1885e70fac239802105e6182c30ac2bf07b60152305c0f107821a242ec460789be30422ecc10d09ca02bc0a3812b0a92176411785db981e313c1408c4c8bb3290452d828114b90bce2ec80f100420f0433c8147057e0f6c13084f709be302461f82f314a1176607883c10baf1a24078812d028e30b460182810d0a30ac13f85bd8aa2120a2d9c3db057d08ae310822b032d11ce038806d08e5168e0578ac28a9b0cbc2a644d1828e2b2218ec31d09a219b22c6c0f3167d09d613a86508afb003c151456380d201b45364535828e2eaa13accbf133e0ffc13a44ef80262a6226cc147176d13260b5839314510f1e01089fc820703c41ed83c7020504660b58118895b137c56344a1933e32fc245445d88ba156466f445f81de06dc22f449b89be27da245c6c9090b1924187445f84ae126a226c257091510be1ff84a0844713bc67f40e980aa03a4111441b803a280a1f5c085084d0ef627184e118750d9600c80da8663021417443118c62194215bc0ef056d0c2626f8c38856f095c22f426989be2caa131c4df1831))) (q (ReplayFast.packedGroup 6 0x91651e8013155108e650980131501088e54d8013145d07fe141844b0751066e124819a83eb01ac53641cd86ea080423f8520833f05ec151412f89ce04ba0c9c65b0c5d01661ac805880eb01d42e2412b89ca04aa0c8c355060105f61ab84d6809b0634026417980de18420b6c25302ab0a0c2f5874a82970c8c17886aa828701c407882b6822728a40098a92821306b42c740cf80fa077a063c015082902f61468030814b0dc405286ec815b01ac0ca409181e60bb2046c4df021630aa028c9c70532048a026c5a507d60234018804d02ca01d420c883506ce033a026c04d00a2005400b89e904c20fd426f8a78809b014404883eb011a00c402680ad002a005c0028003000202f408980c702f902f605e81130472134205ec113158102b63ce8015002e02b41b980bd0102051c008802913f102f6168899f044502b600b85bf1212241439f814703f62b14002819104ae0ffc1cd830f079a02b41b68377082e0a12026c051002a013405e84f30b82293205ec017021a183c2e08ab8809b014400a801707d60234018804d017a13cc0a38a52817b043420c8147157d01360488051002a005c00283eb011a00c40c8804d09e627bc146873f02aa038a026c4190e7e01340714051817a024402880f309be17040858b2a80a3042405e809107d6023401880510296044c0a1414b829600940ca806b02261e7453b414b82262c7a028c3eb011a00c4028814b02da01ac0a3879d14f505b601286310cf205e40a382b91419052e012825707fe0654035816d036e064c0a5861b099d05b6655853d0cf20ce4363414b8f3a27a2028c28d0e7e051c0fd8b2504ae0ffc63084df0cee2c8c0288d22821302f404883eb011a00c408480f309e6052a084c0bd01220fac04680310212052c0ff810d09ca281c69181b7165609e40b681f48297044c58a410987d6024405e814b011a00c4084819f09ca33fc6918488833f051c58d410982da065403582b1021105b600c88248213095c0d386f30cf219dc13f8cbf19320a04366823f02120734539414b962604340578147140a2c8c592801d036e07d2067c32b06d102f60a5802101220fac0468031017a05b400580cf033e0dcc0a385c109be0a9462e40cf8b06033c11cc2b106e6095c0108c61097619e40b58c8901020a343308156819f1704146873f09be033c623416d87d602340188091029602f4010816d033e171c107867907ee0f640a3808105723314532419f87d60234018819f028e09ec624416d8042095c0b685c70cf208e20b6c25702da08e61588c6082db095c33c8677078232643258239047e17045608245188d02f601080f305860bbc0378373042e171c10783dd0cf20fe41fd8c6d0562008423181a7017a02ec12a816d075a0c72177c14701020bbc6628a5c85df1cfc0fd846300ce1e7456242c381e61284111c257004219e4161414b844602441f5808d00620bbc17c839103fe139467f8d2302950e4617c8113028e30d217cc4f30b060a3439f8113019e076a177c02107d6023401880f3055219e417782f9021a139426f82b919fe348c53442f980de008420486b5055219e426f82b9028e294c61f867f1a460d4412883bc85df0084177424587ea1fba111c3eb011a00c404882f900ce002c03282230b82004401b8c26844700841f58391048a13941118d230af50e4617786790cee32fc64c86cd05021a1411f827f072204242d1439182122ada17cc2f90b8213cc61342f9804203cc31886890cf20bbc2ec824485df095c161c1a7056307ec39f427999fe2cb20e6c0af14f105560aa85a1021210cc16683cb04f20f6c16141098fde04240aa40fd82d616da026c12700520e8432281cd0562013407e42b9836e0e7439f427b88c2327c1c6424d89be291a0bcc0811989031e146873f02aa168422d82cd02f1024604883eb011a00c4063824d028e0c0c2a48081051a1cfc071828703f60844115831b05de0ae406581e10a9201bc1b983a504f605ac35681570866174c651833c849b051c12642ef89ee17bc17c851485730ecc1cc845b09662132126c3eb011a00c404880c70a921384126846f025509362708d2309a5031e063814709be053c58741e189be2c3a063c1e105de051c0638c1708c20f6415c824c818f067c063838d81020a3439f85c301c5031e219846106be031c60d42ef828e0bbc0a7824c85df053c26f8c2301020ffc6628505058306dc523414f8bde1544146873f0bc217740a782ee85731de415c85ae849b137c60f41e18216137c2798c08829f1544160409187d602340188091022711841ec8081051a044c008409187d62c2412683eb011a00c4606873f012208440fd80e30f3a0a1c41b822b18260c6c36486a90c6a04cc0da81b707422902048c73f01c608940f081fb051a0204181819f043221bc16382cd029e05940ac8aad0122132c520416f85a620bc0b7860107620e62126c3eb09e6300a09fc3670eea07dc12684dd0a62146205fc0bf027d0ca61b8855e85d70dc43af42c98812056a15bc4090d6a157a128c3751a7509160a38c2c811b170404641f584ae07d40df41bd8c6a14ec118419587ba31ac12b8513037d04d6356835e818f0ca4356408d826a005c00a808d018e29dc3078a068287051c59640c7811a04d400a83eb0286031c50281bd140606540a38a0c832b) (q (ReplayFast.packedGroup 6 0x2e6c03f80eb9796051c5de806f06e6096c5e6407f804603cc32781bd0d5100ae0158ba7005601fc1f58ba50b4a2b9c075853506e20ffc0f28465006210cc1c640eb87d62e9401a80eb10f62eaa075c37103ca0286412803080ff2e9c07583eb00fe2eb45c98ba5088a0dc40508065010201f420c825b15cd028663d8ae706be1ab427180a081d70fac075407f87d603ac5d68ba505ea01fc2228ae703f6008c232839b04b103ae5d68bab0be22e9204bc013152100ae1f5802b028e169404b80eb17922eec5768023022a020403b80310c062a4c07782830a6e11a40e8862d07ee132208acaed198a28a40928b99040204540538a92822b01bc01183b081d70c0c02780eb010200c4301808b026a045415a84e304c22f0c5cb8aeb07b6028435c83a2822b0204007825d00fe049c08a4135810200c403b80f3012e0f240a282831122075c03f8134828b2f0c51781d1153503ae0798cc5028a029e1b3883503ee1dd407580a6828b33141e48097024a051409ac4e304320f2404b8275044a27f409a8a26844b025c0098285044a2baa142c06701420f7213acb971442089622281d084332a445368a8b026b1114050813483a301ac009875e83571ddc0d4805902c60e7a0a2ca2f15ea2a6c5d0820101a3019c0a2409786e20de4575402b812e0fac0158219006203bc0d58bc717322eec03881d100fa2bb4068852083a3009466281bd046228a435486b5075a060c57641ab81de0a14032807d00ee074413a83cd07fe06ac112428581de33142cc828517820dc4223832902861ac41fc8cbb071e0f2c11b8af2850b0ffc63d8579044b2bac2168b9684330fac10c8bc717322eec07b825706e20e345768cad086601bc2c3421981c61cfc112828d010203cc1428bc1198a03dc516838d04322bcc21982cd096a16841fc428581e6020466280f70b320e3421984a300c20dc412a402b87d61ec4018802b177600d41b8801100fa01dc5768a93050a004c02f8a28850b008c03880ef0dfe17ec20f402b87d61ec401880ef024a019403e807703a200ac1ff827597820ad41fc402b80620744000830303562bac548837900260c9c51383db013a049c15e802a83a30be41ff841d0af22baa0aec02504e9025e04b80ef07d617f41508285003200d4017815d03a201c45e04285854217f4077831d0006004403e828503a3128c0e842a197922f1c1508bba863b0c74011801f0732037c0e88af2863b0044032807d01220be65798345178105ce01a80da819b11241418566812f025c0008003000a0334018808101ee004401a815d17922f1c0b98b9882bb0574142cbcf17822bcc1b8825b8d2a08de1ed838682bb0ffc0e8825b17860be45cb40cd812e000406d80cd168a2d2c01a82751679033606d803506060c7407b80cd04920fe40ae8bc901122e62066c0f706b61c5c06680b110f10576002800300020fe41ff827514420bb45454097812e00c40408cc50732007c3d8808102ba2f2411b8bc682bb020466280f302ba2f3c5168bc106e2111425a8cd1050a2bca0aec081198a05741c7809103a201bc5e182ef81122e5a048c3ff01210576079808102ba31ec1ff82ef03a3074457542ef841e019c548415d81e605745e78bc106e208220aec0f308121aa41d282f10721025e1b28085012e2f245e38b4502ba0db411bcb9918f605ce0448aec82bb2f1c5e4808502ba2e640448257037a2bb437d8285046d057618e80350c3e2a4c177806715da18dc0b9837f02b90bbe5e48bc7010a102437187110eee03841b5843305dd025e0428423012e2d2c13a81251679025e0428125063a31ec04b843104ea2bcc0338a9884eb03cc042827488632b940338a8a82bb03b40ae442381e60214204863109fa0fdc1ff8b4b08461ec45cf4423863a28b423e82530cfa2bcc03c83790402051454c41ab888e320a044c521011206aa20ec02306f219a21ccca29073228ba20cc0f10b19105e00984148803008c1d943fb974a0f6451141d18be22bd2015c02b099612640e843f989de28b212dc3ff04b50f8e0f28030814b102435486b501490f6600f83b2879f0fa409389451a4e14221e6c023004a2b921e4c023003e27f21dec55919f50ece1f483010ade0bfa1a6c2530699051600981448763036405d8ceb18da1a8c3568182875b004c1c78a92836707ec0d943a586e203cc1ff81e50062096c011801f01ee27f21cec55119f50e6e1fb816b09390e6651385f114590e4607b8aea86f70ffc1ac864286ef1af41d1436d81de03cc5a2803509f10bb600f801305d90da61ff82ec86bb0d6443a4339880a0f4a18ec08319890c3e00f842e85f300941bc82010e7506ae1bc81aa85e30de4168409781060d6c0b2809706f60da2177c5f70a5215842a185e519650b6e1ac869c83d7081c0f542cb869614241f1835c85870de403686fe831703cc20486c10d6a1aac02a835107b618ac0c5833e85730fd42cd42b780de006c249875e8563006c2e340fd80d6006c05c80fd0ebd0a662908cef04a10a161fb8116846318c433c8689046109ce037806b14ed097e12982ca84370f3c11e41ad843606b20ffc07103fd045e03e81170cfa09cc30b825e847703bc11d4281905e0b6c065418b86d6062a13dc0ef050609e6010855684ab2bec0268aea8493092400a801713d109264fe801314d9) (ReplayFast.packedGroup 6 0x1fc59240ab850603bc0118131062e167c34486c10d6a131411d823d19420524120824304a60b540558c4d027a0e2462240ab80460f7463681310dc206cc055408f81de00e41f5812f02b2023c593859f1932058c59783b3166a0b5423882530c962ce20b1c0ef08121ad41948447166a10bc1d78b3a82b304bc1f580390b8205641ce861d02c620dc26f8a0b16560d2459b416394122ca400f829f07fe21ec5994159873a054e077861d09be282c595801f011904be1f58039025e054c0ac83e907120e1c10c415981de0c5c354802302b2196c1fa831b06020d4420f8c5118961d441868c5682b3137c62a834518bd054e077802305860c6c0dd802301de0b0c18d865b09be29ac62a863918bd04be2e0803902a60e7426f80ef02b20d140978c5882b3008c6268c47106e0da46294153807203bc18b86b50d52008c161831b037621ec26f831b0cb6060c62982f1188d05261b9874a8157008c1bc852b0a5e02ec2fc80aa8127029c239408f8046007c507408d80e2111c175403980be00e202cc077052900e63d88035007201641988baf011a2ee45a0844b17460a0c0778a250d2e2ba407d8a8f03a2004c1ba82b1011e1a2410d40758866006c006864707ba31b406c80d1016e0cdc0b5809302b2054a02cc03900b20b2c03a4137863608aa088c03505aa06bc106838907d20af40888cfb05fe0c041f284ff087d01d601c8059180a01d43d88274820f1b0435a810680eb00e402c808d0292017c6018c05160e302c51f8015026e02045af808b00e904de222806f003612dc158875f180e1c3c1b5820d026e091c0ef41498072016404684df02c6302203ac449160e28fc00d84b70286301c1b58149041a1f1c2d8821f0b69016601c805900ea045626f8389163101d602f80748147131464c82fa80eb00e402c8b15011a2c740518b13088a137c58c83f500ea0c04539835100d60d0435884c5193232ec01a8166814700e402c808d09be058c58c405980be0162050c3891855016602c80a10146016401c808d09be063c03782030036005420486b5022a137c450800707d20c0408d835104a230e2101c11514a1063e08a8c2a8147016405180a1806a03bc05041079a5e05041a040db904a0272051c05f00b200e4046830709be028c053806f04ee036c101801b05621c3c083818f1865041e20486b50d82111442d8d2f0ebe0d04208836b08f204dc1f085f5020e17242e7871d052e1622101ca51031f05c419640db80de063c00d84090d6a080c06d8c330a2e34ea101c06f0036102435a8445096e0d0428b8c38831f01bc5268a4f088a0dd41af875f0d6200642628c991976059e09e80a08147137c5258c2b014e005432d8875156e0c6c1a88043031e12fa03ac077040607dc15d807502ce028a183cc2f14aa01bc00a801b08121ad426f8c4109ce21d426e80dd06a2046c1288c3c832301b4313865d08920c1c0818d3680b3021401c808d00b2058e0b8808509ce137408d81a90eee0e7c0c8832b02c615cc281405980b206a43bb81630a920e7a183c06d06ed0bee65d813d81e60a0c22480b3027a08f217cc3f704410bd607984b68087006c021413d869a04f2021c06701b2010a046c08d00720bd41de8bb085eb00e40b9805f175e2ba401a8a2501f620945478b41002618e40978bb2812f025c51342ef84a230c206dc47b1629023601c808d0b82017c01a80fb104a036c13b8ab914e627bc0188ab709be18e455e81211575023601c82ef006a036c04642ef806a170426f82ef02162c62177c335104a00c4305805f002e139c6918a510c7204bc61c42cb89be0e24604408f811e2eca15ac02b09da1d62150c07b19090a1600b801513e109de00b801513dd09d607880f316bd097600b801513e508a600a801f0829089626f8c408433137c62a41f580e2322465f8613060e1d2a0f2c4eb18260c3c52041d787da0bea0d5c3750042050a09dc13b078d05f61188bb6828b09a45db413b8036007457240d18036034209ac171176d00ae01585c1011f023c1f58bbd026a051409d8aee828b037c5158013071e2a5209ac08f026a2bbc1f58bbd0277101c0154135811e2ea45e683eb177a00ac03e8c771456007c07b8b470bbe01c414180ef0b3e131464c813b0476056411f8c9c822b139c0a640a580d6198a047c02b0b82023c01580a50002000c1d940a580562284047802b0b4a02945e18ba517822bac0448b97006a0044040807701d72a4400983cf144d02960158303010a03aa047c08f0b8200aa047c08f114200aa047c08f06e20cd40158115014a00c4038840115ce2bcc3598af4814b04d41e680a500160eca052c135010202940938cc5014d02961e680a4826b02043f283c907661cf4093c06f03e9045619a802b00fa03dc018876100e20dc419a8cc507f61664077875f08962f3c1188ba0811f00ac450808f022a2e945e18bc101de00c404080f700222bac01a82ee824b02141f4801102fa09dc11484530e2e0b2a047c02b022a2e945e18bc10bee1694575802301122e5c3d8803105060d1c16186890e1e0c6c11d85cb011e15b45df411580560c0c042857101d70b6c0d540cd8ac6100c53f407f81e60332015c02b07d62ef45e28ba901e61694577802306e601fc04080ea80ff01fc57740eb968e111c4d380ea80ff2ef45d480f3024a)))) (q (q (ReplayFast.packedGroup 6 0x28b2024c0f302be0fe2023c02300562a445e08067032602441998096808b2a5c0a08a98801b0fdc1298023001a19043138ceb01b201141828049008e068408f8119016d011612980670026003432080d901a202e40d0816b0afe011201cc03900be00aa04ac07706ce0aec0fb83010152146c24782a705b100e608d803901e600ac001805901d613a426e8095172e04bc548806702b200a404b4159804604c433c815506d6032c417859503f608d4060415587ba152427481550dfd025601584e909ba046c079800300de054c097809517421524037837309d2008c10b83dd02ab0c6c14d819703f6165416940958052088a01cc02b00b203ac2748583177600ac26e803900b22a4c08d8bc912d625bc04a805d02a90256015854901de2d140408287070e056c66283f3091a149c51482d906a202520aac06f06e6008c10b820f08121d7c24a84130d6a10dc159818680bb044c014c31f066600a402e40eb81d600aa0a0c2570191046e08d800302aa0504015415580b22e9a0a0cb930282017c5d24141975a00ac274837300de11141a186ad0a920a6c0fd83870a7220bc1f78169091904961aa835702430d3c25482ae823700ac02c80eb8ab6271a055cbad0b4e2eaa02cc5c107720334450805907722ee45d78003172a2edc1dc8ba307d21b9417f859b06c20d8c54780eb01de2d040bf80aa81d7095c0378021011e2d040408231016b004c1998a24811f0084141815503fe02d4379405980b2117404740cd87ce0492047c02b00b20b6c02fc3590a8d016602c80030056058402f8023080e2e5c5e18bc104ae0e241f486e505fe166c1b0836306362a4404780670102209406680050052289c06c803f02fe06d415780c1046605d4202827c819b08c46628096811f2a44033803101d609ea02cc559006900e62a482bb03ee0aac0c24035938e00aa001c00300b2023c01c8ae7006a017e2038ba4806b01640018ba7006a00e4001805915ce008c015814102422e94018841906e6111c03083af1755016601a805f019a046c00180390056016412440cd806a017c001811b02ce2bb408d800313fa00e4047802b00b2048453680cd006203bc0b181d515ea1a240ac416780be000c01c83c90006046c0478aeb007200ac02c8121019a00c4223842f075e2bca047c08f000600e40a0802a811b008c046411b80be046a0a9c37304b5046e0018167007200ac67c815302c2046a0b3c15302c700e400182b482bf0dcc011816282a7054c01c8003005600d402c41538072000c01581530226057c0b3809702de004c0b68a9a82df00ac517816d8b4e0ebc1fc41678072000c015835910ea151a0afc1530072008c0af80390006025c1b98005004600ac41b83f902c70ffc11b832682bf00e4001802b06f620dc1fc41538072000c0158153066a057c0b18a291526059c0778031006a04820b3c03906e60cd4001802b060603440fd882f05a612c40e0416380720dcc03783350046000c015830301e60f74639864f04122a6c5178bcf01a207ec0e1882e82bf00e40a98335000600ac0af80ef109600c20afc03902a60dcc19a800300560c0c0af8a29152603440fd816e82bf054c01c800300560cd442583450061054e01c800302a60cc45e18bbb1522289c079806703aa1a24079803502b300e4001802b02420b5401882530901054e01c8023000600ac1988bbb1522019c04888371781052627b83db064d037620486a902621be406e4141810a0a52001c05f0005020e04182e8825f0d9c2a3412181020a5203fc6a90d8201fa04acc9101290386041877706b203840d4837d08a20abc19781d6822301bc152410387fe0efa06ec02307fe0b440af830c81570abc22b833880071ec4001408d80de0dcc10440038006023429682b90006023400a824c81270dcc152408d811a05cc018408d800600e4046809301562c2406e8389161503760388a01003e111c21780dd162102ae049803900060b6c0428a01003e2c2c07880dd16220ffc26183df089e1022049c00303c10236001803907d602341c4809301e213546064093862e1ad40498149073a0d1460e409380da0c0c606809310e604843a881e48127303418b86a905a205c4609408d87d60234001809309be044460f40938072008c03683b30006181a046c003011a03c4131408d8006098c01c8003062e023404983af0d6a00e4607814910f63082049c06d062e1aa436080930d6a008c6098373088e0afc0a0833c8127008c03f408d80460234303408f801e0ba203fc4850619000e01a803900fe005c00a8003011e28241ea8294811f00e403f800307d600c400a8017000a023c07d85c113e227d44fd837302da0b52047c015002e0014000801100ee09744f889f5088e0dcc16a89a704a627e40aa883713f5000e1f58003014e0922001c379002a005c0018001002201dc4f882a5093501fe03f83eb006101fe03f809300fe0194213407f81de00e4047828307d602ac03f810300720e2409786890c62007c0888a08825f08f4650825305aa2cc2081c12f003e040a097c28301de28245038a0505aa07d4129879082070a0c077859f098a326411d823d047e094c16a8b2116520afc081829e80ff02ac26f807f07122c8c1ec8a0a80ff054c097801f140e01fc0b88a0c825f0fd418083510cb60c6c3318b1f02e2) (q (ReplayFast.packedGroup 6 0x2da071c0a10cb60cac1fa826100aa02d402d80b1014e04840108277016f038420a8031050e081c12581290201028605a80a1016e0bca070c82f09620b4a05bc0e10142271c27085a50ab6016c1dd8549025e151c090827306a2181429c80b70195038605089c7016a156c07181da8143271c05a855b0142271c071854b0052169401289c700b60eec2a4812f02420164302853901960dac25284b301c200c4257847302a902864e3855b0142138402d83bb0a9204843028539019607ec1b584a509660a6c07086ad0abe00c2071c05507de0fcc1c081890816165c0a5826a8143271c05a855b09e61694014802100b60eec2a4812f024209dc3028539082a032c01884a509660382010c02101410386040828702ae0b6465e40d189e60892014c5a50051030e03583ff0185032661887df165102f66218c3d163a0a6460540bb9566027c53c40b9836e0c5205bc1fb06d6119c19f40a38146141a05ac5a5000902c6109805b105e0b4c1ca80b10a9a0b92059c56d0b0102ae03581d48143009420d409f80de03cc0a940638cfe15d404f8062812f0ee408a408f8772028203cc06d04f500d601a82ce80bf097408940438026010a02cc285012d01062a98040808f0764001403d801a2e6201cc1c9033500d60c68002801b1d840014005800a003457680390ab200d201cc039000a00345768553006b0ee401a8ae88073001401c8005001a2bb41dc8ae90056000c1e680950dca0fa40b08007024e0d4417f84db063610841b585490502032c25584a707a50036002800d007a2ba40158545000a00f4574802b0a3e000c57283cd15e200341f582550b7e247441b8af307fe2b9c07982570942032433c86890df20dbc65581a7085208f40d68592807b0034002800315ca0fac12a803d003204ec41280bf15a100f60018005001a0fac12a8079024e2b9c08682490315003601e800515ea00340158003079a0014572865b0ea20c6c57983ff0d921a943548cbb01662b440408ae701e606f201ec00515d21834006c005001a00e61f58aea801b0034001800509e62ba41e6802b15ea11145788ae5012a29b457380f300c227f412481d103aa20241b5870f0d82032c69785f50ad61722006c095024d001602c800d000a13cc5d84005801a000c00284f3172900160068039000a042c5dc803d1766011c02f808f175d017e5dc8ba3039a04d2023cba301e600841058baf00be2a3c0b88144807b2ee45d1803d175e011c047c8750cb60d6c05a8a8e808f00f45d780f3008e2a3c02fc02100ce0c4409a403d81e61114037802110ea1d441a88bb70682095c6448353011e02045a040398c1a0016010800d07d613cc5d7806f00be2ecc1008375015600145a08447072e186412c86ad07ee05ac6368c6b072600f2002c00d09e600e402f8bb3174602ac00283eb175e000c0108081071a10cc1af86b5037a1362055c4f3001a017c01c83eb175e2ecc1ba806f0042000c0d58b41071a2e8c21980f30ebd017e00684f3004200e40558ba3000a20dc5db826900be2a3a055c00d09e62e8c006803907d613cc5d780f305521be433c851f00de2ed44b385bf004202ac5a082bf053e20dc5db827904ae13341fe81bf034e15a40fe81088157020441b817c815300dc07d4079821a029a030c445051d00e6279803880b70d8c1f98300807300345d18039001a01bc010805a807b02ec3bd803d1449016e5dc809501e62a3c02d840900bf004c0148a2480b711140834049850612e201cc3eb001a2ebc02c80f500b6156a006c059000600e40068b99174e008c0248bbb06e60442024c02b009203bc0708b44809302140158751178e095c011847d133e196c18d830b06d61c5c54983c1198a044a006c003001a2e4c024837300be003401c8023000603cc0308b9f07fe0522030c03900be012401585ff01e60dcc01184f707b60184193405f801a000c5d08049000600342d38b9f02e200e2024c00d00062e4c001800d007201245cf8b97004603cc1ff800307be2a2c21883690026099c51040498ea200aa006c03900b20034024805e80c30fdc162405f80be02ac02f8bad00de0dcc015844506861ab42dc8c7305be065a02fc0f302e2017c037837304b62f3a02fc0f306e60cd4011864f04ae01844cf83530102180a02ec06f02a5003600680390093154401a40478a9214fa006c03902e200345d28bab007201e45468067010a011c1b581d30696012420c8459024901261ff82ed04ce288a023c02b00f22a341ff8039198a21d432d81251446039c192838b01b21d52006c03902e2008c079800d17862f041ff8257044200c404081bd00fd003601c807902ba02140798a9900ce008c32d8cc506360fe451685ed026200341a940458866111c05e83d6807300e4022805900062e641f58bbb00562e9c0a38bc704ae0dcc09f80470062017407782170636064a023c0e30e7e0a1c0fd8211026e1a1a022c003008a2e4c001804501e6011c5cf804902be2e5a024c02306f5011e0158837007101160228039027e00aa022c03907d601145d2802b106e2eac037837300720fac01183ff0c9e1a8c3528ceb197617a401880e30e7e2a340fd8383017606d406c83a1144501160158039027e00ac01c883707d6011c014802306e6011403780f307d601240a1866900620ffc146808101fa) (ReplayFast.packedGroup 6 0x2f4a053c2610666065c21585ac814b006c57c405f80be03bc0798b5480bf2d3c0788bd4808f017c05284f1031a011a052c4f3012d028600a846c812f018402f83eb02e20f0a030c05f028e017c03084df02e22fea030c05f09be025c030817117c9025e0b88c0080c30dc426f8097088a05c404a8aa500d60664030801f1471025e450817117ed017e0c6800d012e0fac050810d14622f5c5e9805f17ba137c0578bd880bf00541dc8bd5096e2bdc26f805f17b102860c6800d012e2f441f58bd317ae0284085863e814306340068bdb17ba17c45ea84070b4a2bda04bc4f3012d027e034813c812f0fac0c6800d09be025c5f88be717fe0fd41c385a51605025e26f83eb031a003404b8bdf17c62f941c483f505722f84047826104ee28cc17a85a515f1025e26f83eb031a003404b8bed17f60e2443a810b05722fd41a88bfd01862a8a04bc4df07d60634006809717de0e241fa865b05722fac130831b153e0ffc14288410bda019c0328c7b15f5025e26f83eb031a00342d283710136025c037802302be0a945fb409b8712101c580409796020dc404b8afd029e0f8a04bcb050be22bf2047cbe509ee2fa2044c4c7160901e603c8ad300ce2a0203cc0690b99017e04d832307e20ab202dc4df000901562a484e1084a12ac20740538aa6271a026c37106521ab43588c7319760c2c3248292809703c41b440258396009201fc10501ca034a01ac549093d00a60fc80d50a921242012c62104ca0302010c0f30795007600e85c10042007402680b480430edc00e805303da00740f78021009600a401c814700c6009401a829d180a300c5838a3f15560a2c0098055035600fc6034055844e2d7a01ac12b0d560a8c2888312804313cc01a801d005200e40f6802500a60a740318021076e0a2c11384c110d610f411f81b503f6081c06281a306a219e433b82d71912326402a8c2705de2c5202ac6cd086a30b458d8b7302f230ea014c029003a013402a4029842a00a202ac02b00a200a2029c1ed00720094102829d0516033a025c55107ea196c36c824f0dbd01061c3855f07b61ac465d8292807f081c21e4035828e0072014c01d009a00140f68039004a0a741458029063605ec435843d036a07ec16682c7026604742b2867880530074026800503da00e4012829d05160bfc260817b087a03e4322401d803a0fa401482ff07120bf2014c5a5003a0fa41808351114209840038389077200140108041005200d426f803f017a025c61c8c3f039a302201fc3e906020d440dd831b0712101c53c80a5166100d60dd832b00b6048400384db07d20c041dc854909560f4c1e88628805300741dc80cd000a22841c480290432137c0478b23182202246294029803a06ec195805b02420ee4066800507d20c041c4840507a60f4425380cb08bd007600e850d003a07b401c8025053a21ac02d84c102f607c41dd8491024213fc27a82ff09ba03e42ad8177075500960f381c6803b0fac01a8029004a02d400e8c45181a312c1fa817100aa312461380890b4a2c7a00ec3f504c2183401f865b06360fd42d281710096014c00e859b00b2017c0db80e3062a0804592405f940a022452e4053817230ba025ca4118062c2460981b707fe141201fc3f50c1a09846148c0f0cb60c6c52c81b7062a05c4627403580520fd41308025016a00a401a887506a2196c18d85a5007e13cc010804b0cc60ae4139404b90ea0d446028b15053205c461a403f90ea0d4432d831b09e6032201ac3f504c221d41a8865b0636169401a803f088a13cc010804b00a60dc41858c7d0675014e01083f514062c1c00a80f30b3605c453980ad1635012e222887506a2196c18d82510fbe014c3568c6b0ef606dc0b88a52807f00d42d2887506a2196c18d83f509e6008401f83870cc601ac2cd8a7c807f2c7452a8c0b00de03cc11740358b4a13cc32d831b07ea00fc1c38b0d006a0c540b88b32807f2c5c6038a4f01e606dc021859b157500a601f8025016a00a42d284df189a296c59184f3012a06dc61584bd158500fe012803f0b4a02d40148501036e137c62c8b2b012a13cc0378ac705ce30ca01fc5a5004a02d42798029004200fc02584df00f2027c160805e80f3137c2228b0f166202540798371033202ea02fc09f02b6307c31a877a8097137c6128b3914d603cc037846b02b500fe01484f30b4a009405a80d10612137c5288b191812005417a4025816a02841fa865b02e20154130831b016e017c6258c49181a309c52b8257004a06dc00a803f034a19e429185a500962c7c08f807901b203fc01881651581017e05b80a10cb60c6c1fa826100aa05c405a80e70162029c02f80e1070e281a070c65b0656016c09080e103f602c41fa8261014e09cc0b880550636039c012887506a215740db8133070e19e433b842116162cb429186f706d6095c02580cb021e1822073ca4d186a30140db801504ae00fc05880a7162a036455c40b78142196c195831b07ea098402a8171016a02dc00e802500b602c4053812100b203840fd80e31482297450289f101e6019c0ca40e3836e04cc3268679133e1b2459280d9158902e660a8c570172297a00eca4b185a300c00e81b7002a06fc33c86770a46326402586cd023e08fc08040b78142196c19583f504c2038c012838700b602c405381210492))) (q (ReplayFast.packedGroup 6 0x6a022c3eb006607bc022404d877201341f58033042a101c0014039812e0092014c0030b8207bc0a3802903de000c0118051007228dc5508b550026015c5ea403987fe2d6c5538a3b00260d12014c06f0046014423285e718e600a402f83dc805308e42238a3700262a82010c02907722fa401c8033004200be2d28002805300e40198bf9005e2e84436805517d200a45ae806d048a194202ac02f174200e4019886d147a2fe4010801f00060e3c07b8245082a2d72017cbf909e62fa401c80330042000c0178d3116ba01541148a3c80ab00e401984f317d20084001802f1a6202740254039866a021402a402b801a00aa016c0390c450086203806f06e6008c152833500420a4400d84df044e2e82010cbf906e601bc1a186b119760e1c1ed802117b900a62be80290542000c008801901522aa403383b917f200b4122818b17b901b603681ef174101b603980bf147a0224063400f8a92003a034c1ef172a0d9c43a804a80cb0e240254061803607bc02dc4df1729016601e83b91729014602884df044e003400e805880a300740288227001a00141508b9480a30074113800d00a20166085801a80a3137c113800d06060014028802480af03bc0f78aa100d2189c20486af0d5207c40ce82f7047e00cc206827f062616a4151800303062f8202ac01d084e00ca026c4df0049012e26f801a808b01c424b402981d200ca00dc01b17ca043451c8029002602a4552402980522f6400d8be507722fdc0798047173a0fac019810d147216940018bfb06ea015200dc02917f6006c1f580330b4a000c0378bd9008a03cc1d98bf6808b00a45fd830300360fac01985a5000601845ce804517ee01740268c010aee2d62014c02917ee0ee45f2804587d600cc2d2809a8053006c1f580330b4a000c0378bd901e6138401480450812012c5f2810d1472015c5ac8577180211140bd82b680af0fac019817b063101565ec80f300360fac01985a5000601bc3af814304122d64600828d0e7e21dc0fd80751549012e00d8bd901e60fac01985a5000601bc02284090d520dcc046864f068a1d7c6008bff16b210cc1c2404587d600cc014804b147204345f2804517fe2f6407985a5000620dc02e8c0080371694001802300362f940868a38808b00a40228be5021a28e4025c01303de2a92022cbd901e60fac01985a502be000a014cbd907d600cc2d2800300522ffc2798be5004606e41ff866a8053011402b8aa500ee012c600802905c22e745ec85a500060fac019879d04e22d641fb861906e62f9408680a11471011602b8aa500ee012c600802905c22f6407983eb00661aa43608055008a1f741384057809630045ce8bd901e60fac01985a5000601bc00b8057147204345f2802306e610240cc86a9008a015202bcb9d002e13840258c0117b203cc1f580330b4a000c037801b08121aa467f80558b4a000c1f5803317fe13cc3278be480972e745ec83eb00661694001806f00962f940868a39003600540c5404b87d600cc2228bd901e61694001802306e602340cc8015154a183c51c404389be00f2019c05b0066012c5f5403380862e5c01983c280930714109807a8067012401980568093010c5cb80b10092271a019c043172e02c40b88bf104ce28d401982b900b22a7c5e980f3078a01945ef8055022e000c03380dc80cb0a1c040854904d60c842dd81cf05c607aa02dcb970087010c0cf8bde808707bc54f886d146a004c0218beb015e21040bd81dd044e019402b81d50812167c05c86890d8213145f8814717e6027c5e9404383de2a7c4368a3503ba089c435807d00ae06d400180ad0caa010a025c389078501265e9804b146a13cc5ef801f00922a7c02d855502062fc202dc4f317be012c0248a9f071e000c51a801f17e601b400a805a80db0a0c03680f102a20642024c04b146a13cc5ef801f01e204b41e2801300d2141c204807f17e2153c2aa8bef17e60a44024405b83de2e5a025c12d078a016c5f9829117a60a0c025807902d6132c1c9825305f101e60f1825f0751016e2a8805b17dd012e034806d0095016e26f886d172d012e54f8c79000500e601c8bdf06ea2f8a01cc37906e62fb2015c0b7004900a60f981e9074d00960158b94801f07c424f40038006003c2868004801f13cc01489ff014a2be40018af7001e2bec0128afd002a00e458180910572121a01cc1710005003e1ae80038006137c002886d001e27fa014c26100520fd4001400f8072003c213804a8073004403284f3014a00e40128afd0096051c041826f160a2b4c53780a315ed012e57d802913fe13cc052802515fa137c00281ef14de004c113841515a500e6581802515fa2be401489ff014a137c00281ef14de004c01c8afb01062b4c03c804a807307bc0128afd090e024457b402980c6016a001c01d160216440014025805200141db80248053009426f82db160100961c48b01004a2b4c113805a804b2bdc57d83b911422c0c2e08b050176170458283b915f22284270814d1602009426f8a6f00520012012c0ef0506112c0388b0109be001401c802513fe007c00980ab0166103205dcafb15fe188c3594033803e006c5ef803315f502e600f8368816f017c02340a5803e029203dc07b016e08b431940b781ae0ed431940b5998a28da058c047015f03cc5e940ad81de) (q (ReplayFast.packedGroup 5 0xfac019800306e601bc00282a50035000607b8000800b005c000800f0012008c00f8003000a021c0038a210092011a003c00f0046000c0138000800b003c01180030002020463b800f003e006407d89ea8003006c286801b00020084003800f0606151401540018022006c28680050016001c02f801b001e0c0c1f58033005600c400080df00ba000a000c00114621d4451d83ff01320b72002c011002a004c00b8005071e2a2a00bc50d00350046003805f0016003c1f58033011a00ba005c01b0a1a002c003803d002a005c55080770169002e003800f06060fac0198011001601ac038806f15422d540018227087600e2008c007001e0044040807d00be000c01180248023006c00783eb0066004400c85a50126000a012c00f07d60b24019401b803600940038043005221b401a4029804a001c014822716a900a60968007004a0fac0078bf503de2a840198371060607741dd886d00fa03b451b8003009e00a406c829101161d5a012c03b001e0c0c0258025042a07bc01d83eb001e0c0c0168003006601040078023006e00ec181804b004a011400383eb00662a0401f815b0026017c204403b806e012c01d8005167a0714002807d18ee2884007859907d600cc0fb8417151500ee026803b006b003c1f5803303e200d40e28028809b003c01b83eb006607c40e2800306e6010401fc86d142500de0258037044e021c0078303004a00140138048806f012c1138051012a2a2a007c00f006e0a8c007c00717c2003c5e880f310ea0d441fa855d07d600cc034850d011e2a745ca844500d6005c1a086b50b4a1024001801901b60602007c01b007e001c5f08b5107d600cc026800f06a2105400c801100fa000c33f8180809b018454e800f06a2005c0628b94801f018454e800f07d600cc0038be100c22a74035805307b601345a8844701e209b42e8828900320fdc3588011098a01f40018181072625140b5813880a70fac019800717c211dc5a8804d803600fe113805a800f0ee401f8389000e018454e4007807e0ee4003800f8026005c519886d1729001e01f83b917a2001c0778b51044e0e2400d83c50099001e1dc803f07d600cc03580070ab2014c20486b500ca2e5400782150005003e01f83b907d600cc0078be304a20d4410e400f8712003a029c03f07720e2400c89370006060402580631729013626f8058807f014c01d804d02c2019c02a84db00ae0714109806d03ee10fc01f854080db019c02681610246084c1ca886105a5019e64f804c80a701340b0805700a6071400d84df03e2029c5104057809a01542ac85530036137c007800480ab271c026c04d0712) (ReplayFast.packedGroup 0 0xe800302f6000c0d8800080070034000c001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23784 : (runProg 6 (evenMask 217) (s23784,get4 s23784 0) p23784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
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
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h50 h74 h75 h85 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s23784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5287,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R Z6737 u89 89),Z1167,Z1167⟩,⟨(R Z2212 u11 11),Z7631,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3251⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z5702,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1476,Z6933,Z1476,Z1476⟩,(R u48 Z2364 48),Z3531⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6066,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7104,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u116 Z2674 116),Z3861⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2009,Z7470,Z2009,Z2009⟩,(R Z2998 u114 114),Z5060⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1218 32),Z6793,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2261 48),(R Z7729 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3317⟩,⟨⟨Z293,Z5746,Z293,Z293⟩,⟨(R u32 Z1535 32),Z6964,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2411 48),Z3644⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z6126 u89 89),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u98 Z1846 98),Z7148,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2795,Z3881⟩,⟨⟨Z941,(R Z6518 u89 89),Z941,Z941⟩,⟨Z2029,Z7500,Z2029,Z2029⟩,Z3046,Z5116⟩⟩,⟨⟨⟨Z159,Z5564,Z159,Z159⟩,⟨Z1309,(R Z6831 u89 89),Z1309,Z1309⟩,⟨Z2310,Z7795,Z2310,Z2310⟩,Z3351⟩,⟨⟨Z330,Z5842,Z330,Z330⟩,⟨(R u96 Z1600 96),Z7009,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2472 112),Z3706⟩,⟨⟨Z648,Z6300,Z648,Z648⟩,⟨(R (R Z1896 u33 33) u53 53),Z7402,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z2839 u117 117),Z4825⟩,⟨⟨(R u116 Z1022 116),Z6604,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2076 112),Z7544,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108,Z5167⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5661,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1420 32),Z6865,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2340,Z3447⟩,⟨⟨Z360,(R Z5986 u89 89),Z360,Z360⟩,⟨(R u96 Z1644 96),Z7080,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 (R u113 Z2602 113) 116),Z3824⟩,⟨⟨(R Z694 u10 10),Z6348,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z7436 u89 89),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z2958,Z4902⟩,⟨⟨Z1095,Z6704,Z1095,Z1095⟩,⟨(R (R Z2162 u10 10) u34 34),Z7598,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R Z3156 u117 117),Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5297,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,Z6744,Z1181,Z1181⟩,⟨(R u75 Z2231 75),(R Z7702 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3260⟩,⟨⟨Z258,Z5707,Z258,Z258⟩,⟨(R u85 Z1501 85),Z6944,(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2378 112),Z3560⟩,⟨⟨(R u75 Z544 75),Z6071,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7120 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u116 (R Z2678 u114 114) 116),Z3868⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6424,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2016,Z7483,Z2016,Z2016⟩,Z3009,Z5068⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5483,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u96 Z1235 96),Z6799,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2279 112),Z7772,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322⟩,⟨⟨(R Z298 u66 66),Z5791,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1549 96),Z6970,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2431 112),Z3651⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z6138,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u116 Z1854 116),Z7154,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2808 u51 51) u53 53),Z4751⟩,⟨⟨Z967,(R Z6528 u89 89),Z967,Z967⟩,⟨(R u48 Z2045 48),(R Z7518 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3050,Z5133⟩⟩,⟨⟨⟨Z164,Z5577,Z164,Z164⟩,⟨(R u74 Z1347 74),(R Z6837 u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2314,Z7801,Z2314,Z2314⟩,Z3375⟩,⟨⟨Z344,Z5857,Z344,Z344⟩,⟨(R u96 Z1604 96),Z7020,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2476 112),Z3719⟩,⟨⟨Z658,Z6316,Z658,Z658⟩,⟨(R (R Z1918 u97 97) u117 117),Z7408,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u118 (R u116 Z2867 116) 118),Z4848⟩,⟨⟨(R u116 Z1030 116),Z6624,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7551,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R (R Z3126 u53 53) u57 57),Z5178⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5681,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1430 32),Z6881,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2344,Z3460⟩,⟨⟨Z403,Z6014,Z403,Z403⟩,⟨(R u96 Z1650 96),Z7086,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2612 113),Z3828⟩,⟨⟨Z721,Z6368,Z721,Z721⟩,⟨(R u118 Z1970 118),(R Z7443 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2962,Z4910⟩,⟨⟨(R u85 Z1124 85),Z6713,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7604,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,(R Z3180 u54 54),Z5242⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5305,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1189 85),Z6779,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2243 48),(R Z7709 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z268,Z5727,Z268,Z268⟩,⟨(R u32 Z1520 32),Z6951,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2388 112),Z3613⟩,⟨⟨(R u75 Z548 75),Z6088,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1798,(R Z7126 u89 89),Z1798,Z1798⟩,(R u118 Z2776 118),Z3872⟩,⟨⟨Z897,Z6444,Z897,Z897⟩,⟨Z2021,Z7488,Z2021,Z2021⟩,(R (R Z3023 u51 51) u57 57),Z5072⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5516,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1247 96),(R Z6807 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2287 112),Z7778,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3326⟩,⟨⟨Z309,Z5826,Z309,Z309⟩,⟨(R u96 Z1559 96),(R Z6988 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2435 112),Z3666⟩,⟨⟨Z622,Z6143,Z622,Z622⟩,⟨(R u98 Z1859 98),Z7167,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2820,Z4763⟩,⟨⟨(R Z986 u81 81),Z6576,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u112 Z2058 112),Z7532,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3068,Z5137⟩⟩,⟨⟨⟨Z177,Z5586,Z177,Z177⟩,⟨(R Z1355 u89 89),Z6853,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2330,Z7814,Z2330,Z2330⟩,Z3385⟩,⟨⟨Z349,Z5865,Z349,Z349⟩,⟨(R u96 Z1608 96),Z7068,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2482 112),Z3759⟩,⟨⟨(R Z666 u73 73),Z6324,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1924,Z7414,Z1924,Z1924⟩,(R u113 Z2924 113),Z4858⟩,⟨⟨(R u85 Z1070 85),Z6644,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2121,(R Z7579 u89 89),Z2121,Z2121⟩,Z3132,Z5186⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5685,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1444 96),(R Z6890 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2349 48),Z3498⟩,⟨⟨(R u1 Z424 1),Z6024,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1655 96),Z7092,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2616 113),Z3832⟩,⟨⟨(R Z749 u11 11),Z6376,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1989,Z7458,Z1989,Z1989⟩,(R u50 Z2966 50),Z5001⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z6723,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u98 Z2179 98),Z7610,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u118 Z3202 118),Z5259⟩⟩⟩,⟨⟨⟨⟨Z88,Z5362,Z88,Z88⟩,⟨Z1199,Z6786,Z1199,Z1199⟩,⟨(R u48 Z2254 48),(R Z7715 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z277,Z5738,Z277,Z277⟩,⟨(R u32 Z1531 32),Z6957,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2404 48),Z3617⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6110,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1817 u97 97),Z7142,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3876⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6502 u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2025,Z7494,Z2025,Z2025⟩,Z3030,Z5091⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1278 u17 17) u57 57),Z6815,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2304,Z7791,Z2304,Z2304⟩,Z3333⟩,⟨⟨Z322,Z5831,Z322,Z322⟩,⟨(R u32 Z1578 32),Z7002,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2458 48),Z3699⟩,⟨⟨Z640,Z6164,Z640,Z640⟩,⟨Z1886,Z7171,Z1886,Z1886⟩,(R Z2834 u117 117),Z4779⟩,⟨⟨(R Z1015 u52 52),Z6592,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2070 112),Z7538,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u116 Z3080 116),Z5145⟩⟩,⟨⟨⟨Z187,Z5637,Z187,Z187⟩,⟨(R u75 Z1394 75),Z6859,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2336,Z7827,Z2336,Z2336⟩,Z3434⟩,⟨⟨Z354,Z5895,Z354,Z354⟩,⟨(R u32 Z1632 32),Z7074,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2487 112),Z3763⟩,⟨⟨Z671,Z6340,Z671,Z671⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7420,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u113 Z2936 113),Z4880⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6692,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7585 u89 89),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3150,Z5210⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1451 96),Z6898,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2359 48),Z3505⟩,⟨⟨(R u74 Z501 74),Z6042,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u98 Z1749 98),Z7098,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u116 Z2664 116),Z3856⟩,⟨⟨Z774,Z6398,Z774,Z774⟩,⟨Z1996,Z7464,Z1996,Z1996⟩,Z2991,Z5055⟩,⟨⟨(R u118 Z1140 118),Z6729,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2191,Z7617,Z2191,Z2191⟩,Z3226,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1175 85),Z6739,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u75 Z2224 75),(R Z7697 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3252⟩,⟨⟨(R u65 Z238 65),Z5704,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1485,Z6937,Z1485,Z1485⟩,(R u112 Z2375 112),Z3555⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6068,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1765,Z7105,Z1765,Z1765⟩,(R u116 (R Z2675 u114 114) 116),Z3862⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6416,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2010,Z7471,Z2010,Z2010⟩,Z2999,Z5061⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5451,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1221 32),(R Z6795 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2269 112),(R Z7730 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3319⟩,⟨⟨(R Z294 u66 66),Z5749,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1546 96),Z6967,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3645⟩,⟨⟨(R Z590 u11 11),(R Z6128 u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7149,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2796,Z3882⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6520 u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R Z7513 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3047,Z5122⟩⟩,⟨⟨⟨Z161,Z5565,Z161,Z161⟩,⟨Z1312,(R Z6832 u89 89),Z1312,Z1312⟩,⟨Z2311,Z7796,Z2311,Z2311⟩,Z3352⟩,⟨⟨Z332,Z5846,Z332,Z332⟩,⟨(R u96 Z1601 96),Z7013,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2473 112),Z3708⟩,⟨⟨Z652,(R Z6306 u89 89),Z652,Z652⟩,⟨(R (R Z1897 u33 33) u53 53),Z7403,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2840,Z4833⟩,⟨⟨(R u116 Z1024 116),Z6616,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2079,Z7545,Z2079,Z2079⟩,Z3109,Z5171⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5662,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1424 32),Z6866,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2341,Z3451⟩,⟨⟨Z372,Z5994,Z372,Z372⟩,⟨(R u96 Z1645 96),Z7081,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 (R u113 Z2603 113) 116),Z3825⟩,⟨⟨(R Z697 u10 10),Z6352,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z7437 u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z2959,Z4903⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z6706,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u98 Z2164 98),Z7601,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3157 u117 117),Z5231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5298,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1186 85),Z6745,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2232,(R Z7704 u89 89),Z2232,Z2232⟩,Z3261⟩,⟨⟨Z261,Z5712,Z261,Z261⟩,⟨(R u85 Z1507 85),Z6946,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2385 112),Z3561⟩,⟨⟨(R u75 Z545 75),Z6074,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7121 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u116 (R Z2680 u114 114) 116),Z3869⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6436,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2017,Z7484,Z2017,Z2017⟩,Z3018,Z5069⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1238 96),Z6802,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2280 112),Z7773,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3323⟩,⟨⟨(R Z299 u66 66),Z5823,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1556 96),(R Z6983 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2432 112),Z3654⟩,⟨⟨(R u74 Z606 74),Z6140,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7155,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R (R Z2810 u51 51) u53 53),Z4756⟩,⟨⟨Z968,(R Z6532 u89 89),Z968,Z968⟩,⟨(R u48 Z2047 48),(R Z7520 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3051,Z5134⟩⟩,⟨⟨⟨Z165,Z5580,Z165,Z165⟩,⟨(R u74 Z1349 74),Z6848,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2315,Z7802,Z2315,Z2315⟩,Z3380⟩,⟨⟨Z345,Z5859,Z345,Z345⟩,⟨(R u96 Z1605 96),Z7031,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2479 112),Z3735⟩,⟨⟨Z659,Z6318,Z659,Z659⟩,⟨(R (R Z1920 u97 97) u117 117),Z7409,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u118 (R u116 Z2878 116) 118),Z4851⟩,⟨⟨(R u116 Z1031 116),Z6628,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7562,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R (R Z3127 u53 53) u57 57),Z5183⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1431 32),Z6882,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2345,Z3462⟩,⟨⟨Z404,Z6018,Z404,Z404⟩,⟨(R u96 Z1651 96),Z7087,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2613 113),Z3829⟩,⟨⟨Z724,Z6373,Z724,Z724⟩,⟨Z1977,Z7453,Z1977,Z1977⟩,(R u50 Z2963 50),Z4916⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z6718,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u74 Z2172 74),Z7605,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3182 u54 54),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1190 85),Z6780,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2247 48),(R Z7710 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z269,Z5730,Z269,Z269⟩,⟨(R u32 Z1521 32),Z6952,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2389 112),Z3614⟩,⟨⟨(R u75 Z556 75),Z6092,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R Z1812 u97 97),Z7137,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u118 Z2780 118),Z3873⟩,⟨⟨(R u50 Z898 50),Z6448,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2022,(R Z7490 u89 89),Z2022,Z2022⟩,(R (R Z3025 u51 51) u57 57),Z5077⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1255,Z6809,Z1255,Z1255⟩,⟨Z2295,Z7779,Z2295,Z2295⟩,Z3327⟩,⟨⟨Z310,Z5827,Z310,Z310⟩,⟨(R u96 Z1560 96),(R Z6989 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2436 112),Z3668⟩,⟨⟨Z628,Z6144,Z628,Z628⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7168,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2823,Z4772⟩,⟨⟨(R Z988 u81 81),Z6586,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u112 Z2061 112),Z7535,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3074 u52 52),Z5139⟩⟩,⟨⟨⟨Z184,Z5597,Z184,Z184⟩,⟨Z1360,Z6854,Z1360,Z1360⟩,⟨Z2332,Z7815,Z2332,Z2332⟩,Z3388⟩,⟨⟨Z350,Z5867,Z350,Z350⟩,⟨(R u32 Z1627 32),Z7069,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2483 112),Z3760⟩,⟨⟨(R Z667 u73 73),Z6334,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1948 u54 54),Z7415,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u113 Z2927 113),Z4863⟩,⟨⟨(R u85 Z1071 85),Z6648,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7580 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3134,Z5189⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1445 96),Z6892,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2350 48),Z3500⟩,⟨⟨(R u1 Z426 1),Z6026,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1656 96),Z7093,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2617 113),Z3852⟩,⟨⟨(R u75 Z761 75),Z6388,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1990,Z7459,Z1990,Z1990⟩,Z2975,Z5007⟩,⟨⟨(R u85 Z1129 85),Z6724,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7611,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3207,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5368,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1206 32),Z6790,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2255 48),(R Z7716 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z281,Z5743,Z281,Z281⟩,⟨(R u32 Z1532 32),Z6958,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2405 48),Z3618⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z6112,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1818,Z7143,Z1818,Z1818⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3877⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6504 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2026,Z7497,Z2026,Z2026⟩,Z3032,Z5097⟩⟩,⟨⟨⟨Z141,Z5560,Z141,Z141⟩,⟨(R (R Z1279 u17 17) u57 57),Z6816,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2305,Z7792,Z2305,Z2305⟩,Z3335⟩,⟨⟨Z323,Z5834,Z323,Z323⟩,⟨(R u32 Z1580 32),Z7005,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2461 48),Z3701⟩,⟨⟨Z643,Z6168,Z643,Z643⟩,⟨(R (R Z1892 u33 33) u53 53),Z7172,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2835 u117 117),Z4818⟩,⟨⟨Z1018,Z6596,Z1018,Z1018⟩,⟨(R u112 Z2071 112),Z7539,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3093 116),Z5146⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5649,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u75 Z1403 75),Z6860,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2337,Z7828,Z2337,Z2337⟩,Z3437⟩,⟨⟨Z356,Z5956,Z356,Z356⟩,⟨(R u32 Z1636 32),Z7075,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2512 113),Z3820⟩,⟨⟨Z679,Z6342,Z679,Z679⟩,⟨(R u98 Z1957 98),Z7421,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2942 u89 89),Z4882⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z6696,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2136,(R Z7586 u89 89),Z2136,Z2136⟩,(R Z3152 u117 117),Z5211⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5699,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1457 96),Z6899,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2360 48),Z3506⟩,⟨⟨(R u74 Z504 74),Z6050,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7099,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u116 Z2671 116),Z3857⟩,⟨⟨Z777,Z6400,Z777,Z777⟩,⟨Z2004,Z7465,Z2004,Z2004⟩,(R Z2993 u114 114),Z5056⟩,⟨⟨Z1148,Z6730,Z1148,Z1148⟩,⟨Z2200,Z7627,Z2200,Z2200⟩,Z3234,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5289,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1177 85),Z6740,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u75 Z2228 75),(R Z7698 u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3254⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z5705,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1490 u21 21),Z6938,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2376 112),Z3557⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6069,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1770,Z7106,Z1770,Z1770⟩,(R u116 (R Z2676 u114 114) 116),Z3863⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6420,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2014,Z7472,Z2014,Z2014⟩,Z3005,Z5062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5453,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1229 96),Z6797,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2273 112),(R Z7731 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320⟩,⟨⟨(R Z295 u66 66),Z5751,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1547 96),Z6968,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3647⟩,⟨⟨(R Z591 u10 10),Z6134,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u98 Z1848 98),Z7150,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2797,Z3884⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6522 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R Z7514 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3048,Z5127⟩⟩,⟨⟨⟨Z162,Z5574,Z162,Z162⟩,⟨Z1316,(R Z6835 u89 89),Z1316,Z1316⟩,⟨Z2312,Z7799,Z2312,Z2312⟩,Z3357⟩,⟨⟨Z333,Z5849,Z333,Z333⟩,⟨(R u96 Z1602 96),Z7014,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2474 112),Z3710⟩,⟨⟨Z653,(R Z6308 u89 89),Z653,Z653⟩,⟨Z1899,Z7404,Z1899,Z1899⟩,(R Z2865 u52 52),Z4838⟩,⟨⟨(R u116 Z1025 116),Z6618,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2083,Z7548,Z2083,Z2083⟩,Z3115,Z5173⟩⟩,⟨⟨⟨Z194,Z5671,Z194,Z194⟩,⟨(R u32 Z1425 32),Z6867,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2342,Z3452⟩,⟨⟨Z379,Z5996,Z379,Z379⟩,⟨(R u96 Z1646 96),Z7082,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 (R u113 Z2604 113) 116),Z3826⟩,⟨⟨(R u74 Z702 74),(R Z6358 u89 89),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u98 Z1968 98),(R Z7441 u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u50 Z2960 50),Z4904⟩,⟨⟨(R Z1121 u54 54),Z6708,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z2167 98),Z7602,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3158,Z5234⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5303,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u85 Z1187 85),Z6746,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u75 Z2235 75),(R Z7705 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3262⟩,⟨⟨Z262,Z5720,Z262,Z262⟩,⟨(R u85 Z1512 85),(R Z6948 u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2386 112),Z3564⟩,⟨⟨(R u75 Z546 75),Z6076,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7124 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u118 Z2774 118),Z3870⟩,⟨⟨Z883,Z6438,Z883,Z883⟩,⟨Z2019,Z7486,Z2019,Z2019⟩,(R (R Z3020 u51 51) u57 57),Z5070⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1241 96),Z6804,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2285 112),Z7774,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3324⟩,⟨⟨Z300,Z5824,Z300,Z300⟩,⟨(R u96 Z1557 96),(R Z6984 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2433 112),Z3663⟩,⟨⟨Z618,Z6141,Z618,Z618⟩,⟨(R u98 Z1857 98),Z7156,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2812 u51 51),Z4757⟩,⟨⟨Z979,Z6572,Z979,Z979⟩,⟨(R u48 Z2048 48),(R Z7521 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3052,Z5135⟩⟩,⟨⟨⟨Z173,Z5583,Z173,Z173⟩,⟨(R u74 Z1350 74),Z6849,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2319,Z7812,Z2319,Z2319⟩,Z3382⟩,⟨⟨Z347,Z5861,Z347,Z347⟩,⟨(R u96 Z1606 96),Z7032,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2480 112),Z3756⟩,⟨⟨Z660,Z6320,Z660,Z660⟩,⟨(R (R Z1922 u97 97) u117 117),Z7410,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u118 (R u116 Z2879 116) 118),Z4854⟩,⟨⟨(R u116 Z1035 116),Z6640,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7563,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57),Z5184⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5683,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1432 32),Z6887,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2346,Z3463⟩,⟨⟨Z405,Z6020,Z405,Z405⟩,⟨(R u96 Z1653 96),Z7088,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨(R Z747 u11 11),Z6374,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1984,Z7454,Z1984,Z1984⟩,(R u50 Z2964 50),Z4926⟩,⟨⟨(R u85 Z1126 85),(R Z6720 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z2176 98),Z7608,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3184 u54 54),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5309,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,Z6784,Z1192,Z1192⟩,⟨(R u48 Z2248 48),(R Z7711 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z270,Z5731,Z270,Z270⟩,⟨(R u32 Z1522 32),Z6955,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2402 48),Z3615⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z6094,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R Z1814 u97 97),Z7138,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3874⟩,⟨⟨(R u50 Z899 50),(R Z6498 u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2023,Z7492,Z2023,Z2023⟩,Z3026,Z5083⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5526,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1266,Z6810,Z1266,Z1266⟩,⟨Z2300,Z7780,Z2300,Z2300⟩,Z3328⟩,⟨⟨Z320,Z5828,Z320,Z320⟩,⟨(R u32 Z1575 32),(R Z6990 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2437 112),Z3670⟩,⟨⟨Z631,Z6156,Z631,Z631⟩,⟨Z1871,Z7169,Z1871,Z1871⟩,Z2830,Z4773⟩,⟨⟨Z989,Z6588,Z989,Z989⟩,⟨(R u112 Z2065 112),Z7536,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3075,Z5143⟩⟩,⟨⟨⟨Z185,Z5603,Z185,Z185⟩,⟨Z1371,Z6855,Z1371,Z1371⟩,⟨Z2333,Z7816,Z2333,Z2333⟩,Z3397⟩,⟨⟨Z351,Z5870,Z351,Z351⟩,⟨(R u32 Z1628 32),(R Z7071 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2484 112),Z3761⟩,⟨⟨(R Z669 u73 73),Z6336,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u98 Z1951 98),Z7416,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2930 113),Z4877⟩,⟨⟨(R u85 Z1076 85),Z6652,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7581 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3138,Z5191⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5692,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1446 96),Z6893,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2351 48),Z3501⟩,⟨⟨(R u74 Z497 74),Z6028,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1657 96),Z7094,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 Z2661 116),Z3854⟩,⟨⟨(R u75 Z763 75),Z6390,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1993,Z7460,Z1993,Z1993⟩,Z2984,Z5041⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z6727,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z7614,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3211,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5414,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1215 32),Z6791,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2259 48),(R Z7717 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z282,Z5744,Z282,Z282⟩,⟨(R u32 Z1533 32),Z6962,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2408 48),Z3619⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z6113,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7144,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u118 (R Z2786 u114 114) 118),Z3878⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6506 u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2027,Z7498,Z2027,Z2027⟩,Z3038,Z5100⟩⟩,⟨⟨⟨Z153,Z5561,Z153,Z153⟩,⟨(R (R Z1280 u17 17) u57 57),Z6817,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2306,Z7793,Z2306,Z2306⟩,Z3337⟩,⟨⟨Z326,Z5836,Z326,Z326⟩,⟨(R u32 Z1582 32),Z7006,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2465 48),Z3703⟩,⟨⟨Z644,Z6294,Z644,Z644⟩,⟨(R Z1893 u33 33),Z7398,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R Z2836 u117 117),Z4821⟩,⟨⟨(R u116 Z1019 116),Z6600,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u112 Z2073 112),Z7542,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3101,Z5147⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5651,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u75 Z1406 75),Z6861,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2338,Z7830,Z2338,Z2338⟩,Z3445⟩,⟨⟨Z357,Z5970,Z357,Z357⟩,⟨(R u32 Z1642 32),Z7078,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z3821⟩,⟨⟨Z680,Z6344,Z680,Z680⟩,⟨(R u118 Z1958 118),Z7422,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2946,Z4888⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z6700,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z7587 u89 89),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R Z3153 u117 117),Z5217⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5700,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1458 96),Z6900,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3512⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6052,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7100,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u116 Z2672 116),Z3859⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6406 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2006,Z7466,Z2006,Z2006⟩,(R Z2994 u114 114),Z5057⟩,⟨⟨Z1154,Z6734,Z1154,Z1154⟩,⟨Z2201,Z7629,Z2201,Z2201⟩,Z3235,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5291,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1178 85),Z6741,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u75 Z2230 75),(R Z7701 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3255⟩,⟨⟨Z247,Z5706,Z247,Z247⟩,⟨(R u85 Z1500 85),Z6943,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2377 112),Z3559⟩,⟨⟨(R u75 Z543 75),Z6070,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1783,(R Z7119 u89 89),Z1783,Z1783⟩,(R u116 (R Z2677 u114 114) 116),Z3866⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6422,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2015,Z7473,Z2015,Z2015⟩,Z3006,Z5064⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5459,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1232 96),Z6798,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2274 112),Z7769,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321⟩,⟨⟨(R Z296 u66 66),Z5785,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1548 96),Z6969,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2430 112),Z3649⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z6136,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u116 Z1852 116),Z7151,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2807,Z4743⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6524 u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7515 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3049,Z5129⟩⟩,⟨⟨⟨Z163,Z5576,Z163,Z163⟩,⟨(R Z1330 u10 10),(R Z6836 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2313,Z7800,Z2313,Z2313⟩,Z3372⟩,⟨⟨Z341,Z5851,Z341,Z341⟩,⟨(R u96 Z1603 96),Z7019,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2475 112),Z3713⟩,⟨⟨Z654,Z6314,Z654,Z654⟩,⟨Z1912,Z7407,Z1912,Z1912⟩,(R (R Z2866 u52 52) u54 54),Z4844⟩,⟨⟨(R u116 Z1028 116),Z6620,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2084,Z7550,Z2084,Z2084⟩,Z3121,Z5177⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),Z6879,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2343,Z3456⟩,⟨⟨Z401,Z6002,Z401,Z401⟩,⟨(R u96 Z1647 96),(R Z7084 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 (R u113 Z2605 113) 116),Z3827⟩,⟨⟨(R u74 Z714 74),Z6365,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z7442 u89 89),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u50 Z2961 50),Z4909⟩,⟨⟨(R u85 Z1122 85),Z6712,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z2170 98),Z7603,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3179 u54 54),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5304,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1188 85),Z6747,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2236,(R Z7708 u89 89),Z2236,Z2236⟩,Z3264⟩,⟨⟨Z263,Z5723,Z263,Z263⟩,⟨(R Z1515 u89 89),Z6950,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2387 112),Z3595⟩,⟨⟨(R u75 Z547 75),Z6086,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7125 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u118 Z2775 118),Z3871⟩,⟨⟨(R u50 Z896 50),Z6440,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2020,Z7487,Z2020,Z2020⟩,(R (R Z3021 u51 51) u57 57),Z5071⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5507,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1244 96),Z6805,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2286 112),Z7775,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3325⟩,⟨⟨Z308,Z5825,Z308,Z308⟩,⟨(R u96 Z1558 96),(R Z6985 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2434 112),Z3665⟩,⟨⟨Z621,Z6142,Z621,Z621⟩,⟨(R u116 (R u98 Z1858 98) 116),Z7157,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R (R Z2813 u51 51) u53 53),Z4760⟩,⟨⟨(R Z985 u81 81),Z6574,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u48 Z2050 48),Z7531,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3055,Z5136⟩⟩,⟨⟨⟨Z174,Z5585,Z174,Z174⟩,⟨(R u74 Z1353 74),Z6852,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2327,Z7813,Z2327,Z2327⟩,Z3384⟩,⟨⟨Z348,Z5864,Z348,Z348⟩,⟨(R u96 Z1607 96),Z7034,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2481 112),Z3758⟩,⟨⟨(R Z665 u73 73),Z6322,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7412 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u113 Z2921 113),Z4857⟩,⟨⟨Z1036,Z6642,Z1036,Z1036⟩,⟨Z2112,Z7566,Z2112,Z2112⟩,(R (R Z3131 u53 53) u57 57),Z5185⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),Z6888,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2347,Z3465⟩,⟨⟨(R u1 Z423 1),Z6022,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1654 96),Z7091,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2615 113),Z3831⟩,⟨⟨Z748,Z6375,Z748,Z748⟩,⟨Z1988,Z7457,Z1988,Z1988⟩,Z2965,Z4932⟩,⟨⟨(R u85 Z1127 85),Z6722,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7609,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R u118 Z3189 118),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z6785,Z1193,Z1193⟩,⟨(R u48 Z2253 48),(R Z7714 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z276,Z5733,Z276,Z276⟩,⟨(R u32 Z1523 32),Z6956,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2403 48),Z3616⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z6098,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R Z1815 u97 97),Z7141,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3875⟩,⟨⟨Z920,(R Z6500 u89 89),Z920,Z920⟩,⟨Z2024,Z7493,Z2024,Z2024⟩,Z3028,Z5090⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5529,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1276 u17 17) u57 57),Z6811,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2303,Z7781,Z2303,Z2303⟩,Z3331⟩,⟨⟨Z321,Z5830,Z321,Z321⟩,⟨(R u32 Z1576 32),Z7001,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2457 48),Z3672⟩,⟨⟨Z634,Z6160,Z634,Z634⟩,⟨Z1873,Z7170,Z1873,Z1873⟩,Z2831,Z4776⟩,⟨⟨Z992,Z6590,Z992,Z992⟩,⟨(R u112 Z2067 112),Z7537,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3078 u52 52),Z5144⟩⟩,⟨⟨⟨Z186,Z5627,Z186,Z186⟩,⟨Z1375,Z6856,Z1375,Z1375⟩,⟨Z2334,Z7817,Z2334,Z2334⟩,Z3433⟩,⟨⟨Z352,Z5871,Z352,Z352⟩,⟨(R u32 Z1629 32),Z7073,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2485 112),Z3762⟩,⟨⟨(R Z670 u73 73),Z6338,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u98 Z1955 98),Z7419,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2933 113),Z4878⟩,⟨⟨(R u85 Z1082 85),Z6690,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7584 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3144,Z5203⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5694,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1450 96),Z6894,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2352 48),Z3503⟩,⟨⟨(R u74 Z498 74),Z6030,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1658 96),(R Z7096 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z2662 116),Z3855⟩,⟨⟨(R u75 Z769 75),Z6396,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1995,Z7461,Z1995,Z1995⟩,Z2985,Z5053⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z6728,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2189,Z7615,Z2189,Z2189⟩,Z3222,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5443,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1216 32),Z6792,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2260 48),(R Z7727 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z289,Z5745,Z289,Z289⟩,⟨(R u32 Z1534 32),Z6963,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2410 48),Z3620⟩,⟨⟨Z565,Z6120,Z565,Z565⟩,⟨(R u98 Z1845 98),Z7145,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2787,Z3880⟩,⟨⟨Z936,(R Z6508 u89 89),Z936,Z936⟩,⟨Z2028,Z7499,Z2028,Z2028⟩,Z3041,Z5107⟩⟩,⟨⟨⟨Z158,Z5563,Z158,Z158⟩,⟨Z1307,(R Z6830 u89 89),Z1307,Z1307⟩,⟨Z2307,Z7794,Z2307,Z2307⟩,Z3341⟩,⟨⟨Z329,Z5837,Z329,Z329⟩,⟨(R u96 Z1599 96),Z7007,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3704⟩,⟨⟨Z647,Z6298,Z647,Z647⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7400 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2837 u117 117),Z4822⟩,⟨⟨Z1021,Z6602,Z1021,Z1021⟩,⟨(R u112 Z2074 112),Z7543,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3105,Z5160⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5658,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1408 u89 89),Z6862,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2339,Z7831,Z2339,Z2339⟩,Z3446⟩,⟨⟨Z359,Z5980,Z359,Z359⟩,⟨(R u96 Z1643 96),Z7079,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3823⟩,⟨⟨Z681,Z6346,Z681,Z681⟩,⟨(R u118 Z1960 118),(R Z7435 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u50 Z2957 50),Z4900⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z6702,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R Z2159 u10 10),Z7597,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3155 u117 117),Z5227⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5701,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z6932,Z1466,Z1466⟩,(R u48 Z2363 48),Z3528⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6058 u89 89),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7103,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u116 Z2673 116),Z3860⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6408 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2007,Z7467,Z2007,Z2007⟩,(R Z2996 u114 114),Z5058⟩,⟨⟨Z1155,Z6735,Z1155,Z1155⟩,⟨Z2203,Z7630,Z2203,Z2203⟩,Z3248,Z5280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23784 ok23784)
