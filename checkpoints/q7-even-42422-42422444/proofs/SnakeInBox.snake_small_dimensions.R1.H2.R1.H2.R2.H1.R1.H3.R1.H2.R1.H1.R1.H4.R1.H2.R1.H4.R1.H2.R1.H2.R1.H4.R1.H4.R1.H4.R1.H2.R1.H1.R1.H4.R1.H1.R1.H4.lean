import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 1071947978699030566) (lf 57349)) (node (lf 1071961176731410598) (lf 7379481348182792060968) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107619411) (lf 141297310908438) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 1044943972181000204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898509) (lf 9372026932528314974224) (lf 1062958370958950470) (lf 44531361898509)) (node (lf 16711622825) (lf 9371765743541136310324) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 891820489163980868) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 1044942872669356046) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859676187) (lf 7822176177757792567324) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 9298276018015710412876) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 74770146230280) (lf 1056849) (lf 1056849)) (node (lf 3277079) (lf 1071938082557214740) (lf 3277079) (lf 3277079))) (node (node (lf 1324087979945549830) (lf 7822176178857304195102) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8560262142083443769480) (lf 10804936716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 1125974681821200392) (lf 16846282987) (lf 16846282987)) (node (lf 3375433) (lf 115454224252954) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1543626759) (lf 6862891436130552741904) (lf 1126008766681628722) (lf 1543626759)) (node (lf 16174686381) (lf 7822347321140702724136) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 141303082745882) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980418741) (lf 127551268519948) (lf 16980418741) (lf 16980418741))) (node (node (lf 29139004497941) (lf 8043492068447412797464) (lf 115456640434250) (lf 29139004497941)) (node (lf 8389107757) (lf 9298113876334496874550) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 945864782056669254) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061708313116862) (lf 1062964968028782606) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 103364831715476) (lf 6862999529118679597084) (lf 103364831715476) (lf 103364831715476)) (node (lf 116561924391109) (lf 9298122900026426048596) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 1125974681820708872) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 82466727739414) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 9371729702649489375262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120960239378628) (lf 137449758998540) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507057823917) (lf 108856348885004) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375445) (lf 130849803452442) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 7379454313390888255504) (lf 1071986461069115442) (lf 79791760605864921497911300)) (node (lf 12685058213) (lf 9371846803936382615596) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003799) (lf 1157554857613033508) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 747680004065902606) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519273109) (lf 8043618169236979400728) (lf 9224444009022999085138) (lf 954862087519273109)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 141303216980042) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 8559964871516177481748) (lf 3260675) (lf 3260675))) (node (node (lf 122608365592727) (lf 9150422815860589019164) (lf 122608365592727) (lf 122608365592727)) (node (lf 126457663258823) (lf 88520619204628) (lf 126457663258823) (lf 126457663258823)) (node (lf 15638257863) (lf 1044909887320178696) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 1062931982679687190) (lf 3457321) (lf 3457321))) (node (node (lf 8560118009301034107016) (lf 7896044219945569435678) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 115459526115342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1125981278890524684) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211625) (lf 882795691884707876) (lf 3211625) (lf 3211625)))) (node (node (node (lf 42334217805837) (lf 7600959357463881646096) (lf 107760058974276) (lf 42334217805837)) (node (lf 3825655849) (lf 7600959373956556062766) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 1125991177113255974) (lf 5973401685) (lf 5973401685)) (node (lf 8523833403) (lf 91262820859918) (lf 8523833403) (lf 8523833403))) (node (node (lf 117659959279767) (lf 6420178592157042720796) (lf 117659959279767) (lf 117659959279767)) (node (lf 516145) (lf 9371900862525073948744) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 141302814392424) (lf 17114587355) (lf 17114587355)) (node (lf 3293453) (lf 1071938082557018132) (lf 3293453) (lf 3293453))) (node (node (lf 29140078370853) (lf 8855392004271011168284) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 1062938031873163272) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 1125974681821003784) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 1125982378402594838) (lf 3408193) (lf 3408193))) (node (node (lf 15906218149) (lf 7896161313535881281566) (lf 15906218149) (lf 15906218149)) (node (lf 5436416017) (lf 1157532866306408468) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 108856349179916) (lf 140203773255855) (lf 140203773255855)) (node (lf 3482023) (lf 891803990382493734) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483101701) (lf 3383707) (lf 945863679390810162) (lf 2483101701)) (node (lf 3288719377) (lf 8855256902879259574312) (lf 3288719377) (lf 3288719377)) (node (lf 119861130461395) (lf 1157562553255018518) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464106941382832) (lf 1126008766681628684) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44531361882121) (lf 6715317487938654404632) (lf 8707809067571555745862) (lf 44531361882121)) (node (lf 67624193450011) (lf 9372026952319524274228) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398278171) (lf 1062957275004371012) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598973) (lf 1126007667169984526) (lf 16980598973) (lf 16980598973))) (node (node (lf 1270064574955225115) (lf 9371702679952213475356) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105505) (lf 8855392031758801862734) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1125974681820692488) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 8781596016378737475604) (lf 3408153) (lf 3408153))) (node (node (lf 127005875314855) (lf 9297915704756752678942) (lf 127005875314855) (lf 127005875314855)) (node (lf 181424653697099) (lf 108862456250380) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930637) (lf 945830696458010632) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490121) (lf 7919255578) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4764917767) (lf 8855139796094808195088) (lf 130849266286642) (lf 4764917767)) (node (lf 3691421747) (lf 9298086847040151207976) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 137449758998554) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555109966004) (lf 137447141720076) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 127551268520010) (lf 46732801187861)) (node (lf 12685058221) (lf 9371909859828724056118) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1071965573770756166) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 1062977062656868366) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224596) (lf 7527091322972686172188) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 15705358564) (lf 7748299118475156291592) (lf 15705358564) (lf 15705358564)) (node (lf 3195173) (lf 738672807227195414) (lf 3195173) (lf 3195173))) (node (node (lf 92919941079177) (lf 7527091324072197799966) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298815684) (lf 90170758299662) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 129749619949580) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490133) (lf 747687703063347236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110512261243017) (lf 8043555114444149587984) (lf 1126030756914511922) (lf 110512261243017)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1125990077601628196) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259417144) (lf 82468338319374) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 47830836387863) (lf 9371864807339775852568) (lf 1126027458379694184) (lf 47830836387863)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 141304022384714) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 738671706104954900) (lf 3326211) (lf 3326211))) (node (node (lf 122058542678175) (lf 8043681221830785957916) (lf 122058542678175) (lf 122058542678175)) (node (lf 44535120453701) (lf 141296371073032) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7748371176069194350600) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 1925293) (lf 9297996769550045495326) (lf 1925293) (lf 1925293)) (node (lf 122059751022790) (lf 129753177489422) (lf 122059751022790) (lf 122059751022790)) (node (lf 1648386740299874350) (lf 82468338319372) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3244397) (lf 945846087204814884) (lf 3244397) (lf 3244397)))) (node (node (node (lf 17043571204103) (lf 7600977371862391160848) (lf 8781596042767016542276) (lf 17043571204103)) (node (lf 8120639541) (lf 9371864819434403758126) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 141300532297778) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 107756703334414) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 7379409283991684235292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056825) (lf 9372062992111659581512) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 141303082827884) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 882786895791685652) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681179164676) (lf 8855419025868775440412) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107668906183) (lf 88519813808136) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 882780301674709000) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 1044917584841736214) (lf 3522881) (lf 3522881))) (node (node (lf 1062952877965025444) (lf 8855401012569777553438) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948559) (lf 141297176887316) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762365821102) (lf 129749620244492) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3408249) (lf 1062940778772709414) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 4630618117) (lf 3506559) (lf 107760058925106) (lf 4630618117)) (node (lf 3288670225) (lf 9371783751342576058408) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 17247387674) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 7919452172) (lf 974899) (lf 974899))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 1044943973120802886) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 8855355989767643299894) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 107762945015876) (lf 67626072694859) (lf 67626072694859)) (node (lf 69826975227999) (lf 1062958370958917646) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15944730714125) (lf 9297933718055750565916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459212463857270853) (lf 9371909873022863589454) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 882780298318823432) (lf 1810641) (lf 1810641)) (node (lf 3522841) (lf 1044916485330108436) (lf 3522841) (lf 3522841))) (node (node (lf 126456052433063) (lf 6715398556030482104350) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921925) (lf 115459526115340) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441600868428) (lf 8781713103371979554824) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3260747) (lf 1044943972181000218) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13745036271621) (lf 6346391609265000529936) (lf 1062964968028782642) (lf 13745036271621)) (node (lf 1482805) (lf 9298122875837170237480) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 90170758414372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135043460841767092) (lf 891794094777597966) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 99516339658901) (lf 7600842268271616311320) (lf 1126030756914511946) (lf 99516339658901)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1126008769299300422) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 129750291808270) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 9297978754052024352796) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468216364308684806) (lf 9372081014206750490710) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 15638241445) (lf 675614714251886600) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 7231871356900223533078) (lf 3326245) (lf 3326245))) (node (node (lf 101716168335497) (lf 8043600158137004769310) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556295) (lf 17247387662) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 81367216062476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375457) (lf 891802890870865956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109962438312073) (lf 8043564121643404345360) (lf 8560181070686570725444) (lf 109962438312073)) (node (lf 65424633159703) (lf 8855364991469339918380) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631447) (lf 1157532867514368038) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712016089) (lf 129749620047886) (lf 16712016089) (lf 16712016089))) (node (node (lf 10256777044238889312262) (lf 8855401009271242670104) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292319) (lf 9298077857433082495048) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1071972168693039186) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 8043699236229295472668) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 141296371187720) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 882780298319118344) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 891795194558070806) (lf 3506479) (lf 3506479))) (node (node (lf 1417261) (lf 8855337962174994251806) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 17247944718) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 90163309215756) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244399) (lf 1125990074983989284) (lf 3244399) (lf 3244399)))) (node (node (node (lf 43433863667727) (lf 8855364976076177129488) (lf 8781695121958818873412) (lf 43433863667727)) (node (lf 12416639157) (lf 9150512897748741242926) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 141301337702450) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 127550328553486) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119307280507029) (lf 7895918118056491204636) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564849) (lf 9298086866831360507980) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 141303217045614) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 9224254823753788719124) (lf 3490065) (lf 3490065))) (node (node (lf 98967590600869) (lf 9298239962830412316700) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455598217) (lf 88520618311692) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 8560181037701221892104) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 1125982378402955286) (lf 3227973) (lf 3227973))) (node (node (lf 91277957943850287122137102) (lf 9150566932148176764958) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 1157552657516003348) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 891820483057057804) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506553) (lf 882796794349125670) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1006706695) (lf 6715299469142098378768) (lf 1044943972181000242) (lf 1006706695)) (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429617172) (lf 141300532297754) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980582613) (lf 115456640434188) (lf 16980582613) (lf 16980582613))) (node (node (lf 114361021759633) (lf 7379409281792660979736) (lf 1126008766682021958) (lf 114361021759633)) (node (lf 8389107771) (lf 9150512902146787754038) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 108862456283206) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 129749620441102) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51129237069837) (lf 7822203199355556839452) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 9150666037728258162766) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 1044909887320080392) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 1071938083094380564) (lf 3277083) (lf 3277083))) (node (node (lf 22542605918217) (lf 7600842271570151194654) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 141303082745868) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 81365202747404) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490125) (lf 115456640434202) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 7526983229984559317008) (lf 1062977062656868402) (lf 40133852274697)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907539) (lf 945846092506480676) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 1062930883167813646) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 98966516727957) (lf 7896026202248525037592) (lf 9224416987425234813010) (lf 98966516727957)) (node (lf 4228341807) (lf 8043708259921224646714) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 141302814277706) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 675621311321653268) (lf 3195139) (lf 3195139))) (node (node (lf 86440483642843358226989070) (lf 7600896313666168111132) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 127007486189767) (lf 9372081028500401651824) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 8707538817509052563464) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 891795194289471510) (lf 3309863) (lf 3309863))) (node (node (lf 128104447385737) (lf 7379535385880762466334) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556239) (lf 141300532297742) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007367613317292) (lf 945837291111350284) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3490145) (lf 1062939679261081636) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740957921293) (lf 7896026197850478526480) (lf 945863679390859332) (lf 24740957921293)) (node (lf 855785096552431766) (lf 9372080991117006307372) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191327264458147414166) (lf 1044926383820439590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 90163309215758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782161559) (lf 9372026936926361485336) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325151) (lf 9298086864632337252424) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1157562557281550418) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 81368826920980) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 945844441561317384) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 1044909887320375304) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424565) (lf 891795197510860822) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307602444) (lf 7896134291938117009438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448841) (lf 747686058761961492) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485231) (lf 91262820859916) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375473) (lf 1044925281423130660) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9961593105864873598982) (lf 9298113855443775946768) (lf 9224444001326417690692) (lf 9961593105864873598982)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 141303216980018) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 137447141163022) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 9297870667660967264284) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548465) (lf 9298140910026889052236) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 141304022384758) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 891794097999233044) (lf 3293461) (lf 3293461))) (node (node (lf 125356406571173) (lf 6420223629252828135454) (lf 125356406571173) (lf 125356406571173)) (node (lf 8560262142083443769540) (lf 17247191052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 945830694042025992) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 91267384262682) (lf 3211591) (lf 3211591))) (node (node (lf 12819226791) (lf 9372026940224896368670) (lf 12819226791) (lf 12819226791)) (node (lf 8855378520966094717072) (lf 88520619114516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279994892218925104) (lf 107760058925068) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3375485) (lf 945847189132427302) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 17314136068) (lf 3506557) (lf 1125991174495977510) (lf 17314136068)) (node (lf 1450033) (lf 7822203205952626606120) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 1157554856673509398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507057856689) (lf 1062958370958917644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854089) (lf 9372062961325334003728) (lf 1071965570347909190) (lf 26939175854089)) (node (lf 16711622809) (lf 8043618184630142189620) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1157533969039278148) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498287898684) (lf 1062957271447273486) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 50031738724379) (lf 7895963154052764991516) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 882780298318807048) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 81371779907604) (lf 3293463) (lf 3293463))) (node (node (lf 1324087980348203014) (lf 7895963155152276619294) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8560262142083443753096) (lf 17247387660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1958123) (lf 8560235080896750436360) (lf 1958123) (lf 1958123)) (node (lf 3408201) (lf 127550328553498) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 7600761199080276983824) (lf 115454224449586) (lf 2617368583)) (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 141303216979994) (lf 14832804051) (lf 14832804051)) (node (lf 16980287669) (lf 1071986461069115404) (lf 16980287669) (lf 16980287669))) (node (node (lf 46731190542357) (lf 8855148807692109463576) (lf 1126015363751493706) (lf 46731190542357)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 137453853442267) (lf 1157540566243360838) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105473) (lf 1071972167417741326) (lf 2105473) (lf 2105473))) (node (node (lf 120957017759892) (lf 7527082315773431414812) (lf 120957017759892) (lf 120957017759892)) (node (lf 125358017413317) (lf 9371909876321398472788) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892581) (lf 5534689829625983565832) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 82471291142166) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678565896) (lf 6862999530218191224862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129756332400836) (lf 141304022384652) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104396091597) (lf 4966170636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391829) (lf 137447141720090) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92919001391241) (lf 7600815242275805528080) (lf 129750291808306) (lf 92919001391241)) (node (lf 12685058197) (lf 7600977387255553949740) (lf 12685058197) (lf 12685058197)) (node (lf 65427317907479) (lf 1157555957124677668) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975031351) (lf 82466727706638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 7896107267041817853976) (lf 1126015363751788626) (lf 1237015)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 10805493834) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 8781325800401094754324) (lf 3285391) (lf 3285391))) (node (node (lf 104464343359638) (lf 9297996768450533867548) (lf 104464343359638) (lf 104464343359638)) (node (lf 126458200129735) (lf 141303082745889) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257831) (lf 74774709747720) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 1071939182068645910) (lf 3506473) (lf 3506473))) (node (node (lf 12550791341) (lf 8043618172535514284062) (lf 12550791341) (lf 12550791341)) (node (lf 131405666967751) (lf 115457378631694) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 738672804676943884) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309929) (lf 8781532974780047196196) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9887797112474236461060) (lf 8043681215233716191248) (lf 1126007667170033732) (lf 9887797112474236461060)) (node (lf 3825655833) (lf 8855337970971087274030) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 1157562554328760358) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 882796790993436686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 499769) (lf 9298122893429356281928) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 1126027460996972648) (lf 14967070879) (lf 14967070879)) (node (lf 3326221) (lf 81371779710996) (lf 3326221) (lf 3326221))) (node (node (lf 10773132750418941878276) (lf 8043744272225569259548) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 110514274869385) (lf 1157554855733985288) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 7305793433487435923464) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 8707809041183276679190) (lf 3440961) (lf 3440961))) (node (node (lf 15906349229) (lf 8043735266125826129950) (lf 15906349229) (lf 15906349229)) (node (lf 7583965201) (lf 891801246838079508) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017742) (lf 4966465548) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3506545) (lf 91264431570982) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 4630585349) (lf 3408255) (lf 1044942872669356082) (lf 4630585349)) (node (lf 7583703087) (lf 9297978760649094119464) (lf 7583703087) (lf 7583703087)) (node (lf 14363033811) (lf 91270269943834) (lf 14363033811) (lf 14363033811)) (node (lf 9445818463007429755056) (lf 115454224449548) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82208726765350394861289480) (lf 6862891440528599253016) (lf 945864781318471750) (lf 82208726765350394861289480)) (node (lf 67623924949019) (lf 9372080995515052818484) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398212635) (lf 1157554859760517188) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980484285) (lf 108856617779214) (lf 16980484285) (lf 16980484285))) (node (node (lf 1270064576834273307) (lf 6862963500321660567580) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9445588753034933305504) (lf 8043744299713359953998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 675614712372772872) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 945837293527777300) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446375) (lf 6862963501421172195358) (lf 100067236446375) (lf 100067236446375)) (node (lf 181425459003467) (lf 108860308766732) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930605) (lf 9224317867551502254088) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 137447141163034) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 9297861653864642740240) (lf 7919452210) (lf 4765048839)) (node (lf 3959857203) (lf 7896161319033439420456) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 141304022384666) (lf 14295916693) (lf 14295916693)) (node (lf 138555109834932) (lf 675621309442588686) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 10182836931263069331460) (lf 8855193843688383250456) (lf 1071986461069115466) (lf 10182836931263069331460)) (node (lf 12685058205) (lf 9298239977124063477814) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1157555959406379078) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 1071984262045827086) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 43435608825863) (lf 9298239994716249522262) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906709733) (lf 666607519560531976) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 8781388851895389683734) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402149) (lf 7600878300367170224158) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 91270269943822) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 7918960652) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539285) (lf 8781397866791225835556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92369178460297) (lf 7379481334988652527632) (lf 137447141720114) (lf 92369178460297)) (node (lf 30239992635415) (lf 9298077842039919706156) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1157562554194542628) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 1062931982679457806) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 47832447000599) (lf 7896134288639582126104) (lf 1071986461606002796) (lf 47832447000599)) (node (lf 12819325087) (lf 9372062984415078187066) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 1157552661676752978) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609750) (lf 9298059818845317169180) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 48933166964805) (lf 88519812956168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166769830) (lf 747672308289945608) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506477) (lf 8560172038198548529174) (lf 3506477) (lf 3506477))) (node (node (lf 1532079) (lf 9371783745845017919518) (lf 1532079) (lf 1532079)) (node (lf 130855844044998) (lf 141303082745870) (lf 130855844044998) (lf 130855844044998)) (node (lf 132507192090799) (lf 82471291109388) (lf 132507192090799) (lf 132507192090799)) (node (lf 3309933) (lf 1044925280483360804) (lf 3309933) (lf 3309933)))) (node (node (node (lf 25840603766799) (lf 8043699229632225706000) (lf 945863681806843972) (lf 25840603766799)) (node (lf 3825541145) (lf 7896134300734210031662) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 10805133362) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 108856349179918) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 7526983236581629083676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 9372081006510169096264) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1126029660020228204) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681447600132) (lf 9150566931048665137180) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502125705) (lf 1125988426656464904) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 9224254817156718952456) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 8781713111068560949270) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 9298122870339612098590) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 945837291111456788) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762097385646) (lf 130849266089996) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424633) (lf 1071947978161668134) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 2483200005) (lf 3539327) (lf 1126007667169984562) (lf 2483200005)) (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 107762944606234) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 1044950569250865164) (lf 1007699) (lf 1007699))) (node (node (lf 114910844559497) (lf 6198817661073102192664) (lf 8781713137456840015942) (lf 114910844559497)) (node (lf 4094124085) (lf 9371864823832450269238) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 141300398473284) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 108859570569230) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 9371720694350722990108) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459208065542299652) (lf 8855419053356566134862) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105565) (lf 891787497707782152) (lf 2105565) (lf 2105565)) (node (lf 3162395) (lf 9224416953340374351892) (lf 3162395) (lf 3162395))) (node (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 141301337702412) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868396) (lf 1071931486024613896) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3293515) (lf 1062958370958917658) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133315338245) (lf 6715326490739862650896) (lf 1071972167417741362) (lf 40133315338245)) (node (lf 29140480991253) (lf 9298239969427482083368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 141298250432548) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 81368826675214) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525703317) (lf 7895990173451506008088) (lf 137447141720138) (lf 117108525703317)) (node (lf 16980091037) (lf 8043681238323460374586) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1157562556476244038) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 130849803452430) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 9371765730346996776988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762355195910) (lf 9372026973210245202010) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1941733) (lf 7231799291609604079624) (lf 1941733) (lf 1941733)) (node (lf 3162407) (lf 747680006481952790) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 8855256897381701435422) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 107762944606222) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 882786895388639244) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408225) (lf 90164919943204) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900812294652559497) (lf 8855220860888101011472) (lf 8707755023276515573828) (lf 900812294652559497)) (node (lf 93696104730989123407855638) (lf 7896161321232462676012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1157533967026012198) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058409375531192) (lf 7919058958) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256777044239291965446) (lf 9298122867041077215256) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 115456640434209) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 747678909923115028) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 9371864809538799108124) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 738678858701897736) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 891787497708077064) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 8560181045397803286550) (lf 3162419) (lf 3162419))) (node (node (lf 59926403915789) (lf 9298059819944828796958) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 137449758998542) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 882795691481792524) (lf 140203907735727) (lf 140203907735727)) (node (lf 3285391) (lf 945846089620799524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961448981879765196806) (lf 9298086833846011674640) (lf 1044942873609175108) (lf 9961448981879765196806)) (node (lf 12416639145) (lf 9298086850338686091310) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 127554154201138) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034554964132026) (lf 129749620244494) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101715094462601) (lf 8043492070646436053020) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564833) (lf 8855392030659290234956) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1126030759531855982) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 891794095046443028) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682631073957) (lf 9372026939125384740892) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502109321) (lf 141297176444940) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 8707754990291166740488) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 90163309215770) (lf 3293509) (lf 3293509))) (node (node (lf 11879702695) (lf 9298140884738121613342) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 1062938032678469652) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 107757106135052) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539321) (lf 9224254833649393369126) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1543577607) (lf 7600743184681767469072) (lf 1062958370958917682) (lf 1543577607)) (node (lf 16174686383) (lf 8855355982071061905448) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 17247584282) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980582581) (lf 1126015363751493644) (lf 16980582581) (lf 16980582581))) (node (node (lf 936845490254913672) (lf 7526983234382605828120) (lf 1044950569250865226) (lf 936845490254913672)) (node (lf 4094074909) (lf 9298086854736732602422) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 141300532330566) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 7919452174) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 85837127663781805736280084) (lf 7895990175650529263644) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 9298239990318203011150) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 1062924286097997832) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 9224443974938138624020) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 7895990176750040891422) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 141303216979980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 82464848592908) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359055) (lf 1062977062656868378) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 7600770206279531741200) (lf 1071984262045827122) (lf 40134926016521)) (node (lf 12416622757) (lf 9297942734051098345516) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470487) (lf 1044925284308811812) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511223) (lf 1071938082556772366) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 116558702772373) (lf 8855256894083166552088) (lf 8781713144053909782610) (lf 116558702772373)) (node (lf 4228341791) (lf 9298086856935755857978) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 129753177489482) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 7231799298206673846292) (lf 3219847) (lf 3219847))) (node (node (lf 86441664234464075638292494) (lf 7822257242551085383708) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 127008023060679) (lf 9372081032898448162936) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 8781325793804024987656) (lf 1876133) (lf 1876133)) (node (lf 3326247) (lf 82468338548758) (lf 3326247) (lf 3326247))) (node (node (lf 6789194545579406164104) (lf 7527109338470707314718) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61029271330887) (lf 10805133326) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 1044916484389896204) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 1071946878650040356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 9371765723749927010320) (lf 1044942872669405252) (lf 42333143965709)) (node (lf 104465954168998) (lf 7379517380278345973806) (lf 104465954168998) (lf 104465954168998)) (node (lf 999917878962176150) (lf 1157554857747251238) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827377979451) (lf 90164919828494) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100066162573463) (lf 9372080980121890029592) (lf 100066162573463) (lf 100066162573463)) (node (lf 9371806279240076607646) (lf 9371873840927309676616) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 1157554862176436328) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 945837291111596052) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 8855364982673246896156) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485861384) (lf 1157540562082611208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 1062924286098292744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 1044917583901966358) (lf 3359031) (lf 3359031))) (node (node (lf 11879686309) (lf 8043708244528061857822) (lf 11879686309) (lf 11879686309)) (node (lf 7583965261) (lf 1157516373631746068) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 882796790993436684) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408241) (lf 1071946879187402788) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187857) (lf 9298122862643030704144) (lf 1126007667170394180) (lf 1187857)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 10805493810) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227553884) (lf 891820483057057806) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7969822190145161576584) (lf 9371657643955939688476) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 9150666036628746534988) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 74767730311176) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 945837291111792660) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 6715371534432717832222) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 90170758299660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 1044909887320571912) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 107756703334426) (lf 3227975) (lf 3227975))) (node (node (lf 16040452263) (lf 9372062969021915398174) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1125988427461771284) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1126007667169984524) (lf 132507192107241) (lf 132507192107241)) (node (lf 3391869) (lf 8781695105466144456742) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 872488965) (lf 3539325) (lf 891820483057057842) (lf 872488965)) (node (lf 3288719405) (lf 9297942731852075089960) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 88520753332246) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014896) (lf 1071965570347876364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 44531361898505) (lf 9372080975723843518480) (lf 108859570602054) (lf 44531361898505)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 107762944655428) (lf 16711884953) (lf 16711884953)) (node (lf 16980599021) (lf 1071964470836232206) (lf 16980599021) (lf 16980599021))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 945830694041518088) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 8560235087493820203028) (lf 3326231) (lf 3326231))) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 107762944606220) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2056427) (lf 8707809033486695284744) (lf 2056427) (lf 2056427)) (node (lf 3424585) (lf 129749620244506) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 7822122127965194256400) (lf 127550328750130) (lf 4764852231)) (node (lf 16174686377) (lf 8855364989270316662824) (lf 16174686377) (lf 16174686377)) (node (lf 121510330785941) (lf 10805493786) (lf 121510330785941) (lf 121510330785941)) (node (lf 15369674933) (lf 129750291808268) (lf 15369674933) (lf 15369674933))) (node (node (lf 46732801155093) (lf 9297870665461944008728) (lf 1062977062656868426) (lf 46732801155093)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1157552660871446598) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 115456640434190) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224596) (lf 8043591149838238384156) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 125358554284229) (lf 9298239993616737894484) (lf 125358554284229) (lf 125358554284229)) (node (lf 1925349) (lf 666607514997129224) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 738672805616582678) (lf 3490079) (lf 3490079))) (node (node (lf 97318121824421) (lf 8043591150937750011934) (lf 97318121824421) (lf 97318121824421)) (node (lf 129757137731789) (lf 88520618311694) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104396091565) (lf 115454223958028) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424597) (lf 747687701452734500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110511187435657) (lf 8855193839290336739344) (lf 1126029657402867762) (lf 110511187435657)) (node (lf 12148056213) (lf 8043699245025388494892) (lf 12148056213) (lf 12148056213)) (node (lf 65426780905495) (lf 90170758971428) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 882787994900283406) (lf 2039929) (lf 2039929))) (node (node (lf 17044108140551) (lf 8855337958876459368472) (lf 1062977063327989864) (lf 17044108140551)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 17247944778) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 675621315885056020) (lf 3293443) (lf 3293443))) (node (node (lf 122056529404054) (lf 9371783744745506291740) (lf 122056529404054) (lf 122056529404054)) (node (lf 126458200178887) (lf 137449759055994) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040911047) (lf 738665109035188232) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 82471291338774) (lf 3522857) (lf 3522857))) (node (node (lf 1433773) (lf 8855274911780210950174) (lf 1433773) (lf 1433773)) (node (lf 131406606491847) (lf 127554154201102) (lf 131406606491847) (lf 131406606491847)) (node (lf 1648386740367253550) (lf 82466727706636) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3342697) (lf 882795694837497892) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887797121270329483268) (lf 8855337954478412857360) (lf 8560235113882099269700) (lf 9887797121270329483268)) (node (lf 8120639543) (lf 9298059828740921819182) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 141300398063666) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140459) (lf 1071947978161569806) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 13745439023113) (lf 13745439023113)) (node (lf 499761) (lf 9298239987019668127816) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 1157562558757945448) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 1125981278890770452) (lf 3211535) (lf 3211535))) (node (node (lf 1315079681447624741) (lf 9298122869240100470812) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107132035271) (lf 1071945231127920648) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 882780298721918984) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 945838393039405078) (lf 3473729) (lf 3473729))) (node (node (lf 130304007577765) (lf 8855392005370522796062) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 1157533965818052628) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017710) (lf 115454224252940) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3539313) (lf 945847186716246054) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1409392645) (lf 3441023) (lf 1062957271447273522) (lf 1409392645)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 14631469267) (lf 141298384551962) (lf 14631469267) (lf 14631469267)) (node (lf 1007735) (lf 127550328750092) (lf 1007735) (lf 1007735))) (node (node (lf 82209907429036952849072140) (lf 7526974227183351070744) (lf 8707908146763358076998) (lf 82209907429036952849072140)) (node (lf 16845873339) (lf 8043618185729653817398) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 1071964474259128388) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513899808129212) (lf 945864778902454286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834289691) (lf 7895981168451274506268) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 747672307484442632) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 9224317874148572020756) (lf 3473689) (lf 3473689))) (node (node (lf 126455515512999) (lf 7527046288075924013086) (lf 126455515512999) (lf 126455515512999)) (node (lf 181425459019851) (lf 10805133324) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129722466349) (lf 8781695088973470040072) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 891820483057057818) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 9371648630159615164432) (lf 137447141359666) (lf 1122313)) (node (lf 3959873587) (lf 8855392010868080934952) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 747687708901818404) (lf 14832803989) (lf 14832803989)) (node (lf 136354744402100) (lf 81367216062478) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 10182981059645284720644) (lf 9297915701458217795608) (lf 129750291808330) (lf 10182981059645284720644)) (node (lf 16980091061) (lf 9372026953419035902006) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 108862456643654) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 127551268519950) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 8043600157037493141532) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 9372026971011221946454) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908965) (lf 9224038644374604775432) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 738672810179985430) (lf 3260709) (lf 3260709))) (node (node (lf 97318121824393) (lf 7822239229252087496734) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806795) (lf 141298384551950) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127393965) (lf 738671705165299724) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 747687706016137252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109961364504713) (lf 7527055287578597376016) (lf 891820483325509700) (lf 109961364504713)) (node (lf 65424633258023) (lf 9371864818334892130348) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 91270270042150) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 82471291109390) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447049751) (lf 7896161310237346398232) (lf 1126029657402949740) (lf 47832447049751)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1157554860700041298) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 738671707715567636) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 7600977378459460927516) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 141296371089416) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 8781532967083465801750) (lf 3522861) (lf 3522861))) (node (node (lf 1925307) (lf 7600959365160463040542) (lf 1925307) (lf 1925307)) (node (lf 130856783577295) (lf 141303216979982) (lf 130856783577295) (lf 130856783577295)) (node (lf 140203907735783) (lf 3355656204) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342701) (lf 1071946878650236964) (lf 3342701) (lf 3342701)))) (node (node (node (lf 43432789811215) (lf 9371864802941729341456) (lf 9224317900536851087428) (lf 43432789811215)) (node (lf 8120639529) (lf 8043708253324154880046) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 17247584306) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663447770) (lf 4966465550) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 84122774184073) (lf 7600770212876601507868) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 8043708269816829296716) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1157562559026380908) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 8707745989688981749780) (lf 3440913) (lf 3440913))) (node (node (lf 99517413531813) (lf 9298140883638609985564) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 10804641804) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 891787497976676360) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 1062931983351250966) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 945844442366623764) (lf 14027432137) (lf 14027432137)) (node (lf 9372022478413690945710) (lf 7919255564) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3449251) (lf 91267384360998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 4630683653) (lf 5829855753602429288464) (lf 108856617779250) (lf 4630683653)) (node (lf 7583703057) (lf 8855337967672552390696) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 141300398063642) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 1062964968028782604) (lf 1007667) (lf 1007667))) (node (node (lf 96767761850504) (lf 6420178589958019465240) (lf 1062958371630317638) (lf 96767761850504)) (node (lf 4094124077) (lf 7896134305132256542774) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1126007669787672644) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 115454224449550) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 51129237069845) (lf 6862972507520915324956) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463588810756) (lf 9298140911126400680014) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810593) (lf 74771756859400) (lf 1810593) (lf 1810593)) (node (lf 3195163) (lf 8781713109969049321492) (lf 3195163) (lf 3195163))) (node (node (lf 26940786663461) (lf 7379481342685233922078) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 141302814277644) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 9224443968341068857352) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3342667) (lf 108859570569242) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852209157) (lf 6862900443329807499280) (lf 115456640434226) (lf 40133852209157)) (node (lf 33538661720085) (lf 9372026945722454507560) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 882795697723179044) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 945837291111350286) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136316053) (lf 9297942723055982067736) (lf 8707908153360427843666) (lf 117110136316053)) (node (lf 1564735) (lf 7600977394952135344186) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 115459526115402) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 1126030756914511886) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 7379535384781250838556) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757849094) (lf 9298276037806919712880) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15906676933) (lf 7305586267904576503816) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 747680009434742806) (lf 3211559) (lf 3211559))) (node (node (lf 97318121808009) (lf 9150404802561591132190) (lf 97318121808009) (lf 97318121808009)) (node (lf 61029271330891) (lf 141300398063630) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298240007368015970476) (lf 891794094777597964) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440993) (lf 945846087204618276) (lf 3440993) (lf 3440993)))) (node (node (node (lf 15944059559941) (lf 9371729694952907980816) (lf 8781541999571487998020) (lf 15944059559941)) (node (lf 101717107859607) (lf 9298122878036193493036) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 91270270238758) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 137447140966414) (lf 2056315) (lf 2056315))) (node (node (lf 100615985504407) (lf 9371909843336049639448) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226783) (lf 8855365006862502707272) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 115459526410322) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 882786895388885012) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 7822347314543632957468) (lf 270353) (lf 270353)) (node (lf 57730333745161) (lf 747686057956655112) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 74771757154312) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 8707754997987748134934) (lf 3309875) (lf 3309875))) (node (node (lf 59927477723149) (lf 7600977379558972555294) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965263) (lf 141304022384654) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 90164919828492) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309935) (lf 9224317882944665042980) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9961593097067841052678) (lf 9371873810140984098832) (lf 1062957272118689860) (lf 9961593097067841052678)) (node (lf 12416639129) (lf 7896161322331974303790) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 141302814277682) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 130849266089998) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 101715094446217) (lf 8855148809891132719132) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105535) (lf 9298122895628379537484) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 1157562559160598638) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 7748524305053594992660) (lf 3178773) (lf 3178773))) (node (node (lf 125355869667493) (lf 9372062967922403770396) (lf 125355869667493) (lf 125355869667493)) (node (lf 128106595131529) (lf 141297310679052) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 8781541966586139164680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 90167872618522) (lf 3342661) (lf 3342661))) (node (node (lf 16040468655) (lf 9371927861033094037534) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 1157554856539291668) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 945863679390810124) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3187075) (lf 891803993603883046) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 2617319431) (lf 7895891089861657165840) (lf 1071965570347876402) (lf 2617319431)) (node (lf 11879686313) (lf 9298077839840896450600) (lf 11879686313) (lf 11879686313)) (node (lf 14564368595) (lf 141301337702426) (lf 14564368595) (lf 14564368595)) (node (lf 16711852213) (lf 1062977062656868364) (lf 16711852213) (lf 16711852213))) (node (node (lf 1220629) (lf 7600770210677578252312) (lf 1062964968028782666) (lf 1220629)) (node (lf 8389107765) (lf 7896161326730020814902) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 945864778902454305) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061709118423230) (lf 137447141359630) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85837127663781805736280076) (lf 8043564128240474112028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377215173) (lf 9298276019115222040654) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 1071931485486956552) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 1125981278891327508) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 8043564129339985739806) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 10805493772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 3355557900) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277139) (lf 127551268519962) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926082057) (lf 7895918111459421437968) (lf 127551268519986) (lf 40134926082057)) (node (lf 12416622741) (lf 9371765739143089799212) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003847) (lf 1157552658589745188) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 81371779465230) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116560313385109) (lf 9150404799263056248856) (lf 1062964968700084306) (lf 116560313385109)) (node (lf 8523341883) (lf 9371873833230728282170) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 141303082745930) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 675621312932266004) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798358) (lf 8043618171436002656284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 10805583884) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15369543845) (lf 675614718815289352) (lf 15369543845) (lf 15369543845)) (node (lf 3408169) (lf 945838390623223830) (lf 3408169) (lf 3408169))) (node (node (lf 8560118009301034123428) (lf 7600896314765679738910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197523471) (lf 17247584270) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 1062930883167813644) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 90167872733220) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217707533) (lf 7600896307069098344464) (lf 1062957271447322692) (lf 42334217707533)) (node (lf 104465954168982) (lf 7896026214343152943150) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962077846) (lf 1157555957258895398) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727731871803) (lf 1071946878649925646) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117658348617879) (lf 6198817663272125448220) (lf 117658348617879) (lf 117658348617879)) (node (lf 516157) (lf 7896161336625625464904) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 1071984265468428392) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 1044916484390141972) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 7896161312436369653788) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 1044923633363648520) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1071931485487251464) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 1071939182068842518) (lf 3350935) (lf 3350935))) (node (node (lf 15906250925) (lf 8855364983772758523934) (lf 15906250925) (lf 15906250925)) (node (lf 5436448785) (lf 88520618557460) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452463) (lf 91267384262668) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441009) (lf 1125990074984349732) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9346855575561) (lf 9371927853336512643088) (lf 945864778902487110) (lf 9346855575561)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 17247944754) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227553852) (lf 107757106135054) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 7969822190145161560200) (lf 6862945485923151052828) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105533) (lf 9298239989218691383372) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 666607512983797768) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 1044916484390338580) (lf 3211543) (lf 3211543))) (node (node (lf 30239724216359) (lf 6862945487022662680606) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 141298250317836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1071931485487448072) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 108856349179930) (lf 3293511) (lf 3293511))) (node (node (lf 16040583343) (lf 9372080983420424912926) (lf 16040583343) (lf 16040583343)) (node (lf 50033618231379) (lf 1157516373765963798) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107217) (lf 108856617779212) (lf 132507192107217) (lf 132507192107217)) (node (lf 3416479) (lf 1044926380934758438) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1409359877) (lf 3359103) (lf 107757106135090) (lf 1409359877)) (node (lf 3288719401) (lf 7896026211044618059816) (lf 3288719401) (lf 3288719401)) (node (lf 119861130461395) (lf 141297311465494) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107209818288) (lf 108859570569228) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 26939175837705) (lf 5829873772398985314328) (lf 8560235114981610897478) (lf 26939175837705)) (node (lf 33539064487963) (lf 9371864822732938641460) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 1157552660737228868) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 107760058925070) (lf 16980599005) (lf 16980599005))) (node (node (lf 1270046982769180699) (lf 9297915703657241051164) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105521) (lf 7896161339924160348238) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 74774709633032) (lf 1827033) (lf 1827033)) (node (lf 3375385) (lf 8707809040083765051412) (lf 3375385) (lf 3375385))) (node (node (lf 127005338443943) (lf 8855193846986918133790) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486237360290627659) (lf 141300398063628) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 8781596009781667708936) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 130849266090010) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 8043483056850111528976) (lf 129749620441138) (lf 2617434119)) (node (lf 16174686353) (lf 9150512894450206359592) (lf 16174686353) (lf 16174686353)) (node (lf 14295916741) (lf 8658010138) (lf 14295916741) (lf 14295916741)) (node (lf 138555109966036) (lf 130849803452428) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 46731190509573) (lf 6715371531134182948888) (lf 1071984262045827146) (lf 46731190509573)) (node (lf 12685107357) (lf 9150548930943806783542) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1157554859894734918) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 1126015363751493646) (lf 1056893) (lf 1056893))) (node (node (lf 120958896832669) (lf 6863008536317934354460) (lf 120958896832669) (lf 120958896832669)) (node (lf 125358554316997) (lf 9372026969911710318676) (lf 125358554316997) (lf 125358554316997)) (node (lf 1925351) (lf 7231790284410349322248) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 7231862349700968775702) (lf 3178789) (lf 3178789))) (node (node (lf 101716168335525) (lf 7379517371482252951582) (lf 101716168335525) (lf 101716168335525)) (node (lf 129757137707204) (lf 17247191054) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507057627309) (lf 127550328258572) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473749) (lf 7231871364596804927524) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110512261177481) (lf 9371702673355143708688) (lf 130849803452466) (lf 110512261177481)) (node (lf 846777897163456660) (lf 8855355984270085161004) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511432038939215052822) (lf 141298250989604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259417176) (lf 891795194289242126) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 30238650343447) (lf 9298059816646293913624) (lf 1071984262582747240) (lf 30238650343447)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 137449758998602) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 81371779514388) (lf 3318163) (lf 3318163))) (node (node (lf 999903581619609750) (lf 7896107269240841109532) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1646665) (lf 88519812939784) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 1125982378402398230) (lf 3391789) (lf 3391789))) (node (node (lf 1532077) (lf 9150422816960100646942) (lf 1532077) (lf 1532077)) (node (lf 1071978771065200838) (lf 141302814277646) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1648379043718479918) (lf 891795194289242124) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3178861) (lf 891802894092255268) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9887797121271134789636) (lf 9298059812248247402512) (lf 8707809066472044118084) (lf 9887797121271134789636)) (node (lf 3825639449) (lf 7600977388355065577518) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 108862456250418) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140443) (lf 91267384262670) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107210772) (lf 6862900449926877265948) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 9372026963314640552008) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 1157555961956515948) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 7305793440084505690132) (lf 3244303) (lf 3244303))) (node (node (lf 1315075283132653572) (lf 9371909845535072895004) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912455614601) (lf 1157555955245629448) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 7748515291257270468616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 8707908120375079010326) (lf 3506497) (lf 3506497))) (node (node (lf 130304812884133) (lf 8043744273325080887326) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 88520618754068) (lf 14027448521) (lf 14027448521)) (node (lf 8855513644349823500462) (lf 127550328553484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3252619) (lf 1044926379994791974) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 2483134469) (lf 3473791) (lf 1071964470836232242) (lf 2483134469)) (node (lf 7583703085) (lf 8043618178033072422952) (lf 7583703085) (lf 7583703085)) (node (lf 14631485651) (lf 10804936730) (lf 14631485651) (lf 14631485651)) (node (lf 974931) (lf 130849266286604) (lf 974931) (lf 974931))) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 8781695123058330501190) (lf 82209907429036952849072136)) (node (lf 16845889723) (lf 9371846809433940754486) (lf 16845889723) (lf 16845889723)) (node (lf 52232909840411) (lf 1157555959272161348) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243729007) (lf 1044943972181000206) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9150548944137946316878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 74770146246664) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 8707908119275567382548) (lf 3490073) (lf 3490073))) (node (node (lf 126456052383911) (lf 8043555122140730982430) (lf 126456052383911) (lf 126456052383911)) (node (lf 1679437) (lf 17247584268) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1044909888260341768) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 107760058925082) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13745036271623) (lf 6198817656675055681552) (lf 1044950569250865202) (lf 13745036271623)) (node (lf 1378133375436881971) (lf 9298113868637915480104) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14295802005) (lf 1157516374705487908) (lf 14295802005) (lf 14295802005)) (node (lf 138553767657652) (lf 882786895388639246) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 10182981059645553156100) (lf 7895981166252251250712) (lf 130849803452490) (lf 10182981059645553156100)) (node (lf 12684992669) (lf 9372062982216054931510) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 141300532691014) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 1071986461069115406) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 8855256896282189807644) (lf 34636696870935) (lf 34636696870935)) (node (lf 12027664488512367419398) (lf 9372062999808240975958) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15638241477) (lf 6124994647185017716744) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 747680004871340054) (lf 3309861) (lf 3309861))) (node (node (lf 128104984289447) (lf 7896026205547059920926) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523139599) (lf 10804936718) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167116) (lf 747678904554258444) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3318163) (lf 882795691481907236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438246537) (lf 7600842263873569800208) (lf 7748524331441874059332) (lf 109962438246537)) (node (lf 65424633258007) (lf 8043708252224643252268) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 141298384650278) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070709319761976) (lf 3355656206) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10256777031044749778950) (lf 8043744270026546003992) (lf 1126030756914577518) (lf 10256777031044749778950)) (node (lf 12819292335) (lf 7600977402648716738632) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1071972167417741345) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 738671710668357652) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 7896125283639350624284) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 725160912994074632) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 747672312853348360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 882787998256103446) (lf 3359023) (lf 3359023))) (node (node (lf 128655344124076) (lf 8043681222930297585694) (lf 128655344124076) (lf 128655344124076)) (node (lf 130856783569094) (lf 10805493774) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507192058063) (lf 7919058956) (lf 132507192058063) (lf 132507192058063)) (node (lf 3211631) (lf 90167872929828) (lf 3211631) (lf 3211631)))) (node (node (node (lf 43433863553039) (lf 8043708236831480463376) (lf 8707908145663846449220) (lf 43433863553039)) (node (lf 8120639513) (lf 8855364992568851546158) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 115459526115378) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663447738) (lf 115454224252942) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 101715094462613) (lf 7822131141761518780444) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564857) (lf 8855365009061525962828) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 130852689199214) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 882786898744475668) (lf 3457297) (lf 3457297))) (node (node (lf 125905692598437) (lf 9371927859933582409756) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 17247092748) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 7748524298456525225992) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 1071939182606008342) (lf 3195205) (lf 3195205))) (node (node (lf 61027123585039) (lf 8855419026968287068190) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948557) (lf 1157540562887917588) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 137447141163020) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 1125991174495420454) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 4630814725) (lf 6420151563962208682000) (lf 945864778902454322) (lf 4630814725)) (node (lf 11879702701) (lf 9298059825442386935848) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 108862456250394) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 679987) (lf 1071972167417741324) (lf 679987) (lf 679987))) (node (node (lf 114359947894920) (lf 6862900447727854010392) (lf 1071965570885075014) (lf 114359947894920)) (node (lf 4094124061) (lf 8855364996966898057270) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 1157562556342026308) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824415) (lf 127550328750094) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 33537051025421) (lf 7600842270470639566876) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857246212) (lf 9371927887421373104206) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 945830694041534472) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 9224434967738883866644) (lf 3244315) (lf 3244315))) (node (node (lf 31338833174565) (lf 7527055295275178770462) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 129753177489420) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 1125974681821560840) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3457357) (lf 7919452186) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666230281) (lf 7379409277394614468624) (lf 1126015363751493682) (lf 22541666230281)) (node (lf 11363464596172608667668) (lf 9372080988917983051816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 52232641470535) (lf 90170758610980) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 1044916484389896206) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 7600878297068635340824) (lf 1044950570190569554) (lf 117110136348821)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 127554154201162) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 137447141720078) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 7527109337371195686940) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 9372063014101892137072) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 675614715862499336) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 882787994900512790) (lf 3227943) (lf 3227943))) (node (node (lf 128105521160357) (lf 9371765731446508404766) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232104534031) (lf 108862456250382) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298226494919463764140) (lf 81368826675212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473761) (lf 1044925280483164196) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42332338626565) (lf 7379517363785671557136) (lf 891820486278299716) (lf 42332338626565)) (node (lf 105015642742935) (lf 9372026947921477763116) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176198) (lf 141298384846886) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523849851) (lf 747687700647411726) (lf 8523849851) (lf 8523849851))) (node (node (lf 118208171548823) (lf 9298239960631389061144) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325167) (lf 9150512912042392404040) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 141301337997394) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 891794094777843732) (lf 3178761) (lf 3178761))) (node (node (lf 1319071) (lf 7896134290838605381660) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877828) (lf 88519813251080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 945830694041829384) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391797) (lf 8781541974282720559126) (lf 3391797) (lf 3391797))) (node (node (lf 11068532865974057410572) (lf 8043699237328807100446) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465169) (lf 738678859507204116) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 90167872618508) (lf 140203773485263) (lf 140203773485263)) (node (lf 3342703) (lf 8707908128071660404772) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9961593105863934074886) (lf 8855391997673941401616) (lf 1071964471373447236) (lf 9961593105863934074886)) (node (lf 16711622839) (lf 9298113871936450363438) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 141303082745906) (lf 16711885015) (lf 16711885015)) (node (lf 1144052309766652090) (lf 7919255566) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 6789122479188201341064) (lf 9150296715071022415900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548473) (lf 8855419052257054507084) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 137449758998646) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 8707754996888236507156) (lf 3277077) (lf 3277077))) (node (node (lf 125356406538405) (lf 9372080982320913285148) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107132035209) (lf 10804740108) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 891787500929466376) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 91262820859930) (lf 3162439) (lf 3162439))) (node (node (lf 131403519221927) (lf 9298239963929923944478) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 1157555956050935828) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 1062957271447273484) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3219847) (lf 91267384557606) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 4764803079) (lf 5829873768000938803216) (lf 108859570569266) (lf 4764803079)) (node (lf 11879686289) (lf 9371864816135868874792) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 141302814277658) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980418773) (lf 1071984262045827084) (lf 16980418773) (lf 16980418773))) (node (node (lf 15944596496389) (lf 7895918115857467949080) (lf 1071972167417741386) (lf 15944596496389)) (node (lf 4094009373) (lf 8855392018564662329398) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427474) (lf 945864784204152902) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445881521099197104318) (lf 1044950569250865166) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127663781805736230924) (lf 9297942725255005323292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276964864197) (lf 9372062995410194464846) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1712289) (lf 74774709649416) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 747680004065935382) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 8855220868584682405918) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815684) (lf 17247944716) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639725) (lf 107756703039500) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342675) (lf 129750291808282) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 8043492064049366286352) (lf 1126027458379579442) (lf 79790579942186610048679940)) (node (lf 103915996881045) (lf 8043618180232095678508) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 1062939682818326564) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 1125981278890524686) (lf 8523800631) (lf 8523800631))) (node (node (lf 116560313417877) (lf 9371765728147973521432) (lf 1071972167954841682) (lf 116560313417877)) (node (lf 4228309023) (lf 8043735281518988918842) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 130852689133642) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 7748308132271480815636) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 8855274910680699322396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570236615) (lf 10805583886) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040927463) (lf 891787497707880456) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 1044917583901769750) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034123400) (lf 7822257243650597011486) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61029271330831) (lf 115454224113678) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 81371779465228) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178857) (lf 1125990074983792676) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42333143932933) (lf 8043618164838932889616) (lf 1071964470836281412) (lf 42333143932933)) (node (lf 855785096552431766) (lf 8043618181331607306286) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 141298385207334) (lf 1777753) (lf 1777753)) (node (lf 8523833435) (lf 90167872618510) (lf 8523833435) (lf 8523833435))) (node (node (lf 117659959230615) (lf 6346391615862070296604) (lf 117659959230615) (lf 117659959230615)) (node (lf 516153) (lf 9298113886230101524552) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 127554154315880) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 1062930883168059412) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 1157552656710696968) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 74774709944328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 82471291535382) (lf 3375425) (lf 3375425))) (node (node (lf 12684992677) (lf 9371873817837565493278) (lf 12684992677) (lf 12684992677)) (node (lf 7583965257) (lf 141297176690708) (lf 7583965257) (lf 7583965257)) (node (lf 131407143362735) (lf 107756703334412) (lf 131407143362735) (lf 131407143362735)) (node (lf 3457393) (lf 882796790993535014) (lf 3457393) (lf 3457393)))) (node (node (node (lf 26939175854093) (lf 9298239956233342550032) (lf 1044943972181033030) (lf 26939175854093)) (node (lf 12416524441) (lf 9372080992216517935150) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 141304022384690) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 945863679390810126) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 32437673631771) (lf 7600815248872875294748) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 9372026965513663807564) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 738665108095467528) (lf 729121) (lf 729121)) (node (lf 3227927) (lf 1062930883168256020) (lf 3227927) (lf 3227927))) (node (node (lf 1324083581899038726) (lf 7379454321087469649950) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8560262138234951729288) (lf 91270269943820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941739) (lf 74774710140936) (lf 1941739) (lf 1941739)) (node (lf 3342663) (lf 4966465562) (lf 3342663) (lf 3342663))) (node (node (lf 131404458746023) (lf 7527046293573482151976) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107603027) (lf 88520752775190) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 945864778902454284) (lf 132507192107185) (lf 132507192107185)) (node (lf 3441021) (lf 1062940779444273190) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p28783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e1c1855181863213041d045638ac61594294460b8d66182a8bfc5830bc922c644e806b116145f63b082ea939b17c42e34995939a01bc0368994939b27340358a60a2d745ac175517b82da07020a2c157028945e636a87bca2ef061412c51758d9e1faa8b9c5030e361ff43d947478ffa1d1a264c159099145c63fe87a28f731b4c3dc8502a2df0564262812689931324093516d8966163c0ec839d0e961e663dd8798a2d71d7c403c809100d1bf63fb86fca2d31ff43ab5167821e02e238bc7e70e2d45962978324a2c7152429451618afa16da8afc53d02f12df65be8b7b061531266248c4b061545760ad91410a320c2a8adc11f046e1c748acc7ed0eb1455e2c28528a2ab150c29451538a5614a207bc15b01ed45461d9833097b72f645ed830a9127055c0ad8892a29f1a642f2514d8472069c0bb514b8b0244f28a4c4270819451e2a48190a28b11fc8a051438a7214a207dc15b090603ea8a0c15b01f5050e0ab82cb02851b9637287f70f1944fe86d878ca27b1514294513b8e6e44e63f386e6887714f42944435887610d428151378856103289ac5810a51449e3fe871aa2371aac2fb8c7185d61f7c3f087648b271a9c355859298db10a42064c118a7614a23d6c8090f591e6e404879a8f8f1fd43e34a7f848a05e2380c7d30e0129a635986af0d5a29fc53e858914d130063d7877c97bf446c1c646bd8d7a000a5c1d1210e652b3e00687910006446438b46cb8d961dd2362c0030c6b1b1c36245df959e304417a86350b021abc356866f0cda05ec359851d0a26142c184830304b631f43078c7118da2e0c0e181491762177c2f1852921d214cc29c8c0118ee31941cf812d04a20e4c4d445df8d661ac435785230a8a14fc2ef86270b622f7a5c1c6b30d5a17942f48545170544268848330959f184431a85810d5a1acc28e850b17a2008c56785e50bd230ce2a283c8959f18d42c086af0d5a19bc17a81c303d6142c18481490c2205ec181825b17a218442c086af0d5a19b430b8cd7198a1acc358851d0a32144c89385e30a46151429f85b10c4e32bc6708ce9084e0ecc1cf8379192630cc5675127890e0eac874838d224e1e540c191338d961cea898c73b066a448e365877e8e2b04b408680790e2a43d63fb86e4a1d3147428583c921ab114c0704c33868e0d341918c9297bf31dc63a8c690a3a1464289850b093e31b421383b318ca0de41cf834d159f0e4c5674b838a3a2a5e28583c88f1f1f9c3c746358d5e1ab42c286350cd91e7600b816a8d771b2c39846358c6a1aec3ce4a91800643a40b5479d8f3a31c237ac7f50de91e763078c7c8f23044408545c38b8616fc54b47358fa61e72389c02b03011aee31a86ba8d87008c0f681828d77184430b8cd68c6b121c2c2817b0d661abc356851d0a260c0c17a866f050a1c4c294825b0c6a1aec87a91270c2233c4662852d0a6614e46708ce9073e324c2f8839315211aee35d861119891aee35d838d0c2233c41d88cae8d771e3435d87790c2233c4657852d0a7200ac1d88ce119261afe1a683308c6b05ec17a830304b614a424386b10a3a142c63c8c6d18fa1afc87a83c721aa31a43c6802b07621aec3bc83350c8218d454c46bf98fa31e46368c11090e300401382510d7e1b0c3c686bb0e6a0604296853b18ea066c61946c398da43541c683ab06891afe60084870866101435f838d07722ec235fc6bf0a7630ca35fc78d0f1e1e4435d86bf0d861bf435e871901a2000c08580e30026043c05d8bde8e27161435786b30a461c4c5c1912318ed2e0e608848718da148c35886af17060e5c1c5878b0d6e1bd43138629220e10441188bdf225f044400680aea25b17c457747138b0a1abc35687130cdd44a629186b30d62147428c854106f615e23b6c1c702f11c4e243871322521db2895c1c702e944a628e850b03960f3430885870a2614741d28cc517a22e7c1dc81ed072e299a893c6110496301a892c4270c4d1db629186b30d5e1db465e91238b62078464751218fea1c9a3b6c5230d661abc3b6838f0b5e2e641ca90fb1915447e2918c8f8d621abc18182fd0c52441c123476d8a461acc35886af07161e2c35b876d191e16bc31391070822109c5fa90fd1915323e29191070a3a144c1d286b30d621abc18182fd0b620784621c2470c511c4e2918285090e1acc3578c231982447c1c7912117ee323c67385b103a207846218b9b0026044408580670e261b763fa86dca243148c883511f8a46121c35986af0b5e339c6478bf7220f1ac4357842b0c4d323e29186b10d5e189c2088427220e323a88ec38b2237000c3c791198fce1af288bc63d163d43ce00b816694731acc35790f3147144561c980170716444e88083128f271ebc3c9511187260e2a887c3b1221b0e34885c3352213437c3c6510787260054882c38b22070c5c880c78b21ff1fd43b650fd802a0c5a87dc427064d43e62028626a1ef0c641cf50f58a3a142c22983cd068943ce35986af0b1a163c53d50f1998a28ee3088c6c947328ec2c48a38a1df009c1288180a1db05a4875c00321d31c9c3fa86b4a1cf004c0e9839721cb044403350e387260c5a870c6b10d5e18a286fc7f70ef14376229840ea1b71fdc39a50d987620cd286bc6b30d5a07ec2f250d598f231b463483b10719434e0158182a1a3147428c833706f1) (q (ReplayFast.packedGroup 6 0x1f6c36687fb0d0612dc05b89328163283429686b10d5e1acc0b186290af202c418382fd191d283635686b3155a1ac45578163151e153c3578ab10162336c2c48c831525216e0b1885b0a720c9242dc6ad1546144c28e80b10d5a1abc55886b3155a058c5478c510b120c3c64547a38d621abc318c5390c4d058e35686311526058c016851d06120c1c04d91b310b518c60b1802d0d661ac428e85190c621e8c18c8383225214b42b847a38d5a1acc55686b1155e18c4506855104da058c01680b10d5e2ac4351851d0a32144c1848303154611a4257864f0fd21b343d18c2f10b600dc45f80fd013a2a0620c830d073d18c60b1802d01621ab435886af0a3a14642898309060e0c0c17e8a8117c215341c181c106320c6c5518631048a2f6c5fa4be1950202c428e851319b6159487b8b638d621abc3134a8181621474289839f0d5a1abc5588a8102c600b43588aaf0d461464289830906060bf41868319154611a42578b630a9a193c3f486cd0f46106404e8bdb81fa22fc0518be096c71abc3568ab106321ac418d86b3155a058c016858b147a0c1c1818bdb0381058e05886ad0d622abc3598aad0d5e2ac428e8519060e0c0c0b1854d0aa228348d48b63070607042c585890a7a28f4549816d063218c28d4c6ad0d662ab43588aaf02c61544506804710b646a454991b38d5a1acc55686af15621624058851306120bf45cc805b024e24ca8d4c0b11907147428983a497b705b4318416381621ab43598aad0d5e2ac428e8513190616245498a8117b6058c1cf4a818d5a1acc55686af1562162c51e80b10d622abc18382fd04da09a45068a81191f05b40f44bdb8d621abc5ed8b5f0a5a189a5edc6ad0d622abc55184690d5e2ac4351864f0fde1b443a086b3155a320c2c48a930b1628f4058851d0a260c1c17e8bdb075207a418d815f034618c40b68a0c990702c435686b1155e1acc55686a316c6336c1ba8bdb19061f7436787eb2352323c55184690c9d323e35686b1155e02c45b191a919b60db41ba86b3155a2f6c64187dd0d9e1cfc6458ca7068e1044647846508e222fc0248a0d0342068c0158017066646c618a91afa1fe1dda8d4c26d04de283402488be991f02c45b18cdb06ea1ab43598aad17b6320c3ee86cf0fd61ac455786a30c9d320e05886ad0d662ab4351851d0a2617e41ed8c5187522a4a5edc213042a2834023885a82c702c435686b3155a1abc5588319152616245b1837519b502c6299857f0d5a1ac455786b30d5e146428985af02c602c4234846d08e22a8c54788bf063210c405a8628816346a42c386ad0d622abc3598aad0d5e2ac4351851d06120c1c0588933096e0a8c365868305ce09b413787fb141a22fc36687db0bf20f7c1f18a8f10b6012404d40b197b6027435991a90b0e1ab43588aaf155a1a8c628864f0fd21fac3f886cd0d9e1b4c3fd87dd0e1e02c445f815301d600b4617885b016708541f185f881631abc3568ab10d4602cc0588aa3150212bc14e868298a309bc13488bf01622a025edc6ad0a260c2417e8bdb17c304a44994bdba352161c35686b1155e1acc55686af15621a8c28c8309060612dc15186830d961fec173826d04de1b3450688bf0fb603f42fc804907be2a3a365c2a3096e193c34184fb8fd20c463fe87fa82c7058c0af8c8e82c70c4404e86ad0d662ab40b18a0d04261ac4557826d2352161c351851906120c0c5ed864f09f611c42fc88bf0fba03f4367802d0e7e068a188c6ad0d622abc0b18a0d04da0fec35791a915621a8c365831117b62f843274c2f8a3a0c24183809a97c31a8c35786ad15621ac455791a907f6058c506826d0d960c4455186b3155a084c2bf85af0b0e147428c84fb08ca11b42fc8aa9151e1f7418c86cf0a521cfc19d81a3005a0dea5edc6ad0d662ab410986b1155e09b48d485870d46147418483070fd61fbc36786d10fba1d042fc81a307c600b404d885a8d9711a4257864f082e45c43f4431182c61acc357857f0b5e16c40e891a90d5a2a8c188842b17e10c463568aa30d620e3c35786b30af20d1c18c83110d8f08c431443118622441c5f043118622005c3ba81658d7605aa0b1c6b30d5e15fc2d7838f0b6207448d486b1060e0c0c17e82f50326189c3148529220e1044213823102da1b2c2a185410d8e058c5f28bdb005605943b9cb8303011b1e183830305fa0bd46178c470bbe183462441638026058c393872f0d6e1b1c3998773062e31443898c828d9730f46438bf100261b2c0b151ad8e5e1cc63d787728d971cc43658316a35315fc35686b1155e1acc55686af0a3a14642a685510a9e283454785330b6216bc31391a906320de28d5c7ed0ffd1c4636a8710a3531ac43578307060614a4314854902da06f22f5c42f0c4d17a62f585270bd1448e65983b119e93336666860f19d127fe2a889fe8daf1fd436b473b8e76448c19951a788a60d128d2c53323471acc357857f0b5d468635684eb0a41467e25f8126a33b0b2c0a4519b843a05b40dd4911a3360a6414a8910a337242c1508942a33345d43b1518387da460a8cbc2f50a1605222d4c5a90a514656287918ca327140c34988070f6102de05b8124854f0a9c8c8c1590249463e153916ea31b0564093518b885e02f28c4c40b093d461e2988176a30b01bc0368894a3070c641bd4b87970a) (ReplayFast.packedGroup 6 0x35c06c89f901620afc1758099110201fc09c43598a320c24181912501f101fe35986ad0a320c0c170821100fe28d409f804913f2035c8a041398d5a1acc3588b37015211b45738465165a13cc384910711b209a43b087230d5e2ce415181510d462dd406b80d913f202c415f82eb027e08440418a3500922d22054c6ad0d661ac459b8709220e236413487e90dd60544351851906120c0c3278359013a02a407e8b27005a04e43c1888121c21e1c04850e18d661ab41ee83e103de2b9c18c8b028f0f1acc356820d0412295c0e28a7c8f07010c0228a1882730c2418186ad0d661ac459b8709220e236428c8359013a03e413486af16721a8c3f4864b0ec21c8c15181510a3a0c1c088813b165a035c06c89f901620afc09c82eb00fe1cf209dc7b30e461abc35686b3167212dc0a886b1166e1a8c28e8309060e18f405880d513f21354281813b01021cf604c888086b31ab435886b3166e09a435187e90c96193c384910711b208c439e91290d5e1ac431583090606146407e802d0f661e0c35686b3167212dc0a88b370d46142c3c3830d0a72109c5f790e106322b9c50c804311020f84281835908720ca422b8b2ca1c31ab435981ef0646016c02288808f0f4384581853b0a6607bc3c3858f17e944a635786b1046218ac892c3bb085e2c0a39ec54d0d5a1ac43598b3704d21abc59c82a3096e0c1c1818b7316ea1cf4076815f169207040cf8a34a20f09a40a884710142039a3a0c7e10e812f860a98be0a1af1ac435791248ec70bac07487630e171fb43854ccd8ec60baa641c6b30d5a15148bf4c518a9a193a627c64f23320baa620c15301d60244617c70b0fda1bb2601c51d0a260eec883853317ef14e41cf47a98da61ea23adc8090eb52d0e8b9811c9607147428983a095ff1fc4574c7bb0e1d2b8610585f895a703648a04aad8546047a50cc6b30d5a28642a78aac94331acc3568a1915cd2abe183830322f5293635986af148314cc2d847d98d6e1ec23d1c5030eef1c2c3f687b48da31b4437747278fb21ade4048720895b46ac3d24437893e19b21ddc09d03de1acc35886af0d5a1a8c28e85190f4629343158231048a2bfc299852d155e322c5a18c4119b6005c5698ca706f20d345708ae915ce2bac256846907b615440b487270d6e1ddc1dd878714810eee10782a10d061fec3ff86cd0d9e1ecc3ed87a50a0617d420b83bb086e0cb2569caaf15fe14cc5268b030816114c5694aaf95fe14cc52686af0d6218ac1228aaf03dd2f8607587df023d2f6e35986af0d5a27f42c489f896072bfc2998ccc95ff2d8c526d1a503de2bfc2c78a4d0f0d2bfe2158ccc95a7300c63b830305ea0974674824f0161293635886af14992abe3c3858e94d303b406f458f8d661abc356858f14d22ce2506cc7719d20c0c17a8a0c955b155451a4aa399260e4c6624a198aa22862547c6b10d5e1ab459d863d16612a1e281864f22ea1ed2534c58d14b129361228a1f8a7618a22c7c6b30d5a16242c78a5683771acc358851d0a320c1c18181bb06f6150c2b747a3885e1e8a4a9c375064524ce18b886da35a05a22bcc6b30d62150c0d9857083df07bc8d286ad0d5e2c143598aff0a260c2418382fd03d229342bc83070a3a0c2404c46d58daa1bca3a2c307234a1d122bcc86d0af2049c4a948c998be184462747dd98ea184467047578a7605da0b7c16d02de438239ec15122b507be0af91a50d621ab458186af160a1acc57f851d0a32144c184830706060bf40f7854d0a9e15445698a1f0e7a21b40aa87dd02da05bc543829d0eae04a44a98933070206fc07e854911921fbc0508bf70be22fd2499c269005a01244648471014203ac11b91690e111d5e35886ad160609a43578b05053a1acc57f8551143e153c569809d046e1d5c3668709126600b402488c908e203aa499c54d0a3a14641c1842f064d1fbe2c190d68fbb1ab43588b030d662bfc0f7854f15a6154450f873d10da46943578b050a260c2417e8a4d0b162e6402c853b12a629fc094473d8a3a0c241838047013507be4998a930d5a2a3c543853102be1ac458186b30a260c2417e82450252254c5518a1f0aee15c429f826d0d5a1abc58282fd0a260c240948953054612dc0a8851906061fbc43681ef005a00dc07e88c883df1acc3568aff07c6084c3578b050d460c1c17a81a30e7a1cfc36686cf0ff61bb43b187dd0d06023c17585f703de080453447ef8d661ab457f82130d622c0c351851d06120c1c04d802d008a068c464874108e21b443f7864e95471ab45478a87126646943578b050d662bfc28e8309060e05b40dc8a4d013615e44364a938a621acc3588543035615c2506ca0d18b52a3e35886af046224cc2988628947b183433f4a0d84b627ee12680b0926714ec17e86ad0d5e2e543588513061218a4122812917e2254c0888c1e90b70c4c8d681668ffb14cc31447df8e361ff438445b98da21f7a2dac5b90a4a16d23c3c3070e8b0bf40f445798b1601645cc45778af2148c2bb414b8162031c04e82630d661ac435786ad0d46144c18482fd029627f44fc89fb0a9e1b2c09488fa8297030c285830905ea052a0b1c64f06b61fbc3f08786816f1b543a240b190b61ab43598aad0d622abc0b18a8f0a9e0f7c3578ab10d46144c18482fd141a14b431480b1147a083c2c582a10bf2))) (q (q (ReplayFast.packedGroup 6 0x1ac459d85eb11b611c41b1802d0ce60544134807f0d4614642858bf11996193c05187eb0fe22ca43f687bb06321ed43878b0501d20f6c25a80c3086a116459845eb86c600b4339815102de1abc35686b1167601fc35180450092221451b821507c615446658ca5077619243f586270fda0c643768b0500b602421ddc6af0d5a1464285843d08ae2cc20b1c3df0a9e11b40b1416f8a7209a435786ad0612144c17e816f160604a452c8b05023a01844bb426987761c6c2f585230a4a09a22f5c3bb16061abc35885ea8e4710bc192471f8d5e1ab428c850b08b21c8c38ec49d15611c6e1dd851d0a261c6c21783a08e3705bc5b146d38a7629fa318c4b7155a18c434146cf88a6037208ec6b30d5e04740f746cd86c60c8a339c53921ad127635786ad151e1274598464d82a609bc23880e715fe193a318c8030b1f1eec38f449d8196301a134c51d0a2629345fb8528839307244b78945020a23ea0e4c26913960404563416f860e0bf40a5c53b0a6607a2044cb95183e04445f840818102147418383090132144c17e81270d5a052c1d281ef0776163c0b78b99011220b20b7cc21173204445fa414b8d661abc299857f0b61046e63885f881030c248cb851d060e026428982fd024e01fc35886af0d5a142c18181c50392071c64183cd02de046c0f487450a660e840a590d7037a127c33985b5010218c424e89750aa22422318c07f0d621ab44418551108d16d61b1804e893b144c285849f0612465c3568081093a09a45bc8ba700fa2d4224ec07f0d621ab45658551142109a608180ff13e9046e28e851303c20e940f78a0d0a260bf4184812700fe1abc356858902362f6c4bb80ff1599052e35986b10a8215c41a08361029505be0e281c90a9206348a1814b8a3a144c1d0816f0e89022602d805d122502062858513093a1474183830901321ab45ca8cb916be2f1c6658ce500fa124443e407f8d661ab4289830905fa01fc093897280ff1ab4359851d06120c1c18182fd05ea01fc06180810136457444088d9011207bc02d8b4901ca0eec5b9411d8b6a163c5cc40a9860e0bf4557816d0aca468c0f440898a3a144c1d083a50a6a161c35686b10d662cdc18382f505fa0c0c03f80c30102457446c826f08e20c2404d88810d5e2ce415184b702a21a8c28c850b21ae1a0c3fd86cd0f661fa4325845b165a11042218b9316b60224281408180fe030c35786ad0d662ce415184b70d622cdc351851d0a32144c285830305ea00b43268b270c62020446c847104de02a408e81ef23020e941d08ae70b0e109c0a586830d961fec50c86cd0fd2192c22d825f165a062422084450686328a08ec1510d5e1ab43598b39096e0a8c016864d164e18c4367826902391b3e38f86d310061c6c36687e90d5a1acc016864d164e020446c86af167212dc15186b1166e11c413786a3147a192a08dcc1b072e2de2054c1510e790206318807f01861abc35686b316720a8c25b81510d622cdc351851d0a32144c184830706060bf407c80b5013a2a2408d871d0e3e1b3c369875910060204341815f0b0e07a4054463180fe030c35986ad0a32144c285830906060bd40a389f902022ccc24f863111b2300c07c464d80fe030c35786ad0d662ce415184b70d622cdc35185190a26142c184830305ea11a43b0814713f2040459984a3093e19541fd867f0ffe1b3c3d28417013a028c32647618d5a1ac43598b3708d21abc59c807f01860a8c25b81510a3a1464289830906061d8446c80f9013a046c38e86cf0f4a106418683a107751d86234815104de028c39ec0eb0fbe046a391c30305ea0972326c0f911b118c635686b305ea142c03f80c30612051c4fc851901922cb4232c40508b50d66202843084d31474184830700b61cf209dc53d064d04e629e832481530e94042c58f03dd01fe03f86cd0ff61abc35686b316720a8c25b86a30cfe195435786ad0d662ce4289850b05fa0bd41488ac90cba128c599408184d208da03fc6af0d5a1acc59c82a302a21ac459b86a30a3a146418483070e121fa403f8a8901022364238826f01d2039c01680a301362c9c4408037007228d4573808502be05b452b8059015231441c140a9841a0c3418c81ef07ba45b2042c6a3060e0c0c62881c081031ab4359807f15121ac4357851906120c0c04080f9016a0eec3188b0281031fa435686b10d662cdc351851d06120c1c0548b2d08ca0204440809b0f0603b40218045146a15dc1368b9517e21934088813a81031ab435886b3166e02a459684650f661c8c3578b39096e0544351813905be09b41328a3501620d6406a80ed13f21354281813f010a02045a441398fd21ab4359807f15121ac459b80a9165a119409c87610d5e2ce415181510d460bac325863d016203544fc82c1057629f40e58ac886b30c24181851901fa1ab435886b3166e11943d986af167212dc0a886a300922b9c1f0850309aa465c4fc41398d661ab418182fd05ce08441068a3514ae05b412386ad0d621acc59b86a301da04e432740a98d5a1acc3b086af16720a8c0a886b1166e1a8c06b80d913f202c413282bf01520baa09cc54d155d02a635686b30a3a0c2418387870e7901fe3b087230e121abc35686b316720a8c0a886b1166e1a8c28e8309060e09a488388d9015213cc232846908da2cb45938ae706b2) (ReplayFast.packedGroup 6 0x2e6c08e8a39077216fc438464d860e0c2428e8099232e1ab429386af038619bc0e585130a461acc0e385b1074a177c32385eb0c3e142c336849f0a32447c0ba8397072a316c64585430a9206a41c083228c3f21344348071107117ae35685270d5e070c33781cb0d6617a42ef81c70c8e147428985230b620e9418491970c3e2e645cd85eb0772193451c461f8d5a149c35781c30cde072c35985e90bbe071c323851d0a26148c2d883a50a1619b424f8309232e0bf4093807d223e05d435183b90c3e01ac533805b122d1a8e62e81a916cd1936035861e8bd70ee42f546478a3a144c29185270d661abc2d883a50a162dbc5de8bad1796151c2a48397079a2f345dc83b10bd5070e1849197060e147404c85270a461acc35786ad0a26142c25181c30a8a0f242f481c5039616c41d284910c9a1bbc28982fd0612049c32386a30dce125c424886b00c2209a326c1c30d661ab428e850b0a8a0f242f481c50a46149c35785b10922144c1d281cb09460c248cb864d0ddf33243068cc48c9b144c17e8309024e191c35186e7092e1934527895900c22bb2373ccb319da0ecc1cb8aed129a04044ea46a39856306461083b3072e07bc5768663156919361d9806d194e0e5c4eb4647974618345cf44918a3a144c1d2850b09461acc3578b6f177a2e9c5ea8bcb092e0e5c2fb41c38a26142c2518309232e0bf409383070a3a026435683cd0386306c6648bbd198212440e581c90d1e3312248c6b30d5a12443238c5703da214c42785bd10a9191e3568549193633141de868f10e9124635986ad0c8e01b4037899f0b7a26820e1c5130a16128c1849197060e147404c82f5038612441dc83b3184633d465584970a920804324883f00e22142324c06d00de2672248c6ad060e0bd45e68ba717aa0ec424b8bb90a9208045e8868f00fe170453c41c38a1614741e6851309460c248cb82fd024e0c1c04c86af0d5a12446118b9b179a33d424b8b1512b22c5c43789db0cb601640358ab9149e070c53644918a26142c2518309232e0bf409383070a3a02642488bd5185619240e281c70c3e191c42e80ff104519265d185270a461acc357851d0a2616c41d28ced072e17aa323c61f00d6245c0808a6c8c3f1acc35689df13ba16fc4cc44918c3e125c2488c1d0ce6125c5bc86af0a3a144c1d08c15072a07bc32c8af08c3f1acc35786ad16262c5458b85bf0cb629b40e58ab88bef2be457b858b148917ae0f786b30d5e2bbc2de8a430b162bc22bbc12d004201e400191190dcd12760a880a304d603aa221c61f0a5110e635582130aa617e210fc21f013110d62e3838907b71e4c3ea43bb89c21a821bfc4e708ad03d607a80bc86fb0df428b837e87530fb425d852086f71aac2fb435b87ea0262134c2a30d01099627782d90d41068e297895282df141428483a482c711d427283e70a4104f628187d9027d047e0aa805b096a047a094c151053e016408f412584de11c406ac5030eee039a054c73b0301026e19083250a6a0e92044c26d034502063f180478f761bc2022c21507c60232021c0430a9a05bc13486af0d5a1ac459d86a306121464289850b06060bf417a8047005a15e4040836d025225dc0a8804511b609bc238864f0fe21eec38780e90186117412f871c808b1abc35682fd04d2144c184812912ee0544021804701020dd4016854d02de1ac459d851d008a01244428a370c4e09b4044805b23022c12044c07f07c60854351851d0a260c1c17e80910de21eec3a187e3034602cc0af858703d20ea408e408182de010c02382690d5e1ac4359830305fa15dc0dc8c42808f147428c8047011202041bd40898d5e1ab43588b3b06120c0c134851901fa236c238826f00861534351864f0fe21eec38781530112030c07480470a3a144c18382fd01aa0c645828129013625dc4429107006e016c5458a370152047206ac6af0d5a1a8c021854d06120c0c134851901fa236c3588b3b0112030c326851305fa2ca4051812512ed022604080470d5e1ab4184830304d2146407e88db0a3a0dec339871e808f1abc35686b116760c2418182690a3203f446d826f0086153435184710c9e1fc43dd870f02de1acc28582f515d615bc2a0854304b62ac4023845d0939011e35786ad0d622cec46d847104de054c184851d060e030c1dd80e8808709a4184851305fa0494021851d0a32011c0408378808f09a435686af12ee1ac459d807f15d6153c04440438d5a1abc4bb815104d21ac459d807f0d460c2428c8303061a19cc0238aeb07be153c2368bf119960f6c016816306b60b7c173826504da09bc3c087890f0a2ac451b88db10121eec3f6804301f21c843f886ed110a030c06c80d50c8e024459889fd022210e409e43db80fe1abc35686b11676153c184851d0a320c1c18180fd16be236c1ddc03901362212023c6ad0d5e25dc28e8519008e02041c040478d5e1ab43588b3b008e09b41378a370092236a023c363005a19cc13486af0d5a1ac459d807f0d46146428585eb11b611c41ed8551146e011c442821507c610d432584571662110c58283191652028c5f783bb17c9110e0a884b500b6024437986ef0ed61f843de870d0a06110c074443580fe0f8c10a86af0d5a1ac459d847102a21fac3f887ed0f761bb4387809101d6016c0518b0506322ca21edc6af0d5a)) (q (ReplayFast.packedGroup 6 0x1f403247c9846218b23e0c3e90f811e263c483408f83089430547bf8726104c87e47bd833e1eee00481668f6f09240c847b58d0e19d23d9c1eb0bde179a3d8c01900fa001435e86df00c91ebe2c0854518211e9607680ba8f2f1ee4408478987560e223c2c3890f070d1c1c783228f0310e486f83328eef00943bb477d86c601323bcc39707111dde1d983348ed717d43b4c5b90e7504960a981248c63054431846cb8d4e1b2a0ddc6550375099635682648ecf4614458449d88d61272134c6a704d11d963558ae08c9f1aa432746938d4a1a4a34ac6a50d29022e0aa808a8c971aa4325467d8d4e19f2048c155012102360aa808c8bf31aac2fc40eb82a603aa073c15301cd03a60a980e88cff1a9c33f46838d4e1a0a33dc6a70cf51a0635386808beb1aac2fa474d8ed61d323aec7bb0f111c963dd87248d731d7435c47058eba1c1237dc75d0df51b8e3ae86e28db71d7436d47038f5e1c0a37cc7af0df11b863d786e08ebf1f843cb47498fc21d223a7c7ed0f491c663e987188def1f4c37b47438fce1f2236fc7e70dbd1cfe3fb87c08db31fdc36c473d8fea1efa281c7bd0a051cee3db85028e531ed4281470f8f66140a364c7b10a050bae3b382ea8d6b1d9417540038d6a000a35cc6c9000510e635c8002811f0554047413f829e04fa1efc3df08710eee35683ba843f057410f435b82ba0d6a022c155008902ce35580b28de311ec8c146e782b2467a350c15723391a7e13c919a8d3b0fb48c0409782ba025a04ac15d012902660ae809882470564091412182b204820a3c157028d182635986088c0f1acc30346058d66181207ec15b01f903e60ad80f88d1b1ab435046538d62194a0a4c157029119ce356869e8c9b1ab434e46478d5e1a32321c2af099115e62a387ee886f1fb439f43cf85d6140c8bc876887971d7c17543c785d61dac3b4431d86120c74825861721850c76309861520690c2630786110c1a40da0e6c3cf0a120f2a0ddc5130a160bf417a84a30522191a058c0b10b0a0c72058c30901622a4c21b811d0d661ac418e85250ae215e433981ba816321543bb84370612215408e86b30d621abc28e850b06060bd41e3831d0a4a15bc2b883470326096c0588781004a1fac198877d0f5e1ce40e690f90c85073662f884902fd02c642a80b1063a147428583c70f021fac0e6864681630bd4181825b016117de404874e886f142c289849f086d170e86f8728886f10dc2c286af0d5a19b2054c02b015110de42a86e70bed0c76184811d10b902c66318c7f19f209340584309861231a43088cae86131b9c2e18855023a1abc356851d0a32142c1e388c90f0610dc1fd864d0de21614294866d0cde121c387831d08661174202873b01b2121c18482fd233e02ec39e8bbd171e2fa4012800d0ec11cf6184851d060e0e3404c878d0fee1de419a832d003e00941a3804d16991cee08e81cb03211c3e6708cc517a200941c6878d0fee1de435f870e863b102c18e88470c861acc358874310d6061439d873d0c721e1221bc6e70a3a215428583c70b8623243c1864d0ff6161435786ad0a2610da3fdc5190a16115c35986b119f233943fd8643161e1cec5868551030a288a2fbc51d0a160f1c66491230a16144c24f851908ae332466c87fb0bee30aa3c1c8550e89190e32186b10d5a1e0a435c6b10d5a01fc58f854f15b51c6e012910c8d831b0400145c38dce177c37840b1816233d435986b10a3a142c1e38cc90b86448c38d4869a3620cc2351c017062919363f583b11779191e32386a30d5e1ab4326485d8a5a14a242ac51d0d5a04743598583152e178a428c01712650c7628e8519063a0de2427c9af00da2162424cc5f03da33c2321c6b10d5a190c88b80b08c8718e43218a988e37212438d47438d661d0c42785550aa22b52427c6b30d622c642a98ad6909b06740c048498c722a62423c61118e920b600b83168f071e0c58847438d661ac43a147fb99661fec67c47eb905a1fac655482d87720ef464d47fb887a33623f5c3b319811d163a28cf08f031e045ea47878f0e1dea3e8c7e70fa117de2498b0a838716240f74085998a32f43478084824f144c28584a30d661abc6738cc1024e070c2fb47df892e0e323ecc1830c6b000c31a87388f9f003c0b3471b80561c6a3bbc2f50606096c6558cb3195e314c3bb8c688f0f1f9c3e885c88f0b16fc58c473b8d661ab439d8a6a8f072a5431d8b0e8ddf1acc35886af0ddd1e0617a830304b62f345d68bd117621dde34789fa8ec30cd43acc0030ef21fdc35c47458c2231e23a1ca25144e153c509473d8d661ac45388a6f0a9e298239dcb110b7e2c32390c78d0b921c7e3fb87ce8e3b0eac1c6471ba262060a387ccd70ce6324a379c6e70de333e43088c7e8ddf2cd4519855515c91b9e306861518f91a8e331865d008519363238b170cb62c52323c6af0d5a2ae455e86591575187e32b8ac48bd709240c145e9869a0c4a0e1cb9b072e339a093cc23092e33d208ec51d0a16047461983cc823b070c2ef86ad0a4e1abc33781c70c8e148c35985b10396144c17e8309024e0c1c28e80990bd204745c78cc118ae32f42a185491972326c2f883bd12b6294402c8870823b1ab429386af038619bc0e586b30bd2177c0e386470a3a144c29185b1074a0c248cb8307013217ac30f864d1732) (ReplayFast.packedGroup 6 0x4044a1430390da0c52021c0430de50bf626d82c523250bd6162869484db136c16283ce83df23c4063888e838723940648888837725444eb80ff156d010e0218b2882c3237c4c781031315049e202849e823b111412880a8816325ec50380c9114d021656280ff12d9010e02190f080ff01ec2da404380fe144c35686af0a4a19b4285849f0bbe19bc14284870d66047402185e503d6178c1d5830305ea15e46068bad0292096c38a90e917f901fe042853900fd021657f851d0a260e940f782fd060e14ec0f486af010a2d7c2968cdb187a2e540e986571495021657f82fd060e14ec0f4851d0a260e9402186b30d620c0c17a854d016202146768c491746074c2bc8a47149206f44ff40b18a9a0c1c1818b1f16c5021657f851d0a260e9432b81ee80ff0c1c18182fd05ea01fc1cb8b87072601fa021c53b008501fe57f8c8b072a2e62021c0b1023a070c28e850b00fe010c2b28307060606f40e0836302c20f348d383450636149457f86af0d5a0bf417a8b49032207ac0e5866f024e124404283b90376325c6248017161d021657f80851991070e03f830300860c1c2b281c10162058402481bd0a4a047435786ad0a3a1464289850b05fa0bd41e6849f02920d143368291039e061406d845a82c30bf41838aff03d101fe28e850b01620f345994043969a058402187450be243c41c9852d0a72321a021c74500fe010c0b08b4d0be2070c05886b10d5e09b418d8af116020cdc57a86390a5a338218dcaff0a3a144c18d839e84db01fc0e186b10d5e1474285826d079a2c72136c07f15fe1abc28e851304da2fdc568426d8e8a2d340b085f100fe17cc0e180b1065211b41ab875d0fe214e457f86af0a3a144c1cf8a1d04da193a1abcaff0d5e1474289850b06ae0c341cf83cd15e1058628e86af0d6601fc0e18b1b0d622cd40218b4d15fe144c29c852d073e2bf45518639165628ec86883930dde321a03fcb4d0e8a14b403f85f10fb901fe29681610d5a1abc292866d090e43c428e851315fe14e41cf81c3169a14ec03f839315461844632407f80fe1acc3588afb14360e143c590ff0c6633846498c470aaa11a20b0c07f0a5a14742898aff0a720e7c5a6853b0e8a1acc3588ae10cae325c5968c4b002e2bec50d81610aaa0c4a0e1c5390e8a2bfc35986af0a3a144c1cf84fb03de070c2de8afc89f71474289874521e20ee45a685190a160e4c55641c38e8a2d3428e851315fe0e7c0e1807f0a7643c41dc83ab0162047435986b114362bec1a0834709f618cc62344fb8a3a144c57f839f0d661ac457d807f0a32142c0b08aad08d3005c189416184da1dc43a185950cae18cc1508161150a189457984af08d219fc27d864a96cf45d439441c38b7a070a5b1c6b30d621abc57e8a1d0aa22c025afc52d19c91c560108714939719644e54b5b876600945a8d10907112d3657f8ce90c2231da5a4c30305ea114c12e4b438c661a4a59dc7eb0e1d2cde0d48050966704741a04b2d99920e4c64b4b29823a455a593c151053e01845a14b1f8af206f258cc19b02fd2c5e0d48174962b15ec2944b138afe14a2575caeb0be92c460968078961f3024615857717a92c360c990f2961709740c74b05833628d2581c1ed004605fa57fc11d15f315fc57bc5330a512bbe1ea89b386221c3a45dc8bb019226ca570cae119c92bb631a818095d716e44074ae783520632570c68f19c12b6e2be8c1090b7005c1a6885a95af007c54c4ad5869a0c4c566d1af06612b2e29b8528959315ec2f14ac790061a0a55ec5e10d192aee13b8652812f026404b822300a12ad6091918d055602f2558c4b909452abe10d860685ab0b540a44aad97662ed42904a998eb20cc23dbc1eb0f6d2a5e1d8838895271b8c3ca4a8f88f203f2545c67f15130c448be4a7f87260c5c1c58a7d8822121c2064a798222019c36f86bc94e301bc0474a6f8ada18b2536c43314d710442054a678a7e14a2530c02113bd296636087190211295e1548217061529462a28340949f2e4c5c8830a949b16040ff914e948b0e5c1c98dde948708843034a238a86288a51ece69069e343a51cd1750c9d1e160128784946b009c0c04a27869e3502511c1ab031928668b586948fc30d4c3f04a118f1e0e2a506c279037d27f600a88550f7d27ee29881b906da15ca4fcc52306810da622991a706860f9c1a1840f06d2254a4efc6bd122e1e3c3c449dd881a102c2248952934319d433782d3077525be206840b0642126c4b7478587661e124cfc38f06411e163c283309333041403c43af875e1c3a4bbc855062d1096212840c92eb14e487d4789868e1e224b9c4870866103a4b7c47508b9254e24c849b0a41251629c83229267109c205491790aa0c4a489c01b000e1b02484c581228523ee1ba916491b70d141a183ab068e2366889838883070944013818291930d8c19248b186ba0d02442c54106c20d023ddc1990f7521f62a0887c9107121c1c6488180560cca43ec361068521d6297852890e303b4028486ba2020e2242ad0ff000521261a384110649211e1a8833290130d4c69f40d181a21c0436047fb81da012a3fbc0190d891fd6139825c8fdf160433b86750d321a24185423b8476069c3ab44cb847e05e2159c4cb056646423f6c7e90fd70c4433f47e78a8e07dc0d2818c8fc30e4c00583128fa7)))) (q (q (q (ReplayFast.packedGroup 6 0x147c182896b1816182c4b48c150cca135414a8293050e243c49285f7120a154463945f785f60c1464744d582b2057441383e3042a11c413786a9029a0f1c1e582eb0fe61adc2fb80470c9e13bc2a78551129230740ac815d104e055c479851b0a3e136426a813512b2258c0478337005a0e0260ec50d05e61a342dd8159120a0574413821502ae23cc1808637125a306c48e8b2d00d607c4061817b04bd306e18083050bba061460881bc982b056433c896d0a2a0bec52186469817145417d86470eb6290e2c286768eb714341798bd08cf3055c0ac88f30576057441388a10a3e19e414c875b12d609bc2388c0b0ce230542a68c1b041a082410a890f123a25a42e98a42983711c413786a7029a313a60ac67904de11c460586710d4e05640ae88270a1a053428f830505e6182c4b4821507c60f1c60a911b183316ec3464c15900a187c33e8159060a147c30589690a9e252440281570c3e16240dd867f02b2147c28a84af21ee257a605c6a702b20574413815711e6187c286814d0a3e0c141798ceb0c9a072426d8c0b0a9a182c4b482150be22862605c1590d4e0574413814d181625a410a8c4e9817055c0ac88f309b6147c18286070b761a5451c880c8eb719e4450851b06021d6c3388c0b0ca5303630e895e9817187c0ac815d104e30245b58039006e25242b68904981305740ad8c090ada012a604c15d02b60132603c053006e2daa3adc6790a1a0bcc346864d0b0219d2129c75b04a5187e28682f30caa193430f464b829a192a601c15d02ae20d410a89c49283055c0ac89c702022502183c15702b20c1a445c15702b2056c4458101112d192e3dc87f10c953006022811101cd2ff64b580ff13e12fde07f84b713e522860ab815902b6228407f889097eb147c18285690c15187e0ab81590c3e07225f8c08f0da21ad230fc51505f619543238bef0cb2187a5f7c15702b2198c32d831a8cb3055c0ac8659060f0c1c4e44be9979a00ac3bf833097cb0b5c2ee868c8f6b12ec3da4bdb88fe03f25eac00f002e0e725e8c64d0cae1a325e6c02b0d711b961dc81ed0dc92f2e1a183e706892f1e1548246977b15f434286748b9f173c1f4860897730d8c1a14a1b8016286a5dac01907722f7a5d8c79507192eb620880be8e5b1bdc3964aa98c2e31aa3e7c1d30f9d2a9630b8c0e93d30c040ab82f302b6096c06d45e78a8e07ec2f348d182ae056c55289e9018e23424f6c15702b62aa44f680c711a922760ab815b113a032c4ec4ba78c1e2e725d1c60f179d2e7e1a3804c973730a43068c2497072e0c0b346cf82ae056c3674b998e1633325cac2a30cfd2e4e36b8002971f146c286854908b92e1e5c0861117390c0e05180a106050d6628d851506b12de60d8805316eb09d40c74b7384f209c40c74127897213740934b6f86da0d025b1c04b00a20fd410f4b5f907a031c40e4b4d8a56299a5a4c02507661d8235fc3bd0d7d2cde10a83e306f52cd62e9868c966709bc23880e9185e023a596c06b058204fa595c273043206140df44ef84de192a0a3c4ef028d2ca60a182cb02921144271840e88f711ec239834283cf141428883cc83cb079c0f2830a963f0b4c273868c957b0cdc55e8323098204e258ec39707152c3e12b81908df71bec3ba4b01835214c42a18a2302ee2c5c50ec18f059e09c4021435b86b609ec13a8a1d02ed0d6e025835b166d2bce5798aff95fe0ee41de901495ff40a41d9901c95fb0b64277814895f712f43234af595ea0632357c5470d5d2bd6291817495e739d473583b11cd92bc60f085370b652b86270866b0c9927fe240847d0271178e16b89fe89d713ac2f14ad18436182a55ec16309ca04e4239846c875313741d44ab78be21652556c395062516de0f085370b6d2a8e27482d4951715142f34a85872a21ac18b4a5782f209e40ba4a4b86a60c4a524c07d00810fce1f986088e8b06a43a24a47a0320d3c8054a3b898211b23a2c175055205da156c5370afe077c17c82ed039e05e40ba8201055a06ac3a24a1d8a46063a1d3c3e507990e8e1d3851107451b6e36d877494370d3c18949ff89d62af23e1c7c30ab127762b681c0931f137c272840e88eb06cc0c643a988ea0ea24c5c3b907191b961c686e500f125ee293819089db160c0fd854709da1bcc168814889db13b427785ec92a70cdc1e4488182ba056c4404889981604445ec48818352012a436c193068e014a3f7c15d02ae056c465881d00da227a3eec15d02b6012a3e1cc010f851f062a483408ebb149c29187458b6e1c562d8870587de1822379c1fb0a8e0642377c53508520c9c192840b081a0dcc26e83a88d67034c19a86b18e0a1dfa357c5e50bda1f040c6463da1b6437c01588810c7a06022c5c24b15d9083e2c5820e8d5b11dc329446588e6119232bc5810a7e217227fc4f709fa13fc32d82bd151518963a381d6841f083c2fa45f389ce178e169864c8bbf121414180fc8b97166c2e586068abb182c30386470aba160442e457989d21a822b2c53102e5155615685290b02191a290c53f0bf6179a262c4bf098a103228ec4bb0982103228cc5fb0b65144e2be91528087010c52b436980860da2285c0430fdd13ee02189dc8923010c4a943a980860ea20b1c04302c511b602185208617010c185439f8d7643ca1abc02506610c6e04289f2860f) (ReplayFast.packedGroup 6 0x5340ac84a90cfe1ee414e846b1242187449d412f82ae056407381c90112057404281011042134c445861f0a3e0c140ad86070c1616ec2a681250d2a19c44069175025e25045fa8567180e23f2097c26f08e2193a073c15d02b2021408088210c3e147c18280e7127e181c3058287122a01ac32b8bd281cf0224042851b0a1a0c0417980e705ea04bc5a08940825f16ec0ae81590202208448a806b07c6085435584d311160534238812f0f721b2428187510fc61adc36a81f106f62cb40478551018e031451a80310c6904be0ac851b05f6147c28a84a9094a12244a1893b0c8e0494332812f0a8a2f145e0854f084e0de449a42f58a1a0bcc34640e7810a143417980e70d1908de042888b08e209bc0ae8159020220841f186ab09a6192a073c15d02b2040441084d3111616ec2ec85dd0bc224e4036812f01ce2e644a040e788e2039a097c159095212944a184431275039e0ae815910420f8c10a86ab0a36053428f87b90d92140c3f1879b0daa0dec1e0808f0a9a153c194802d070224d2044c15d02b2021408088211116055c17082c5026604bc16082bf039224544938287173224fc4a083e3166600dc3cb88fc810b055c0ac80891386039c5608085058a0b040e4828714bd02160ac8089127a055c4e1851f060a039c56086070c16049404282a3096e16ec0ad88c1046e2b0c238826f093a057442f861f029a0bd40e484db0d2a204440987b9078e0f5c1048ab90baa297a17ac51f060a181c0ae885f02ae270c0a682870ba2297c55c820909b20f5c1e7413789b60bd2098c7ed0c9d049617d85150cae191a073c15b0112230411b8ac308e209bc24e8159127a057442f815713860c040a682fb0a2a0c1410a83e3024a021432380e7008a0a6c14f8113022e2a0c51f8c410c4200b401b8a0f02da1a7c0e0854322ad039e0ad88c102ba217c0ab89c302b20b14099812f05820afc0e48b3314be2a343ad802d006e2cac507404582620f8c10a83cf05d6045408c804715d2011409680e6826308540984125842a11c413782a3024a04c609b813502620bac0238ae91801049615184b707c60854238826f079e140c099812f0daa01140888124846f1274044815b118205640ae885f02ae270c30f8a39046e09ac1338a0f15062fd45cc8ac103920f8c26d815b1182056449e81571386053430e861b157e0214258846b1675127604481571386187c0ac851f060a1aac35286a7168a2b040e480850cca181c30585cd10b908de0448a81147208dc0ad88c102b224f40ae885f02ae270c30f814d05d645f4574831113e2283c01b849d09fa2afa4f8c089150228e411b815d10be187c5fa89f107c62b02540c1571386056416280a094730564044893d02ae270c14d82a31506186c04249f182b623040ac893d02ae270c0a682eb22fa2ba418884fd157e12c423580a3079e04c407349dd95d2011c237896c89fb186404284b70cfd08de0ae885f042208545078bf51581022630f815d02ae0534450823701fe0a5c41f808909fa13dc235846f08e2278c4e789f10bee19e43a083c7042208544c289dd13dd1d060ab82670c3a269233cc157100a186454045f782ae056415e80a197320722044c157046e03fc0ae883f052e228430f81590142261401b821104d617dc0e48b3f13de0f8c5cc89f10aa202240488a390dd902261358211006e055c0ac82fb060a0164088816101d607a4386815f0e82022226ac26b042200dc17584d5008e19e259fc15d02ae20fc0a6851f060a181c2e8828713b626741eb864905722cfc5f845f7914209ac0ae815701fe20fc1088037052e053428f83050d4a0af426a83c705d604444098047012213d41f1869513de16ec30340a182ae08dc07f88a10c3e17dc050826f04ce27c44d28bf513de1a460ab815901fe2e640e4815d107e0f8c14b851b0602053430d865317ee27cc338854d19ee19fc40088030b721ee43488b369733146c286830105e62d065e88652814308dc07f815702b2028415c82b7057a26744d881c90f2f1e5c2e585d90a1a0bcc33a864c8b97143417985ca8f2f143417d851505e6191c332875b18361a322e5c6730b1f161433a42878a3e0c142e98606814308dc07f85f702ba055c41f861f029a056417d851f0a2a0c14050820d041208540b0899d13de172c30389dd0b7617542e989cf13b6072433b83e109ae191c34a8bf70f2d028611b80ff02ae02844d288a102ba20fc0a685f7052e333438582eb008e25b42c783c70f5620145a0862313c612c408f40a1829a08dc07f85f7052e333438588a101420a1c075411f814603ac08f8419005e00c448b4b41846e0a5c07f861f02ae2fdc540c67f13e5277628f83050ad6182a4b6c03907c225ae0758679822202422fbc1570d561aa44f78bf513e10a1e0ab823701fe057441f88a105f6147c28a83050072273c14386ab0d4e27bc2ae89f2850f08dc0ab80ff1142057441f8039139e028414b814d02b2147c28a83c705d61eac2c7811f03760a1c87b89e2850f147c28a84b1150108de450830102ba055c0a68159060a056c4798827057619e44b682870c36186449280c112be0a4c13380a508d62d0426a890517ea25a410a8ccd0e1645640758237005a00e40af89dd1291135601b8211173203aa143c51505f6056433c896d0c8e055c47982bb1142)) (q (ReplayFast.packedGroup 6 0x14fc2f2412f8af62d32092c2150be9047e10a83e30ed5047628682f30c99039e0dc8174810b0214050cc250c22303a044c0890cba196c4fa40899396270a042c15702b20bec28a861f010a0224082810301ce04942dd80a103920a1c15e86470d2a23e440584a905321faa050c1250b76039c0ac8085011204140ae81570206207c05088f507c61aac0a682fb0a2a04bc08e811f166e1f8c3dc84a9094a23e447786470cca110a08fc08501120414081812501ce05640ab80a111ea153408e812f02b205740ab881f07c61aac0ad88870a36143418082f30c9a194c2c088f704de153c2a888e911ba08dc0f8811f0952129447c844311dd047e08e812f0b7605640ae8157103e0f8c10a86ab02b6221c0a685150e521cec38586d10b7203ac04780910bea003401086bd0dbe083c47c811f0886238c05288ee841f083c2c48066846f146c180851f060a10ea0f8c15902ae056c443814d0a3e1454074870b0e52129c25288eb21ee23ba08ec15902ba055c40f83e3042a056c443851b060214fc2a285470bba176c32988e111da23dc0378bcf176e2f145d5854f0aa200ac31e811d087200c4599412f82b2055c0ad888708e22e6447b412581ce05640428089020a05740ab8103103e028447a83e3042a1aac0ad88870c3e053409288f909520a6433f88030f7211ac23888ef11ee18745cc88e30392099c27f41258a2a0bec32382f51485039e042815902ae143417984d103921a340ac80850112040c0828157099e23b426881c90a2a176c0738299052623e4471811f8c421552073c089010a0414081815702b213440e484cf11da178447082b90bb6175c2dd815b110e13344788b9911ee09bc279815d103e028447a83e3042a1aac30f851b029a147c88d82eb0a9a153c0238ae911d20cdc1c081f1005a17cc658809101d60644196800d18c22f343bf40a1810a0224081810502ae056428f83050c0e028426884cf0392174447640a1810a0224082810301ce02840ab81590a3e0c14303860b024a23e414c84a90d4e187c0a68b3a81cf055c0ad8159110e11bc23888e9023e23da050c08902ae0214082810302b2147c18286070c16049447c82990d4e16ec0ae881f02b6221c30f814d09ea0f5c1f088ed11d2039c2ea811f0392238447b82bd041209bc50c4089810a187c0ae8157029a056417d851f0a2a0c14445808911ce20d411b80a1128209bc09784f507c60f5c1f089c5137a26e430380e70baa15742dd81c913260c1c161820905462862097c15701120214445815911ce02844a08471046e12ac0a6812f039213441e0c7b90fe204c631984ee825f1434179868d046e021444580a1128211c40ab81590112239c255814d02621ee43f8826f0a3e0c14097860b0a9a193a097c157011212244de85bb046e021444580a1128211c40ac88e70956053409885030e221b54364879b0f721f8c137815d106a146c180851f060a2714601812f06f625b421b8551137200b44be81c107060e0429e83290a8a0f0403789930bb214a2244c5bb046e021444580a1128211c40ab81590112239c255814d0262140c38886d50f721f8c137815d106a146c180851f060a039c2eb85db138a300c097837b12da15444dc897d086e10ee01681c108760e0a21bc7110daa25aa098c085014225040ab80890c3e133424784cf138226f407389c502620bd42eb85db086e07c4663443782ae0cdc4dc854f196d07c628d850d08ae19d4221840c82631434179868d025f15340448157010a222c050894108e209bc0ac88e70956187c0928307054604c2073c51f060a174430340a1846e055c044808502b204bc0f880e709a2028211bc1570112056428f83050d561a944e281c90eb6182a0f8c15701120564042888b0a360c04235846f137e26e45cc81c903e2194c08f8c0302ae2714097815d106a0c14179854d0ada25f401b826b01221bb402384370fc606841bd817b0b7616fc100899283e3055c0ae883502b2239c28f851500b643dc4dd411f8a3e0c1408f412f82ae057441a851f060a0f8c1f089c51372047e2b3860a81cf02140ab81590112239c255815d106a222c0a6851f060a1ee438785031006449c8b886d50e22039c4e2860b17ea159c4be89b9042209ac4b640e7810a055c0ac808911ce12ac0ae88351116187c10a815702ba20d40ac88e7172a272430c861b137e268c133829b12da047a044c085111605740ab814d02b2056c08084d31042039c0e486a5025e24fc1f1808903e2250430c861b1276248406084a508d602943878be722e2124c20b41f18a2a0bec044864701ce19dc292852702ba05640428101104204bc49f83e302ae072435284d31116147c1378471091212742a7893503e205640428101025e24fc0ab80e7039218cc11b449d829a32dc327848b16cd1226322815d02b2208449f83e3029a147c28a854d0ade193c3f887b903e3129c252893721ee24ea044c08902ba05640428101104204bc49f83e302ae039c0e486a509a6222c30f814d060e19c42548ceb19e617c467181f1128209bc2388a8683e305740ac882118122dac01c8037126a15b447e408982ba05640428101104204bc49f83e302ae039c0e486a50112134c445861f029a0bec28a85bb0d2a20441438647060e12a43dc847103e22502143c5810ced07c640583111022) (ReplayFast.packedGroup 6 0x2e6421d826f0d6a0bac3688725011e04fc0168039019225244b183370de103fe0ac80450636022c257895f02ae083c25981bb127a0a64353808911e60aec0ad889102ba209c0a6806d173210ec13786b50da2023c01c869d1291022e18d808b011b195428682f302ae0564107831b008a24f432d864d0391022e0ac8045127a0a64353808902ae23cc15d815b1122083c0428587029a1a044018805078e09bc133843b124a2e640e484db0f7211ac606408982b2011449e815711e60aec0ad889102ba209c10780850b0e0534182850109f20f741f183d7037616244ac85a70b32168c18d891101121a0440283c704d609bc482843b0ad2173c57b4089841e14340ab815905e6195432d81c90ba219ca022c20f010a161c0ae8157008a228407f883f011204a408982df05120ae42fb843b08e2023418d8bf704d21ffc40088050e161b440ec80eb086e03a4088809f07ae15dc04541d9841e011407f815702ba20fc45080890252044c16f80850b0e0a240468bf7063609a440189dd139e20042dc82b9133a0adc4d8802d006e2614595854d0ad602cc2c4408d841e011445080ff011204a408985f7087611c40ab8159057a072415c899d056e26c40ae883f052e02142c3850d029a147c0ec858907c60a6c0b085ad13ae016c25a82e90fc6011c3cc87b9011a0e6c1db89db060717841e642e982ba055c41f83e30a1a0bcc60c812485370f8c02c81d70e961d1c02387db012217e401680370a9a2cac4c241d98a1a0bcc59a412982ba055c107804501fe20fc04286ab0d4e16244f985a313ae016c59e408982ba055c107804501fe20fc042850d02b20bcc1068209042a05844ce85890b36169404481158ba619d4339408982ba055c107804501fe20fc10a8589010a056410681610b4e275c02d85a5063619c40448ba08227055c107804501fe0a5c450814d02b2044c27b846b08e2278c21d8b990e8207241e386790c322fba089c157041e011407f88a102b2044c1378267087626945cc81c90c3619c45f785550d221622089c15d02ae083c02280ff107e0a5c45080850b0e146c0a681590a3e1ad41e3917d05d61d243af85b9100a449c57489dd139e044c26a829b02520f3c5fb84b5022a12c40dd80eb13c6168c01683190b120e0c2a6811a8253083c02280ff02ae26144e7815d107e0a5c04285870a3e0c1427882e90bea16242b5860902520c6c34080890ba2174c32489da825305740ab820f008a03fc41f8297114202142c381590b4a168c0b089d700b20764094839d17aa0c0a174c157041e011407f850d0a3e16ec1df83cd13b50a6e0a68045052e45f408983c7100a1ad42dc86d102ba055c10780ff107e02142c3850d02b20bcc318808d09e2016402d8161037616b42d3831b0b121a040928655011216ec339411382ba055c107804501fe20fc14b80850b0e05641ee83e3037616242d3816100b21892022c20f010a05740ab814d02b2147c182815b1386230442f811305360ba421d86a908e214cc5de811d03920b140228ac10ada1534304857b0c9e2ae42e785288c9f053410781571386057442f815b11820ba421d86a908e20a6c0898159010a2ef408e81c9058a011456084db0b0e0f5c0368631041a28fc2d2831b096e1ee456346318d6a0f3c36881190119187625b86828adb1aa42c386cb0c9e2b143f985a5078e083451f42e9841e2a0414d811302ba217c0ad88c102ae270c0428587029a05645de811d03921a941748ac1042a01141e384f708d6201455f86830c322b12174c15702b2083c0428bbd023a15b40e4429b8226057442f815b1182055c4e1820f010a161c0a6815905d209bc133843b15062e640e484db0c36187418d8abf096e11ac05186830c62200c02c805b0f7228fc0dd83e30b4e2b02089c20f010a0b8c172829f022e0a6c08982a3147e2a0c56285a5158219740ae885f07c6056c4608c4108d611c455f861d0875197651f80850b3e2a0c0ae885f02b623041808305005a00dc01c8a0f1566192e0b685630381188634183dd1365046e10a83e30235187e0ac815d104e24f41078085041a085448785a50b1117662d186588baf0f8c3b480b28abb055c0ac820f010a2ef42eb80a50202222c0ad86190c3603044df80a30bb1029610785d7111602145de858702ae05640ad811d0392157430c861b018224ec49080a50bb32fec24b8be68abb055c0ac88e7058a134c0ae88211116146c180815b060e1964254867b0ff2200440385b90d2a16ec329854d016624fc2b485670aba23f22ebc085177a083c2c3851b060205740ab815902b6040c082881f110e04740e4866309a20af42eb88f9053219f43fc8801100e16e434a85bb0ca6153405988f50ad2159c2ae88dc8baf055c0ad8159110e186430d80c111de238c2d4c0a517f516260ab815912d203fc4f7455582ae0564107850d05e619340e4851b0602194c450808502ba056c2fd85690ace014c2b78555006e00f4431456f82ae056448280ff130915b628d83010ca6057442f815b118202142fd85690ace283c2aec053006e15565b58b690d1e2d9227fc57b15ed10ee107843b15850c6e107815702b20c6a27ec30505e608040e7449d83c2073a244c0ff124910ee0ab815917f90cb600f8332850f15f42d442378a7e21d2107c085177a2e6a0f8c57b0bf6))) (q (q (ReplayFast.packedGroup 6 0x15342a7881311d21a5434983190b7a18e41bc88ed066e23c2043c085041e01140178103020a020c15e84d10cc6011c0ab815b02b2221c23886a9029a1b244038b42810705640ae8157103e0f741f188eb0b4623d2017c0470d52011410780850b0e05740ab814d02b2222c238826f177a020c08084ab106a04740e484d1005e00e41f0808b01121ee4172820d10061a0c0b085a5060d00be022815702b2083c0428bbd0106040408e81c909a2057441a84ab008e222c23886a9029a00bc1ee83c0805f011410780830202055c4dc8159010a14cc5de811d039213442558047111609bc23886a90b0e146c28f8305137600bc043830d011216642d183070d9615341bc913d0c1102260ab815d106a05344e28c0307c60222043c157041e02145de8045010604042558047111609bc2388087137e0c6464a84971909021e05180eb083245c4384402f82ae26ec4dc815d106a11c4354851b0a3e00b401b8031005e25f448b808701fe0e0c3f4831922e226fc0518418810702145de820f008a222c0ae81591042020c01c8031005e24d405284a7094a123449b891703b224ea052c045041e055c0ac88e702ba20844458085177a04740e482c509a6011c13784710d52053405280ff0fe21fcc3dc83c707ba0f8c49b893f0b4e168c48840ff88e204c2052c15902ba208410780451116020c01c8935006e23f40428215041a082449f890b122a15ac2cd80fe8107055c0ac820f010a2ef408e81c9008a239c269815d1042011c445826f08e21aa42c3814d022604a449f808305ca083448585a70b4a24dc3108306810705640a6888b02ba20840ab88e709a604a449f82c501060f7405285d9126d04a610a83e30105044e1078085177a0114245848d198d03fe0428301060a00b40e081bf0a6e061c29440838106140c36a808e814b05740ac88210b0e053427c83dd126e169c2d18911060e0f1c4028680811b1544059408782ae057441a814d0a9a15ac043408b80720f84044c4370a05021e2eb89c4808f0224022820f008e04040ab8103138e12ac042858702b2147c1828bbd023a15740e4830709a2196415186830ff2201c04382e118061a542b485bb0c11021e023820f008a040c0808157138e157418382a3095602142c38683100216e4044815d106a146c18086530a9a15a404385f913890226022820f008e04040ab8103138e056c44b815d106a02140ac897d006e2ef408e855d039219643ee8b6a810f0f8c1f089c50ace26e2023c045041e0294023406b802225da023c15702b2250408288f6808b083c28d830102ba0564022893d104e011c1088215120a1624035843b0ad2194a035c045008e05640ae882700d608444828209123a0b9c0ab88f302b6224418082f308e2021c07480c3018e45dc4964087808a011c30f831b02b20574413820d121e0214107893d042a16242d3895109660b942c38709062202343404083825a04d43d180e880d705640ae8827010e020c5b6404782ae056402288f302b622440ae8827127a083c0428301060a022c023812d01fe0b8c14a8293121e24942cf861b087611c403580e9005a00dc01c89050c962522035c08502b20114045804702ae23cc0ae882700d624740368959025224f407f8293124a186c21d820f052a243c2d28589039206ec09a80890576161c383870d100e16e413385f90aa215ba07fc15702b2083c022808b008e23cc0ae882700d62474036895902520724352812d127a0aec0ad8891029a044c144843b01fe333438580e908d618644af428988e209bc3b141298a1a147c181411383760564022815711e60574413804700d624741078135011624f415d815b112202142868301029a0c140168037007224144a4811308761aa413783cb199a201c8ba81290afa099c0e48be50ac62b2c0e0426782b20c1417986930d2a18ec2dd892d030a08020ddc159008a055c10781bb1279011e0ac8045127a083c0ab80470377195408e86610391011e0ac8045127a056c448815d104e011c01b8031005e2414362872f03760a54149890f02ce24940b68ba88377056c0ac80451122022c0ae8827008e00dc48280391292044c21d826f0d5224f40ab88f3005a0aec042851b0602053428f8305199a45d4094857d0ac60e040df81c10a922b2a094c15b02b201144488113087611c40ab820f023a13bc31981c88227056c0ac8045112202145de861b0c3224944af80c10b51011e045808902b2011449e815711e60aec0ae8827010a05340478047022610ec07f861b177a24945a2829305d5044e0ac815d008a209c044815711e6056c448830105e62ccc06180c704ba24b207fc15b02b2011444882670c362492045c08902b20114107815702ba209c18d808b096612bc0dd895f011a03fc33881290512044c047428982b60564448815d104e00e4018802f1292245c0ecc3191929044e0468159008a24f418d8299010a161c08986ea8253055c0ac804511e60574413850d0a3e01b44ac83cd008a05640ab88f302ba209c036895900d6247410780ff03920234044893d010a161c2dd85d5026e2bac2c44113862219f207fc15902ae0114479815d104e03fc4ac811300d624742f085ca822701140ac80ff12b20c6c04584af12be055c10784b3037613c449e82990d4e022447982bb02b622440ae8827029a) (ReplayFast.packedGroup 6 0x13d45d8463d8a4a047a31dc3b30e3518ce2f880828c6314b485344fd8c223f12170c53909f9050e1d98576823f0b840a1811f0ced174e29985d28c4b14cc31245d38a76174a312c52d1ecd18863a784168c3f14cc29690b48c3714b429990a48c3300942fbc6b907661e541c445f58f2a2a5a2f4d12f0df60c5a2f3c017002237522f0c6e10e5d177600885db869a245a2ecc6111ee9175e2968efc8b4f169c6e9459d802216722e9c52d1fad15be096856e8ba314cc29690388b9714cc29c906682cb074c0b245bd89f2066c39991210ad916b60e98a908b530e640e980668b4f003c0068eca8b4b183c6fc45a383362e0c58c459f8c1e3b8a2cec0151b59166e1cc8976811b088c04645998b3200440068eec8b3337dc00a8dbc8b1b1634008800d1de116366fd80151b8106861cc8916816f068405b87e48b170e642f44589a1ea01d22bcc3bd03da15da2b7c44501a515b6009823302d115a67c085678c223e62269c34f09a5157600f89168ab33ed42aac6111fa5153e00a8ece8a431844835450b80263bba281c3bd0ec1140601286c489fb14b4299906e89f3092c58244f7832209cc0c644f5804a1ae2277c60f208513560cd871289a72b3450d44d1887a0cca259c18d032209cc0e044ab8c2218547ee44a78c2e12863079010893b185c246c60f1f790ede00f83b6891339ac3088e928907185c73542fd85fa1652238ce6908cb184474344438c223ab221dc285049208ba21bc3dd0833184430a8eb687bb39e43068e7687af39bc1e7c6111d490f2e30a8ea68783183c30b8e76877f1cb405643b7869e0cc21cec49317bd0296052804e81ef03dc025439ba0da183483540838b8e020c58c4385a172183485b43838c1e415a1bdc49308061ae43cf43698c1e3a1a1adc34d224243fc39e90f3011216342ab433d887a0cd207bc0f701f2120c027432d88e610c218dc4df15610c1e0cd81991a310c0e13d8479228109b60a7826c85fb1d0c39541af85e20bfc0d78b0a85eb0b1c18542eb869e0cb2174c1910fea0632082c52305d1040e175810511c6040c4d24105820a1222175c921150604044d142e9889211ec20542e581da03bc06c818f032208640e042e38a4a148c0ff819105a617b2170c4e302890b7e0ad815901710b763ba831685b3124c1c542bd87260e1215dc44b08150ae625c846c856f0db41a1429b8926447214cc4a1005d03ee8a080fb08f20cf214bc0b9228a02fa136c6a504d9021604281ce852b1aac2eb4293804e162a144c0290d650a1e0a782fc84df12d459342698a820da2133c1a906b5083e29e8abc841700bc285408787ca021a023c20b008d083601286be841300143e941d98afe12720ebc5390e4507262c185e6837715ec290418589ba11920b0c02b02fd05362a38a4c828f15044fd4131896e09a2094c549068904962a08b6e823f0b640a3411d8a920d0a08dc881160104561668ae0822714f419140ff869a03ae31e8558814b09fc07c408d87d60262045c2b10986191a044c34d08d1021e1f38944810b03b4534857901b5020e3e88736808f17041bd40459d1e3aac1d88e96805f14340ab815905e602142c3820f008a00bc0818105010e0724041804709e213d426788ed011223e414c8681100216e404586730afa19d2045c15902ba055c40f85bb0ba2049447a408982ae05641078087039201140178105020602140418047099e23b4044848f02ba207c08e857d050e14a447585ab02c201745c640898a1a0bcc2ed868c8107195408e404782ae056410780870392011c022802f0206056c082888708e2057440f86a9010a161c286814d05e6022416e82b911c2023404188f90d02200c3dc83dd07c623ac47a85990229020e04280470d52083c022802f020604140ab815b02b2221c238808905ba021c0e482b711ca0ae4470808d01d61d34170815d103e161c286814d05e6020c39d85b9011623ac07f80a502c103fe02e81d68117020c2c3815702b2168c2ce85ad011623d2046c15702b212a425384a511f223ac477859d05ea1774221408b82b205740ab881f011a17d446e85bb030a13f2044c15702b2083c04381c9008e0114017810302b60414443847102ba207c35480850b0e143417980890fca022c0b08295041a03ac27c84a9094e23e447585a311ea30642fa40eb900a161c0ab814d02b2140c340808311f1022e0ac815d02ae207c0a6808b0a060f741f188eb0b4e23d2045c15702b203aa044c047041e0114017810302ae056c0ac8105110e09bc0ae881f0d5202140a6808b02c20224075c4a9094e23e42d688ea8113083c0ac8157008a00bc082814d008e1aa4081815d103e056c443826f0116058404381c908e202142c3850d05e6022447c80a58b4a23d460c811e81170a5410683c68113011c1078045005e040c0ab815b02b20414443826f08e2057440f86a9010a161c0a682990d020f1c4018215041a1ee447a816107ba169c4754087808e083c022802f0206055c0ad8159020a221c137847102ba207c35480850b0e053433184d1057a021c47c84a905321a0440188050f720f1c1ee83e3041a23ac47a85a702c1021e01782bd008a13443318047041e040c0ab815b02b20414443826f02ba207c35480850b0e146c0a6851f010e129c25288eb11de168c2d688f502c2085414a811b078e)) (q (ReplayFast.packedGroup 6 0x1ae2561c0150d712b0600b8168957f10cc1ac86cf0c76319a55cc233225d2ace2c281cb03f62682540ca81169d2ac60ac815b085202ea540c00516e129362a1887490db00240cc90ec8533455c14c48558afa2bda3a9c53922ad0a66286829886b3184430b835919a902a60c9834701510d663088ab110aa18441ac8753084e32423a9c51b0602055c0ac82fb05e6056c5b48c9101b614e412d80bb11f622041238a8086b318441ac840d1566102a1acc42b08220c3442a8611060205740ab82f302b62da45fc80db002a092412d80dd11020d64622802f04660a1411787550ea61cc4890831510da05a242ac611149a2ac400f8ab91922002c1a78abf0822215418a4abf88162af621987809573109c499840d156710cc2438cc30c762f3a558c6cf19592a56003800d168d276621f844519a91fbe286851f0792055c54187ef152a031c4ec48bf917a22e431c88be955f2ffc3088c049553092c1288c7a95072aa464c8a8319512aa61d983bd197d2256633861119591d6606580cd11290d5e3ac8356951b15142bd8aca950f2e8c5e049ab955232d244ec157113a26aa541c3b107722eda540c6530c59297e0129150943b0c0417d830505e62872526c6170c22335251fc01702ba056c48b8003068e44845868052928b00744a24a3b9872185c6184a3996b2185c5ab4a35833e06746164a1d97821ec45274a19802a00445b842df848a0b7a425c84b00e220da507c487050a00ba140c28113ff08740df49fb93fe194a4fac395220927ce32986ad08fa102a323cafb0846191a4f8c47908fe102a4f7c42b017d130e0d5918681cf14c407342d188e6130c236414585a2037c0a249e387ca0e841d184c70b61277629b81748243270c09049db8a46149c2d743f787de0e820edc2f104b902661fb8098836b076c0da817493af008c36249cf8a92085a4e5c36303ad272607680b88847108c20649bf84ea26fa17ac27105e9271e342857d177a19bc27084b9093d27160ff8b0e938702e48b780bc9383150429449bf88f22b4a0fac1fd03e917561f485d5155d16de2bf85b6937b14dc2d849b9834a26e24ddc3f70c11026611380989373076c0f98af4936718bc3138481136309f432949a586a22b5a1d4c3a90649268e1ca838a87530c9c1d4840c933b137c2364993864a0c8c2398a3a930b183c6d5497d8c1e389a4b6c54110b925ae09580788eaf09143ab45e9801a17a22c5c0110b1506be2a181ae852b055414a42878d4a0a1a3f4c8e90fd1099e17f8266808f0f5402342b78a820ada4b4c1fb0a8e06320fac1f50615258e2be853322c5257e2f986ae92b31a14336495186a6067c524494983c21b4a470c53111c1251687587ba928746548a049418d0a458249fd03b127b0ec41ce493b83c21a142d849399fea150c84846818c2e1a0249bc0110d7123862a188e0926b1ce4581492d8772008c1ce492789260e323aec685177a19bc3ae82f10775249631a86c28f331a143cc8bbc92431a14317484d849a1b0a3d6c01d1099111e3d6844685330bcc28a82fb05220a6248ecf350c223cba48ac6111ebe3c0c2de90a88e4b1c947f142fd85fa059a1dfc3bf02d1244630886171ff1243e30b869e8f131dd43ca8788904f093c413490b868e294247ec021025a23f43604671804204b433886c08f93004436246458c8a1f22482c60f208d23f638080d28997077c26542179102085a47cc6170d39166e008859a8c0f18446c4408b8c5a022c314436586ca181a47bc763204523ce2c2885c91db0bcc180825c842f1d1457381a9162e063c0bb8217059e2dcc18548e98c22185486748e78c223f6a471c6111ed11e261c9878891c3288c0d58177143a05d246ec7ed0c22236e30a8fa2918340fc306903c914318447ce48978b0a3042448d02d11171834815486b859a1a32431c62f0c4e09f4356485f80321ae241fc6ad0c591e263c48312906b0e4c46d48279e46092c7bc4821a066204e30890be9023184478c480d8c22185478e480ba182183485f47f59f7a18347df47f39e8a18347a347f19fde18347f647ed9f121fae3068f8a8fd3411c30690488fb3009c12587d88fcb0e5441647dd8046166a3e9c681202d1f4630b87a38c22422a3cfc61720f91e6e209849322091c1e0cd80230e0d1e66336828f0d191e5e3088f5e8ed7008c35c43cf8c2e0f3a3b4c6170ec7184485045d98bb23dca3afc1ed00f11d6e1288ee28ea33b243088ece8e9b3e943088fac8e973ecc3a4c6111f9d1d1e7d887438c223f1a3a0c6111cbd17a61ca85e88e7b1844866473b8c223ffa39bc6111d611cce299852d1d5111a643584688e5b067c2b646ed87261bb2392c6111fed1c8e3088e668e37184475947118c2238f2386c6111e051c260e990e70bc205aa35ac5330d691c1e31a8b028df7184485e46f19eee18447bc46ed8e621e4c3c484688dd73df43088f948d97184478546bf8a6639ca277c61709dd1ad6296908c8d67185c80a46ab8c2e406a354c53320351a7e3078fec8d3b183c8154695877210d2341c6170d051a463078e768d1f36740e985948d07183c7c446818c1e407a33ec60f1e0519e63078e3c8ce7183c77c46718e320432332c0210d71198e12586c28cc314b483f465d833a05fa32dc49322211966813852b2049193e29990268c970e5c14d46498766) (ReplayFast.packedGroup 6 0x20ec0ab815902b627b40f785bf06b20944677405f9076055c0ad88d1019a032c45140579076055c0ad875880ab150443a403583a61ef2019ca830a1a147c1e6883b02b622743f780cd019222da018c03100b600cc02a800d001e00145eb803516a50156019805b16f6004c0048b71168e00d621788fa80670bcc180805b006600d455882fb060a041c0198035000a016c5588033147100d654a8a808067016c0ae815b06ea06e4029403180b6040428d850d02ba056c0558031006600340028055169e1df422e800d000a2d3c0ad805b02ba1df45f1883b006a015c2228bf880af00340028b4f1102040418082f304be015a02ac05b1076040428d850d060205740ab815905e6056c558825d08b600d402b80c90386015440c405782ba0564495805510b100d641d815d02ae05640ad80cd03de01545af403380662e240ad805b02ba1df45a38007073d00ce02d830105f60c14179814b0156001c5a3888116fe0ca441d81010a361434180815905e6056c12f8b9d08ba1114128892b013e22e2018c0ab00b605740ad8057027200c4019800d168e1df4213805e806700c402d8033006a2d3c5588a38806b016c09c842702b6016c0ae877d1076040428d850d08b20284358805b085e04e2019c05b02ba056c5b88b4715621df402f403182ae056c01a80310066226202fc2f306020bec1828a4f1076040428d850d08b22e2421f82de80af016c055830105f60c14179829900ae052c02f805b107605740ad8007168e1df45c4843f084e2e4202fc83b02020c040ab815905e6017c0038b4711022dfc5c082590496239405389ac80bf016c41d830105f60c141798b711562293c2208b9c80af016c41d851b02ba055c0ac851f001a001402b831900be16841c0888101822ac45ee806117b1030641d80c10d632f8c21f8bec818305640ad80c08b43016c0ae815902b61df45a780c1848a030202fc10111d9015e0ae815702b2017c40f805711d5017e0ae815700be015441c4299815616840508005001a016c29e815d02b61ac43be833b169e2ac414c46b1868e000402d883b0202146c286851f08b20e04558888117ba2f8c5ec824b06661ac406945a181560b7c02d81010a3614340ae815b0b42001c5a3877d08b9168602d839f86020bec18282f302950b7e41d8101060205740ab82f302b620f444f8031168e22045c0825916fe092c4d740ab80b602ac00782f306020bec182801302972dc45588107974e293a055c30105f60c141798b7d001a2f5c02d8ab1147502860ae815702b220f402a88f080eb039448986f70155016e28a851f0742016a039c38f12ed018612588e500aa20ca02ec99b018e22ca02dc05d00b6071c017405b80c2304c41d805d17660574096815700b620e45c2815911d601543328795190a121c1c3806f038a265a02dc83b00c22b3402e8bb3182604b40108585190a2e141cb8c8903c230d4007843921ea028402d807300ea07ac1d583b9076632346408a8b0a8a16848ab40a1907600843608719020d01760308b8500ba018441d8bb3025a304a030c83b02020c040ab82f300c2005c008800b171a28645bd8b47170222045bf825904961b4c0f08b9716da0e4c4d4812d16ed017602e883080c30284566883b02020c040ab815905e6056c1cf8b870d7a1c5c03082df072a052c44d8ba5022223ac44680c9018e225c4a78929171e097a44dc395107605740ab815902b604b402e88eb10621ec408881e117e62d3c5cf81a085bf20ec5f38bbb0222041e0968107141e29620a5c0030dba052c5d48ba51776439c0888bc900ce07444a0414b9076055c0ac812d00ba23ac3d88111169e28fc5eb4061959a0e7c0a58b8680bb05740ab815900ba23ac02c883880bb05740ab815900c2017440f414b9076052c5dd812d05be250436988311976074c61b42df85be07440ac815b186e2a4411880c1085626aa0a5c5850a360c0417d8305072a226c0e8814b05be07a434285af126e10ac8ab8627143b156c32949379076143428a849f005e0a1449b8617092619c45d749379872287451f8b5891370e543e4872f126e1dd43ca815902b625043698977122e10440608231113630fc32d8a7f1871226e1a3883b02ba055c0ad8a9102d2074c0c98bc900a604b45b0889b007220e24a0c53312810e7e41d80210052009c5668bab176e0e7c4b18bc8873f20ec010801b1696056c0ae804b0326009c5d58881175200a45db854917762db40e9839f0f11263624b911c91bf125c338483182ba055c0ac898d11be016c4184ad38af644f252cc021025a2962566c2f305f60a442868515094600ba0a5c2fb060a052a55fc41122092abe2c1913c93d30a4401748bd8a562c4a41bc8bd01922a9a01ac15d02ae056c41b8035102927760f089dc924f16144b648898a8214bc8ab486f8852102a41dc101155d1b3e5c9804086b322245bf4161805618d40b0410186b22e041ac8baf02020d64635850d0a2a127c243815702b62afc06e410186b231ec367810090470ee4493410182b6055c1ac8823189a03742198baf181e31ac286851f18ce0f2401283b3020201f45ab88811862003c3b0482382f627a2080c15d02ae0564411883b020221ba565c41312ed2b1e29f91348d9f1b3c3078c6e946b2b1c51a8c588ffb1a143fe4ac78332067461d4ac5800a))))) (q (q (q (ReplayFast.packedGroup 6 0x1934121857d0a661a142d8862704fa18e45de82cd014e17fc34647f78a0e15f429986850b62189c326827d143a14a23f7c4af09591ee626e845d0a1e128a3bec3b91332262a3b9c01f069e0ec454c4759848a02fa1acc57f13ba0d645784075800e01d2394c54903191c9e1268180874b1a1434383a483cb0d840f247218c26379238ec6851481197e32f85c88e2f03b402646ef8a720702358c0090fed1abe36e90ff00ce0c5c0878bac8413074c1cb82088d2f05540a8882485ff1a5c32982ff0c111a4e15c8eb8806f081c01b8a7085071214141865286031a4c1808d4c8d2706640cd8d8c858b0b143494669a2160e1a326c533124118e62be8958863714fc18d4281848a1b4c3ab82810c591886297802e8c3b103c206844f084202aa17ac66905e9178624986488b7f009c35c41e58a5e0d0c1a081e50a5e0562204c539084e0c92197c34f0016007c197838d0866121c18a84110811168638080ce8b1311b419943c581da036a13ac3c504e915d615786e68aa70c642a9800b0aea041c2d085891aad16863088d890b1314ec122823b085620fc13c4319802e0c6215fc2bf04f115d630b85718c1e357a2b5c1ff0d5e0b4c0c8455d8c1e341a2a8c5510aa70054008800b19f915462a88d27000a36ca2a8c00d000e340a241c4831d191496390898a85ab138c16a451f803201f42c484388a37103c28ac40b068a2f2c26f84b908f602aa286c34f0ab912b633f84ad082d052e152814a89f7137c1f280aa86cb15042ba83650ae10566272815888e714bc15b88fb0d9a049423984c109ca079405544698a62455220fc39508d10aee20f82ba89230e6450d447f87720e541c4417f899605dc0bc821d014d0106020817e823b15240c740cd8f8204741f280cc88df0b5407043f587ea0d3451343f590123e42025c0ed00950de63b981688097014402583f506f111b62198a6b062911862058487157d11361c98b5a86d711341b5834288b7066c560445988a60282220c615080f184483d43df9ebe114c8424305956a02ea181c1fb12be1bca15fc30301750106037804081430284207413f854a0b1c14840d582a612c405180d4816f0f7c01d8553016d011e023807105820c12074c2bf09b204fa01cc03904c611bc07443f38d9a0d8c4fc43a9877200845ef420185ae1932040cb37010208021cfc28f014d0dee151861c86df135c1e987b886b308942b583f286af138c0a4413d89b204f2100c3e304010ce615282c9014d0c8e00781d3072e0bf62f882fc863717ec56443198016004467f430b84a2357a182c727027d0c067fd819f1f550bee79c843d1e790bd6202862e85e7357c3078d5685bf35446a9834d1ab10b46523835106a6401215cc24b049a3b1214ccf491ea60d4c69a42798856102a13ac3c3015505160a2814884d340341ca902684bf00ec0484259899a0ff423086210e51083e30b8de284030854047402f885200ba094c54902522f2c26f80aa824303b405c82af0241018606e80e108fe01820e1c541234e114c06481c283eb03b406e41ef835a06c405341e587ca0dbc19141c388160c6c20741c1884e00ba0c2c36d009d058e17b8279138505762398456805f102c01783a882b700bc0fa4159805e264a0abc02f05a1052e01782f4820f00bc4704101805e0792066c02f041d032e01786ee808700bc02140c9805e09a2063c02f09f503160178490818300bc0b140b1805e4682055c02f08d9029e017830a814300bc291834509be2f2c20581050571027e012835680c309d407e405b805e0d8c229833f0686148c02d832521ba14741f2841b1339017e2f0820880bb1ae43bf832e80b7148c19c832280af14d458a40338d7a1e3c38e402f8a1a145401784a305e60bec4f4403187660e22017c03300b6109c0198411005e146c080850d08ba00c441d81570a2a056c24f8057195a327c60b8c9908820dec24988cf018a279a02bc83b13b200a4018843921be26ac02b87771781015e018837b154900ce02d85391076146c080850d005e117402b840700620c040ae815705e6455c12e805d005227643b08439150e213c86f80330eee2aa42a38c5480bb00bc44a4057805e146c080850d08ba14548c4402f80b60bec1798057005e0a4444482fb05e6015c01782910b0a056c02d815d0efa0c04182805d0a7a017c8b181be80bf016c29e912a80bb0bcc080830104ba056c02d815d0efa146c2868305038201742a480a700be452422d405d80b60bec179802f0ea60a4202bc05b0156017402b85452285017e04f80a080bb015402d40578a1a145424f805b156202ac0808057030a0174291833b0649015e02b805da286016a02bc51f060a182417981010602097402e815b00b605743be8549037e080402f806100ad02ae28685150946149c2929156813f027c41d40a7946a2d745a9819b16a9028641d815702b602c204fc09f019a032c449409f9076055c0ad88a9018e260a02fc51b0602194c179850d0d1a20ec02f89ed14ba2a9c50385bf0aa2337202fc51b0602194c179850d0d1a055c02f8991136e26d42df863919dd017e28d83010ca620ec0ad80c9106e22fc453855119bd017641d815702b6017c45d88d080af20ec0ab815b00ae0172030c83b02ae05640ad8061019a032c449888702fa0d62030c2f30a1a1a34180810104be) (q (ReplayFast.packedGroup 6 0x1b678f824d1e450166062840e808f137c33b403d888e1b2201cc617201d00de342864d0a66189c13e803d055200dc11080a7051e15f429986850cde1a6401c855b0a5100ee68f86111a1d00e630485170ca500de326803d0a661a14313827d0afa161c32a85af026e153432880b30162035401c8529138204bc2a1855f04b600dc33a866f02fa099408a83bb0156020415a83d1038e0dfc22e83fb0186190c03780b702a2011c04e80a3027a0164036810102620b9c130880100762062036c205114a235c04788b4808f12c40aa8205008e105c3d087a70d6e16e413589f7155603a4036887e808f13cc23389d315ca011c53241558962054408082a30262098425687f909e6119c35b8857134e2cb452d413d809e177a080c6a7054604c440088050b720f1c13582070422214a047c4d9008d00ee36885b9011e09ac01d88c481af138c35040378c9a14cc342862704fa00f401b809d051e04045e340b7827a04c43fc88010d6e16e4135820280df098c12f894b105625c448f80b71261010e273886a806f04dc097857d038e00dc31c84e70f3100de0e385330d0a189c326827d007a0aa42be85af026e194405980b1008602042948543025e096c2af89c101aa00e42a685870caa01c426e866b0c860f4422b845d07f6030c13681dd040a04f4258806f01ae055420b87ab0f4e1b542dc826b10fe29ec01b88d682ab11ac23388c6827b2b7c5928aa110f202dc53b406f82a212c409e821302aa1f8c3d4841708ce29940378866827b27dc572887f14f62ce4160806d08ce1a9409e41dd8186161c25b81310ff21ffc40086b70e9e16e40ee826b0406105c279846710ca298c59689d084072c244f28a9f040621da0eec2cb03ba029a136c0c31652098c12f8205105625c4037891e84bf19ec12f84f112c2255448c804711dd098e3fc88010d6e16e4131826b842617e2131c95b125e23d4414820380da03a2040c3f1043d01be2e0806f04060204732824503323972102cad9153629cc43980b71635080e2e0806f1c7505f633a84e10cdd05561ea85f881ab14cc2b09156816704bc0be40b187ca13ec0588638807314cc3428627026e19442a6857d0b5e193401e82a904fa161c32a81c70a52270409785430abe096c0be81550cde18e4021864300e213741e883f108ba030c05980d70596029c1018039040a28bc51b8a171416241c45686a508ce098c51484d701a9081612f837b120100e63ff88010e1616e42fc8a151156211401c8a0882ab15342c3865504ca045427380ab08ba0f441f880c30c8602ce0aa84f101661f6c188867b145213644c440b3840a136442180b3144908164c3876512f105560aa88ff1426210c5128a21145212dc233829482ab08140aa8a33140a011c4c442059302280c0238a2c82ab055412f82050ff2119c35b897f14022cb442041c7826e14cc34286270afa071c2af852882ab053c0aa882e82fb15f40be425b93420b1c12d41c78d0a15f401e826b038e19ba021c2c9008509ae205864d0a661a14313827d007a15f42d782a904d6029c166869b0cea1ed424f426b8d0a04dc299864d0c4e09f401e857d0b5e0aa41788bd10a0a142413541378a661a144d9864d0c4e09f4329857d0b5e193401e82a90a661a14313827d026e091a135c137074102de10a80b684b3129412c425f895e19ea102c6a7095e0812123c50f0a2e0e8210dc2210c11081638783110cf505f628284bb0f31045616b8042816f09840be80b680e312ec26e80aa807b15f429986850b62189c01e855b0a2500f632686850a66189c13e803d0ca501663b3881b102a01c440b403d9282045431c8059007904de0eb8139048d01661fd8058822b25042be85330d0a16c41f786270c9a04dc25d84e10156194408a8528826f25042be85330d0a16c41f7827d177a0b3415280a70c0617fc3cc850705fd00f6299857d007a14a202cc4bb0a0e127a01ec9410c9a14cc34286270afa16c4403803d08660164283840b026d054e7ac8f5f0766393209bc4bb093d016632685330d0a189c2be85b10ab626c201ec9410afa14cc34285b107de189c326827d0fee201c25d803d0156138433782a5143a016201ec9410afa14cc34285b107de189c3268651007a0be415286090cde1734294403d8c9a14cc34286270afa16c43fb880704fa00f402ccadb048d00f629986850c4e11dc24084850ca2117c4a084bb0afa16c41f7864d04fa161c32a81150cde0a9c01e80a70b9e052c19c8609059616ec02c8b211646294c53a8add119a25745838a9d13c20a8c10284b702a501663ae813700b225944b38947111e243448d8957125623c4150820502a70f4c131826c80b3054405188c311aa234c46586a50cf60dbc401403d8406089410d82270d2e1d740a98ae314aa234c518887b12ca09ac01e8059053e028c5f041538d4e19ec3ff8801100a1d3c368841704be223c48689031236054c150826b078e0b0c4b3425f8146230c457881d115201641f0825e8d2f2c8434b8b2314a628ac53a88cd12ba1a9c150826b05862a24098480784fa15f431c8bbd059a0a9405386030bfe194c28387988fef1fdc4a0857d0a661a142d883ef0c4e202425d80ab08ee46223aec4b1095e259209bc4170f421ea440388030cf627ac09b8b30822b15f429986850b6204542e6875c9013) (ReplayFast.packedGroup 6 0x22604487710f1e2a5a198c869066210443bd840d0f1e220a264c761097f25cc5ef44758ad211d425f85d08607160c18144a38a66102c22884a2897f16e423ac5f906fe11d47ba8f8f1f3a21547cf84bf1f2a113472944bf9f3e3e3c00b84bd1e4617f472944258932109223ac5f906fe21542ec84750992005c25f858f0c22393c2268f7c897f3e6c7c984bf1ca111d62ec84750991076e0fd84f103b511d625e85d30c223c8423a8e4e8bfb008423545f991e6174447985b88beb00240cf801921d9021e29c80868be7074c07d4481979a17d2210c19b054b1b148768739090106f612582a48293004456a40bb837a0522038c0bb0852021c5dc83e5020a113c0388421015505261e28a6909d205222e9c6111f0914162138505018d137626e893289d706ec27581f0898f06f4263409781da025c38b45d19f4618547c445cf872600c22e6c3b3065d03fe39f8f831efa066c07f45c383a21e722e0c24d04a23c822dcc6110fd516861ca85dc8a2b14547cc4597872a37322c7c6111f0515be3088f7c8a3b18447c045158c2e3e2225ec453097913263088f7a887b0944013863516090bae7d082ab8c223e1a090d13308bd02f607189c2817303b409080b9017a463c0e7427381b62a8c06f40cd819a044a111c43d05d5012612281d70092462a0a3c53901da10bc19387a5017a0aac26440998372051c04c8184837b1c5c438822304e606f2263ca69078a11540a443a1898e0e8210bc53b042d078e0f181ce82d30d3c3514093812619140b444a390c6103401b84a289bb113c2248539084e147428280aa897b145486e437f86fe3dfa17ac539084e4524499862f09ba0bd4251c4bd094515ae86c83b10f0d158600881a08abf13c4211c499084513c6055827506ce2942226c34d08990dce1b984f08a5710cc49943bf84660efa052c0a500990cb6202832c897f0d340594045808a12fc85383b3211d12fe1de83b920fd0d7e126824b1ebd0d761198ed285730ae43ad869281a3092c068433d88560c1206ec14501b90cee205814500c10cde2a384fe863f009419e40c18a72109c49980c1063d02ee214886f06420d8c1af8429089e114c190835d066e0cec30e80ab097e02ea1afc41b06be0c82072cd7b01ca3bf2292cd7f01ca3c0a057c6f7015d147e77f81d31b6d0fce214809a87e30fc41f583f28a3b14e443184bd2291026e1b183e50642147404d44218842103228cc60b15a20894394450d8b0a163c021866c8a0b0d7419243e586ba2324190852307ca22c227dd0a51f96074c70644f3a17a42fc2f890b689e30dc405544099e7239ac0968f7c86c30d8420444e78a82144a270c1e122bd137e213803689b702ac0628451081d13663ca877507160ffc871445f8f2a117a094c549081604a4207443f887e18ea07dc009128902ee05f80fb0175135e37d9030827b04f43d982e689a7183c75844c584a223f225dc4bb001e00146a344bb9ba6002468144b7802e002c6a442e7833a155a07dc27b01f5069e17386170a4106960d281a7014d12ce1c9859689632bbc33f44af887a1dda01cc03920d10e1e15e847b072a0e1a256d0270c2e427223ac02108e912963068e06894323f44b98670892b21c42918341011a1c5a0b4c1690b86080a049c19f06a21f0c1014051809a014404981bc81670094059414981da1c5c0288223037a0bbc0a444858c223892240c229030111ee2998e250c2237a223bc023005636821a2c5f309d60d121fec9332292054621984870c75053e0f6866322760f6a025c2bb009504260a7815102110b8623b861b05c20e5423d83fd0d6911ee170861b072a17442e982e1002e186c39985230c2e11ea1fec61b0e66174c1708017076600945a489770d7211f43ca861f07fa0e1a23ec025169229b44bb447b8c3e1164530862480a7038c02944778a6614b470e4123898a048a22ec9f108b911d600b846b8d7a1ae43c7845f8eea29fa22bc57b0a561462223c1ef03190fbe1a98a4887c304b407285a112250f6e0108b10878f0f1c1ddc02707750f1e1e38e41003a342a1e3c02300420f1a1eac27f16e90f461e89037092e408a1e8c493092a40b20edc19109ee076c25943c7803234ba1ddc021003634321bfc6111f2d0dee12788fc86df066c0098359a1d615b219cc00d0d810c461dc882307b62732180c6130c1e41ea17fc60f20e90bee308906085f3185c82742e78942402216bc1f9014d0b260ce8b02857f0afc05f42c5882200da161c54509fd0b06314862f08fa2aea15ac1ed0d290a9e1a8819d0e7e03aa152c00903320de2151c4e512a50a862fe85ae825312e423d8128847b06ac0c741598a92021e5dc8363010e05641a04087810e22c207ac23d01e905a60cf800902d10a7e4e38036852b00a42b7427d80322542109c023124901b6109806c84db057c180426b8a8e15aa131c00b0a190986002851e84bf0ee42924227803e134a110c57d1275084e061882684230044542420780461b92102c4db0589080e00f884683cb15fc57841dd8a8611d20e3c547138905f61ac811282ab15040f2413d803a197209bc1d30f7504c639b8e72822b18446c741018c22347a074c6171dc1035611389ba816f184482b40b387662a62058c6890cdd028e74c8e83072a36a2047c689014d0206126825105f501be7b2824d1e79))) (q (q (ReplayFast.packedGroup 6 0x1ae2c3806b026a3692035c13702320e3c4c2802300d504de2be8da30046156c1618e0d0e0e383a08bc10b007a045c09b81a107ae06841ca84610b0a0e540118917068e000c36b89d70f961ce404e865502f625b414e90b507a6131c0ce8d84853b0e5448b846703a612cc548829d0fdd0f4e81890b509f23d8a0d0c3950536008c1e04137872a04641eb8395058a118208cc493058a441208bc03d022e3a5408c909d0afa008c2ad82c321361c1c84f41198046000c36e89d70e5e074c09b839903421f3c0328d79068e064c03d804e822f045c085803d023208d6736821b8c223a6a08cc0030dba04640e987dd0b522a44208810f046202fa08cc4ad058a11841c7806a82130de4814406b8afa156c01b853302121a14161842d128216bc035849e8217042c01181191c6a369474a821b0bd208cc737421b8822086c01b8ea121ce2a4c4d1421b8916123c1ca8bbf178619542088415006e3a8487381d30dbe1b8436e872b0f961e2c0b5859509661de411a84b08233008c4c28023022e124c1ca86430cf1045e01182cc821700f435c810b022e36e46f28e0b06de384c2a0878910aa385208bc6b90f2a000c36e86c50f9619541ff839512ee245c233821b0ef2439c0e985a90716164c1e984cf17d612cc08c81171675086e1ff839512ee10442018037043640c2201c0371e0d0ffe8118efb04370dbc493860a826b385423d857d2296270470b87071c25042e01e810b043604d4312421b8436083a166c6171cd9086e00186f50dba1b14397821b059a074c1cc87cf21ca066c2eb8efd075f16144e042cd9dfe152c813421b853e0a14567867c826b1ae42e8410b8926083c2498487000643fc37a83ff105a166c1c7810b0afa04244b6810d9cda38cc1b78e9682173bfc55c8268821315f42ad8855058618e45de86851282276c166868d00d7142410d403d80d600f40118482807b1ae43ca83af007a37fc4d1907c807b1b0438c81090d721e5439a800321fe105c6fe8b8b1b42196c701829f006e0a142088671021a042c41686a3080604d425a860f0079105e35c879513461aca1d7c6b90f2a027423b8dff1d1a41f41ca848f091625dc48b8467082232746508037082e42248b883af0ef111de24986b2807b0f64231803c80d701ac01184771d163a3471883950f3501ae00186dd0dea01ac31d86451bfe41f487383950bb24222322c493082637f48978233202918ee77984931de901ae35c879500061bd431d806b04662a4432286171bfd191689781d30822104c01b908880d73bcc77a8db50cb60e5477b82c500d518ee31d802308ee3a2c7468e31072a190e20991048c7740546f090171dae18de1ca841300d5169e12588fc80bf074c02f8136817b005c0078dde807f02f401f459d8b3a169a314c6111e590fbe7e280111bad0676011819d07dd014e1a380528c4f066c3e746258c2e187e3078dec8c37195c7424041802e00ac0cc83b7069e0102305c0170d821bdc1198a91225e074c20880372169182622284c48c070d34075c02b179a10e43e280ea8ab721742918017006e1a142088461071e25044ed81d10ab61b1c54845d9858a25da2e0c7111c59165e38d8e748adf1844703456b8a7e425a2b4c6171bc1152e2098ab88a3b39ac1bc8d528a2b184470c42fd9b4a3a8400781d305f9133600b852088c3008c4bb4401849a084a1bcc1990d6224d21a5c1d3156d0d2612690b6861f066c14942eb87621d842008bde857b1a0c057856881ff121c86e40af86fe11d403685d9057a02bc18786110dde3e3a057c0af0a8e1bc2057c34905d60d341d88089083e165c3088dce80db0af423a80af0bb201b42a280ff061e18447ca802b069503fe23a837f015e176415e806d0a8a005c07f86111f2a00ac21040ff802e3e247be80ff069a1dbc2cb831284cb10ac01b406d833605ec291854b04ca0c3c3088f8f005e0aac7638d43002608cc00e806d06f10c3e3778f7a84cb005c132842100460c3a1f2c39521ba114c230406d833605ec124806d08a6102c13c80df08223b1c07183be84cb05ec2a58f8904ca0f940118e4e87cb005c0cd8aec84cb092431f86410c6e170486a845304ca037c1418b2e857b02bc15e434b8a4618447c7802f06de3b1a1a4c6f10a921baa187ce4f0c22394a15ec8a11f050aae21388c884df0f9406340af815e147428a40af91ba11d42a186f108ea17642a0852305563e5401580af005e3b1c7c48233084e23ec4368d42815f15047ca802b06fe14fc7d08c271f1e3e2415e8ec70466005c01583b117d22f7c2408a910ec21b041a58349099a0c3c13780ae857b0ec489b82790856121c219803721b23e7c3bd878f05790aae1bf84750a8214fc2b7856b055600ac2e9c9330ba645222b5c37f08ea14fc2a0856f0c223e1c3088f7b0ad6393c6e686c3227e11fa2ffd1370ba609e22b5c611005615ac0f68e4e8a3b1a0c28e456b8c8218fc2b545f9876213222dcc34f066111d62fc847511b611d42dc42c78b0607ec0d786f309ee097417682c703d2073a2fcc7ed08eb1d4c23a45f78a7210bc0eb83270bab0d1c1c78b508ba710cc243910e8a1f14e401743818a72075c2178147064e0fb41c0850f01e20c1226cc39309b117463ca89a28ae70a34223436d836607741b681250a5a17542b944758d0611d22c7c3930bed) (ReplayFast.packedGroup 6 0x3b40fa8305158e378c208859b0cb1094e129800f002636c2129c1a100463b6400986c504a6409403f819b205603ac26f834d200d094e009825304df3cec2bc86572051094e009865703eb008c21c90f506522bfc81480f383da25ac07940a9888a0944144404b82f607d402580bb08a20dca025c32902f607d41e2804b086602ec12480a8841f0d1c55e41a18766008c264419587661322079c023077a1d8410984330492038202fc03900be005c007801301e6377c1f98db0830710a413740f3a00a143c76b405f8072017c0798195030502068a581050102452a0c1c0230872436c0c1819b0e0e06848a581050142113c2af41a19e8643bc823419780fe0b0c8144183a04a3cfc37780230872436c805903d08d613140c19039086607b40508ad32075065686e8453097a016c243840b0a8a104401186b90f2a06543838deb2052403c1ca82dc832b40944c5903a81e7017c01c90190336161401184390d8a43b486d872f163206040b38de103d609240e881d3039e406c59480f31e72094480f40f38462036c07080f30d5a1ff20a3d0dd08a603b40a3849b0289051e22981f48103028422784f080bf00e402f842711f5017e011803900be020435c86bd0dbe03ec0e184e7056e10cc0a3845f21ce377a0a3cf41098a410a07dc02301f6401409bc46b203503ee01186b90fae04bc80f8aff203a07b42e4863f042502062c2896d0072017c0118ed7200a0204204843908d643d480d812f15fe1d7c80e4081884a03b415d84db060a0ddc6f0841110e21c5c1ca8317032601ec3b888510dbe08c48b3806280bf40540e182b708663cec262902a807300e402f83d680df0ec4751405f878200e601c8009001e017c682806f00be00e4009800f000213340408db901f604ce1d985f681f7003c70540818026003c6dc89cb001e37fa037c039001e379402fc0390012004c007805f00de23e4249860f0c2e357c21f8f45028e36fa03cc3e90791017e02f80390d021514484806e80bf00e403c805f001e25f203cc00f041d017e30b805e80df005c253405f892600240078001104607b41dc82070f1a04b409990f521b61c7c03b8b030d86171c1f18197032a024430782530dd100e602f83d70072017c47b83b3005610e45a480b321b60d1c03c808100de1844817864109a901be015843921b605ec85b9035134a135427c836f1b1201bc05d8f0a81032f342c28795046e04bc04090bd0b9e41aa040c795006218448188393201101e6015843921b643d45a483b30caa01e404081ed0c2240ca03ccb490166118c015843921ea2f343eb8795076642fc0f68481131601e42e483d909160a1a040c43300560ca486980790492020409580e080bf017c1e0407f8e5e409c812819b0f9e378a02fc0390bc223e202ac611215100f63089084807300e401e805500be3a3474a8ea11b4a0e5c03f8d1706c611cc74f819b05fa1f3c751872f14a21e4c1d5877880ff17cc6d2405f80aa00f401c802301f6222409b805f1bca1084709405f804606841cb805f00fe360c2108d5680ff074c36280030e5e1b743e78065032601fa0d0d09b033643ac3e74137a16a1c1c0d090ba81f7008c6ff908901f6421c210901681f741f41cb805f1ade074c0118375202e2a4411981d71de9015601e803900aa03ec4c28889059a134c0e9839705b21e2c36e912100ca059c03d81930b6a0c1a07dce8b1b423a441cb81d30c9603ec01382d91a26391c3c586dd2242439c03287cf1c6201ec0c987fa80ab00f401c80230d8a1ae439c879500aa222409b829d1046068470f84211bd50a760c281a11c1d04de01186c50e721cbc09b81a10046192c35c87951046185c8204137830a04dc0d0c545121104de8558627214d0156011803d00aa04dc6f084211c0104de01186c50e5e04dc32586aa826f4204313907e81d3184484a40558046195c02a80e91c09015601186b90f2a0152074d0830c96424a02ac823042642141269014807b00f41eb803d007201542be82c312da20843838213069240ba02ac0231bfe405c00186f5006e10442178ab91de900f601c803d130a14d401186b90f2a15a402a882315a637ac3088e2680ab38443088de2807b0f0401c80230d821ae438c8795007a01544118493006e0a7c161842f050a1e44074405593ae1ce402a8136833b066c3934137858604dc0c2c707204a213485440558afa015209bd029026b184485741199aaa18446bf403d80461b0438c803d092600dc14f842f050a1e44339403da10a184480a4039807a00e408c904f1bea416473f9067072e017c6b381d30046275c001872f0dba1f3c0328193033601ec0c290648233169408c8e7d1d060e5c0e9864b05b203ec013878b1a22391436e912121ce019c0b58e2f021e08c44e4411980461ae43ca8119026a192c17f413593ae1cbc82e87cf0336249c82d4119a09a414c2498b1c807300f401c904f1cfe008c2be896d20ca108480441178c2237e201cc03d06d200f401186b90f2a0e0c08b8823058600e208bc2fb200d042e23f913f160501ae13e86db149500f601e810b022e01ac08c8da51c16385401183930d72245c3ca834707120eac1dc8a511c2d04660bd81191b4636a424983930cb644543ca829b068e16fc00e89271b36131c67d411980461ae43ca820f0cb6208c23d914b1c45)) (q (ReplayFast.packedGroup 6 0xe401f8329015203ec3bb8a5f086621bc168832905bd02a6011843921b61b6435c877f0c4202a40208195200d02a601181951aa900fe011843921b61ae43e2803900aa109402f8109019606640548585007e151425e9135024e041413a890b0279049e79f90ef207900fe2c283790332008c362872f0872436c36c903b0bea2c643de823103d607440e7803f1bd502a60cc80230d8a1cbc21c90db0db202a480c85810bea2c643de823103d607440e78de1007f0a3403e803e819700e402f80550212008c21c90db01950426011843921b618840848127033204d427381c3026e11ac80890ef1e6d04de7a090ef208504d60549005025e04da093c6210212008c6a98d5109ce11ac6ad4109804610e486d8d55033240540e18f3b21de40aa038c06108150156038805f00aa008c084812583320a92084c0230c22363c1b78d2a80ab008c02a8039032a008c02a8071007204240928581024e04d42a284bd004610e486d87ad0d7a1b7c15c851b08660f846e282c321ce3d0209ac0230d8a1cbc3de81d10872436c58c81eb0bea08c436c81cf05ea401413e8de0824f40642a2913509ba0b84235900a824b0de401184390db240ec377900f04fa37aa084c0230872436c038805f0072032e0658d5d1aa635642a2819b097a06041858d3081971c1c6ac405580e2008c02a805f00e2032c07dc0230872355481282a72055032e0118055019616ec01186c5032e4052038c05f004600e40388109032a03ea084c0710072068402f8657019704246aa407180be00e403880fb024a195c07981c309ce008c30880cb08d63d3c0c290768197032c0c290ca824b195c30880d281f7195c07d8d7f06f204d207dc0230872436c426813480e3249c03840f38a5e1412065cd3906f23daa038c0710a5e2b1c06540d39aee0de484b40cb80be02a628e901c80e300e402f80fb004640542a081c300e23d7c09686c10e02146c03fc4330a4a033a038c0231e7610e486d90ef0332355202fc0230072017c03f80a9084a032c00b80f300e20ecc025861101a610a4636840b090e126c219866906e6267a069c3b3029e3d3a038c03900be01fc05480cb01e6003c00b8425004604943088127085231b4017840b090e126c291843306e601c4190838f1eb204b412580d314221bfa093c42500463d3c0968185024e020483b41278496049c8284125884a05ec0a382bb09b602ec1b88df081e7005c07983b303ea1844092814f825a092c0a28288824b18847a740f38c42003c00b84250c2203cc137812501020eac83b814f1e9d03ce31081c31be1032e03f80230072065401c805f00fe02a407980230872436c3b58775084a05ec3088287033a094c065808107e641c427c8f4c8197008c21c90db019613e484840cb80461b143978f491ea6371c065819b0f9e3d52129c611084a094c040816b1edd094e011846b0872436c14e8dc709f2094a14ec023084a0e544bb8411081a102c182849b08b90a1e21281470576136c05d834706e2415c18983951c0d094e132908c81e7008c0ca86110c42008c3b5877504a603cc235826f056e10cc2d38f4e84df188482b40f38c2210942c2826f09ce020407990ca84df161413780f30ad509be2a686b522ad094e3108425038603b4182841120ae1f9470340a980be02a43088013001e36fa0c2c3b9029d02a603f805f004600e405481950c220614011843921b6067412984f906de3b12129d091218e3da42a285a7034710cc28d419d804610e486d87070cc63da20c2c76b0c221e54011818503460dbc77c819d1e31068e84890c7033b151425e41858e0e262c07f90908153008c0ca85850152008c0798611030a169c21982b70ad621720c2cf6f025e08dc7b6846b1e9d03ce011843921b62134331896d1eb102a60e180230d7a1b7c21c90db0ed61e5405486110ad63be4703851321ce4252054c3b9109a0e24703838f072a068c82b407f80be00e4079807f002e003c054412789f21ce4381814501a502a62878df280ff00e402f80f300fe02a4025812682d7169c0a2c43304f1049e011843921b6049c30484f92151049e7ad8f5f049a1352054c0230872436c21280a904a6020409387070cc63d6a054c0230872436c0a3819c80ff017c01c80f3015207d403f40a9828a07d47a880a9056d03ce079800f002636da079c02301e60152093cf5d09f2429a02ac43921b601540cd872706de3c0a079c12701e601fe3cb85790c1201fa079c127004603cc2a686c50e5e04d4563812f0bae08cc0b586111c22074c85640f3804610e487a83bd01e5049e09381851229094e7a884f920fd061609380230872436c36086f7030a067422984bd081615142088e0f15723c020ced085033a41fa093c1270f2e05162a680230872436c33185a708660adc3308ac72105049e01186c10dee030c0e18ef3046637f48978411081602a630883de80ff195c857405f804600e402f832904a601fc1d98127002e05140258279086602a42148c6d090e25bc1c78668828b0ecc31081f501533cdc09680a92021049e03f80390342017a025c4250b0a03b415d804b060a136c57e8b290a1219dc093814483eb1094076833c80ff00e402f825300fe005c287900680ff00e402f825300461b140fa902500fe066c065902b0c06401a0fac26f0c42401c2a684250046) (ReplayFast.packedGroup 6 0x12ea145c57d0e390a261f382a2847b150c11e415f82be00e2140c0110d5d096e138825a84eb14ec140426f80161dca125cfe70c223ff2028c0510447092c1118fee849718543f8405186c2150405784bd00a107c63a08e5880a307c40288541117a0db413a824b04de39e2125c1150c1a3ac468f801b08d507c62a081fb0de60d140f882c680a3150445e836d0a820a740288289049619943c4873c85133d1c2fe904480a3150424b80510516237c144860d176a34f2144c5411a760a2442f845e80a3125c14f86650752014214fc60d1e890a7614e840720250a7624b829d0516237c6998bb51e990a7680783a91e6d09d613a8e88851322f47b542879fe618347f842758c1a3a1a137c6111d6d09b630a86112191094e30a824b8c223dc211bc61504471844801420f9bde18346f641f5a022079e3069012837b39840108f2e818321f4442844f03ce0e9c060419d800e35120cbc1970c2e06660cb80390aa9065e0cb80390919065e01c8fb482d7005c0098ee882a32414819414f8b3e3b6a09ec39513bd04de30b8606826b185c6bc41278c223bba092c657201d0436260843082131c3476c40738afa00dc342841100e616ba07dc6bb08bd03d635c8795072a268c53e897681e7088c81540eb8c2236fa01cc0390579034e1dc848717bd03462be89410e3a0e3c2f7843480872ef4021863881971a7481140bb8c223be2054c6911cdd024e30b8e9480a31e24820404b87820f5a01fc8f911ed00ee1dc8388807300e401f803b0096014405480930a1e00240cc8e8106a203ac74340938012066401586c50e5e02ec29c8933084e10cc0498e710ada38da05dce2f1d021cb473440a9805602161a780090d721e043ba843314d605a202fc3b10661014602f804b001200ec015803f00a200e2025c03f0072021402580170a1e11c2025c085009600ec015803f007202a405d86c50e72034428780ca81a300ac132846b061a1b1439c8e7301a613e475440bb821202a60158621046a17e430d802b0bf211ac13280a8810b00fc01c80d1007e012c01d8039010a03cc05d8136819704f472240bb80561b1439c812501ea1ae43ba86c50e5e00dc208831512ee0d341c78e71128208cc2e14085807e00ec015803900be01462fc805108d6049a025c03b007e00e40658085002e003c05d804b19f502ee3108d9e810b00e4065803b007e021421282bb09b61424015817b0d8a1ce409a80ed0176083c06e40858056109415d84db021a18842fc861b00561b1439c872f084a0aec26d80fb06ee1614438819302c243cc38981eb03a20924042410d9a2a39b41bb88710d8a064c39c87271d3503ee2fc846b1a3a04bc68d40cb807e00e406580d1802e004c06840cb807e00e401d802b0196043407d81378dde11c209acd1f1a1e0c1c39340fb807200fc01d802b01ea17e409a859681eb11ac1868ea901ea066c07d41358b02108c29984a30d0a104420e897709b60e3c15040cb807600fc01c805f0196003c0098d98819700ac2fc80cb024f165c2c0823708e1032e01585f908d60142054c6571d5d01462cb812f026100ee01f8039007600740cc800900a2032c05480c7024e1b1409a8739026e143c09ece6909f23a0209bce430e4e393209ac30d0012066400e86c508d61ce409a90ef04ca3ac209ac26501a5049e004810881a739142358e4a819701440048199003a00b406980610d8a1cbc39c81250ada002406541259c5638b427c8e3681e738cc7248e970b7a39b2030d0dd08a6126c20580dd00c22f6c177835681a701440048199003a03cc27381c301a61b1439780f501f615b473440fb8d8a1cbc235856d1ce503d6717846b1c71034e00e8e331c9239b411981bc80a339ac0048199003a0a9201dc03f0076003c67d8013001e005c01f803900a203440c18d9e81a31bbc71740518026005c718850f1cf500ee01f80510075031e229827880a300fc06980fb091200fc01c814702f609e421580f50866031c1b3805101c6045401380d10195045672186111c9904267248e97061e39b207dc039007e249c3108e8b1cf607d4723802708d6099474840d380721bbc01f8471015200fc01c805f01f6042408a80d304664374229849b0816037420880e30bd2369c0cd83be822b032c1f28d9c821300fc2e040fb9cd638c4747823308b61aec22f8da11d220b142f440d38c223ab42de8e4c819739dc738843d1c8502a601f858512da122202fc03f046901563088e6c808344dc0a88278807f00fc02f80390082143c00b84ba8083017c01f800f0026002467e403f80aa017c01180390d721dfc01f80a9019601040a287768083008c21c90db01a6066439386d90d721dfc02090610852102c21982032151034e0118195004610e486d8d7b03361c9c6bf40cb804610e486d86d90d721dfc31080cb03320104393819520c1032e0118195004610e486d86571afa21346bf40a9807e017c01c80a90196008c09240cb804610e486d80cb01a603ec2a284bd022a066c27c87271a7903ee0bd826d0e4e364a069c0230872436c383884d1b1d032e011843921b635c40cd87271aed02a601f805500be00e40548927004610e486d81990e4e0de42b588f2815318840548927004610e486d8d6308d635cc0978d75109a034a054cd6d038605ac69b403f80461ae43bf805500be)))) (q (q (q (ReplayFast.packedGroup 6 0xcc09e80270c223ac4060846b1d0d035e01983dd00661062068c0331cd211ac73940b58a6e15f427386850242035a056c14701de02d411c4033815a00cc26f810500a207dc04180d12022092c07f40d1820a01440fb80ad0066139c2be80830a6e05ec0be86850242035c7b783b903da0784068417d80e60a4a090c25b05810416308812100a207dc05680330afa020c01186c5020a1f54124868501ae3d0c1dc81ed0c7e1722090c05104a200cc041810580461b1439c823c806707dc02880330182041409040ffa08e03fc7a2412180461ae411b8795024200ec7b683931e9d04160fb808300a2008c3628739046e198c1259010806707dc056805100460304082817d08a6437420582790846121c24d8061083a02ac1b38033067d05f6011817c820b07dc0288251020908e60bb89ff02f104160118611020907de05687af010505f63088f3708d63d02095c57f03c205f44ee89bd044a1c1207fc0ff03da008c4c582070f1a04ac86d85eb21a9048601186bd2272084c090824902564352056c0ad027a014486e848700461ae43ca898b0fd102b605687f3027a07da0f2c1e113c60792056c051027a08e401186b9049a0944823904b03da02b2126c05104261fa2125c0230d721e543628739049608f4128904708fe37b2125c02308d60c340828251208508f6011818180e6060211cc0c303ef09dc02841af86c213720cdc239230d04f604180d38a8a160c608408380a2020c0af80d31cb20144041815f01a61d02090c02307721d7a069c12100a2020c0af80d3027a06bc0cd8f2d00b63f120d7cf2500b63eba0cdc051049a020c09080d3027a057c152821300b63f0a09ec15f027a18440fb8fba81a70144090808302be008c0cd81af1e5a3f6c06990dc835f057c3088f2508a643742058487082227d46e8419b80a20484041815f027a0144041812104a2057c10986111f7504f67de82711fb50486041805102be07c4028808302be151425e806d0c523c92036c15f00da048421985a7098a3ef2090c545014244d2041c23d07ba048411e80510496148c293854111821fd4028802303361fa41dc81ed1606020c31985a30e7217bc09e81d10f2606ba125c023097a1fcc3f481ed03ee412c35c80ac83ef09441094121847a1fd411e854509fe12f42dd8051004607dc2a6819b09ba092c3068f47208a404c09090ee83ef08f414381f720790a1e30681f7207d08f611e84188183030426e423d80a20a1c11e42a59e5a1004795428780461084255423d847a1504136423d80a212f411e827784a623a4138c1ed0fb108f613681f78b0625b20edd043202206f61c988d8820b084c820846b201d02b61dc87950fae197c4c54053814e07dc223405180a61524056889700a6152405684bd00a206f44b184dd047a041472c8e731cd20e4c211851b0892113c0ed8e750dda17c43e5868e820b08f42a484dd12c6041439b86111cbe3acc74385f107261bb43e5859503a636aa11ec54909ba258c25e823d020a09c413b8f251e6e3d0c37683930f962adc0e98dc484ef008435c846b0f2a403c522803a84e3152425e8f41201a00844ef83951bd1092e06a846b202108f62a484dd12c612f40828611047a3dbc7b68f2d1e9e1bb41c987cb156e074c6e5423d8c22008435c8795047a11ac83b83b90ef237e211ec0210d721e544b18611219641d423f8e24846f41dc23590ca820b152425e913501420414211844f03b5088e3089074837b014c2a480ad097a01444b184dd037a39c479f90390bfa402a0dec1bd0885070e30890c4837b152426e84bd22ae0af405082e1086606f4839837b1e9506f622f866511c502b621b8053015a06f42a484bd00421fca0dec0ad0042014c2a484bd04a502b602880ad037a13740fa41bd815a014426e8440835f06f42d940ad80a6152423580ad15f204f6822860d2085035682384ff208502b623585490c22185457c90cc80a7014c0d5407383262772029c22300a6008400c8073035e016c09e86111fe101ce06a80210c222474229807280a7088c02986b90f2a02b40e18fdf0f5e25d40de8fea8387014c11180ad0d721e543d786111fe2070c80040ad8446014c05686b90f2a1ebc308900108fe37720e1c975037b0e3c01d405380a606aa02dc45900b600bc03040538e9a0144029824b037a13747ef41bd8c223fc415085391a9e00bc1ae85f4835f0f1c1508f3080a7014c0d5c7231cc1035e86e90d515fa035c33740538e9a014c05680d5837a114c86e840b090e10444fa8dd8815b11ac35c8fe90f2a0b0c7f5847f1bb1014e0d5822300a202b4229805300422472029c46b00a6099439d40ad80a209e402980210c222474039d0dd0816121c20889f51bb9014e362846b0d721b0439787750dee18447ff8ed3006e0b0c29982330ada104403985f503261a8c05680d500a6353a040c425010106ae028824a827b3f7c02d8d4a80a3014409e81c3035504f602885310a82455c09e8361050d04f609e81af03863cba09ec05101320eec0d78541027a37620d7c0510a8208dc25e81ab847a15040d5818d059e14c40d7825d04e209dc2b281e103f60d9211bc0510a6215048ab823685470e543d84051924e0142035c01100d5058e13f816284fb004413e42218a660882150c53905550a7e25c832c809301243ab429d8632) (ReplayFast.packedGroup 6 0x14dc569831d1d4a42fc01b83b90822084470c40c98c22026406440d58be20ad2064c027063a02d426b8ea50f5e0e4c85f84f30569030629b81e102f102be01381a68143015401cc039012f009c18e408d851e07ec2b94039924e009c0d380a1007216ec2a2808d0c2e183c24980d51f7a44541c98017068e441452884130786025c771408d804e1564013854509fe135c0af8017106a02d42a2836b08aa13c428884ff0a321bcc4b481c901b20234144804c8073009c0d380af0c2e183c24983c11f7a411c4c58039002e0ee43c58fed21fe15244b1904303b61efc1a38ee3092a455a057c0270ab2009c0af80af016b24447f240af804e15244b184d707261bb43e580af0c2240bc8198ab703a63792057c027216e42fc55b81d31c3102b62c081fb038e111c14681e28143009c0d380a10c2e183c24983c11f7a3d1401c801700423fb41d4829b0a920e4c06a40a1804e02847da8e6f1e7a005c0af86651fca15244b187892061028601386111fa63d94752801702be1994488854912c61e2485e403b872e00ea04dc011001a3b5203ac11100e902060dd82010635016e00880f48087010c20740558a92085a019c2530fe5009e01980271d3600cc0138054806700cc01380af010200ce019805b0a7a452c060805a80db0e842d8405b804e016c445861500b7009c036805b205901b6019806d0a620eba036c09b00da032204dc06d004e02d4050806d016a009c1bf809b004600cc8308f5f215e40ac07f80ad21ba084c78184871c2208b456740b580661ebc01380c300da026c830902b215e0d7c10980111c2102862a280e480db0204050806c814b00540088db680db009c036809b004605ec0198027014a038c3089029204a3cec0f680ad016a3b648138015158617c410987d70c7e171207fc033004e00540088dc9015a36da071c0a50136008c01382510c2240a436187390f92378a052c0270c22401a04dc09b014a032601380afa166185481540a58136009c7fb8549112e00ca050c7af0065026e0408033004e18447f18549112d0206013806d8c1a18448164033835e009c036902b00da009c7d980331fc6057c07f4033804e00cc036902b1cda151405784bd1e763ecc803801701fe151489a80a1086623f412486f280db009c10d861500da00cc01380a50102151425e809a814b009c194861107be04a2040c545097a3d82036c02701c60324013803301c602bc0408fa9014a01b2040cfc10192151489a80a108663f3c12788fd002a154c0408ecc81c7041430a815f01c5041605786150066009c082811d0a8a068c47e411d8492093c3798ff6820b005c004816b20c602046b240ff8c1a40b2072c4bd1ebd038e013805a819f3ecc064c6151fa100ce0198027017f224403fc61500b718448594033804e0294019823500b63f347d98fcf08023ea202dc02700721c92019c027046a152425e8129004e029419480af006615248ab85850252113c224843311fa016c010812d0cca09241d584390f8a04740c887c10dfa064c0fc81cb068e158c067868d1486038c24c8405018a0c141b380e500fe093c2ab864f0be240a2052c5e71be6003c7e0409b9e52057c799405b91fa1edc2bb403387be184479d402f81fe02fa013c02f004e00cc02d80c901360294003c105000e003468041059a4a00146d840d181a234940048ec881a3004c0ce40c9804e00bc019809b00b6029430880d0814b10942148c6d08160afc18284490dce0bdc8a0409b80b6060c1b1809b083602941f8841b018a1872019c027006603240828015002236c2082c0c90066009c76a800d1bbd032601980270192005400880ea8193009c01986111bf2003477740b19da200346ed405180a2005c2a740518a163f12019c03300a21b4a019c02f004e00cc05880c9002e0182064cfaf00723f7a058c121005e020421280b0806704840178081084a00cc058c549025212f4224844f01560d9c3e083eb009e2de405840c788ca005c3a040b1835a161406381f90396178c05881ee818f15248ab8585228e097458f82ed051e19bc0e785ab03d100ce090802f0102009c0638033020a057c3a04033804e00cc15e813d02be3f0c0c280c8827b3e9c0078dda8243009c09e8121017d02b62298129015904860908026827b009c07f81218c22035a08ac60d1dc9002e08a80170016351208acfaf00123542082ce57002e398a017c105005e009c15081150c1a37bc0089012822b40440088dec820b00bc01381051ac200146f74105805e009c3068d5f000a37b207fc00b0022340205fcd51000a377a017c02f0c2a009c30882a11c52004483d4051885644dc1228575017d00be02880270c2a00bc3088d96805f03fc29e8005000e00bc6e040ff81fe35ac0088d0881ff00140058dfa81af035c6b480111a0d035e002800b1bf103460688d07001a34aa068c005000e36fa064cf270022370a041c6150c2238a2030c0111ba101460d7805100b311040fa4051804e005c0088dd10067005c30883ee804f014409e8033010605ec06b802708a6016c05a90dd0816121c24d841101ba27c402c80ad00c20d9c19f83ab071a1e2c87f813121c611c2056c45321ba126c06e840b08b2032405640278066045402880270066020c068817d1cee094431a818081a304f4028802701fe030406840ff80a2)) (q (ReplayFast.packedGroup 6 0x14043aa872f004a16142b68a910326074430880f5019207ac0c5843b039d03d61948f691a7a054c4d240c9804a10e487a81430c220f6c1de90ae80bf032401a8617004a161402f8a912286215407a81950a3d017e2c282290456450c07a84a100be3af207acefb1e1234a41378eea81d31ddc0728f00819308cc01a8617004a43b40c98611031a063c8ab863d039607e48ab8025156609741598b730206121c324853902324284042906081873b0469180931d8502e67888f191a56024e1de89a480f3064413983d501fa141c23c846e80cb0394857403580ca01e401a81c880fb09e419b830280f3185403280350c224262035c617079500e600c803880d3006400b90a706a6067c01c8e0e80cb00d404b404d872a414a01cc07d0d9d00d601a80391cd63ec40349005002e1a0480b82bd202a01ac6a98de1009a40740d189690d52064c07d404d802e11fc032804d0f16104476b86dd006e439c80d404d802e11fc02687950cca3ce2035d0151bc2005c03590190242406c22f86e3041101a601a803900d201ce377901680d31a0401cc03502d6161401c8e6900d225b47384069805a343c73680271cde15248ab86bf0fc21dc43c7865b057900e62c2896d005a009c01c9009025240bc8118d5700d6379201cc963005a002c0168549007200642b840398d72009c30781a720561e248214035806a1d0c013813c806b00d40398086806b1f443778035007100ee2a1885c807315bc01c82f9057a1e7c007803b046617a42088413006e1c24844403b8c2e3bd201cc0b7057a00ec118803d007202ec2f48411006e03a201dc2bd007a00ec11980ba80770e5409180bb0bd204442088923006e0e8a01cc00f02ca117a01ac0350b0a05640344035807600d43e886170072382a01ac03b00f21f440168585012639f46b286b10e5e258c4b6905d006a416a049c0930b0a003c09a801908721b6413e861712da426a03cc07300d300ec3e8406383f616140e38447048602e2026c0ed072a003c1dc847f083e1e2c1a386dd21fe013418b807b08220324031403b8076009c01e4065872a440c23f403b8a1e079c0bd803b0a8e019401380b680cb009c1ca8265226e121c4d186110f1624e484b90950f8e0d2a01dd15700ca030c01d81fb00cf009c174814d00ce0b8a032c065084a009c3088f590cae10ac034827880cb01942c28425085609e442e806985ca0c12033c98f00f101968ab863d001e009c0e6803b1c8e3d5c7a483b908fe0e5407a878b0dba2be41d18f5513aa074c034806480772be40078027007639ec748839503a6117c37186bb00ce1e74087823113dd00ee013866500421e5407a90550076414a00dc0210036344a0f3c0270add03ee07d87ce83c70e5442d405f9d763b0c02f8d2282fb0ec4137817c83b7004c0048d2a823b007c08e808520ed04761d880090239072681081bb8c1a407a0dac0091a5901561a78054835f35ac83c801f0bfd068e2a39134833b11040f34199801e00246824197872602220c2c3ed0749060e2a3890880af151c02b412982523ed20c0d0c120da362c1d883b682fb2694839416b8b0a05662a49142828f124c567413d8c2e04a601c8fc8820b0d342c440e381c603fc082874b0252005400085ff0ea104e61c98480820b03fc3778104825304a401281f082530ec425f81288257093c14a412981ca1d841d88e5a8243150c289405f803e0d3c02f411d803e1322089c4ab0fe9041627e8fae81ff12742ac40e5804a140a071c8e71f750366295876081ab185c2aa40cd8c2a185c7ea40af877a0c7a050c3bd153101ce30b8039804e00e42aa406d8bf601b422b4039804e01cc01380b50072009c2a48753063901ae1ca806a807300b401380af1222009c25b8611014200e40138ea48073152442f878915f200e2050c0271b1102660cb831c805b00b404c80a1005a1a0a050c0271f01021e30b80868133185c01680270acd00b604c802d01421a72064c10f0f49028630b8099805a009c8118087804e1d8a016c02d010e028404c802d0a720324366838f004e11cc307831d207a411c0af8fbd036a0f0438280d50442410a064c53902b21a7a050c617013300b404c80878a8a021a04cc02d08e60d8c0138099205e40cc05080cd0272044c7f2838f1cde035481884e10c4604aa050c02d004e02647da80a1004e40cc239902f06c6148c29a8341068640c42728de5079a0c8c1f581930b6902860ac90351fca18340cc90368133009c04c802d063a009c1b180cd0a7a044c23980b5036a1c14409836302260e3c01384730c223a9485b822101aa135a04cc02d0132009c18e80270332009c05a40998a720562048c855063901ce0af831c80ab00445564039804e135a016c0390142032402a8073151a14dc4e7802d0d3e184c30783c1208e008c1dc809100220e72039c03900aa14dc4e780c9014239a47ef8073151a403a039c8230f1a436c0398b0280ab0324050803901a60152048c0230926208c1dc81ed040e097c3c6820521ea1c7c40780770b8e1b441f182150121015604c805507821a7c307903d2086411c0f683108193028401c8027201239bc064802701b22a3481940d9a06a183481b83b9006e10441088de48193009c8188393013240bc81a80551fca035481987af0611028630b80a10072009c05786110192) (ReplayFast.packedGroup 6 0x13c01a80250125013e0278055006a0024280872f0af6151c4b481fb0326059c0e881cf011a0c72027c079006a007c00482bd06522bcc012843921ea01fc04281b303ba07ac03b807b013e0d1c0274085804a027c1a69025205e0bac81d407fa00e402449e900e80f3015419b807900aa00d4012801f032a184401a90610b0e009435c805d0efe01fc589407980aa007c01a80790c2e18440d3857b0a8e161c85080b3069a0b84294407980f200d402a86110c2e009435c877f0122150c85f820d216d0196047820d0fd1015602a808500ca00d40128195204d021600f805500ca00d4012808501421ae43ca85cf017d028601a8025200e404c1d98bdf092e0af2042c0250b0a140427a872f0efe1e540428093041a173c01d9024812717e480340858126173c04290288127401c1d987791bbd023e047803b2079023e306803b207d017635c877505c20d34236878080ab015402e86150c2200d4866808f069a02cc856408f85c2455c2a190c480ab017430a861100ca002401a8055004a1ae43ca85cf2165015601286b90a02000c3bf87950e5e173c02a8969032606cc1ad84fb21e5015602a807f8a8642bc10690a880ab1614012915700aa18c40728433081610442cd803b1c190176308801f20ea00d4004801f00ca1404397861500ba160c4b481fb032606c40d981ad02ce1f3c13580a703a237ec14681ce80bb009435c87950c2201fc02e807d1bf1017682f805d1dd101fe0128611046616b46fc407d87661de203cc01f034d019600f8065006a009403c90092062163c8114079806a069c30780250d72410c26c80ca80cb007c01a86110c2e009435c8795034e015e85080310726135a02ac025041a0d3485585611c1d007e00f805507821bbc737405580ca015c01a8065003e01fc29a84f500a9019601a801f057a01e4032850100fa1cbc1d99027010b378c3e7819312d101960c1806480f301e400f803500ff0ca4579807d804a036203cc035003e13d401a853900ab1e543bf87850195007e37783cf006a1da401286b90f2a1dfc29c8784801700940ca400980aa007c00580d10012143c179406587a21924065405f87660d3c0de401f857a015401a805f1a1e39b43488e6f0dde28f4734801f122e0e546ce405f80aa00d403e807f09ea1dfc3ca80850766019403c89a500be0edc8098125201502160128d55010a401a03fc4f50efe01fc04783b3076e40242579010811f17846ab407fa0463554079900680fb1bbc01284f50f2a032c1d9806500fa269403f85e1206d01fe2c28183149a24fc817407d9aae358449e81831ab901e66a8847d072a340202fc4f50f2a1dfc072843300be262c243840e80bf355402f900680d340f4307902e80bf0ef41db405580aa0a7402a86ef0012003c2ae819880ab015415e405d828a039202ac61500aa00d41e786ef0202007c30880851d0d015602f803509ea1dfc3ca877500ba01a402a86ef00f2365485885cd035d01e62a3858310ba01f202ac4f50eea01e403f86171b1641b402a8e1a80ff185c851407989ea1dfc01281d7085e14e41a38327071e186485184d1216501a601283bd01ca0284219807910de13240344079804a02841a385bb09ea1dfc0eb8069127a0602034cd81069e418a02ec03509ea017c03c805d0dde10942c287750f2a1dfc1328279085600ec2198305137e1bcc03f806908be0ecc1978d9080bb00d403c805f011e027402e8617076613d43bf8611034e0edc6c4405d804a000c02e86170a8e25a427f865720b2427484d819306b5023e2c281d7085e14e452689b3030a0c9a034c0691af901fe5a4905e80bb13d43ba80250c2e427c6c38ccf19a241a41d9834f04c605a402e839104b22f7a03cc05f006a03942198279004a02841a384f50f2a075c0d3834f0c2e35e423f8d0480e3007c685405f8c2a017a032c3b30fbd017e02f8065002606d2032c03500be01c40328e3f1a5a1404397807912d21bcc0fd81931b8200e43e783511e2e13ac78940798d721dfc78d83bd01ca0edc2198ef112663c340578f1c80cb00d402f807100ca25a40c9835880e3009400f8d2080cb017c01a80651a42395475a801f0872437c74e893d04de4364753852b1d11019602f803500ca150c012861111d209b46cb83510141019601286b90f2a10e487a85010eaa1cbc23a8025046615b40c9818d031e07ac124822f0c2201fc3be90ce80bf017c30881da80bf017c388806512d2064c02f803500e20d62032c05f0e22017c01a861700ca01c403c86111a3e3a6c377811c80f3000c890808e80e3007c08040658b0a23cc3088e9b1a3e3acc8a1817c80bf00d4012805f0a8e25a427681930a0210e415e872f21be15b430b806500f201c4219861116923c0a03ccd291df636e41d987cf22ae0edc2e5406583f6151c032806722ad01966948ebf1df636e409683b304c1017e02f8617006a13d43bf806500f2150c04980e9086601c420784e306ae037417789f101f9024e7848d2901263c1203cc8f30c2202e2032c03500be185c03c82330a021cbc012858515220744047861100ca10cc038840f16520b540e7406589ea1dfc3bb8064811f150c30890b70e5a362203cc233004a43b40c98079031a095412b8ab303e6023a02fc2bd006a0094360870100be150c06480b90256030a064c2330a86))) (q (q (ReplayFast.packedGroup 6 0x16c2ee838480530034018800300aa017401d81e10056083c1ca802900b6202c1d88047044e039c6ab405d80aa000c018806b001a00ec015805d00520fec1ca806680c707842bd853b0bf601b40f2850901010176015805d00e500ee0f080370076018a039cde51b3a0ecc09780131bcd017618e802b00b5015601881a700620034808819d00770784110842307ee2502006c03b0c2e00ec018800d00061664015848504460e5424085dd00aa184486540558a7601dc0e1400d807600c402e800d179a1e5403985210c220152039c00d007600ac018846b00e5012629d8077009101ce0068bcd0f2a01f4232405d8076017400a80730c220e4c2408e2680e70e4c015853b00ee18442ed8e2080bb00ec0188116807700ac018803b00ba000c035802b148a0a6c4fe8f7a80bb403431b8de8807700c401d800300d600ac29d805d201a09a42ee8481207201dc820405d806200ec001806b179a1e5403e8e6f000601ac01d8bcd0f2a01f4015846b1cd100ee001806b1bd2377c5228dcd005614ec4c68481122e37bc6f5834d158e379a018c0310dde00fa018c53b007601cc01881e109c2295c12086170006001c6f08f7d1cd6124c011892d159e017480e4073807600c430b89dd032600ac30f800d0c1e05840f581d9050a051c7c44031807600c4277403b807601cc37787a280e714ec37786111c3200345e6877f0f2a1e141e7403b806201cc047800d0a7600ac04884e10dde08c47c08e6f007621240594091838240c2047c6ef1bc900c601886170062023c29d81c10f45023e018808f0dde1da2047c0310c2e023c0158031001a1af43c7807d0c221bbc752408f8dde007c018c6ef00621f4a046c16f093d00c604686ef019600341cb8bcd0f2a00c4348800d179a1e540188e6e811b1bbc029408984fe05ca042c00d14f1001e003800d005a378203fc0a5001a37ca026c397009901ee28b80f8807700ec19c4079894a382203bc58314cd01d66f88f8d1e92358c03a8ee680df0ccc19a8045069a080c688805f1ac901ae04d8db1002a377a005c6150c22002a031c0631281019e3908dee80c7091c086403b8dee44ba001c003007614ec26589490c8e10ac122862e80c318140e683f880bf0ecc1dc9054805f00bc4e1403b863a000e29d8002805f250c14b4003800610943698063055e4632001c17b00061b4c3ab821d005e16143e9802d13820182017c003005e00e630b86110fa2034c85f402f8c2e00ec308803f0eae064c70c810b079d000e0158039005e000c0d380cb00d216840294047876200441ca82eb029240ba001c0390c22185c369824503a2069c8508e1900560e54001403b8072069a017c02b065200e401d81a7099625243ab8245032606e40bf805f0196011c017815105d637940858e6e80bf184430b90bd21420f3c06b805f1b1101961cc85dc80c710ac3ac400380220a04001406182c606fa02bc01d1589015602b8ea480933ab486285cf215100e62878038808f0a3c2c2853f0d3207f42f280550c02011c1e440398072057c07f817b00c210bc024827480c314f421781d70eae0914537405d82b60a140ec4035895200d202ac15b0bd901460a082da8073143c18e4029802a2b2a002c0050071006e014801a809f099c000403b836e066a01ac6a71675003e0f880ff004e1d1c01a800f0e9100d67d9800f87fa009c3a38113001e13f40718657004a18447e78fd900820ecc0288012801f3ecc1d98025099201042ce400b804e4262004c3010735000600080090016018400080090fea00d400080091cb23ecc1d9800b001e00940098fb7024211ac7dc4013869a0cc2005c00f0002002472c80351f5e3ecc1d9805500163eca007c00100123ed4000848d0013002400087408013000425580350002038c2c0803b006a00040078009002600542f380410ea1004e07181a3004a1ae402e801308d63f2a004c009000213f2009c7750efe0412007c00101a900260078009006a00041fe80ce801f00040668009806a00040c180e280030024007804f1b3a013c00480c7009e00240098001006a018c377861700d638d40c1806f0bed018e0278009001e368a027c009009e02f402780090026003c031850f1b61018e0278009001e014e30f8de4809f002401a804f00a6018c308804100a1018e00b82fa80a7013c004803500a60ecc02ac0010a72109c4ba85d50649014e0278009002618442878f02809f00240278017034d013e0048013000200d430b86111e1604cc850401f8c2e1452004c009009e10da004c01f009e014c7348009006a161403b8e751cda36741ca8089007639c2029c07f00ca01ec2a391350b02013c004803512d207ec0468055057a064c0d881b3035a019c0e7826b00a627cc105806303a20aa4158848721e618ac39784110df21cc43c986c5062a01e4195838680ff013c00f846480f700d400f804f08ca01ec2a184430c220d347598e9b1b560ec420f407b803e013c232915715f200d4027852d088618440988eb3032e3a6a03ccda3157238ca032c04f00ca02a203bc5810a8e25a40fd808d1cda064c0d981cf1ce207440f18d9c80cb013c1e740558a8e44d40fd80ad00cd013e02a833700ee013c03c8055006a0ca457980250d721dfc2bf8065004a048404f834d207617e4812407780f2007c8078079003e) (ReplayFast.packedGroup 6 0x9240c489a105a605dc3118687148608c400d855106fa10e401690df000e102c00e843300de0a6403a88fd07e9006e377808d02750016083823b03a200c40c582db032605b434d862d143e199c01086ef0096007c00d80050f061ec2010c02102ae103c016403193e627ec016c04b003e006c0d382a3007d009e013818b02da00c43168a1f17b6037c06d84e902ae0574377802080230004004823b005e00ac4dc81a90e8a05d400881c5004e062a007c0290002002411d8107005e00ac4dc802d03be029c0fc800f004e062c0b6808b0063177c35680de805b00b4007c097001d00b60048001137208ec01781790482029c0fc802b004e00c41658034801f00940008009020e26e401486050056005418e86ef0aa2003c05f85f90fd100a6000800904760094083802f005626e42bf81e100522774060803900762c5c3458623034a04fc1659163006a00b418e403192f6073a013c25504ae029a012c02f001200044dc858303f61bcc01281790296073a012c0090a8e07ec27b80011372077c0f08025014d003e0138033017e003c03c402f8a760002016c40d0f72102a015c001006e0004018802b005e002426189b9014e270c01681f904ae2c3c07680f10506451c29181790eda078450f808b07021a1c01080ab0d360142017c2f701de270a015c009000208ec0188001001200ac29184cb007a00ba015c02b000200c4017803783be1b4a018c245000100ae00080091372013c0d48ae703f20714053823f02e1009600080090b0600aa010c3a3012a0df4030400f804e07341d1804d001e39ec82a905300be44b4828400f80b6008400340018002002648780b50012009c00740098dde00940d580090e4a010476840258e4a06ac1d980250012027437780b1099100260d58725004a0ecc018805b00121322018c0410e4900a62bf8028803f007c029402d805a0002001c0030131006601381c8802b006400a401b826e0bca00cc0250036006469a401d932a212c430400f9fea18447f04007886e001c0008044800f003c0d586ef000d004e0c381ce800f004c29d8585003a009c00a80471372025423481a306fa00dc01d81e1229a00c40034037804e0df40098015012a012421184da800f161423489b9004e001c2288037081a1434021804902ad00de003858508d226e401380c5053e00dc024c3a300c1001e003840e808f141c15d844b13e20cea00ac01b00e2391a009c013004e1222009c047008a009c11a804900aa39d457980010bfe38b400a85b90026343c08d8e7080ab08d402480470c223acc2ff8e3d002a17e2024c0470092184473a85d31cd101260238e870ba63aca023c045000216042a38c10808b003c0d5403d835205da01dc9b9004600e64dc803903b20ab416b403983f6076201ac0db01c22a3c018c27b011100b63f381c7014e09542a381c7034a063a015c1ff144609aa014c53703c21c542db4023851a0e7a00ec04f035226e458b8745038a029c0c582570eae004607b8b6300f6087a007c15f001b000c0074009802a36ba003c49b01b9000e003800900060422004c011005a009c006800302f6002401d831c8023000c003800d0022007401d880c803b008c008c00d000e000c6d88ed7005607840088ed500d60e5400e8ad516a23b741a780e71a4900761d98e2c80231bbc0a7400d8006001c0848011001a001c013801c8023001c0018029002236f477b859900063bb401585a11e1e0e5429d807709023c52008c029001a001c00880030175004600680070a7600c403b8035072e000c09380110902204201ac00301d500c6006800700620e5c01580030c223bbc2ee8f108063000c6d98dbb089a3662014c00d0047001c377801d8c2e000c365400d8006001c0068ed500d6007476b80271db6183c0018ee2803b000c6d88edf1dc6000c015801d1dba04e47708657022900761c985dc801b000c0038ee30a7607043078eda801305540064007800e184400e40078012009c00380ca803b002400380872056001e00480070a8214ec8ab8096800f001c004802d02f600360f0853b13ba05e4506822504820bc410c828b05220762003c009005a001c01383290a76185c3088615155e00e409b90b709ae13cc70c8cd3072e015c3ca87c50f9a1de41c582e7156e16441da83ad06aa075401a4007801200b40018329000e009c29d8aaf02a20bcc00e80690d8a1ce416480a880130024011803d0019008e014800d0012184470387d100b6008c7494029801a00c400480b6801b002400180311bc2405480281bb204200ec80d8e6b004627f402d9016801300c4001800900fe00a4023800d0076011401586111c220124073837f215a07441cc808480932f343ba8055023101160048029008e003400180310076185c03f804906fe0e8c0158bcd0efe1dd40e6805d0222018c03290a5008a0e644a68123213501962ee858b041a028a031d0ab0b16429a02ece0d1c1e08346d140498c222f343ca87751c2201242c590ac80ab12448564047805200c400482fa8053002401580310006003401d9027200e378c1cc8029204a0dfc042826303a2039c6aa40299bc60194803400d817e00260188003001a00a401d80470056000c30b86150b1a0024041839500b6120486040098c2a00242fc9078808f000c01d802b00c6185c2208083072a)) (q (ReplayFast.packedGroup 2 0x40af800a801f0004004815f003100163778001000a0022006c0010012057c05f4009801a0002002c15f00b100060178009000226e411d8011001e161444b8023000a004c0ba4005804a00240008011001e225c2a481cd047626e40178095004616140148107005607440ef81c5014e009c08f8015000a) (ReplayFast.packedGroup 0 0x28003000100160058001001200340038005002e0682005c009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28783 : (runProg 6 (evenMask 217) (s28783,get4 s28783 0) p28783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h69 h85 h89 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s28783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R Z7628 u123 123),(R u1 Z3 1)⟩,⟨(R Z1199 u71 71),Z5330,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u57 Z2095 57),(R Z6252 u89 89),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2872,(R Z7003 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z357,Z4900,(R Z7771 u101 101),Z357⟩,⟨(R u96 Z1457 96),Z5597,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6534,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,(R Z7131 u71 71),Z3182,Z3182⟩⟩,⟨⟨Z622,Z5081,Z622,Z622⟩,⟨(R u96 Z1653 96),Z5814,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),(R (R Z6720 u70 70) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3427,(R Z7268 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5201,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1869,(R (R Z6058 u70 70) u89 89),Z1869,Z1869⟩,⟨(R u113 Z2718 113),(R Z6862 u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3652,(R (R Z7437 u77 77) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4757,(R Z7704 u89 89),(R u1 Z99 1)⟩,⟨(R u96 Z1242 96),Z5390,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,(R Z6332 u77 77),Z2167,Z2167⟩,⟨(R u122 Z2990 122),(R (R Z7025 u70 70) u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z471,Z4932,(R (R Z7801 u101 101) u123 123),Z471⟩,⟨(R u32 Z1534 32),Z5691,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z6575,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3262 u123 123),(R Z7153 u71 71),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5116,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5841,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),(R Z6747 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,(R (R Z7296 u77 77) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1014,Z5234,Z1014,Z1014⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6098 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2773,(R (R Z6892 u70 70) u71 71),Z2773,Z2773⟩,⟨Z3707,(R (R Z7484 u77 77) u123 123),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,Z4789,(R Z7723 u89 89),Z164⟩,⟨(R u122 Z1351 122),Z5472,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨(R u57 Z3015 57),(R Z7055 u71 71),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z511 u66 66),Z5007,Z7829,(R Z511 u66 66)⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6616 u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨Z769,Z5145,Z769,Z769⟩,⟨(R (R Z1814 u67 67) u97 97),Z5887,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2604 113),(R Z6787 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R Z7348 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z1041,Z5262,Z1041,Z1041⟩,⟨Z2002,(R Z6142 u71 71),Z2002,Z2002⟩,⟨Z2797,(R Z6916 u70 70),Z2797,Z2797⟩,⟨Z3794,(R Z7523 u101 101),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z267,Z4860,(R (R Z7746 u101 101) u123 123),Z267⟩,⟨(R u32 Z1418 32),Z5543,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z6446,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3118 57),(R (R Z7096 u71 71) u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5059,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1629 32),Z5773,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R Z6668 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3378,(R Z7244 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z894,Z5174,Z894,Z894⟩,⟨Z1847,Z6010,Z1847,Z1847⟩,⟨Z2663,(R Z6838 u89 89),Z2663,Z2663⟩,⟨Z3615,(R Z7376 u101 101),Z3615,Z3615⟩⟩,⟨⟨(R u85 Z1128 85),Z5292,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2048 48),Z6196,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,(R (R Z6983 u70 70) u89 89),Z2833,Z2833⟩,⟨Z3830,(R Z7579 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7690 u89 89),(R u1 Z38 1)⟩,⟨(R u32 Z1209 32),Z5359,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6292,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2891,(R Z7008 u70 70),Z2891,Z2891⟩⟩,⟨⟨Z366,Z4909,Z7777,Z366⟩,⟨Z1482,Z5649,Z1482,Z1482⟩,⟨Z2302,Z6550,Z2302,Z2302⟩,⟨(R u122 Z3191 122),(R Z7136 u71 71),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5087,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),Z5819,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R Z6730 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩,⟨⟨Z971,Z5206,Z971,Z971⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6066 u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R Z6867 u123 123),Z2748,Z2748⟩,⟨Z3658,(R (R (R Z7442 u77 77) u89 89) u123 123),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4764,(R (R Z7708 u89 89) u101 101),(R u1 Z103 1)⟩,⟨(R u57 Z1258 57),Z5395,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2171,(R Z6346 u77 77),Z2171,Z2171⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z7036 u70 70) u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z478,Z4946,(R (R Z7806 u101 101) u123 123),Z478⟩,⟨(R u96 Z1556 96),Z5697,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6586,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7158 u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z723 u70 70),Z5129,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6757,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3489,(R Z7312 u101 101),Z3489,Z3489⟩⟩,⟨⟨Z1018,Z5249,Z1018,Z1018⟩,⟨(R Z1976 u70 70),(R Z6114 u71 71),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2777,(R (R Z6896 u70 70) u71 71),Z2777,Z2777⟩,⟨Z3713,(R Z7493 u101 101),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z187,Z4808,(R Z7729 u89 89),Z187⟩,⟨Z1360,Z5478,Z1360,Z1360⟩,⟨Z2217,Z6398,Z2217,Z2217⟩,⟨(R Z3074 u58 58),(R (R Z7060 u71 71) u101 101),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z519,Z5028,(R Z7842 u123 123),Z519⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z6628 u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,(R Z7204 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5152,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1819,(R Z5956 u70 70),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6799,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5266,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6150 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6924 u70 70) u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3813,(R Z7539 u101 101),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z305,Z4868,Z7750,Z305⟩,⟨(R u32 Z1426 32),Z5558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z6500 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R (R Z7118 u71 71) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z590,Z5063,Z590,Z590⟩,⟨(R u32 Z1638 32),Z5787,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),(R Z6684 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R Z7249 u101 101),Z3392,Z3392⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5183,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1852,(R Z6022 u123 123),Z1852,Z1852⟩,⟨Z2672,(R Z6846 u123 123),Z2672,Z2672⟩,⟨Z3619,(R Z7386 u123 123),Z3619,Z3619⟩⟩,⟨⟨(R Z1147 u70 70),Z5299,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2064 112),(R Z6204 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2837,(R (R Z6987 u70 70) u89 89),Z2837,Z2837⟩,⟨Z3859,(R Z7583 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3885,(R (R Z7695 u89 89) u123 123),(R u1 Z42 1)⟩,⟨(R u32 Z1218 32),Z5372,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R (R Z6308 u77 77) u89 89),Z2136,Z2136⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R (R Z7014 u70 70) u101 101) u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z379,Z4916,(R Z7785 u123 123),Z379⟩,⟨(R (R Z1515 u77 77) u89 89),Z5676,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2312,(R Z6562 u123 123),Z2312,Z2312⟩,⟨Z3228,(R Z7140 u71 71),Z3228,Z3228⟩⟩,⟨⟨Z676,Z5100,Z676,Z676⟩,⟨(R (R Z1733 u33 33) u50 50),Z5827,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6738 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3439,(R Z7281 u123 123),Z3439,Z3439⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5223,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1925,(R Z6074 u70 70),Z1925,Z1925⟩,⟨(R (R Z2755 u50 50) u53 53),Z6874,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3666,(R Z7455 u77 77),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z152,Z4769,(R Z7713 u89 89),Z152⟩,⟨Z1307,Z5406,Z1307,Z1307⟩,⟨Z2184,(R Z6358 u89 89),Z2184,Z2184⟩,⟨(R u122 Z2998 122),(R Z7044 u71 71),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z497,Z4971,(R Z7814 u101 101),Z497⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6598,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7165 u71 71) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z5136,Z737,Z737⟩,⟨(R (R Z1788 u33 33) u51 51),Z5862,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6768 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7322,Z3496,Z3496⟩⟩,⟨⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1989,(R (R Z6128 u71 71) u89 89),Z1989,Z1989⟩,⟨Z2782,(R (R Z6906 u70 70) u89 89),Z2782,Z2782⟩,⟨Z3758,(R Z7513 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4821,Z7735,(R (R Z191 u66 66) u67 67)⟩,⟨Z1380,Z5484,Z1380,Z1380⟩,⟨Z2228,Z6412,Z2228,Z2228⟩,⟨(R u122 Z3092 122),(R (R Z7077 u71 71) u77 77),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z536 u9 9),Z5043,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1604 96),Z5759,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6639,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7217,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5160,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,(R Z5972 u77 77),Z1828,Z1828⟩,⟨Z2646,(R Z6829 u89 89),Z2646,Z2646⟩,⟨Z3542,(R Z7362 u101 101),Z3542,Z3542⟩⟩,⟨⟨Z1095,Z5273,Z1095,Z1095⟩,⟨Z2030,(R (R Z6164 u71 71) u123 123),Z2030,Z2030⟩,⟨Z2821,(R (R Z6948 u70 70) u89 89),Z2821,Z2821⟩,⟨Z3821,(R Z7545 u101 101),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z320,Z4879,Z7755,Z320⟩,⟨(R u96 Z1440 96),Z5563,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z6508 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3154 u121 121),(R (R Z7122 u71 71) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z595,Z5067,Z595,Z595⟩,⟨(R u96 Z1645 96),Z5794,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R Z6696 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,Z7256,Z3397,Z3397⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5188,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1857,(R Z6034 u70 70),Z1857,Z1857⟩,⟨Z2676,Z6850,Z2676,Z2676⟩,⟨Z3635,(R Z7397 u123 123),Z3635,Z3635⟩⟩,⟨⟨Z1173,Z5304,Z1173,Z1173⟩,⟨(R u112 Z2071 112),Z6212,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2841,(R Z6992 u70 70),Z2841,Z2841⟩,⟨Z3863,(R Z7595 u123 123),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4739,(R Z7699 u89 89),(R u1 Z89 1)⟩,⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u58 58),(R Z6316 u77 77),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2984 122),(R (R Z7020 u70 70) u123 123),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z4927,(R Z7796 u123 123),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1523 32),Z5684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z6570 u101 101),Z2327,Z2327⟩,⟨Z3252,(R (R Z7147 u71 71) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z680,Z5108,Z680,Z680⟩,⟨Z1749,Z5832,Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R Z6742 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,(R Z7288 u123 123),Z3446,Z3446⟩⟩,⟨⟨Z992,Z5227,Z992,Z992⟩,⟨Z1943,(R Z6084 u70 70),Z1943,Z1943⟩,⟨Z2763,(R (R Z6884 u70 70) u71 71),Z2763,Z2763⟩,⟨Z3677,(R (R Z7472 u77 77) u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,Z4775,(R Z7718 u89 89),Z159⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨Z2201,Z6374,Z2201,Z2201⟩,⟨Z3005,(R Z7048 u71 71),Z3005,Z3005⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4996,Z7822,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1574 32),Z5727,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R Z6608 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R Z7177 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z745,Z5140,Z745,Z745⟩,⟨Z1797,Z5871,Z1797,Z1797⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6774,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3505,(R Z7344 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1031,Z5258,Z1031,Z1031⟩,⟨Z1993,(R Z6136 u71 71),Z1993,Z1993⟩,⟨Z2786,(R Z6910 u70 70),Z2786,Z2786⟩,⟨Z3762,(R Z7517 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z261,Z4843,(R Z7741 u101 101),Z261⟩,⟨(R Z1407 u89 89),Z5508,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨Z3108,(R (R Z7084 u71 71) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z548,Z5053,Z548,Z548⟩,⟨(R u96 Z1608 96),Z5766,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6652,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3352,(R (R Z7240 u89 89) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5167,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,Z6002,Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6833 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3566,(R Z7368 u123 123),Z3566,Z3566⟩⟩,⟨⟨Z1121,Z5286,Z1121,Z1121⟩,⟨(R u48 Z2041 48),Z6182,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2828,(R (R Z6960 u70 70) u89 89),Z2828,Z2828⟩,⟨Z3826,(R Z7555 u123 123),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4887,Z7765,(R Z326 u5 5)⟩,⟨(R u96 Z1450 96),Z5580,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6520 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z7127 u71 71) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z614,Z5071,Z614,Z614⟩,⟨(R u96 Z1649 96),Z5809,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R Z6712 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7263 u123 123),Z3418,Z3418⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5194,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1865,(R (R Z6044 u70 70) u77 77),Z1865,Z1865⟩,⟨Z2680,(R Z6856 u101 101),Z2680,Z2680⟩,⟨Z3644,(R (R Z7421 u77 77) u123 123),Z3644,Z3644⟩⟩,⟨⟨(R u85 Z1185 85),Z5309,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2079,(R Z6226 u123 123),Z2079,Z2079⟩,⟨Z2866,(R (R Z6999 u70 70) u123 123),Z2866,Z2866⟩,⟨Z3873,(R Z7616 u123 123),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3878,(R Z7632 u123 123),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1201,Z5333,Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),Z6276,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2879,(R Z7004 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z359,Z4902,(R Z7772 u101 101),Z359⟩,⟨(R u96 Z1458 96),Z5603,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z6536,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u58 58),(R Z7132 u71 71),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z628,Z5082,Z628,Z628⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6721 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,(R (R Z7270 u101 101) u123 123),Z3428,Z3428⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5202,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1870,(R (R Z6060 u70 70) u89 89),Z1870,Z1870⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6863,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3653,(R (R Z7438 u77 77) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4760,(R (R Z7705 u89 89) u101 101),(R u1 Z100 1)⟩,⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u122 Z2168 122),(R Z6336 u77 77),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2991 122),(R Z7027 u70 70),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z472,Z4933,(R Z7802 u101 101),Z472⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6576,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3264,(R Z7154 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5118,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5842,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),Z6748,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,(R (R Z7305 u77 77) u123 123),Z3462,Z3462⟩⟩,⟨⟨Z1015,Z5236,Z1015,Z1015⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6100 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2774,(R (R (R Z6893 u70 70) u71 71) u101 101),Z2774,Z2774⟩,⟨Z3708,(R (R Z7488 u77 77) u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z184,Z4791,(R (R Z7725 u89 89) u123 123),Z184⟩,⟨(R u122 Z1352 122),Z5473,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2208,Z6388,Z2208,Z2208⟩,⟨Z3018,(R (R Z7057 u71 71) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z512,Z5015,(R Z7832 u123 123),Z512⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z6622 u101 101) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7184,Z3324,Z3324⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5146,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5934,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2605 113),(R (R Z6791 u77 77) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3514,(R Z7349 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u85 Z1070 85),Z5263,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2009,(R Z6143 u71 71),Z2009,Z2009⟩,⟨Z2807,(R Z6918 u70 70),Z2807,Z2807⟩,⟨Z3799,Z7527,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4863,(R Z7747 u101 101),(R Z269 u5 5)⟩,⟨(R u32 Z1419 32),Z5547,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6448,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R Z7097 u71 71),Z3121,Z3121⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u32 Z1632 32),Z5777,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),Z6670,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3380,(R (R Z7246 u89 89) u123 123),Z3380,Z3380⟩⟩,⟨⟨(R Z904 u17 17),Z5178,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨Z2664,Z6839,Z2664,Z2664⟩,⟨Z3616,Z7378,Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1130 85),Z5293,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2050 48),Z6198,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2834,(R (R (R Z6984 u70 70) u89 89) u101 101),Z2834,Z2834⟩,⟨Z3831,(R (R Z7580 u89 89) u101 101),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7691 u89 89),(R u1 Z39 1)⟩,⟨(R u32 Z1210 32),Z5361,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6298 u77 77),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2892,(R (R Z7009 u70 70) u101 101),Z2892,Z2892⟩⟩,⟨⟨Z374,Z4910,(R Z7780 u123 123),Z374⟩,⟨Z1485,Z5652,Z1485,Z1485⟩,⟨Z2304,Z6552,Z2304,Z2304⟩,⟨(R u122 Z3202 122),(R (R Z7137 u71 71) u101 101),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5091,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),Z5823,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R Z6732 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,(R Z7276 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5211,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6067 u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2749,Z6868,Z2749,Z2749⟩,⟨Z3661,(R (R Z7443 u77 77) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4766,(R (R (R Z7710 u89 89) u101 101) u123 123),(R u1 Z104 1)⟩,⟨(R u57 Z1261 57),Z5397,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u122 Z2172 122),(R Z6348 u77 77),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7037 u71 71),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z480 u9 9),Z4948,(R Z7808 u101 101),(R Z480 u9 9)⟩,⟨(R u96 Z1557 96),Z5703,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7159 u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5132,Z724,Z724⟩,⟨Z1772,Z5858,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R Z6762 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,Z7316,Z3491,Z3491⟩⟩,⟨⟨Z1019,Z5250,Z1019,Z1019⟩,⟨Z1977,(R Z6118 u71 71),Z1977,Z1977⟩,⟨Z2778,(R (R (R Z6899 u70 70) u71 71) u123 123),Z2778,Z2778⟩,⟨Z3715,Z7497,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4816,(R (R Z7732 u89 89) u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨Z2219,Z6400,Z2219,Z2219⟩,⟨(R Z3075 u58 58),(R Z7063 u71 71),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z522,Z5030,(R Z7844 u123 123),Z522⟩,⟨(R u96 Z1601 96),Z5751,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6632,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7205,Z3328,Z3328⟩⟩,⟨⟨(R Z775 u71 71),Z5155,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1820,(R Z5958 u71 71),Z1820,Z1820⟩,⟨(R Z2626 u123 123),(R Z6807 u89 89),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3533,Z7356,Z3533,Z3533⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5267,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6152 u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2817,(R (R Z6930 u70 70) u123 123),Z2817,Z2817⟩,⟨Z3816,(R Z7540 u101 101),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z308,Z4871,(R Z7752 u123 123),Z308⟩,⟨(R u32 Z1430 32),Z5560,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R (R Z6502 u89 89) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R (R Z7119 u71 71) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z591,Z5064,Z591,Z591⟩,⟨(R u32 Z1642 32),Z5788,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6686,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,Z7250,Z3393,Z3393⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5184,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1853,Z6026,Z1853,Z1853⟩,⟨Z2673,Z6847,Z2673,Z2673⟩,⟨Z3620,Z7388,Z3620,Z3620⟩⟩,⟨⟨Z1148,Z5301,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6205,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2838,(R (R Z6988 u70 70) u89 89),Z2838,Z2838⟩,⟨Z3860,(R Z7584 u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7696 u89 89),(R u1 Z43 1)⟩,⟨(R u32 Z1219 32),Z5374,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,(R Z6310 u77 77),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7016 u70 70),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z398,Z4921,Z7787,Z398⟩,⟨(R u32 Z1520 32),Z5679,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R Z6564 u123 123),Z2313,Z2313⟩,⟨Z3234,(R (R Z7143 u71 71) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z677,Z5101,Z677,Z677⟩,⟨(R (R Z1735 u33 33) u50 50),Z5828,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6739 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3441,Z7282,Z3441,Z3441⟩⟩,⟨⟨Z989,Z5224,Z989,Z989⟩,⟨Z1930,(R Z6076 u70 70),Z1930,Z1930⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6879 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3668,(R Z7456 u77 77),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z154,Z4772,(R Z7714 u89 89),Z154⟩,⟨Z1315,Z5413,Z1315,Z1315⟩,⟨Z2189,(R Z6360 u89 89),Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R (R Z7045 u71 71) u101 101),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z498,Z4973,(R (R Z7817 u101 101) u123 123),Z498⟩,⟨(R u96 Z1561 96),Z5712,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6600,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7168 u71 71) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5137,Z738,Z738⟩,⟨(R (R Z1789 u33 33) u51 51),Z5865,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6769,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3498,(R Z7324 u101 101),Z3498,Z3498⟩⟩,⟨⟨Z1025,Z5254,Z1025,Z1025⟩,⟨Z1990,(R Z6130 u71 71),Z1990,Z1990⟩,⟨Z2783,(R Z6907 u70 70),Z2783,Z2783⟩,⟨Z3759,(R (R Z7514 u89 89) u101 101),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4822,Z7736,(R Z193 u66 66)⟩,⟨Z1383,Z5488,Z1383,Z1383⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨(R Z3103 u123 123),(R (R (R Z7080 u71 71) u77 77) u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z538 u9 9),Z5045,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1605 96),Z5760,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R Z6645 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7225 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5164,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨Z2647,(R Z6830 u89 89),Z2647,Z2647⟩,⟨Z3553,Z7364,Z3553,Z3553⟩⟩,⟨⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R Z6166 u71 71),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,(R Z6949 u70 70),Z2822,Z2822⟩,⟨Z3823,(R Z7550 u123 123),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4881,(R Z7757 u123 123),(R Z321 u5 5)⟩,⟨(R u96 Z1444 96),Z5564,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z6510 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3155,(R (R Z7123 u71 71) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z599,Z5068,Z599,Z599⟩,⟨(R u96 Z1646 96),Z5798,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z6698,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,(R Z7257 u101 101),Z3399,Z3399⟩⟩,⟨⟨(R Z931 u81 81),Z5189,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1859,(R Z6036 u70 70),Z1859,Z1859⟩,⟨Z2677,Z6851,Z2677,Z2677⟩,⟨Z3639,(R (R Z7400 u77 77) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u85 Z1175 85),Z5305,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2073 112),Z6214,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2843,(R (R Z6993 u70 70) u101 101),Z2843,Z2843⟩,⟨Z3864,Z7596,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4743,(R Z7700 u89 89),(R u1 Z90 1)⟩,⟨(R u96 Z1236 96),Z5386,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R (R Z6320 u77 77) u101 101),Z2164,Z2164⟩,⟨(R u122 Z2985 122),(R Z7021 u70 70),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z405 u70 70),Z4928,(R Z7797 u101 101),(R Z405 u70 70)⟩,⟨(R u32 Z1531 32),Z5685,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,(R Z6572 u101 101),Z2333,Z2333⟩,⟨Z3253,(R (R (R Z7150 u71 71) u101 101) u123 123),Z3253,Z3253⟩⟩,⟨⟨Z694,Z5109,Z694,Z694⟩,⟨Z1750,Z5833,Z1750,Z1750⟩,⟨(R u112 Z2483 112),(R Z6743 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,Z7289,Z3452,Z3452⟩⟩,⟨⟨Z993,Z5229,Z993,Z993⟩,⟨Z1948,(R Z6088 u70 70),Z1948,Z1948⟩,⟨Z2764,(R (R Z6885 u70 70) u71 71),Z2764,Z2764⟩,⟨Z3680,(R Z7474 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,Z4776,(R Z7719 u89 89),Z160⟩,⟨(R u122 Z1348 122),Z5429,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2202,Z6378,Z2202,Z2202⟩,⟨Z3006,(R Z7049 u71 71),Z3006,Z3006⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4998,Z7823,(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1575 32),Z5730,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z6610 u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,Z7178,Z3320,Z3320⟩⟩,⟨⟨Z746,Z5141,Z746,Z746⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6775,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3506,(R (R Z7345 u89 89) u101 101),Z3506,Z3506⟩⟩,⟨⟨Z1036,Z5259,Z1036,Z1036⟩,⟨Z1994,(R (R Z6138 u71 71) u101 101),Z1994,Z1994⟩,⟨Z2787,(R Z6911 u70 70),Z2787,Z2787⟩,⟨Z3763,(R Z7518 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z262,Z4848,(R Z7742 u101 101),Z262⟩,⟨(R (R Z1408 u89 89) u123 123),Z5522,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2238 u123 123),Z6432,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3109,(R (R Z7087 u71 71) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5056,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1624,Z5767,Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z6656,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,(R Z7241 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5168,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1844,Z6004,Z1844,Z1844⟩,⟨Z2659,(R Z6834 u89 89),Z2659,Z2659⟩,⟨Z3572,(R Z7371 u101 101),Z3572,Z3572⟩⟩,⟨⟨(R u85 Z1122 85),Z5287,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2044 48),Z6184,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2830,(R Z6961 u70 70),Z2830,Z2830⟩,⟨Z3827,(R Z7562 u123 123),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z353,Z4892,(R Z7768 u123 123),Z353⟩,⟨(R u96 Z1451 96),Z5582,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R (R Z6526 u89 89) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u58 58),(R Z7128 u71 71),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z616,Z5072,Z616,Z616⟩,⟨(R u96 Z1650 96),Z5811,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R (R Z6713 u70 70) u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,(R Z7265 u101 101),Z3420,Z3420⟩⟩,⟨⟨Z936,Z5196,Z936,Z936⟩,⟨Z1866,(R Z6046 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2708 113),(R Z6857 u101 101),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,(R (R Z7434 u77 77) u89 89),Z3645,Z3645⟩⟩,⟨⟨(R u85 Z1187 85),Z5311,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2083,Z6230,Z2083,Z2083⟩,⟨Z2867,(R Z7000 u70 70),Z2867,Z2867⟩,⟨Z3874,Z7619,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7688 u89 89),(R u1 Z36 1)⟩,⟨(R u32 Z1203 32),Z5338,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R Z6286 u123 123),Z2110,Z2110⟩,⟨Z2888,(R Z7005 u70 70),Z2888,Z2888⟩⟩,⟨⟨Z360,Z4903,(R (R Z7774 u101 101) u123 123),Z360⟩,⟨Z1466,Z5621,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6538 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3189 122),(R Z7133 u71 71),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z634,Z5083,Z634,Z634⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R Z6724 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3430,Z7272,Z3430,Z3430⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6062 u70 70),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6864,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3654,(R (R Z7439 u77 77) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4761,(R (R Z7706 u89 89) u101 101),(R u1 Z101 1)⟩,⟨(R u96 Z1245 96),Z5393,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2169,(R (R Z6342 u77 77) u123 123),Z2169,Z2169⟩,⟨(R u122 Z2992 122),(R (R Z7029 u70 70) u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z475,Z4935,(R Z7803 u101 101),Z475⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6580,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7156 u71 71) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z720 u77 77),Z5122,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5848,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R Z6753 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7309 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1016,Z5242,Z1016,Z1016⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6102 u71 71),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2775,(R (R Z6894 u70 70) u71 71),Z2775,Z2775⟩,⟨Z3710,(R Z7490 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z185,Z4795,(R Z7726 u89 89),Z185⟩,⟨(R u122 Z1353 122),Z5476,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2209,(R Z6394 u123 123),Z2209,Z2209⟩,⟨Z3052,(R Z7058 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z517,Z5017,(R Z7835 u123 123),Z517⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R Z6624 u101 101) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R Z7186 u123 123),Z3325,Z3325⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5147,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5951,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),(R Z6795 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3515,(R (R Z7351 u89 89) u123 123),Z3515,Z3515⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5264,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z2020,(R Z6146 u71 71),Z2020,Z2020⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6921 u70 70) u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3800,(R Z7529 u123 123),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4864,Z7748,(R Z270 u5 5)⟩,⟨(R u32 Z1420 32),Z5549,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R Z6496 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3133,(R Z7103 u71 71),Z3133,Z3133⟩⟩,⟨⟨Z567,Z5061,Z567,Z567⟩,⟨(R u32 Z1633 32),Z5784,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),Z6672,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z7247 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5181,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1850,Z6014,Z1850,Z1850⟩,⟨Z2670,(R Z6840 u101 101),Z2670,Z2670⟩,⟨Z3617,(R Z7381 u123 123),Z3617,Z3617⟩⟩,⟨⟨Z1134,Z5294,Z1134,Z1134⟩,⟨(R u112 Z2058 112),Z6200,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2835,(R (R Z6985 u70 70) u89 89),Z2835,Z2835⟩,⟨Z3832,(R Z7581 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7692 u89 89),(R u1 Z40 1)⟩,⟨(R u32 Z1215 32),Z5362,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6300 u77 77),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z7010 u70 70) u101 101),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z377,Z4912,Z7782,Z377⟩,⟨(R u85 Z1501 85),Z5658,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,Z6554,Z2305,Z2305⟩,⟨Z3208,(R Z7138 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5096,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R Z6735 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,Z7277,Z3436,Z3436⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5213,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6070 u70 70) u101 101),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2750,Z6870,Z2750,Z2750⟩,⟨Z3663,(R Z7444 u77 77),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z4767,(R (R Z7711 u89 89) u101 101),Z141⟩,⟨(R u57 Z1267 57),Z5399,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u122 Z2181 122),Z6350,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z7042 u71 71) u89 89),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R Z483 u9 9),Z4950,(R (R Z7810 u101 101) u123 123),(R Z483 u9 9)⟩,⟨(R u96 Z1558 96),Z5704,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6594 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7161 u71 71) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5133,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),Z5859,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6763,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3493,(R Z7318 u123 123),Z3493,Z3493⟩⟩,⟨⟨Z1021,Z5251,Z1021,Z1021⟩,⟨Z1980,(R Z6120 u71 71),Z1980,Z1980⟩,⟨Z2780,(R Z6903 u70 70),Z2780,Z2780⟩,⟨Z3716,(R Z7499 u123 123),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4817,(R Z7733 u101 101),(R (R Z189 u66 66) u67 67)⟩,⟨Z1375,Z5480,Z1375,Z1375⟩,⟨Z2224,(R Z6406 u89 89),Z2224,Z2224⟩,⟨Z3077,(R (R Z7066 u71 71) u123 123),Z3077,Z3077⟩⟩,⟨⟨Z531,Z5036,(R Z7848 u123 123),Z531⟩,⟨(R u96 Z1602 96),Z5752,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z6636,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7207 u101 101),Z3331,Z3331⟩⟩,⟨⟨Z777,Z5157,Z777,Z777⟩,⟨Z1821,(R Z5960 u71 71),Z1821,Z1821⟩,⟨Z2628,Z6814,Z2628,Z2628⟩,⟨Z3534,Z7358,Z3534,Z3534⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5269,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6156 u71 71),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2818,(R (R (R Z6935 u70 70) u77 77) u89 89),Z2818,Z2818⟩,⟨Z3817,(R Z7542 u101 101),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z309,Z4875,Z7753,Z309⟩,⟨(R u32 Z1431 32),Z5561,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R (R Z6504 u89 89) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u121 121),(R (R (R Z7120 u71 71) u89 89) u101 101),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z593,Z5065,Z593,Z593⟩,⟨(R u96 Z1643 96),Z5791,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6688,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,Z7252,Z3394,Z3394⟩⟩,⟨⟨Z920,Z5185,Z920,Z920⟩,⟨Z1854,(R (R Z6030 u70 70) u71 71),Z1854,Z1854⟩,⟨Z2674,(R Z6848 u101 101),Z2674,Z2674⟩,⟨Z3632,(R Z7390 u123 123),Z3632,Z3632⟩⟩,⟨⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R u112 Z2067 112),Z6206,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2839,(R (R (R Z6990 u70 70) u89 89) u123 123),Z2839,Z2839⟩,⟨Z3861,(R (R Z7586 u89 89) u123 123),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4734,(R (R Z7697 u89 89) u101 101),(R u1 Z44 1)⟩,⟨(R u32 Z1221 32),Z5378,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2151,(R Z6312 u77 77),Z2151,Z2151⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7017 u70 70),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z4923,(R Z7789 u123 123),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1521 32),Z5681,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6566,Z2314,Z2314⟩,⟨Z3235,(R (R Z7145 u71 71) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z678,Z5104,Z678,Z678⟩,⟨(R (R Z1736 u33 33) u50 50),Z5830,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6740 u71 71) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3443,Z7283,Z3443,Z3443⟩⟩,⟨⟨Z990,Z5225,Z990,Z990⟩,⟨Z1931,(R Z6080 u70 70),Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),Z6880,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3670,(R (R Z7459 u77 77) u123 123),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z156,Z4773,(R (R Z7716 u89 89) u123 123),Z156⟩,⟨Z1324,Z5414,Z1324,Z1324⟩,⟨Z2193,Z6362,Z2193,Z2193⟩,⟨(R u57 Z3002 57),(R Z7046 u71 71),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z501,Z4977,Z7818,Z501⟩,⟨Z1572,Z5717,Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R Z6602 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7169 u71 71),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5138,Z739,Z739⟩,⟨(R (R Z1791 u33 33) u51 51),Z5869,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2554 113),Z6770,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R Z7330 u123 123),Z3500,Z3500⟩⟩,⟨⟨Z1027,Z5255,Z1027,Z1027⟩,⟨Z1991,(R Z6132 u71 71),Z1991,Z1991⟩,⟨Z2784,(R Z6908 u70 70),Z2784,Z2784⟩,⟨Z3760,(R Z7515 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z258,Z4825,Z7737,Z258⟩,⟨Z1394,Z5497,Z1394,Z1394⟩,⟨Z2233,(R Z6418 u101 101),Z2233,Z2233⟩,⟨Z3105,(R (R Z7081 u71 71) u77 77),Z3105,Z3105⟩⟩,⟨⟨Z544,Z5046,Z544,Z544⟩,⟨(R u96 Z1606 96),Z5764,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z6646 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7238 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5165,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1838,Z5978,Z1838,Z1838⟩,⟨Z2648,(R (R Z6831 u89 89) u101 101),Z2648,Z2648⟩,⟨Z3560,Z7365,Z3560,Z3560⟩⟩,⟨⟨Z1115,Z5277,Z1115,Z1115⟩,⟨(R u48 Z2038 48),(R Z6168 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R (R Z6951 u70 70) u101 101),Z2823,Z2823⟩,⟨Z3824,Z7551,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4882,(R Z7761 u123 123),(R Z322 u5 5)⟩,⟨(R u96 Z1445 96),Z5566,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6512 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),(R (R Z7124 u71 71) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z605,Z5069,Z605,Z605⟩,⟨(R u96 Z1647 96),Z5805,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),Z6700,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,Z7258,Z3412,Z3412⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5191,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1860,(R Z6040 u70 70),Z1860,Z1860⟩,⟨Z2678,Z6852,Z2678,Z2678⟩,⟨Z3641,(R (R Z7409 u77 77) u123 123),Z3641,Z3641⟩⟩,⟨⟨(R u85 Z1178 85),Z5306,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2074 112),Z6216,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,(R Z6994 u70 70),Z2864,Z2864⟩,⟨Z3866,(R Z7603 u123 123),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4745,(R Z7701 u89 89),(R u1 Z91 1)⟩,⟨(R u96 Z1238 96),Z5388,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u122 Z2165 122),(R Z6324 u77 77),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2988 122),(R Z7022 u70 70),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z459,Z4929,(R Z7798 u101 101),Z459⟩,⟨(R u32 Z1532 32),Z5687,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u101 101),Z6573,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3260 u123 123),(R (R Z7151 u71 71) u101 101),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z695,Z5110,Z695,Z695⟩,⟨Z1752,Z5835,Z1752,Z1752⟩,⟨(R u112 Z2484 112),(R Z6744 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,(R Z7292 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z999,Z5230,Z999,Z999⟩,⟨Z1950,(R (R Z6094 u70 70) u123 123),Z1950,Z1950⟩,⟨Z2768,(R (R (R Z6890 u70 70) u71 71) u89 89),Z2768,Z2768⟩,⟨Z3703,(R (R Z7477 u77 77) u123 123),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z161,Z4778,(R (R Z7721 u89 89) u123 123),Z161⟩,⟨(R u122 Z1349 122),Z5453,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2203,Z6380,Z2203,Z2203⟩,⟨Z3009,(R (R Z7051 u71 71) u123 123),Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4999,(R Z7825 u123 123),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1576 32),Z5731,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6612 u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R Z7180 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z747,Z5143,Z747,Z747⟩,⟨(R Z1812 u97 97),(R Z5879 u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2558 113),(R Z6777 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3509,(R Z7346 u89 89),Z3509,Z3509⟩⟩,⟨⟨Z1037,Z5260,Z1037,Z1037⟩,⟨Z1996,(R (R Z6140 u71 71) u101 101),Z1996,Z1996⟩,⟨Z2795,(R Z6912 u70 70),Z2795,Z2795⟩,⟨Z3764,(R (R Z7520 u89 89) u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z263,Z4851,(R Z7743 u101 101),Z263⟩,⟨(R (R Z1409 u89 89) u123 123),Z5526,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2240 u123 123),Z6436,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3115,(R Z7091 u71 71),Z3115,Z3115⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5057,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1627 32),Z5768,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6658,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,(R Z7242 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5172,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨Z2660,(R Z6835 u89 89),Z2660,Z2660⟩,⟨Z3613,(R Z7373 u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u85 Z1125 85),Z5288,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2045 48),(R Z6190 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2831,(R (R Z6969 u70 70) u123 123),Z2831,Z2831⟩,⟨Z3828,(R Z7566 u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z354,Z4897,(R Z7769 u101 101),Z354⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z6528 u89 89) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3180 u58 58),(R (R Z7129 u71 71) u101 101),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z617,Z5077,Z617,Z617⟩,⟨(R u96 Z1651 96),Z5812,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6714 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R Z7266 u101 101),Z3424,Z3424⟩⟩,⟨⟨Z941,Z5197,Z941,Z941⟩,⟨Z1867,(R Z6048 u70 70),Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R Z6859 u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3649,(R (R Z7435 u77 77) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R u85 Z1189 85),Z5312,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨Z2869,(R (R Z7001 u70 70) u101 101),Z2869,Z2869⟩,⟨Z3875,(R Z7621 u123 123),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R (R Z7689 u89 89) u101 101),(R u1 Z37 1)⟩,⟨(R u32 Z1206 32),Z5357,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6288 u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2890,(R (R Z7007 u70 70) u123 123),Z2890,Z2890⟩⟩,⟨⟨Z365,Z4904,Z7776,Z365⟩,⟨Z1472,Z5624,Z1472,Z1472⟩,⟨Z2295,Z6548,Z2295,Z2295⟩,⟨(R u122 Z3190 122),(R (R Z7135 u71 71) u123 123),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5086,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z5817,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R (R Z6729 u70 70) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3432,Z7273,Z3432,Z3432⟩⟩,⟨⟨Z969,Z5204,Z969,Z969⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6064 u70 70),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2734,Z6865,Z2734,Z2734⟩,⟨Z3656,(R (R Z7440 u77 77) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4763,(R (R Z7707 u89 89) u101 101),(R u1 Z102 1)⟩,⟨(R u96 Z1247 96),Z5394,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u122 Z2170 122),(R (R Z6343 u77 77) u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z7032 u70 70) u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z477,Z4940,(R Z7804 u101 101),Z477⟩,⟨(R u96 Z1548 96),Z5695,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6584,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7157 u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5127,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5849,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),Z6754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7310,Z3488,Z3488⟩⟩,⟨⟨Z1017,Z5248,Z1017,Z1017⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z6112 u71 71) u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2776,(R (R Z6895 u70 70) u71 71),Z2776,Z2776⟩,⟨Z3712,Z7491,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z186,Z4798,(R (R Z7728 u89 89) u123 123),Z186⟩,⟨(R Z1354 u89 89),Z5477,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2214,(R Z6396 u123 123),Z2214,Z2214⟩,⟨(R Z3073 u58 58),(R Z7059 u71 71),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z518,Z5019,(R Z7838 u123 123),Z518⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6626 u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R (R Z7200 u77 77) u123 123),Z3326,Z3326⟩⟩,⟨⟨(R Z773 u77 77),Z5151,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1818,(R Z5954 u70 70),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6796,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,(R Z7352 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5265,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z2024 u101 101),(R Z6148 u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6923 u70 70),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3810,(R Z7537 u123 123),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4866,Z7749,(R Z272 u5 5)⟩,⟨(R u32 Z1425 32),Z5551,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6498 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3134,(R (R Z7105 u71 71) u123 123),Z3134,Z3134⟩⟩,⟨⟨Z588,Z5062,Z588,Z588⟩,⟨(R u32 Z1636 32),Z5785,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),Z6676,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,Z7248,Z3385,Z3385⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5182,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1851,Z6016,Z1851,Z1851⟩,⟨Z2671,Z6841,Z2671,Z2671⟩,⟨Z3618,Z7383,Z3618,Z3618⟩⟩,⟨⟨Z1139,Z5298,Z1139,Z1139⟩,⟨(R u112 Z2061 112),(R Z6202 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2836,(R (R Z6986 u70 70) u89 89),Z2836,Z2836⟩,⟨Z3854,(R Z7582 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3884,(R Z7693 u89 89),(R u1 Z41 1)⟩,⟨(R u32 Z1216 32),Z5368,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6306 u77 77) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7012 u70 70) u101 101),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z378,Z4915,Z7783,Z378⟩,⟨(R u85 Z1507 85),Z5671,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2310,Z6556,Z2310,Z2310⟩,⟨Z3222,(R Z7139 u71 71),Z3222,Z3222⟩⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨Z1723,Z5825,Z1723,Z1723⟩,⟨(R u112 Z2477 112),(R (R Z6737 u71 71) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,Z7278,Z3437,Z3437⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5217,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1924,(R (R Z6072 u70 70) u101 101),Z1924,Z1924⟩,⟨Z2754,(R Z6872 u123 123),Z2754,Z2754⟩,⟨Z3665,(R (R Z7451 u77 77) u123 123),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z146,Z4768,(R Z7712 u89 89),Z146⟩,⟨(R (R Z1275 u9 9) u17 17),Z5401,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u122 Z2182 122),Z6352,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7043 u71 71),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R Z484 u9 9),Z4960,(R (R Z7813 u101 101) u123 123),(R Z484 u9 9)⟩,⟨(R u96 Z1559 96),Z5706,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z6596 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7163 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5134,Z736,Z736⟩,⟨(R Z1787 u33 33),Z5861,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2551 113),Z6766,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R Z7321 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1022,Z5252,Z1022,Z1022⟩,⟨Z1981,(R (R Z6126 u71 71) u89 89),Z1981,Z1981⟩,⟨Z2781,(R Z6904 u70 70),Z2781,Z2781⟩,⟨Z3756,(R Z7512 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4818,Z7734,(R (R Z190 u66 66) u67 67)⟩,⟨Z1376,Z5483,Z1376,Z1376⟩,⟨Z2226,(R Z6408 u89 89),Z2226,Z2226⟩,⟨(R Z3078 u58 58),(R (R (R Z7071 u71 71) u77 77) u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z534 u9 9),Z5042,(R Z7851 u123 123),(R Z534 u9 9)⟩,⟨(R u96 Z1603 96),Z5753,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6637,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7213 u123 123),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5159,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z5962,Z1822,Z1822⟩,⟨Z2645,(R Z6816 u123 123),Z2645,Z2645⟩,⟨Z3536,(R Z7360 u123 123),Z3536,Z3536⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5272,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z6162 u71 71) u123 123),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2819,(R (R (R Z6944 u70 70) u77 77) u123 123),Z2819,Z2819⟩,⟨Z3820,(R (R Z7544 u101 101) u123 123),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z310,Z4878,Z7754,Z310⟩,⟨(R u32 Z1432 32),Z5562,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6506 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u121 121),(R (R Z7121 u71 71) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z594,Z5066,Z594,Z594⟩,⟨(R u96 Z1644 96),Z5792,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z6694 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R Z7255 u123 123),Z3395,Z3395⟩⟩,⟨⟨Z922,Z5186,Z922,Z922⟩,⟨Z1856,(R (R Z6032 u70 70) u71 71),Z1856,Z1856⟩,⟨Z2675,Z6849,Z2675,Z2675⟩,⟨Z3633,(R Z7393 u123 123),Z3633,Z3633⟩⟩,⟨⟨Z1168,Z5303,Z1168,Z1168⟩,⟨(R u112 Z2070 112),Z6208,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R (R Z6991 u70 70) u89 89),Z2840,Z2840⟩,⟨Z3862,(R Z7587 u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4737,(R Z7698 u89 89),(R u1 Z45 1)⟩,⟨(R u96 Z1229 96),Z5380,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2159 u58 58),(R Z6314 u77 77),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7018 u70 70),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z4926,(R Z7792 u123 123),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1522 32),Z5683,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6568,Z2315,Z2315⟩,⟨Z3251,(R (R Z7146 u71 71) u101 101),Z3251,Z3251⟩⟩,⟨⟨Z679,Z5107,Z679,Z679⟩,⟨(R (R Z1737 u33 33) u50 50),Z5831,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6741 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,Z7286,Z3445,Z3445⟩⟩,⟨⟨Z991,Z5226,Z991,Z991⟩,⟨Z1934,(R Z6082 u70 70),Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6883 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3675,(R (R (R Z7466 u77 77) u101 101) u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z158,Z4774,(R Z7717 u89 89),Z158⟩,⟨(R Z1333 u58 58),Z5417,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2200,(R Z6370 u101 101),Z2200,Z2200⟩,⟨(R u57 Z3003 57),(R Z7047 u71 71),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z504,Z4994,(R Z7821 u123 123),Z504⟩,⟨(R u32 Z1573 32),Z5720,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z6606 u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R (R Z7172 u71 71) u123 123),Z3318,Z3318⟩⟩,⟨⟨Z740,Z5139,Z740,Z740⟩,⟨Z1796,Z5870,Z1796,Z1796⟩,⟨(R u113 Z2555 113),(R Z6771 u101 101),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R Z7343 u89 89),Z3501,Z3501⟩⟩,⟨⟨Z1030,Z5257,Z1030,Z1030⟩,⟨Z1992,(R Z6134 u71 71),Z1992,Z1992⟩,⟨Z2785,(R (R Z6909 u70 70) u101 101),Z2785,Z2785⟩,⟨Z3761,(R Z7516 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z260,Z4839,(R Z7739 u123 123),Z260⟩,⟨Z1403,Z5505,Z1403,Z1403⟩,⟨(R Z2236 u123 123),(R Z6420 u101 101),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3106 57),(R Z7082 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z545,Z5052,Z545,Z545⟩,⟨(R u96 Z1607 96),Z5765,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R Z6648 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3351,(R Z7239 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5166,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1839,(R Z5986 u89 89),Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6832 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3564,Z7366,Z3564,Z3564⟩⟩,⟨⟨(R Z1119 u21 21),Z5280,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2039 48),Z6178,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,(R (R Z6957 u70 70) u123 123),Z2827,Z2827⟩,⟨Z3825,Z7552,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4885,(R Z7764 u123 123),(R Z323 u5 5)⟩,⟨(R u96 Z1446 96),Z5570,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z6516 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u121 121),(R (R (R Z7126 u71 71) u89 89) u123 123),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z612,Z5070,Z612,Z612⟩,⟨(R u96 Z1648 96),Z5807,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R Z6710 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5192,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1863,(R (R Z6042 u70 70) u77 77),Z1863,Z1863⟩,⟨Z2679,(R Z6854 u123 123),Z2679,Z2679⟩,⟨Z3642,(R (R Z7412 u77 77) u89 89),Z3642,Z3642⟩⟩,⟨⟨Z1181,Z5308,Z1181,Z1181⟩,⟨(R u112 Z2076 112),Z6220,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R Z6996 u70 70),Z2865,Z2865⟩,⟨Z3868,(R (R Z7610 u101 101) u123 123),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4751,(R (R Z7703 u89 89) u123 123),(R u1 Z92 1)⟩,⟨(R u96 Z1241 96),Z5389,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2166,(R Z6328 u77 77),Z2166,Z2166⟩,⟨(R u122 Z2989 122),(R Z7023 u70 70),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z470,Z4931,(R Z7799 u101 101),Z470⟩,⟨(R u32 Z1533 32),Z5689,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6574,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3261,(R Z7152 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z697,Z5113,Z697,Z697⟩,⟨(R Z1759 u97 97),Z5836,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2485 112),(R (R Z6746 u71 71) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R Z7294 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z1005,Z5231,Z1005,Z1005⟩,⟨(R Z1971 u101 101),(R (R Z6096 u70 70) u123 123),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2769,(R (R Z6891 u70 70) u71 71),Z2769,Z2769⟩,⟨Z3706,(R (R Z7481 u77 77) u123 123),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,Z4779,(R Z7722 u89 89),Z162⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨(R u57 Z3012 57),(R Z7052 u71 71),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5001,(R Z7828 u123 123),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),Z5733,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z6614 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z7181,Z3322,Z3322⟩⟩,⟨⟨Z749,Z5144,Z749,Z749⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5883 u71 71),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2602 113),(R Z6784 u77 77),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3510,(R Z7347 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1040,Z5261,Z1040,Z1040⟩,⟨Z1997,(R Z6141 u71 71),Z1997,Z1997⟩,⟨Z2796,(R (R Z6915 u70 70) u123 123),Z2796,Z2796⟩,⟨Z3793,(R Z7521 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z265,Z4854,(R Z7744 u101 101),Z265⟩,⟨(R Z1411 u123 123),Z5537,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2242,(R Z6444 u123 123),Z2242,Z2242⟩,⟨(R u57 Z3117 57),(R (R Z7093 u71 71) u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5058,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),Z5772,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R Z6666 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,(R Z7243 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z883,Z5173,Z883,Z883⟩,⟨Z1846,Z6008,Z1846,Z1846⟩,⟨Z2662,(R (R Z6837 u89 89) u123 123),Z2662,Z2662⟩,⟨Z3614,(R (R Z7375 u101 101) u123 123),Z3614,Z3614⟩⟩,⟨⟨(R u85 Z1126 85),Z5291,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2047 48),(R Z6192 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2832,(R (R Z6982 u70 70) u89 89),Z2832,Z2832⟩,⟨Z3829,(R Z7578 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z356,Z4899,(R Z7770 u101 101),Z356⟩,⟨(R u96 Z1456 96),Z5586,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6532 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3181 u58 58),(R Z7130 u71 71),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z621,Z5080,Z621,Z621⟩,⟨(R u96 Z1652 96),Z5813,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R Z6717 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3425,(R Z7267 u101 101),Z3425,Z3425⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5198,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1868,(R Z6050 u70 70),Z1868,Z1868⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z6861 u101 101) u123 123),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3651,(R (R (R Z7436 u77 77) u89 89) u101 101),Z3651,Z3651⟩⟩,⟨⟨Z1192,Z5318,Z1192,Z1192⟩,⟨(R u57 Z2089 57),(R Z6250 u89 89),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2870,(R Z7002 u70 70),Z2870,Z2870⟩,⟨Z3876,(R Z7625 u123 123),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28783 ok28783)
