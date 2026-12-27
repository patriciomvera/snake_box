import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28506 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3293509) (lf 135253218738246) (lf 1155209)) (node (lf 3288719401) (lf 8855401011470265925660) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 882780298319118344) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 891803990382395414) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 3277173) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 7822347321140702724136) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 91268860657676) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681428) (lf 1099008059235991574) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280076) (lf 8855211853688846254096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9298059833138968330294) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 945833992576712718) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 115459727441956) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402121) (lf 9298059816646293913624) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 127550328553505) (lf 128107668906181) (lf 128107668906181)) (node (lf 876647) (lf 1044916484390141972) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 1062957271447273522) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1188989886728896521) (lf 3293515) (lf 127557442535506) (lf 1188989886728896521)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 7583965261) (lf 8560235080896750436360) (lf 7583965261) (lf 7583965261)) (node (lf 13429734148749316948012) (lf 11408850966) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1220629) (lf 3277179) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 7600842279266732589100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415303) (lf 1107962482066341900) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971786519593046) (lf 891797393312727066) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 999903581619609754) (lf 7896161305839299887120) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515697) (lf 9298113886230101524552) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 738671705165316116) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 1125991174495420454) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128654538801323) (lf 9372080980121890029592) (lf 128654538801323) (lf 128654538801323)) (node (lf 129206509478091) (lf 7305541231908302716936) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443547813) (lf 9076689878363098628116) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 13556596786) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 8855337962174994251806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 8707502790911056789516) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1044942872669356054) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 5756068777307456864272) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 7896107278036934131756) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 127552744914956) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 111061009776666) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 160532187676709) (lf 6420178589958019465240) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468229558850879559) (lf 630578723279699976) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 6376054815) (lf 7231817312605183361044) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 909820588183666730) (lf 1056893) (lf 1056893))) (node (node (lf 130303739125925) (lf 9297915703657241051164) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 74770146312200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1108013067185733798) (lf 135249863294996) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3162411) (lf 1108015258624950322) (lf 3162411) (lf 3162411)))) (node (node (node (lf 95668115996815) (lf 3178857) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802102669479) (lf 6715398561528040243240) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 747674506507763724) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 13556596758) (lf 7852679251) (lf 7852679251))) (node (node (lf 32437673631771) (lf 8855139796094808195088) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 7822347324439237607470) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 909805195020648462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 909817289648783396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 126456052433063) (lf 8855220865286147522584) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 2105366) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056863) (lf 8560036929110215540756) (lf 1056863) (lf 1056863)) (node (lf 3178761) (lf 8560199070791429079082) (lf 3178761) (lf 3178761))) (node (node (lf 34637770743847) (lf 9297978754052024352796) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 738665109035188232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 1125984577425457174) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 127556503011396) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1220749) (lf 3227975) (lf 9224317903835385970762) (lf 1220749)) (node (lf 7583703081) (lf 9372026939125384740892) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 1044909887320375304) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846250187) (lf 1062940778772611094) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9371873823335123632168) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834291348) (lf 8560054939110678544396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028053) (lf 16509747222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572230805) (lf 8855220860888101011472) (lf 121506572230805) (lf 121506572230805)) (node (lf 516129) (lf 7896161326730020814902) (lf 516129) (lf 516129)) (node (lf 9224362949183415074970) (lf 1107963581577969678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672658288700) (lf 9224480012531250675748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118005452542083208) (lf 9298086838244058185752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 1056818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892581) (lf 1107966880112853012) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1126007667169984562) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 9224471030620763357266) (lf 92919001391241)) (node (lf 3959873587) (lf 6715425577628246376478) (lf 3959873587) (lf 3959873587)) (node (lf 7583965201) (lf 134149546344456) (lf 7583965201) (lf 7583965201)) (node (lf 139104127639757) (lf 108856349179926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 3416479) (lf 5704687637) (lf 5704687637)) (node (lf 138001528610987) (lf 7527082324569524437036) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002144061571270) (lf 8707745985290935238668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672215) (lf 10335174682) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270365) (lf 9298122862643030704144) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 7896161339924160348238) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353237) (lf 882786895388655636) (lf 16980353237) (lf 16980353237)) (node (lf 69827243728991) (lf 8560181054193896308774) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 26941055131685) (lf 6715326497336932417564) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593524939) (lf 666607513118081032) (lf 119860593524939) (lf 119860593524939)) (node (lf 7986815079) (lf 111060607123476) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1044950569250865202) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098979476296204436) (lf 9298086841542593069086) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7718232147) (lf 666609712141336588) (lf 7718232147) (lf 7718232147)) (node (lf 111225898279994892218925104) (lf 1107993268392067094) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 7600743184681767469072) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 8043708252224643252268) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 9224470992137856385036) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 134150754304026) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026919682631073957) (lf 7895918115857467949080) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 882782501436162060) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070935) (lf 8707556838504631844884) (lf 14967070935) (lf 14967070935)) (node (lf 2105597) (lf 11408916522) (lf 2105597) (lf 2105597))) (node (node (lf 130304007577765) (lf 7822203199355556839452) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 945830694041600008) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 9224480003735157653524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 16778215474) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113261375897743) (lf 3178861) (lf 113261375897743) (lf 113261375897743)) (node (lf 135252682408119) (lf 9297942731852075089960) (lf 135252682408119) (lf 135252682408119)) (node (lf 102762974726248130400632852) (lf 891789696731103244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 1044950569250865174) (lf 7986896947) (lf 7986896947))) (node (node (lf 50031738740763) (lf 7822131135164449013776) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 7896161322331974303790) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 84671925010446) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140459) (lf 11006263332) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 22542605918217) (lf 7527091320773662916632) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 90168610930724) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729169) (lf 7305676346494193844244) (lf 729169) (lf 729169)) (node (lf 3178765) (lf 127554758180906) (lf 3178765) (lf 3178765))) (node (node (lf 97318524510351) (lf 7896107269240841109532) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 90169080578056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 891802890870751254) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 137452107808836) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1613973) (lf 3424585) (lf 9224416983027188301898) (lf 1613973)) (node (lf 11879702673) (lf 7822176178857304195102) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 1107960283043086344) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1941613) (lf 1125991174495322134) (lf 1941613) (lf 1941613))) (node (node (lf 417813) (lf 3424633) (lf 417813) (lf 417813)) (node (lf 16711622809) (lf 9371900844932887904296) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 882782497342373900) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027413064843444) (lf 1126035154961088534) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 8117414157133615939724) (lf 7527172381168909221904) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 9298239977124063477814) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 9002902898769591320590) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245757) (lf 891803990382493734) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10994736881380318609451) (lf 9298113859841822457880) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8560262142083443753096) (lf 13288874054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 107762072190996) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 1062958370958917682) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 137454523727976) (lf 900812294652559497)) (node (lf 1482805) (lf 7379517371482252951582) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 5460875833932270125068) (lf 14027448465) (lf 14027448465)) (node (lf 132507057627309) (lf 129749620244502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261226) (lf 8043591158634331406380) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1777753) (lf 8707754992490189996044) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 8707745992987516633114) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 6715317487938654404632) (lf 1319069) (lf 1319069)) (node (lf 14295834821) (lf 8855401042256591503444) (lf 14295834821) (lf 14295834821)) (node (lf 16980353181) (lf 1044916484389912596) (lf 16980353181) (lf 16980353181)) (node (lf 14093889002893308837950) (lf 127554489745446) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 59926403964965) (lf 8855148809891132719132) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 7453151213295266594824) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 9076743921558627172372) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1126015363751493682) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 119861130461395) (lf 7231790286609372577804) (lf 119861130461395) (lf 119861130461395)) (node (lf 132506789224625) (lf 1044943972181000214) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84628054252200188107210760) (lf 9297843639466133225488) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 9150666019036560490540) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 7231790287708884205582) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 9224470999834437779482) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1324114369164148775) (lf 7895963151853741735960) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 126457663258823) (lf 91262015512598) (lf 126457663258823) (lf 126457663258823)) (node (lf 14967038159) (lf 6125057704176870785044) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))) (node (node (lf 6936768500368374268044) (lf 9371729701549977747484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629963) (lf 1098953083653898248) (lf 130306960629963) (lf 130306960629963)) (node (lf 13282196226605860044872) (lf 882790193923571734) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277107) (lf 108864805060676) (lf 3277107) (lf 3277107)))) (node (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655849) (lf 7822239234749645635624) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530389) (lf 1062926485121318924) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395719213236274) (lf 1108000964973576214) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 102265185861787) (lf 7895963147455695224848) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 747675606824828942) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791643) (lf 8560172045895129923620) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 89464347826477860678582280) (lf 8855256894083166552088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 17248321572) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194915959185433296928) (lf 93468420816916) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211535) (lf 134151828045866) (lf 3211535) (lf 3211535))) (node (node (lf 105015105904783) (lf 7822347314543632957468) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 91268592222216) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 1062939679260966934) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 111063962566726) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 22541666230281) (lf 3162443) (lf 137452510462026) (lf 22541666230281)) (node (lf 16174686381) (lf 6641602572536254922782) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 108860778528776) (lf 5436465225) (lf 5436465225)) (node (lf 59930564993069) (lf 909820588183601174) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 679959) (lf 3162491) (lf 679959) (lf 679959)) (node (lf 67623924949035) (lf 9298239969427482083368) (lf 67623924949035) (lf 67623924949035)) (node (lf 103367511432038939215151174) (lf 1044912086343630860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511255) (lf 7231889373497756303386) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550765582) (lf 8855337954478412857360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 8855365006862502707272) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 129751902421006) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 1062940778772709414) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102816082665643) (lf 9371909843336049639448) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246156383649867) (lf 16778215457) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443613413) (lf 7748524305053594992660) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1126008766681628722) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530167821) (lf 3424599) (lf 135256305746036) (lf 1207006484530167821)) (node (lf 64324987412501) (lf 9371765731446508404766) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 639588116256112652) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 137447141163030) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519273109) (lf 3441023) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 9371756731943835041836) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 8707773006888699510796) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371592886) (lf 8560181047596826542106) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1315079681447624741) (lf 8855139800492854706200) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 8523604059) (lf 1107966880112623636) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 137450094542886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318390292645) (lf 7379454319987958022172) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625469003) (lf 693629111150755848) (lf 59929625469003) (lf 59929625469003)) (node (lf 15638257831) (lf 9224416953340374351892) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 1108013059601662002) (lf 3309863) (lf 3309863)))) (node (node (node (lf 96217938927759) (lf 3228003) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 9298239963929923944478) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 1126008766681628694) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 972878685320454292) (lf 7379400270195359711248) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12684992669) (lf 7600959373956556062766) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 8559955861018387841038) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 91270471270436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100067236446375) (lf 7822194189957278826520) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535120453701) (lf 108860308766742) (lf 44535120453701) (lf 44535120453701)) (node (lf 14966972575) (lf 8560027921910960783380) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 9224254835848416624682) (lf 3449251) (lf 3449251))) (node (node (lf 8707709974640019669132) (lf 7379517370382741323804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 7231817306008113594376) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 1062934181702746134) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 7600959370658021179432) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 1125976880844029964) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 1099005860212703254) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970779) (lf 7379472327789397770256) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325087) (lf 7896026217641687826484) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 8707628892800135020558) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663447738) (lf 9002902910864219226148) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 128104447402149) (lf 7600959361861928157208) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 1044926381672955942) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810649) (lf 882786895388885012) (lf 1810649) (lf 1810649)) (node (lf 3440913) (lf 891820483057057842) (lf 3440913) (lf 3440913))) (node (node (lf 855780697969082510) (lf 7896161312436369653788) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 12322848423588720623630) (lf 8560054936911655288840) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7315742795) (lf 1125990074983677974) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 127556637229126) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1220745) (lf 3342661) (lf 137452242026566) (lf 1220745)) (node (lf 3288719377) (lf 9298122869240100470812) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 891787497708077064) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846266603) (lf 909818389160312854) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 3309941) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 7896134297435675148328) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 765688905822715916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936103172250681396) (lf 1108015258624950294) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 85837127663781805736230924) (lf 9150359758868735950864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 7822347328837284118582) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 1062927584633176078) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 127554355527716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789194545579406164104) (lf 7822347312344609701912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 127552006717490) (lf 128107132035209) (lf 128107132035209)) (node (lf 942183) (lf 1062930883168059412) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 13153894450) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188989886728962057) (lf 3342667) (lf 9224416987425234813010) (lf 1188989886728962057)) (node (lf 63225610018867) (lf 7822203200455068467230) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436448785) (lf 115457848393736) (lf 5436448785) (lf 5436448785)) (node (lf 13429788191944845393964) (lf 1098971775351734294) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5704458261) (lf 3309947) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 6715425585324827770924) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976631495) (lf 1125976880844259340) (lf 122609976631495) (lf 122609976631495)) (node (lf 113038991888536552793096246) (lf 945840589646479386) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8191210140627843104910) (lf 8855391997673941401616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 8855401035659521736776) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 747678904554274836) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 7748515307749944885286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128655344107691) (lf 6346391615862070296604) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314784459) (lf 8707493781512778776584) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369543845) (lf 9224263830953043476500) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 1098989367538040882) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11611119757) (lf 3539291) (lf 11611119757) (lf 11611119757)) (node (lf 134702591025301) (lf 9298059819944828796958) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033618231379) (lf 78074720927756) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188991568) (lf 1062957271447273494) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691241495) (lf 5829855753602429288464) (lf 3691241495) (lf 3691241495)) (node (lf 4094074925) (lf 8043681230626878980140) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 9224434963340837355532) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 9224416956638909235226) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387750471) (lf 666607520298729480) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523604047) (lf 7305604288900155785236) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 945849385739501610) (lf 1056889) (lf 1056889))) (node (node (lf 103915460059277) (lf 9371702679952213475356) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114897932) (lf 882780298318888968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 137448886583316) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 1126029657402867762) (lf 3195179) (lf 3195179)))) (node (node (node (lf 113260302041231) (lf 3211625) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322663) (lf 7600842277067709333544) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045637) (lf 765688905285681164) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 1098989367538040854) (lf 7852679219) (lf 7852679219))) (node (node (lf 50029859676187) (lf 9297861653864642740240) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 9150512897748741242926) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 945833992576483342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 67627683373115) (lf 945846087204618276) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1384489) (lf 9297942723055982067736) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 891797397272313882) (lf 57729796874309) (lf 57729796874309)) (node (lf 778273) (lf 91269397528596) (lf 778273) (lf 778273)) (node (lf 3211529) (lf 8707773023381373927466) (lf 3211529) (lf 3211529))) (node (node (lf 25841409253391) (lf 9371765730346996776988) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 7231862342004387381256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 747687700647411734) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 129755526299716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1351821) (lf 3293511) (lf 8707908148962381332554) (lf 1351821)) (node (lf 7583703057) (lf 9372080982320913285148) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 1062924286098292744) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16846250155) (lf 11140382742) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 7896161319033439420456) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 93467883945996) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 16778215446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186381) (lf 9297942718657935556624) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056829) (lf 8855392018564662329398) (lf 1056829) (lf 1056829)) (node (lf 9224371956382669815962) (lf 1125977980355887118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 765703199473877030) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8560118009301034107016) (lf 9371873814539030609944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 2105394) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925349) (lf 1125981278890770452) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 909835981346619442) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 9224480037820018114642) (lf 110511187435657)) (node (lf 7717969971) (lf 6862999530218191224862) (lf 7717969971) (lf 7717969971)) (node (lf 14027448525) (lf 135249057988616) (lf 14027448525) (lf 14027448525)) (node (lf 139104396091621) (lf 111055640870934) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610971) (lf 7600869300864496861228) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176198) (lf 107761535320076) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775440087) (lf 1098962979258777626) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 270361) (lf 9298239956233342550032) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 8855392031758801862734) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832803997) (lf 891794094777614356) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893577470014) (lf 108862791794726) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 59926672416811) (lf 7600770212876601507868) (lf 59926672416811) (lf 59926672416811)) (node (lf 128656686547147) (lf 6051198663690790535176) (lf 128656686547147) (lf 128656686547147)) (node (lf 7047274567) (lf 9224281845351552991252) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 14093533234) (lf 3260709) (lf 3260709)))) (node (node (node (lf 918828892453732493) (lf 3440993) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675319459988) (lf 9371873817837565493278) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7718264915) (lf 6051198665889813790732) (lf 7718264915) (lf 7718264915)) (node (lf 132507057856721) (lf 1126007667169984534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13745439023113) (lf 7822104113566684741648) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 9150539918246993887276) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 666610811652964366) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 135250265948186) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 8855148807692109463576) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 693635715132768276) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 84672327663636) (lf 14967070927) (lf 14967070927)) (node (lf 2105593) (lf 1098971775351799850) (lf 2105593) (lf 2105593))) (node (node (lf 130304007577741) (lf 7895990175650529263644) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 1044909887320145928) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 738675003700232214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 1108019656671526962) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 135252279746726) (lf 9371729708147047514152) (lf 135252279746726) (lf 135252279746726)) (node (lf 102762974726248130400518164) (lf 909804095509020684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8255332435) (lf 1062964968028782614) (lf 8255332435) (lf 8255332435))) (node (node (lf 6107389979) (lf 9297870661063897497616) (lf 6107389979) (lf 6107389979)) (node (lf 4228309023) (lf 8855392014166615818286) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 6272631653468280750094) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140443) (lf 1098968476816916516) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 57727112241189) (lf 7600878297068635340824) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 11006148641) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056857) (lf 7453250299084138692628) (lf 1056857) (lf 1056857)) (node (lf 3244301) (lf 9003056036550084984874) (lf 3244301) (lf 3244301))) (node (node (lf 97318524477583) (lf 8855337961075482624028) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 747672308289945608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 909817289648668694) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 9076897070334237114436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1613989) (lf 3457353) (lf 129755928952906) (lf 1613989)) (node (lf 16174686383) (lf 7895963155152276619294) (lf 16174686383) (lf 16174686383)) (node (lf 999912930287337614) (lf 1125974681821003784) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722712141) (lf 93461844148246) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 679957) (lf 3449251) (lf 679957) (lf 679957)) (node (lf 9150418326558640242840) (lf 8855401018067335692328) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003799) (lf 891789696731332620) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 90170288537626) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117414157133615890572) (lf 7600959357463881646096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1056817) (lf 9372026953419035902006) (lf 1056817) (lf 1056817)) (node (lf 8389369947) (lf 111060204470286) (lf 8389369947) (lf 8389369947)) (node (lf 139105067180253) (lf 909818389160411174) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1342130966160048171) (lf 9371900836136794882072) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 17248600134) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 9076680871163843870740) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 13288128562) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3490133) (lf 9224480049914646020200) (lf 1155085)) (node (lf 33538661834789) (lf 7600878300367170224158) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 639588114377064460) (lf 14027432137) (lf 14027432137)) (node (lf 139104127393965) (lf 409622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441557) (lf 3359103) (lf 14295441557) (lf 14295441557)) (node (lf 1126004373065261210) (lf 8855247897879028072492) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 108861046964236) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 107762474844186) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1319065) (lf 7600761203478323494936) (lf 1319065) (lf 1319065)) (node (lf 14295867589) (lf 9298122900026426048596) (lf 14295867589) (lf 14295867589)) (node (lf 1826911) (lf 1062930883167830036) (lf 1826911) (lf 1826911)) (node (lf 140204578889951) (lf 129753513033766) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 59927477723179) (lf 9297870667660967264284) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458688581) (lf 7748299118475156291592) (lf 51132458688581) (lf 51132458688581)) (node (lf 6912794663) (lf 9224317874148572020756) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1062977062656868402) (lf 3211559) (lf 3211559)))) (node (node (node (lf 43433863553039) (lf 3539297) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 8855401012569777553438) (lf 65424767508519) (lf 65424767508519)) (node (lf 14363033811) (lf 7453151215494289850380) (lf 14363033811) (lf 14363033811)) (node (lf 1153054011597586640) (lf 1062958370958917654) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 84628054252200188107194376) (lf 5829873768000938803216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 9298276000423524368428) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 7305577264003856629774) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238713) (lf 9224480007033692536858) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1324114369164197927) (lf 9297915701458217795608) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 126458200129735) (lf 91268122460182) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587351) (lf 738671706104954900) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 8560172049193664806954) (lf 3252619) (lf 3252619))) (node (node (lf 8707709976289488486564) (lf 6862999529118679597084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 1125974681820774408) (lf 121509793849485) (lf 121509793849485)) (node (lf 13282160193960348811304) (lf 891797393312530454) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326259) (lf 9002902928456405270596) (lf 3326259) (lf 3326259)))) (node (node (node (lf 26939175837705) (lf 3457393) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 7896026211044618059816) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 9395421196) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 1126015363751493654) (lf 2007157) (lf 2007157))) (node (node (lf 119857371906203) (lf 9297915697060171284496) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 7748380186566983991310) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 107763145932836) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347826477860678565896) (lf 9150404799263056248856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 91262820859937) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827037) (lf 9002776801278559600660) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 135251339690026) (lf 3244303) (lf 3244303))) (node (node (lf 105015105872015) (lf 7896134290838605381660) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 765686706799460360) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052578913616040) (lf 11006148630) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 9002920943954426413126) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 40133852274697) (lf 3195211) (lf 9224471026222716846154) (lf 40133852274697)) (node (lf 11879653521) (lf 6862963501421172195358) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 9002902895471056437256) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930637) (lf 945849385739436054) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 417819) (lf 3187075) (lf 417819) (lf 417819)) (node (lf 67623924949019) (lf 9372026945722454507560) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 1062926485121548300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511223) (lf 7305676349792728727578) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014032031887) (lf 9298059812248247402512) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 9298086864632337252424) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 135249460641806) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 11140481062) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 129205167055019) (lf 9298140881439586730008) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486246157188956235) (lf 16778272890) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15906676933) (lf 8707754996888236507156) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 945866977925742642) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10537279629) (lf 3359067) (lf 137455463252086) (lf 10537279629)) (node (lf 64325524299813) (lf 7600959365160463040542) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 7305550241306580729868) (lf 14027399313) (lf 14027399313)) (node (lf 9298240007368015970476) (lf 891820483057057814) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838675991) (lf 3473791) (lf 5838675991) (lf 5838675991)) (node (lf 4094124085) (lf 7379535393577343860780) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 111060070252556) (lf 5973385289) (lf 5973385289)) (node (lf 1117028512710705334) (lf 8707755000186771390490) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1315079681447624741) (lf 9297861658262689251352) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 9298239994716249522262) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087583) (lf 1125981278890541076) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118423230) (lf 9224480013630762303526) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 97318390292621) (lf 7600815248872875294748) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 738665108095549448) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781959) (lf 129752305074196) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1126027458379579442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 113810124972175) (lf 3260771) (lf 113810124972175) (lf 113810124972175)) (node (lf 65425170161703) (lf 9372026940224896368670) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 9224038646573628030988) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818463007429755056) (lf 945866977925742614) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320454280) (lf 7600761199080276983824) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091053) (lf 7822320302841473335342) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 81373390077966) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 765702099962249252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1035927981531660455) (lf 7600842268271616311320) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964805) (lf 111059332055062) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587295) (lf 8707601874500905631764) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 7453376411968333201450) (lf 3482023) (lf 3482023))) (node (node (lf 8707709976289488437388) (lf 7822239228152575868956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7305604282303086018568) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915945) (lf 10334978070) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473717) (lf 9224281871739832057924) (lf 3473717) (lf 3473717)))) (node (node (node (lf 82209907429036952849072136) (lf 3391859) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7896107275837910876200) (lf 3825541145) (lf 3825541145)) (node (lf 117112149942421) (lf 8707556834106585333772) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867061) (lf 1108013059601661974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944730714125) (lf 7527046280379342618640) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 8043618184630142189620) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 93468018163726) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663316666) (lf 8560199067492894195748) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128104984289447) (lf 7822320290746845429784) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 111059332055090) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810641) (lf 891794094777843732) (lf 1810641) (lf 1810641)) (node (lf 3457297) (lf 909834881834975282) (lf 3457297) (lf 3457297))) (node (node (lf 855780697969049742) (lf 8043735265026314502172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720590862) (lf 93467615510536) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7315742763) (lf 765703198936973334) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 129755660517446) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1351817) (lf 3162439) (lf 9224480031222948347974) (lf 1351817)) (node (lf 7583703087) (lf 9371909845535072895004) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 909801896485994504) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 945847186716147734) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 3342709) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 8855364989270316662824) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 7231889365801174908940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724918087124272185396) (lf 1126029657402867734) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 86322065875085) (lf 7379481334988652527632) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 9298086854736732602422) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 9529868302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727731888189) (lf 129753378816036) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8560118009301034123428) (lf 7896134288639582126104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 409633) (lf 128107668906121) (lf 128107668906121)) (node (lf 942187) (lf 9932521492) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 1098986069003108402) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11342585993) (lf 3457357) (lf 129756465823826) (lf 11342585993)) (node (lf 3959857203) (lf 9297942726354516951070) (lf 3959857203) (lf 3959857203)) (node (lf 7583965257) (lf 8707908112678497615880) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091627) (lf 1125993373518610454) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3557007381) (lf 3375485) (lf 3557007381) (lf 3557007381)) (node (lf 138001394393259) (lf 6862999537914772619308) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804653068499) (lf 7305793435686459179020) (lf 135804653068499) (lf 135804653068499)) (node (lf 113039213249465437307715638) (lf 1044919782925025306) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 999903581619609742) (lf 9298113855443775946768) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 9298122893429356281928) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 765693303332192276) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 107763280150566) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128655344124075) (lf 6420178592157042720796) (lf 128655344124075) (lf 128655344124075)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (node (lf 9003074085041038983332) (lf 7748542319452104507412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 1107996566926999602) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13758603405) (lf 3318163) (lf 13758603405) (lf 13758603405)) (node (lf 134702322458773) (lf 7822347315643144585246) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 9002650696090946486284) (lf 6107603027) (lf 6107603027)) (node (lf 13577380161132188794928) (lf 13153894422) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5838921751) (lf 6420151563962208682000) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 8855337969871575646252) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 135249326424076) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 129752707727386) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12148088997) (lf 7600770210677578252312) (lf 12148088997) (lf 12148088997)) (node (lf 1468229559387799623) (lf 76969169657868) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 6375989279) (lf 7453178241490100633620) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 1044928579018047530) (lf 1056881) (lf 1056881))) (node (node (lf 130304812884139) (lf 6641602571436743295004) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 891787497707847688) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 9076897043945958047764) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244331) (lf 16375513138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 113261375783055) (lf 3309929) (lf 113261375783055) (lf 113261375783055)) (node (lf 104465954168998) (lf 7822203205952626606120) (lf 104465954168998) (lf 104465954168998)) (node (lf 64327135043605) (lf 76969169567756) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255365235) (lf 1107996566926999574) (lf 8255365235) (lf 8255365235))) (node (node (lf 3959660571) (lf 6198817656675055681552) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 9298086850338686091310) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 1044913185855029262) (lf 121510733439179) (lf 121510733439179)) (node (lf 114248139091603013227069530) (lf 1044925280483164196) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 26940786663461) (lf 6715425574329711493144) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 909811795781828634) (lf 57730333745221) (lf 57730333745221)) (node (lf 761945) (lf 765693303869227028) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 111062083518506) (lf 3293449) (lf 3293449))) (node (node (lf 11142112670088899641358) (lf 7600959364060951412764) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707800064226900869260) (lf 7305649318299359805448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803241) (lf 90163309215766) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 9076861041537218084932) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1613965) (lf 3342663) (lf 127556905664586) (lf 1613965)) (node (lf 11879702701) (lf 6715371534432717832222) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 9127215112) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15772246187) (lf 1098969576328445974) (lf 15772246187) (lf 15772246187))) (node (node (lf 188437) (lf 3375481) (lf 188437) (lf 188437)) (node (lf 12416524441) (lf 8855392010868080934952) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 9002776796880513089548) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982748884) (lf 1108019656671526934) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121506572230797) (lf 7822239221555506102288) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 9298113876334496874550) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 107761669537806) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 93469628776486) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1400875) (lf 7896161310237346398232) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 13154656324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925351) (lf 7453367392674450538516) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 945864778902454322) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 134155988795496) (lf 110512261177481)) (node (lf 7718002739) (lf 7896017198347805163550) (lf 7718002739) (lf 7718002739)) (node (lf 14027448521) (lf 137448081276936) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091597) (lf 115454224252950) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 7822230229749414133804) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108007568621101266) (lf 9002893890470824935436) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775440055) (lf 1107970178647736346) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 270353) (lf 5829873772398985314328) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 9371909873022863589454) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353229) (lf 909808493555531796) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 111061815083046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33538124898341) (lf 7822131141761518780444) (lf 33538124898341) (lf 33538124898341)) (node (lf 128657491853515) (lf 6124985639985762959368) (lf 128657491853515) (lf 128657491853515)) (node (lf 7047274535) (lf 115458653700116) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1098993765584617522) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12470512453668972429395) (lf 6272559594774731063308) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507057856689) (lf 909835981346619414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48932092846101) (lf 7895891089861657165840) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107373) (lf 9298113870836938735660) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 6272559595874242691086) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554777) (lf 137449289236506) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30239724216359) (lf 9297870665461944008728) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 81367216168980) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 17114587355) (lf 9002704743684521541652) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 1107978974740758570) (lf 2105585) (lf 2105585))) (node (node (lf 130303739076749) (lf 8855220867485170778140) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1062924286098063368) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 747682203089190934) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 1126034055449444402) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 7379517376979811090472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530437) (lf 945832893064855564) (lf 119311307530437) (lf 119311307530437)) (node (lf 8255332403) (lf 14093533206) (lf 8255332403) (lf 8255332403))) (node (node (lf 120409073885339) (lf 7379454313390888255504) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 9298113871936450363438) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 8707601871202370748430) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067163867) (lf 1107975676205875236) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 57727112241161) (lf 7822239225953552613400) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 11007172644) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056849) (lf 8560054943508725055508) (lf 1056849) (lf 1056849)) (node (lf 3293453) (lf 129753781469226) (lf 3293453) (lf 3293453))) (node (node (lf 105015105904807) (lf 9298059818845317169180) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 945846087204503574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 9224471022924181962820) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 882795696851353736) (lf 3490121) (lf 134153975529546) (lf 882795696851353736)) (node (lf 11879686313) (lf 9297915704756752678942) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 107761266884616) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 882798990016725014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 221207) (lf 3473785) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 9298122875837170237480) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 909804095509250060) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 747682203894595610) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 7822320286348798918672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 9372080996614564446262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 115458251046926) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180221) (lf 945847186716246054) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1342130966965354539) (lf 8855401009271242670104) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033081294923) (lf 15570575464) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 9224254823753788719124) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 1098987168514752562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143965709) (lf 3539285) (lf 135255768875116) (lf 42333143965709)) (node (lf 29140480991253) (lf 7822239229252087496734) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 6051171644292049518604) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167116) (lf 134148203626518) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990677) (lf 3383707) (lf 12147990677) (lf 12147990677)) (node (lf 1126003273486385306) (lf 9150395803058917769260) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 5973401673) (lf 9002902897670079692812) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371723990) (lf 9076680874462378754074) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319057) (lf 7822122132363240767512) (lf 1319057) (lf 1319057)) (node (lf 15369674949) (lf 9298239993616737894484) (lf 15369674949) (lf 15369674949)) (node (lf 6376087639) (lf 9932292116) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889919) (lf 134151559610406) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 59926403964941) (lf 9371657643955939688476) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 8559955857719852957704) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 15570108466) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43433863667727) (lf 3162467) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 9298122870339612098590) (lf 34638307680295) (lf 34638307680295)) (node (lf 14631469267) (lf 8559955859918876213260) (lf 14631469267) (lf 14631469267)) (node (lf 1153054011597586608) (lf 13288128534) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 828750302635262088) (lf 6198808649475800924176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685058205) (lf 7822239238048180518958) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 7453151216593801478158) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 747687701452734500) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100617059377319) (lf 9371702677753190219800) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200178887) (lf 3355713558) (lf 126458200178887) (lf 126458200178887)) (node (lf 14967038111) (lf 7305649324896429572116) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 107763548586026) (lf 3318163) (lf 3318163))) (node (node (lf 8707655931444491223180) (lf 8043591149838238384156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 6272586614173472079880) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196222757367775272) (lf 909811792090447894) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375413) (lf 9076689904751377694788) (lf 3375413) (lf 3375413)))) (node (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 9297978760649094119464) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 1098955282677153804) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159669) (lf 1062977062656868374) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 981886983952629915) (lf 6641602564839673528336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 9372026949020989390894) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 91268994875406) (lf 138003676356811) (lf 138003676356811)) (node (lf 138004481663163) (lf 8560181053094384680996) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 97318121824421) (lf 9297978751853001097240) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 91268122558502) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827033) (lf 9076563777573532024852) (lf 1827033) (lf 1827033)) (node (lf 3293455) (lf 137450362978346) (lf 3293455) (lf 3293455))) (node (node (lf 855780697969082534) (lf 8855364982673246896156) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 43435743043599) (lf 7231889363602151653384) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 1098968476816801814) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 9224281872839343685702) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40134926016521) (lf 3244363) (lf 9224480033421971603530) (lf 40134926016521)) (node (lf 16174686377) (lf 7600833264370896437278) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 8560199052099731406856) (lf 5436465169) (lf 5436465169)) (node (lf 62129722466349) (lf 1044928579017981974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 679963) (lf 3219847) (lf 679963) (lf 679963)) (node (lf 67623924883483) (lf 9372080988917983051816) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441748167) (lf 9395650572) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440279127) (lf 8707628899397204787226) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 122606218076303) (lf 7822347307946563190800) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548473) (lf 7896161336625625464904) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 9224470993237368012814) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 1098969576328544294) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102266259734699) (lf 9298239960631389061144) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188972619) (lf 630578716099051528) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1044946171204288562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11611021453) (lf 3391835) (lf 9224480056511715786868) (lf 11611021453)) (node (lf 64324987297813) (lf 7822320294045380313118) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 7748272099076415275020) (lf 16174948497) (lf 16174948497)) (node (lf 9298226494919463764140) (lf 909834881834975254) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 115458116829196) (lf 8120901717) (lf 8120901717)) (node (lf 1144050110474928310) (lf 108861986488346) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 160531650773029) (lf 9371648634557661675544) (lf 160531650773029) (lf 160531650773029)) (node (lf 56630151028807) (lf 9372081014206750490710) (lf 56630151028807) (lf 56630151028807)) (node (lf 6376054863) (lf 6272586620770541846548) (lf 6376054863) (lf 6376054863)) (node (lf 1153061708849987774) (lf 882798990016790570) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 130304007577771) (lf 7822176177757792567324) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 747672307484508168) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 9224434967738883866644) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 15838576690) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113811198713999) (lf 3309923) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 9372080983420424912926) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 693631310174011404) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 1044946171204288534) (lf 7986913395) (lf 7986913395))) (node (node (lf 7969822190145161560200) (lf 7822122127965194256400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091037) (lf 8855337970971087274030) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 9076464695083194810382) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854496202495295672) (lf 93469494558756) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 126455515512999) (lf 7822203197156533583896) (lf 126455515512999) (lf 126455515512999)) (node (lf 57729259987013) (lf 115454224113686) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 90169885884436) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 108863060230186) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8559982879317617229832) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 1098962979258581014) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 115461874925636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 82209907429036952849055752) (lf 3473779) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 8855337967672552390696) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319253) (lf 90169349013516) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 1126027458379579414) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 7895981161854204739600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292335) (lf 9150485879449511854132) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 882783596854001678) (lf 138003407855771) (lf 138003407855771)) (node (lf 1135045110511911098) (lf 111061680865316) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 101716168335497) (lf 7896107267041817853976) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 115454224252961) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 909808493555761172) (lf 1777873) (lf 1777873)) (node (lf 3490065) (lf 945863679390810162) (lf 3490065) (lf 3490065))) (node (node (lf 855780147877691534) (lf 8855392004271011168284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300615) (lf 9002776794681489833992) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 91262820859926) (lf 8255266891) (lf 8255266891)) (node (lf 3227973) (lf 9076861042636729712710) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1613961) (lf 3211591) (lf 115462277578826) (lf 1613961)) (node (lf 3288670225) (lf 9298239962830412316700) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 945830694041829384) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906726059) (lf 1044926379994693654) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850316) (lf 3211639) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9298086847040151207976) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 7453250294686092181516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 16375513110) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 103914386186389) (lf 7822203192758487072784) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325151) (lf 9371873831031705026614) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 1098956382189010958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 137449960325156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8560081976655523119240) (lf 8855364980474223640600) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 1318962) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 194621209395302) (lf 1098959680723894292) (lf 194621209395302) (lf 194621209395302)) (node (lf 3473689) (lf 1107993268392067122) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13490135177) (lf 3539277) (lf 137453047332946) (lf 13490135177)) (node (lf 7717953587) (lf 9371729702649489375262) (lf 7717953587) (lf 7717953587)) (node (lf 5436416017) (lf 127552476479496) (lf 5436416017) (lf 5436416017)) (node (lf 132507057873101) (lf 107756703334422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704491029) (lf 3391869) (lf 5704491029) (lf 5704491029)) (node (lf 138001394393243) (lf 7379508371979579588652) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164807) (lf 7748515293456293724172) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672231) (lf 1062934181702942746) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270367) (lf 9371900831738748370960) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 9298239987019668127816) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 81367216078868) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 7748524314949199642662) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 78074452492296) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1892455) (lf 8560199058696801173524) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1126010965704917042) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13758734477) (lf 3375457) (lf 13758734477) (lf 13758734477)) (node (lf 846777897163456660) (lf 7896134291938117009438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7718215763) (lf 9076437672385918910476) (lf 7718215763) (lf 7718215763)) (node (lf 13577380161131920359472) (lf 1098986069003108374) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47832447049751) (lf 7379382255796850196496) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 9150485875051465343020) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 137448349712396) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 9224434971037418749978) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12148121765) (lf 7822131139562495524888) (lf 12148121765) (lf 12148121765)) (node (lf 118211393167559) (lf 76974471397388) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 8559982885914686996500) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 1062942977795964970) (lf 2105599) (lf 2105599))) (node (node (lf 130303739125901) (lf 7600842270470639566876) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 909801896485765128) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731273269289) (lf 9224470996535902896148) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309867) (lf 16509747250) (lf 3309867) (lf 3309867)))) (node (node (node (lf 927837191354318991) (lf 3342697) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1107989974287311014) (lf 7895990182247599030312) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762089264516544363790356) (lf 882782497342144524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896979) (lf 1126010965704917014) (lf 7986896979) (lf 7986896979))) (node (node (lf 50031738724379) (lf 7379409277394614468624) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9371873826633658515502) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 9529638926) (lf 138003542139091) (lf 138003542139091)) (node (lf 114248065300118170422165562) (lf 1062939679261081636) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 31338833174565) (lf 7896017195049270280216) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 90163309215777) (lf 57729259970569) (lf 57729259970569)) (node (lf 761937) (lf 7231889370199221420052) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 115460130095146) (lf 3326217) (lf 3326217))) (node (node (lf 97318524510375) (lf 7822320292945868685340) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 8560027915313891016712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789159081) (lf 882795691481792534) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522875) (lf 135253084520516) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1351829) (lf 3408201) (lf 9003056054142271029322) (lf 1351829)) (node (lf 11879702697) (lf 7600815249972386922526) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 1098953083654127624) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1126029664986939562) (lf 1107976775717404694) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 221205) (lf 3408249) (lf 221205) (lf 221205)) (node (lf 16711622825) (lf 9298113868637915480104) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254295) (lf 9076563773175485513740) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135043461982748852) (lf 1126034055449444374) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8117414157133615939732) (lf 9297978747454954586128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1056825) (lf 9371900852629469298742) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 7748524301755060109326) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245805) (lf 882796790993535014) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 58827026571307) (lf 8855392002071987912728) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 17248583748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15705358564) (lf 8707745989688981749780) (lf 15705358564) (lf 15705358564)) (node (lf 3391773) (lf 1044943972181000242) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 135255500439656) (lf 110512261243017)) (node (lf 11289920815357227335731) (lf 8043591150937750011934) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16174948559) (lf 9224470989938833129480) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 127550328553494) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844155546) (lf 7896017206044386557996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108007568621101254) (lf 9076680866765797359628) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775308983) (lf 1125984577425653786) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 6420169582758764707864) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9298239990318203011150) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 945837291111366676) (lf 14832738461) (lf 14832738461)) (node (lf 14093889002893577273406) (lf 115459861659686) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 24741897609229) (lf 7895918118056491204636) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491869899) (lf 666607514997129224) (lf 128657491869899) (lf 128657491869899)) (node (lf 7986798663) (lf 9002956945263654748180) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 1108000964973576242) (lf 3326245) (lf 3326245)))) (node (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 666609714020384780) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057660081) (lf 945864778902454294) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84628054252200188107210772) (lf 8855121781696298680336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 8855419034664868462636) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 666610813532012558) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 9076897047244492931098) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1324114368627277863) (lf 6715371531134182948888) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 117661570236615) (lf 81372517908500) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070879) (lf 9224065672569438814228) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 1125993373518676010) (lf 3187075) (lf 3187075))) (node (node (lf 130304812884109) (lf 9297942725255005323292) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 9126985736) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 84665750994966) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 1126035154961088562) (lf 3227955) (lf 3227955)))) (node (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 135252682399910) (lf 7527091329569755938856) (lf 135252682399910) (lf 135252682399910)) (node (lf 134704738771155) (lf 1044912086343401484) (lf 134704738771155) (lf 134704738771155)) (node (lf 7718199347) (lf 1098993765584617494) (lf 7718199347) (lf 7718199347))) (node (node (lf 120409073901723) (lf 7600815242275805528080) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9371900848231422787630) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 90169483231246) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 1125990074983792676) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112224777) (lf 7896026202248525037592) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 11006910500) (lf 119310502125765) (lf 119310502125765)) (node (lf 663585) (lf 8707628896098669903892) (lf 663585) (lf 663585)) (node (lf 3326221) (lf 9224434979833511772202) (lf 3326221) (lf 3326221))) (node (node (lf 96218744414351) (lf 9371846795140289593372) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 7305658325498614562824) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150634525732254580904) (lf 1044925280483049494) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 9224480030123436720196) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1122313) (lf 3539273) (lf 135253487173706) (lf 1122313)) (node (lf 11879686289) (lf 6420241643651337650206) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 8560181037701221892104) (lf 5436465229) (lf 5436465229)) (node (lf 68726792478765) (lf 891806189405683734) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 417815) (lf 3506553) (lf 417815) (lf 417815)) (node (lf 32439015923739) (lf 9371909852132142661672) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426780905495) (lf 945832893065084940) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511271) (lf 765696602404110362) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 86441664369572614550798350) (lf 7896107262643771342864) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 7822347338732888768584) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 127552879132686) (lf 6241820749) (lf 6241820749)) (node (lf 139105067049149) (lf 1044926379994791974) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1342130966965370923) (lf 9298122867041077215256) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 58829174317131) (lf 17248878696) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241445) (lf 7453376399873705295892) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 1107994367903711282) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1207006484530069517) (lf 3359063) (lf 137454792163436) (lf 1207006484530069517)) (node (lf 64324987412517) (lf 9297978755151535980574) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 6272532573176966791180) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368016167084) (lf 135247849472022) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474325) (lf 3408255) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998013082) (lf 9297969755648862617644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901719) (lf 8560199054298754662412) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371723958) (lf 9224254827052323602458) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1351717) (lf 7895909108658213191704) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 9372026969911710318676) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376087631) (lf 1098959680723664916) (lf 6376087631) (lf 6376087631)) (node (lf 140204578693311) (lf 135251071254566) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 59926403915789) (lf 6715371533333206204444) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 81372987424776) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 9003056024455457079316) (lf 15638257863) (lf 15638257863)) (node (lf 3260711) (lf 1099005860212703282) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1216014783430770703) (lf 3195235) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 30239992635415) (lf 9371909846634584522782) (lf 30239992635415) (lf 30239992635415)) (node (lf 14631485651) (lf 8707529812508821061644) (lf 14631485651) (lf 14631485651)) (node (lf 1153054011597390000) (lf 1098987168514752534) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 972865490711117960) (lf 6420169578360718196752) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16980091061) (lf 9297978763947629002798) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 7748299121773691174926) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 7231871364596804927524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005875314855) (lf 6641602569237720039448) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 108856349040662) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 7748371182666264117268) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 9002893906963499352106) (lf 3350935) (lf 3350935))) (node (node (lf 8707709976289488486540) (lf 9297969746852769595420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 693629112761401352) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803303) (lf 945840589646282774) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391797) (lf 8707773037675025088580) (lf 3391797) (lf 3391797)))) (node (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785941) (lf 1107962482066112524) (lf 121510330785941) (lf 121510330785941)) (node (lf 64329148440629) (lf 15570108438) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 119859250954395) (lf 6862963493724590800912) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 765690005334343694) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663447770) (lf 108862657576996) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101716168335525) (lf 9371765728147973521432) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1044926379994693665) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 9224137730163476873236) (lf 1827025) (lf 1827025)) (node (lf 3326223) (lf 9224480015829785559082) (lf 3326223) (lf 3326223))) (node (node (lf 792729753094504590) (lf 9298086840443081441308) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12322848423588720623686) (lf 7453250292487068925960) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 8255283307) (lf 1107975676205760534) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 115462009143366) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926082057) (lf 3260747) (lf 8707908153360427843666) (lf 40134926082057)) (node (lf 16174686353) (lf 8043555122140730982430) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 9224281838754483224584) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 1062942977795899414) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 679987) (lf 3244411) (lf 679987) (lf 679987)) (node (lf 94905178124558541550665754) (lf 6641611587432091074604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415315) (lf 1098955282677383180) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 882790193923768346) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122608365592719) (lf 9298086833846011674640) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548465) (lf 8855392028460266979400) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 693635708220522516) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 1107976775717503014) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1053944579064430763) (lf 9372026936926361485336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 630578717978099720) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547845) (lf 9002902902068126203924) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 1062960569982206002) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13758505101) (lf 3473755) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 7896107270340352737310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 8559928838321111941132) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298240007367613317292) (lf 945863679390810134) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 8855274919476792344620) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 8707908114877520871436) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 9224263834251578359834) (lf 2039929) (lf 2039929))) (node (node (lf 160532187643941) (lf 6198817661073102192664) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 9372081028500401651824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604055) (lf 693635709831168020) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 891806189405749290) (lf 1056895) (lf 1056895))) (node (node (lf 95119232770189) (lf 7895963154052764991516) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 765686706262425608) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)) (node (lf 3522857) (lf 1099008059235991602) (lf 3522857) (lf 3522857)))) (node (node (node (lf 113811198828687) (lf 3342691) (lf 113811198828687) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 6641602578033813061672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 738667307118805004) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255348851) (lf 1062960569982205974) (lf 8255348851) (lf 8255348851))) (node (node (lf 1269787) (lf 7895909104260166680592) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 882783596853772302) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 891802890870865956) (lf 2056315) (lf 2056315))) (node (node (lf 126456052383911) (lf 7895990173451506008088) (lf 126456052383911) (lf 126456052383911)) (node (lf 40136939708425) (lf 1318934) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 747678905359712276) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 9076689890457726533674) (lf 3547567) (lf 3547567))) (node (node (lf 26941189349415) (lf 8855256896282189807644) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 84671522357256) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 1107970178647539734) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 9224317900536851087428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79724190736521) (lf 3178869) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 9298059825442386935848) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 747674507313201164) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 15838576662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 8043555114444149587984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 7896107283534492270646) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 909805195020877838) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052309766652090) (lf 8560235096289913225252) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 128105521160359) (lf 8855337958876459368472) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 115457378631730) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 945837291111596052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522833) (lf 1044942872669356082) (lf 3522833) (lf 3522833))) (node (node (lf 1450033) (lf 9371900838335818137628) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9076563770976462258184) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266859) (lf 882796790993436694) (lf 8255266859) (lf 8255266859)) (node (lf 3260741) (lf 134153707094086) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p28506 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50415d9179813a1fae18a829f0fc61faa80fc0991bc93bfe3f583148ccf16c412c8eff013e199c80f502b862a1fdc3fa4eff9dfe027c8154eff8b6245e404f8efea2f306c42c3885910aa222444d87c50f4a06541128140a2ef05ac0a8502b84b216c4333c58710ae025c44e87b302a205ac6f6441380fe0182206c40d08263f3c337902a882719ac3368fae881b199c33486651f6107f62098577081907de0fb831b03f945d61da8328a2e70d048b8c8070f4d45be86e813ca2db21542c3505583de01a23aac755073a136c82a8456a2d7001c1c751698c0e071c0d15055891641528b3c18b004a0182833d067073945960f781608ff3201444d87f8a2c743d41a05161a1e60ca28afc45b06551dde3f487768ee71dcc0a94775908a1dd28aec4970689456e36086a2a2b305b40a8515789f60eba445c86d1115228643688a0a2ab0d1440387c2a2a706c40ca5151807a076a8a7c14121bb161c86e87a4a29b41043fd514ba1be0cb28a4c16b0279451e405834490b7216c2c34b8ba0fa05425b0cb61012e2e2a8a2d07d02a5217e42f8586a287215c2c3514186ba0ca289fc14f0cca41f2829c58720a60d0288cc129015a09ec069478b81a60dac88c878aa27b1a2c2c7513b816e0b6408951398e8a08242e68648871b153439e438b871615f41c6513785ba1c8a89ac4330a4615fa323c7450c8d44ce0998124a26310ec043512f840a1912089c13102251c2e164870aa25b16442ad83070e7a1cec2da90a8a25715cc2bb83e6a25313242a8842d0afd0f0e193841f0785441e2b891070231441609482bf01ce03fa3d1c11509c244143d15127897202fc0675125825a00d428e8102a24708dc11e8d7aa24311f422a511f84fe13143bdc5710ef6033a88ec4cd01b11eee2d987bb02a1446e0f781a48f1f1e3c195477f8efe44663fb8816a22f21dc3bec8510ef94456105842900f1444e2c991098b6a163a457c51f221222bc38651118a3e0b2438680ff115f22bc3cac8510f290e462db83908ebf1d7c3d1510f8b3218da886c5cb04fa1fc63f88648a2170a740ca463f825218fa881c4bd025209fc056863f81a618fc07f47f98ff20cb2419c12b22051e1644987848fdf1fbc18a47798f0a224c3bc475d8eba20ca3f0c75f0fc11f7645a87dc8f1321443c451098592040a883c769108d1dee3c2889310951d6e3ad877aa20b1d7c421479990de1da645a87988e9f20643a787690071440e069863f0205221e44e8886a203093c35250e9a1d20ca287fc32d21d343a409f50fd8ebe1dfa87dd0530b0d41162c39045073121ce194878fa1d204f231fc78f11521e0a31dc75b10e517ce31f858b0c7517c62f985890be1204e43a88128f7f1d7c3df50f98b6643de1a190f5865643ce82f8804914f22a44535049a0920652878c32d21df200c876c7af028143ae3e48150a1d31eb4400c8451001439e2df858ea1cb1d7c3c5414382860612871c571109a1d6c4398644a1c30ca486fc5870ff2437644d8854a0db0edc83648fb876e06bc03688faa1b70084844c7b10ec3226c3b047bb8f7642241a150d9847a050286bc7470aae15fa86ac5e50db9434e28a853514ed434618a86c70eb21fba53bca77020543362b890cd0e59433e2b8909d219b22cc423415585fa0552865c4530a052506029805112814326197852707c5196e3a6865aa08f2514027895a8fdb1fb418a4ad98b0e411c0c94a3b818e25aa510ca3b00a601445104a3b9476013c56c50c1a1820c52863c4b714ed22463af885282ab055413247598eb2224253bc5710f1e22a44244a6194ee0bc453050c5a14e03f2088c1310a5e0124088482f915220ba427c75d109e15c2861c315213a43063f588b3916a22ca3ebc8a90fad42fe18a87d711521fb285ec4d50db542ee14d8f3ca17315e41c850b78c0618f285ac21505a6050c0e847d991261f62859c60b0b1d42c62dc858ea15f16442c750ad85a6085419140d582660352855c4cf08660cbc1c850a98c06163a853c795062a1d743f9506ba0d6065206dc13309ae036a852c13301b541ee2c3907b029d426e164909a8ee7015c3da88890ee5428e30683ae8e631cfc29f87308fc722d43f150a18b6e3c0a84fc73f0a861cc284ec73f0e61426e3a0851f062a040c3f6909991521e3a84bc7450c8e1fc618a887310ea1fc284ac47b08a9227e444889ea12715c441d88b5108d20de45a8836a0a321bc414c8b5105121a644d88689017211440547538ea64142848c1e3032d423e09f87c9a0ee1ec23abc7570f914236300839d20d6065a845c7570f7542263ab880c8ee322743b8508787ea17e4839d0730b0d2076444881c8f5f1d5c3d750858362420e0a09081a0ee1f02416c845105941fe1b885e8a0fb161c83dc7b3113a215a83cc16b027d41de44d87a4a0eb1d541cd5045a08a20723e8c86d0fa141ce42e907190420e72837c3b520db0e6c830d061065141ae3e38821908a20823aac8210b0e1d5442e5069868a419e403881aa0cb0ed4831c39b065a418640c905f91361fe282ec07f00c91d463e187510f66053a82dc25d02a141661da832ca0af06c40a050558b0e0d14829c857100f227440350518f8a0652827c587208e065a826c8890f89412e42c8586a093161c823c7c5208b222442c50438f86410644e87b2a07f109410485cd0c8d) (q (ReplayFast.packedGroup 6 0x169c2db904b228645b4826881d10c6410483b87a52292476c8d441ab835606c48e491d123b212746148f2523aa16c41be904b06a220741f68399077a00046554c298d2a0dc41a883ed027646cc61491a8827716541cc881920ee21a431186210e0219042f685e902c60a3c09d86d9046211e434951d99fba3cbc1b885b106a2412c8b683ed103a41dc1cc91ad236547468e8916d20ee450c820914923b2476e00391daa3bb1bf439283170e79476e0d891ad179e309c12e8888a3b33cc4898800717e13cd679a90d91ac517462398454835706c40d5858d0b4e16dc825914322da413440e886310c241dc42e85d10f4906ae0d883530356467c8ec41ab86aa0fb48e8904b103a0e7426d8457035547661be91d59e4a3054614c5b121ba46b22e8c1ab23aa0d3c1ab914906e6475c61490d908a6116423d85d0a29306c479291491fc1475e23c8452a3ab0fb41ce91d389b6115a2e8c5d11b6930a66149131205906ae8e486110dbe06ac79751d18b6216a47984445a096161c40e88010889451e2c383f5228d473e21a8656a39b10bc32b51cb86360c841345101a286161c825888710424134431839b0326065431184db03ba0a54380816122021bea8e4c09f238f026471951c582f605728e1c5930b1d4456825911522d947063b78802a37f1d5c0c951bd84fe199a8ddc36d06a146e62db837106a146de1de91b5801a31f28d9c3bd2363001c0068ba4a35f026472a51ad82d204f28cfc5b7233d46ae2d78f2aa3530ef40068c808f4b06c43d251a783c609740a951a58b62054a12dc1e302a5094e12d82530ccd468e0498c4ea34320ac425519f86e20d4a8ced0fb0685466e1da9044a33317b42f4828f232f132c36c47098f7a1c244538870a32b027c7875193846e05028c8c5950b1d463e0848014a31b412c0f1904d0325462e35185cf02a111161968445073546260da83bd0f4b1e9426d839aa30f078c0c951858d021cba8c1c0991c8946061b083428f4b065431182950f4945fe04f80931b0945f60498d4aa2f7093c0b1815e97b70d9c5ed51798d821a122e8c5a90ba141a61fa9069073145160b0815d023644ee1418268a2730a9c1558322a26f14c416e8112a2670ef40368036a26306c4893512f84621a42896ca7706a144063939100a24f05bc09e511f813239da88ec7fd100641345c1c7af1705446610287eea22b413483b8b82a2230d441ab8328a21b0b6c39250d582c2057c0ee816321a944160ee8192a2070d5c1f68350a1ab064c869d081027943263d687c71705431680f839ca17b0ed4856d0610731426e0d883b5203e0e62823c7fd207f218c311501f8b4e206441190771dc71d5c5c1c13d03262e060b181dd02b92da63608b67a286221c3514681909e22f230dc1b5077a188a2e8c6c10d02186c2e84a7787da0e624a0c10501ed22d604f8f1a915f0fd41a2478b89861e2a3d1c1270f4522a6104910c913b04a453b489b82524312449c12921a522262d69176910304ac88f487f825222ba0aac28302a921f628d91028e8f1d1c896487b8252444243ac941208d21b6094909a90a312fc88c48458e8a44ba420c12b224d0f0e28b83c28e171d04385474b8e9643523fbc28921591b263a186c88d8f1d0c36346c38e861b0a080c129020103fe09480fe81fb04a407e41038252040a396c73f0e591cbe39f872e8e571cfc3954077825a01da362c7430d8901f6096807c80f304b403c46438e8a190a324c7450c91034e09580d2819f04ac06740d182560342384c7410e111c363a0870c8e0f1d0438346458e8a19123f3c7f70fcd1f2e3fb87ca8f2f1fdc3cb481590a221023f4c85110291e8642887a08fa71fa43e9476f8fd21dba3b3c7e90ecd1db6422876c8ecb21143b2482b90ea20aa412c875104920e644988389063224c4184811912620423efc8930fbd2136454884c907b22a441e47e591521f9241dc8b5107521ae436888090c72224435476b91121daa430c89d10c51d8e44e876290bb226c43f485391362182338c87d0ce1213643d86708b0f21742c3457190a615c2425c84d0ae121264258570908f21242b847f3908e15c218ac7f3062904560938114822f049c08b407b825a01ea08cc12702312b662129138912315548994043808644ea42cc5b302a50e363a3838c90af1d2c85e47498e9244da42ac135226104ce099911c8feb04b488a474d8a2a4412098c4332191022e09a808a810b04d40424089826a0222087c131021d021e09a8086824b04bc0924121825e048232cc74d0cb1195e3a686568cab1d3432a46538e9a194a3e2c60107351ef63a2903e81bb04cc06e40d78266035a06cc13301b11c963a487248dbb1d2c36e473d8e8e1cf236dc74b0db51b663a586d88daf1d2c36b4123825e048a39dc7470e751ce63a387388e471d2439147218e921c8238fc7490e3d1c763a4871c82230b6408847b391261ef23d2c7010df9199e18a857111221fd20d5c66703563ecc773816b0b62161c42b889d0f66054412e8e30835716c40d58fa91dc605ac0d9c1b122dd06ae2d887a5035606c456c41ab8b622d9c5b4858710b222243e28193032e06ac0d9885504b6094c8bc48558b6245123d2c5b1203e06c42c3885710b2215444e888911361ecc3e287a5032a2e040a6813c970306c40f081df22ee05445c08b8302ce) (ReplayFast.packedGroup 6 0x229c42351e181e200ec03051dfa1be0caa838d0710f8d476e15681a4a3b322cc84e4705840a2114437887710f222cc815884f0e0a1cba8eac6012089474e875813ca3a31d9c40651bf8c7622ea8dbc60507aa0eaa8b7c1af22dd45861ae9160a36b43cc1a05161a2c20d028d9c59d0b1d414e2d59052a36318141d5430d825a212c424875b0f0a01ec18680d2a357148428351a98426195a146c02f051a03728d2c4cf098e0d328c4c863209545260348063223b0844045440b8aae102a88ac11b03e601a2880c8a70fd92dbe22c8b6ea18b02446c850c1811e025469a509b812a38ca82ec05300f540b604b8e0a97bf026c5ef502181363aca793c48b1e4b11642294f03812e39da77bc48b08b21142779c4fd08ad3a4e1da905c9a1b04840344cc185a608341914cbd9b5a02447d54cab87f641443234c7d8d821a0a5cbc4350cb52e560498d7a97270ef41da8c909723134c06c488b812e39b23dbc88b0f6d2e3e84984e0971b023c6d64b7187ea0e625b6c35f17b922d6217835090d3430439747bd86ce45d2393c8b51e5d0b068df882284df09748d2413b8b6e0d42075c13b04de1c9c1608ef301d6163468642c1876a412c2c3881d10020b043e240eb827609bc39380eb209620740068c7d036a0ef48808f270f8911de1da87bc84df04ec39380eb0d2a169c2d785a91dee3c0c5b88b6d08ee3bcc1da886908b22db45b88df3065a1ff440e8399011a0fb46ae835106ea09ba434cdf308aa13f404a8e9288ef16548cf8371093a0d4423b847308f22e5421785ed0bd205fc36c4477849a10ac19b426f88ee11c45ca424d88aa114c24e87a482771c9c075824d036221a42d785b903621a5409d826f1fa20ed480f87c509b6115422c911d065909be2d7826f08f62e0e6ce82c781223e4a137cb931722407c2ca826f229104ee2dc81b102760b1c22c901f170616e45c6808d1c892e0e0d883b5065a29dc5c18802971b2e345c78d9108ee11c45ca837506a20fb41cc83bd001232aa5cac7a50afe128c22b475385fa07e2163c5b90362407c2298455093a136c1cd839d076a0fb45c68b8f06a20dd43d2413b8b7206c42ca919f06e212741a883ed02760ec41de833708f60034639808d18b109360d880eb0dbe09343a982c7209645b48269077032a2e540a082251f052e563a9904b209a45b483b8863103a1eac2c69189001a46c48988cc08f5706c488a47538b5e1a762d48ff8849b06c407585bf222a03ac2df81b10e4e16a41268fe1076a1d4a126c5a9172a2e5c2df8695197a116423d84791b6a40b411e90d921aa1ea43d5904d10d6064c34281dd0d3a1a5c0ae8283000e062c18d831f042a093455c8aaf1e03154c39e4e4f8dfa1be4180838c997b16fc2298455093a136c3d2836d06a20fb486246ff8dfe1bdc168872498530a1c36c4be9873a2dbe26d845496d711d422a472781d6472478086df03621c9c7ee83b5058e169c2d78ff70ea729dc84d819307da07741a8815d06ae058c439472783621c9c810875310d316e488a47538b7206c42d78ff706e20d441f6901f07320ef40068cbc8e4f16a48b690772262001c61146a59f1a1a8604b8e4e8c371d4c3d4426f88aa114c264837f0f4909ae137831904d50b0626d83b51e4903ae61488690b62412c40e80eb076a0e6c26d85b10b0e200479240eb81d630a4779886901d62fa477b8b6b16de16c48a188870b0e202c8258863103a41340068c7d036a0ef430d819503260e641cd87010a260b0414a81df07de0fcc26d86fb08ae1c9c24586a106861a9426082529a1b412c431881d209a34328c5c0911ab9452622a8337225b136c1d887c4985303ac6145111876a440e8258587103a200482ec39b1e6b136c7924be981d621a42d88be9076a466c2c3914307da2004820888706520d5c1a8834f2142122c6f9825d23153c9622a845906592fa60758be910d1358e1ba83790f4a115c22a84a308ea15fa5f4c5b12096450c826881d10c641047798be90b1a34368c491b497d316c46b1835106e20dcc6f98f031a1a2fa26b1c3ed236e0e623d1c53b0f45343612e915898534724780486981d63b623ded19b0b0e0fb440091108ebb13f422a41ab88ee1152075d1c90dbe06c40d582c70b6216a436f81b1076a1d743d687a910022084826886306520cb41cc839b032a064c31084190a6e143c102864710de20ec07584e08ebb06c41da8141027a30a43e387c1100220844348329065a0e6c3118621097602a4287867f0f7a11a43ae8876985306c40ca8141044a3c6a384c35722590b1e1da904b0b0e45b440e8863100241dc1cd86230c420ca41968141027a143c163867f0e1129de3e3904d1002208482583290732169c881476b9c1602346b141ab83561dac83b916d0b6246aa3b5d1c9035629dc0d88c290b62412c2c3876b209a2074431880b032a064c0ee82e303c6077c79a8f2523aa32ac6868fd120ba0fb41a2839d1e4f122c8e94f25836246b48d84c29a39206ac53b8f25036246ac614904b103a115426d91a90f8929de7ee81b11e4e412c826819503260b8c0ee916d20ee218c40e876b1e5e46b40f181df1846345479a8cbd236629dc82e4f278b5e16c47934f3583620ef401c80370c3604f41cc862102520b2420e816b02ce425a614c47b08f23cd23d2c4e709e215fa0d5c1ab0b1a))) (q (q (ReplayFast.packedGroup 6 0x49063049240873318041cc53358b660d0a385c51f0e154cce30683aca5fb0bfc97e404985b20122998c5bf06a907662db81d8a65f16fc1a9522d852248b2357c4cb0d5d48c61489230a5530bec95452358a5a48d23a4c60d03490a3626b828c808714ac02145318a621d22996c36706554cae16d85290e450a9630582a4a6530c6c19082648a1710a403c91170c89142628585730a114c9e24b8342a64b13042e486c6a6471494390474b89a21d2a990c2050c8d4c7e0a680d104be1f743c0531d8a9a1cea392c725215e1c8298dc27f0d8d20be05680d308d61e0e4178782a6331b8498c470d8a3e1c323f8c20b08521fc2289c5130e0d4c66173872c93ab03844ea5317a2da217434346a38d821a8a98ac4a708ad19161058644a62718942c750e3841610a487151bd898a46f2988c60507aa0eb2987c47908a947b633491ec9577006c55d530d8b261b2c2f451898bee4622868c27f098a4342985c7250df94c2631d92c6a60f182c37e52078e8609fc26292070d8d17962f2865aa60b4b0c15b53038b660542980c20d03b52df60d7813c96bb16cc2d68ff896ab2d7404f809916a92d765ae809716f946761ae919ca5ff07bc0ae52fd8aaa048297dc4b50a7a15c297cc60d0755012602492928903085c045447f88fe120415b52f7879a0eb28a9c5fb22a54bd61a9842d06a948862c292208c2f185c34352f385a6091a87ad0f5067d4bc61d6842b075d4bbe301870f0df94bb644884cd06320362430c8610f4d4bae217865886e70dcc1a952e989f6115a973c68d05161a4a1c8c5750aee0d541c8834ea48b10ac89a8457248a11521cbc58106520e5c1a052e5a362152c1d652e38b6a4642970c60b0e1e1bf437c830507194b7e2db83710b2a17b296ec1b7027904d60a087c910b104be09a812f080a018a96dc7c902794b661af816910e54b5e365868ea3131c0c32f91890c4541ae3e2860120d54b5607f81150ed21e32969c54705e6045a968c593259f1b2c2f752cd85c60c52965d05f20ee0cac057813e82fb05f4018828502bd4aae21892aaa5930a24140815ea57b0d9c360832b257a17520ecc37d06a107560ea831f03b14b1e10584290c8d4b163bc807a8a2f108c28b8848a587133c2638352a58315cc2bd840ea57f16fc0f9806105fe058295ec80110c94aee20283aaa57316e42f652b78b7a163a95ac43523514ace68292b19f420fd47c952af8a4a1c8a0a2c14502b942e621990b907d54a6e39186928333079c0cc81790342068c943922b03da0a0494d52ad8b6a194a952c52d25494aae108805d010d4aa62a686f30e714a9e306830505f6069292ec60d05fa4972940c30525014a9691a872325470b440d152a18c1a0eac851835106aa49d62a49274a53f0edc194529d8382167431e529b85960ad294cc1dd03414a5e3059295855a1bf2949c52f02254a461b38328a51f115c22a928d898e12ba945c06d00414a2621c8658a50f05e42dc815e87d310ac20743e587d215ec1f252858ece200a941c35f06514a062ab873ca4ff16fc0b0527d8196008a927d24f0ba949ee27c8456a4f3069416681a0a4ef06040ae527589921fda939c5bf24e50a9615281a2a4e7057493181a4a4e3071c8b4804b059e03b4004810ea4df0f2c1b782b6a4c7068417a828324c549b60d29263034149ae17f92698aaa0492933c2f90249499630681a2a4c7085416682b4a4c31194195525f82ba05642c6925d85ea069292dc135025e49660f78060a4af16bc1a152558c6e18e416b852d0e41494e21782130cb149462d5835d0ba60d04927c80b10c949362df8350a49716342c4863d249318dc923c4350cb1491626392438aa20ada920c4f9075948fe1da8398a47b0be42a780ef0241454610b9150a47718241d646af8d5e30a291cc4cb0db51ac62a983010d621ce291bc5fb032546c61e691b0a46b0b6c3198722a467136414880dc90cf05b42ea886702a148c626c80d8a45f000c0008112a45b136436e522b8b2e0522914c3810bdd44e60d082f7034544d6291852708a942be30190ae998305fc130815e96c32d846604d6396c2358a126cb6104991e965b087a4a2532d8489c47f796c244d22bfcb6122510c8e5b087f6856f2d842bf42b596c20c8a125c2b5062e0ada124c24b063a0922329c6590ca6084c0de81a0a44f0ec41f683aaa44b47ec34152238c1a163a910c61b028143b64008882910b1a1c876888487cf10141d743e187ce00341f050cd8a8e0bcc8664937935e02f449b4931935202fc4984a1b89fa03ca4d1c9a3143e039c50d521f8c160ab40d1521d811a03fa90dc10122f71fd4443c75b0f251a8e2d48861110e17548bd86a2912b18ec44a521982da053a3ddc49704ba1eea90bca131506014447852158b66053a8aec5af22b9484e14c904ea42319942c351db8c16476a907c1b5058148360d883b510e5482e1cc88210f5948261db9044a40f1d6442452058b9a04f2901c5ab0681414e1ae9052a403068c1d6829509b61b9a8ffc4fb075947f608a875f0ae147ee42e916ca3f30a640cb51f78b3647aa8fac16b029d47ce11e813ea3e306bc86c42c18c020b02433d08b10cd47be2cc858e85830b041cc51ed8b52412a8f5c6070b1d47a630391b2a1df43bc19451e784d2057a8adc65d22b5479630381c70341434e8698194a3c7) (ReplayFast.packedGroup 6 0x18147d34f9f9f8618247cf542f8b523f1aa16c5ff1d15492e38792ef0df2492ca15c31b071950a63008e20a84f18047a45425860e1cf29fac70f27ea4bbaa11c37b069d50863878692a83f16a4744541d8c0e47ba81bc5ff206d506e80985fd206d3dbe14d8f6ea8330edca0bc1af20d550561e884eb2665504e1db8c70a8233a2c2fe8e60a81f1804730540d834e077496d540b9e1a16c47b9412f86a204bc1aa5409846e4cf29cfc231273d501e8d485eaa25f1afc89754058c120ebaa01d09d02321d7c45f53278d961a42097c12f080a4c9c95d540186ce05b4996927da50a49f29ffc6cb0d694cae30581a48d1f1a44995868ea7fb0dd432b53fb8546070c0ce53f98cd219b481d53f79e9a19947a74d079a16197c68353f58dee4fce17d873ca7e307bc93953ef8d261a349f6c28b24714fae304858e9e3f3c843328f1e9d5b3ab4757c6651d5d4fa67e386651f913be611c8ef8a7cf17e48325205877e06dc90243df84ba36221ecc3d907bd4f6e30093db21914f960d88192a7c70ed42fc8708a7c30d9c93e53cb8bf24f2a9efc2b70f4a11d422853a382de4e8a9eec5f91e594f6e1da8708906b1e5c41a50678bf6419a9ecc40908020ada9e0c5ad27814f5e3d68709900220843848328a2ef16b48bb53d58c023db29e9c4ff07594e5e0b59396a7a33ed42d68f1aa79f17e42fd8d6aa6bf4d7c9a153cd83ba0fb402b53cb8bf63d92250c4a106f60d4a9c8c405025e4a82853d0a7224946862d68f2a87ef46841fb506783624e4273cc37909420d4a73ac3f520ce22ba5bccb790b32164473c4b799cea164c7404b7796ee05c45bc87bf0ae14e9e2d593a6a79311949ab53c7a78e16642c88fb6a78f3ecc2c98fbea78b39bc2c98e68a787156409053c1a2ee05ac9dfc7b120ee4e8a9dec3bf036e00e29ddcc750b3e319a9dcc16b16f94b6e0b592db23e94ede0db90d8a74f4e9c8b653b585b2068a9d9d0e511614ec66ec85991bb94ebe0b887bf10f14eb61df9140a75708dc11a8d72a75317ec0ca53a7a0be450230ac465047a185230fc465047a197c30f50298cc619b481453a589fe0eba9d1c235027d4e862d98f30a36b0d7c8da539f8e02479a811cfa90cda408a864c1b121914e761a0922722814e6e23784509eb33d6475b82971f114e6611a933ca72f04f494c91f4a72b08d482b517784ae45da9c9c161050605729c8c29703294e3e1308160a71b05ac98152638b1616240f7916525fe498c88d51b5a36a4a0a9c5c35d17cd4e260ae81610506062a784c6690cda3c22782cf050bee3c1a749c16f1d254e1e2d58fe0a70b0d7c1a0487386ce05bc43952058b0e412c8b6880110c641dc9028328a4c30d7c93051818b5646029c1c4cd01ad4e062fb9024a40b4814310537f86060482248c49106854df6263848487bf0f7c15b51ab8a9646aa9bdc35707da49329afc1d9030205740af86af26bd4de628585d2a1bf4cdc15b83fd075533ce2fc90de99e333c46795377812e339a9bac4c70911346616982cb24c9344e68c85f91a254dce38186e6a6e317f48ce51e78282188e31188630f5105ee18d832102f6479a9b7d0fb145d4db6076810ea6d70bd415a533787924cda57dc40309460e42517c35f24ad28ae0b0913b02b9275617a936c93a70c5c18f831d04d2062c0af49a78b124daa074c9d301d2269c0738a2e81d303a44ea49d393a62bec0718a2aa6db0bdc93f410f859e043a921c6ef24854dae24e92c308a5490e168872095f30ebc9789242945b0bdc0b04a298ae615d424449678af615f4244496595f228a405f89649287250c51680bd12cd187e2fb861e9287031c0608942a6cf0c0c092535f868e4d7c9b35369842202229b3c347239a17c29b2c45308ae14842445363893a0de4997536190060cb20adc163049e056a9afc2130be14d76292871ca6b7025c66541cf839e072c15a5359a2ae13ec8ff842b08ae15442085357a0ee417c42e813f0656173c3424ccf8126333a9aac09719c54d4e1af832aa6a3148429383ac8f6f05ac3db515b8c020e723dbc5b104ba05443db915aa6934d241d6534f86ba4cd29a6c4fd128143e61af90f8a533069c94c534b8a9212ba920c4f924824d2692283aea68f134422953458a420ada9a1c37d06a5338604b8ce09d2704fc33e85d4910b05ac11b813e8c3317e47494617846e185630f8615065a200c3ff87af10d6185c0a046158c321854442461f90b6217c8a5886b0f5e1a1c30f8140a683093c11751118bf2444299fc5ab06ba477a99ec29926714cee14c8194a67306c4841915299e3027c67842a583860a9299bc3d3056d4c9e93a83ae8d47197435151bd825646f2900c60d2401407e2c0901e905f12fc41747f1825a1fc2871c12d21c5434609590d0a33b16ac8ce52fb85ea09a2866c1272199466e2fc919a8f1704ac3c548a98e8622a2903c12b240d145e20c92fa833704b428b419983360662433c5ad10cd49be1b6926ea4e749cc93f4c7d8cba31f28bcc65d22f103ae2fc80ea91031d0c440487f859221fa285c20b0a154c6e2d79326a5cb0f3497252ad8b1a4ab292fc1ed24bd48fe2fc923ea453165491451f58b5a47d28adc5a922b521ee3a0887a8e970a3c3a5530d898a4c6a322c4290c894bde2da930c8313181497b418783120c840c34285850a0362660c5b51981)) (q (ReplayFast.packedGroup 6 0x15d42be812b0916032405580ad15622a945568aa7156614d407384d10e8a15c44248ab50f2e43943ac881104fe1724080932500662204068849706d50326258857d092a1e2c00b80c9159e24043a28089011600cc44e85410a7a287c02d8ac88193005c258857d025614d406488930ae200cc3cb808b0e9a2aec47b40c981921d1455f8ad101ce134405c80f716951e2e258812b0f1614d447c85710e8a0c3c55f80e70c7d23e63cb90e50e9a034c13c8aa48f1712c42ba812b157a2ac45618acf04f21d1431f80d301be03843c390e513461d6c28b81231592013402d88ff0f13082c03d4495896204ac3a1827f11f2034c3c48785112e212429a8ac3159e172499284950f1523e63a186bf091612c42ba857d002e2204019889d1126150429e8a1f12022b2402d8088910304ac00b808b11fa23e448085150a6a240c3a18847213222040558aa7003623d2440c881017e03fc06f81211345240e563801b12052406561801b11fd23e64808ac5085223e2480c01b084a240247ecac1003623f2a5cc5bf26624bd42a582b6a91b06bc0a053b581e60b3c15842a38b5652320f3c2a3276906ee0dd81e7033952de2a984aea357114c8d58456a9030b2c15a4b5f96be520257ccb5f15f14d265af9348a8d32d7ca34536b96be4daa982cb5f26090f665af83d8a7bf2d7c9ef53d996be4f62920cb5f24814cde5af9336a1bf2d7c86f41cf96be073a23fcb5f08fd49d65af927483332d7c0cc524596be4912937cb5f24dd4a865af92a0a4e72d7c9394b6196be2d826b1cb5f1ac509365af824c8f4b2d7c3d2512996be44a23fbcb5f0fed15fe5af857ea1af2d7c86b432396be0c8a15bcb5f056d0ad65af82b4a68b2d7c2c483550a964bd422989a7268952d61e283aaa96718f410c9288890301042405149823a4522a58c5a9229545d65af85bb0a42121425392f522ea0d52256c4ad06a152be30192b6a95b129c7794937926e27729eac5f70b0d4f2e9e593d4a9570f343028634a953129c99844ad8b7612b285bc599216d186e0d7861b16f9529e1db87c4a94b16448f554a38bf2506a86dc16921b60542a50c1af23a5527e5348a8700aa2852a4cd499212152760d7922086670ccc22a549b8b72464237ac6f523852da62d48b68a41f0ef40f1920e95ff526c57f80bf1461526e06080bd147d25de300819292e725cc4b7869912ed219e3608866a933410c12d54978c0646ca838d071032552560f192daa927007c4655491a74a0aba5c3c1e324292d7e5af8097170d43b699690ed22f1523e2ca85eea91b0d7487b548b876e418aa43d48701b14d1e2a48454a4731b6c91c9346841f057c1078160a9131c7c9578b6b0e45521e26684d308a5521610d808aa90716e40b04347885a0d1c8b58386a903131c29482b68e430b5c39050c38a861cfc10590c2a8ff0e542888847107a138a2b1c33b06d50c4619d83fa861315bc18883090ac646fe32391bf0e5d51f62c992b8a8f716242c68634a4a3110c270426d85ea09b28b0c73b0d6906fe0df819c8fb70b54089461d8d820d9c43342c382d616b41ae916124a218741a0916308422014406907710a6422c09f85d502a2053c16182750cfa0884054823f0fb6211631d88448c3b458430e9250a8f305b41b087baa6d70a049b55089a2b205b484493e092cb16dc2c74943928625923e4c7c924294c16982841095f34d4457c5477885e46a294ec607253951d6291839f0a0d51ce30681a0a8e3148c2834509a8e214220a2c1e702894ed69da80f0a8e3141429192f8828b05d40a253c380c24f0c032546f83b6181c0d247e18ab604820dcc7e1117d05160dc946f0b1a162c0a247cb8f9622faa37c1b903ce0682965c76102d24b2c011546d8d261a3426a828b0db551ae31c863505b614a439053498b1a4d2257cc4c715f151a629084c70a920adaa33c3b70735519621c863489bf137c2fe86e4a8c716ac1a151758a960ada679ccf322e951861ba88b50bd1517e7858dfb812e37eaa2ec1b70281516e0d88c8aa8ab0834a2a545983c63d2294cc169235a4a640a751d38b5a474aa2bc045016a4a4a95ec5a9257905ee2dc817aa2c316ac8b0482f8a3620ba871c74521c51fc63a287f0a19b1cfc866535f8b7e4d7aa24c5b12891469e2d891a6a7ab4f5480953e9a7f24fa2920c609248121fe3a0887ea5af164c96b51598b5a4562a21c5bd2885442e2ff910aa87b164ca1e50378bf640da8d0c5ab23414f562fc93d4894316ec2504e798b6e39e29d0c5ab274140a63379028a643106c99052e58c0a4b929a1c5b726851c163a08704a8ab03e418181faa7e30414078513ba2ca4bfc88d926d05ea44ea92dd25b27e1514e2ba8502859b0b3415754518e1e1bda9c7d14d26594a2e1b3816f251549b62de81ef24b64e3c93651d382d6474aa27c37d0bdd05160a28148a4c7496c931544d8b7206040af526da5fe07bca21926c825f1014097544b880a0d5285bc70f216d512612c825aa73b18047f8539786ba4e5c405880127394f4e30493d2a74b18249d2544788b21a4aa22c6bf0bdd510e13181f302c151062f7821d0cad50fe3029112a87b1b2c34653738bee4dcaa1dc6050cad4e5e3d687b9272d50e680185ff1eb950de70b85ff1cb150d68459396a86731a41ae8c6ea86317f47e452cf82c64b3a7cfcf9f0c06) (ReplayFast.packedGroup 6 0xb452f801710aa00bc015895701d2094c003848884a70b5c13d802f056e14cc16e82db138a04a418e82b9063e0c5c33987190d1211e455a83eb0e86131455482530b861b2444b884f0842195c5594253898a1d0c13d8533070e196c20484a315664cc421082090b9609945bb920704a62a8a074c02f000e121206dc001005e0b5c16d82dd05a20c7415c831f0112002402682b7138a003401f838901b62aa42aa854909460e4407484850f3642642ab40db81b60e221c8c533154a15542a48a1901d20a36172811681b710241c8402b863a00ac06d402f85ba0b6c16b89c505a22a9418e82b9063e0c5c2b985790a5a1c5c294871b0a4a2aa455880e70aae1e443c987850eb60a3401784230056022c00480dc88472a944e28ab101ce2ab455480b912ae108c0458089001a03dc6a083891a920ed46a284050751108e00b802d10a2297a017c9c515520a345528ab1009623d401a8423005e02e462d86e11aa31cec55c402f81b6005c017807d040e297a146c0a112b2037414680170056297c47a80350846081c03e4557820203fc01a80a112b223d401580dc8163159416d82d701fa00a455582d1154a0b9416e89c501c204a415c879b0f42426445e810101fe155c6a88aa723260adc296852915522ab401a80b111e9464e26784d712b135462b282db05ae0b744e2875f01fa1d0c094831f098215c420f842510262aa22b2c2db05ae03f40148aab05a22a9417282dd138a038418f850d0aca146c28e8515155a2aa4558854b28d20adc55784d3099e255c55380bf04fe04543ce87851aa2005c00d88f5007e022a07ec2db05a20b5c55282e505ba271407085770afa03f428e851515522ac43fb8437086a10ac55388f515662aac2e48051022e4c243cf4f238dd61cea07ec41505b60b4416b8aa505ba2714070874302520c7415c80fd0f361da484c87f301fe12dc26280a11dff3c8c55740fd882a15ec55282e501c21d0c094811701fa426442384c1096e2a9c557857f08762aac02888f481fb2a9417280e1022a0ae490e402985b60b4416b8aa505ca0b744e280e10e8604a415c831f00522abc07e8eff0f1a42644598769022e013402888f50112005c8c98aad097a21f44238957083200ac553519385b60b4416b8aa505ca51a45af8ab10aa62ae484fc6e10e5d03f616b82db00522abc16e89c50a3603f42638aac9dff0b5c16d8029155e0b4455282dd138a038418e82b901fe028477f813312b13bfe16b82db00522abc3a1831d28d22d7c558855315723bfc2628f238266255a77fc2db05a20b5c55286e105ca0b744e280e105720c7c791872e90272acc407c62d0cad00a616d82d105ae2a9417282dd138a03843a18129063a0ae418f84b700521e6c3b49099101e04043f98033083a106c20b88f515662aa477f808a901f0c7c15c831d05ae0b6c16e89c505a22a9407082e500521e7441c84b7062e146c28a8aad156203f42ba84d3099e255c55380bf0676126c34a869915721bac39c40fd85b60b5c16e89c50a2a2ac4286909f056d00a625b87430252045c08a804d00a202fc47a8957010e02240148033002e00ac52f8aa70b9e106419d836b101e204c84c884b01fa146c0508b9115593c8e09488b7117a42643d0884f0202045c20e8033009a3c8a84fc2db05a20b5c55282e505ba271407082b9063e15242a68aaf15721a6484f88b7117a42643d08117022a013402880c7017e23d45518957010e0a1401980a101f9155e29985570a96154455c8ab1155e1b8434c872ca2331a2436c415581c2039c50c8ab10a9e048a058c2b90f36426408080330ebe1da416d82d7016211644ac80a1063a0c7c0aa80d89dff14b4316800707d505562be84d909ae13340458ab5154e2abc014874314be145c13e8aab1dfe4aac1008a9e80df2a9417280e1024e0c7415c831f022a045c02680d901aa48c4099857d0962135c55a8aaf154e1d0c0638aa300de23d4014808714be00cc13e85cf02021e443ca87970eb20c5428b86c704022aac34a8699153e4a0455c406f8e862a9417280e1024e0ae40278427153e211c84c810100de199c13e815514bd439620f88472132040401980351e47021c47a495992b2255c0568aac92b302c405589589e03049c20e80510a8a441a755c29109b24292013c02701b529ce2938433056d283621b848092a3136414886d8929f1a7c396493f927e28344a880c7129d283605e80bf14e524fe509893f01822832188c53d062136de09584c5109d36663a291189ab7150406392d48d531aa4780478988521e226acc1b1035e32c26a8c0bf01a13536252845698970b2c17b82b497df183427f929497db054c821897697cb10c4a4247998f3204625d6ce631bd608dc7154b4b846e2f42568cd5102da3562567cbaf0126301a564cc0106ba300a563c16b17da0d745f74ac582d62eb2561cbe527162f8a560c36106ce3de255fc16b18112af612b82591a712aee0b48ba89543366404f8d7a943f465479142c183620b0250ec13f044e450a50bd3bf02a1268e0488d389207356c0da8c4a9203353411a8eaa91ff024407f48fd91fa08d411e8fb691fb36dc11b8d8091f3362c11b8dc691ef08dc6c24893832a1f0483b9192843f087c32b48818a6e105ca3f478b8f16016c02e8a168f17287402c8aa0892b081496640c98962)))) (q (q (q (ReplayFast.packedGroup 6 0x3244ab40718a4a1bac39c92f70e3901be01582db05ae01bc55c831f062e1cec38a865680df0b6c16b831f00de203c554406f8056036c15b807305b60b5c0388ab500522a9c16e89c505720c7c1d880b10a8e150c29f8a1915562abc5af84cd155a255c4ac80b9064e03a4551869b1b260cdc2ca806e81d349ac97e805b01be23d400d887c81630b7416d82d7138a04a4015802f00522a9c0388ab50982107c3f988b30762036c15b82d1154a0b9c18f86570c56427434c80b081c3107c09480e70dc2220429c90e5155615c402687970ebe0a340808a19006a016c47a40db863e1c6c32b407380e616d418f86570c564c4a058caaf16be1334556833712b202e41938d9080e30c7c32c831f00e2175c2c786250cad01d636882b6805f0b5c16d831f062e1d1439f874315662ae455a802f00e201cc2eb86cf0e721ba42c74073863e1962038c5dd00df18ac32d402f862e00b615b87170e7500ae16d82d700522a9c16e89c505a22a9415c831f0ae615d4129802b155200bc01687450e7e2acc55c855b21ae15345558ab101ea0e545b2943b074d00be2ba857305b60b5c18e84bb098212d42618aad156a2abc4ab8689223212948528007090500b620f82530a6604a48728571009a1d7c1468a190a9e156c2ac8ab115722aac370947e80570b5c16d82d1154a0b744e282530a6600a4553812905720c7c01588f5005a2864172802f117e01bc0388571084a204a038c2d705b60b4455282dd138a094c2ba8573154e0c7c3a2873f0e862acc55c8ab50c5a435c2a685530cb62aac07a8aaf0bae0cec1a68b6280df15d429982db05a20b5c552831d0976130425a8aad156a2abc88c85490aa61a545588ab90dc21cb2017c2b9063e1e5c3af8101051a00cc0268086805b094c094854f0ab615642aa8ab115722aac55786e10e7e0b9c28b87e70f2e23fc14f402b87620b5c16d82d1154a0b744e282530a6600a45538129063a0ae4213802b005a03fc0178957098602b40378a190a9e156c2ac855515622ae45558aaf0dc21cfc173833b0a2e212442787f30fce204445e883b053e0a841b583690e5a138c3348601296101be2ba85330ae60b9403780511556435c2a88ab9155e1cfc05f91fc80df045c3cf87690eb61fcc189807a805f0ae416e82db05ae27141688aa504a600a4553802d01fe028418e802b084e14cc094831f00e22864037802f0f3e02c43ad8ab50f1201ec55982070c5a179452f40718aea14cc2a7855b0aaa0a145588ab9155e2a8c370873f05ce12d4340894e805f109c2ba85330ae604a4028806f15561da486b855115722abc39f84b50fe500b62138aa5138a15d4299857302521e343cb8073116601d450c80511556435c2a88ab9155e1cfc25a8570805715d400b801b214a255a014c2dd05b60b5c4e282d1154a0c7415c802f005623d401682b704a6036c07f8101014200cc01a8aa90052005c06e8959065e28a438c83ea80530ae416b82db05a22a9416e89c5025200bc01588f5005a0adc12980db01fe040401a8aa900e214cc18f80291572156c50c82e5022e1e7c3ad80e880530ae416b82db05a22a9416e89c5025200bc01588f5005a0adc12980db01fe040401a8aa900e214cc39f80e10a9e152c93a8a1915562abc9698029083a1e7c3b48ab50fe61d6c25984b90f122ab44ab8ab30d12178c91640e185720b5c16d82d1154a0b744e28129005e00ac47a802d056e094c06d80ff020200d45548071006614cc55886e10206138427180e107262abc89581310aaa1c6438a8aad01ea117c768410385b60b5c18f884321fa03a63c4881280e300cc15b853300e203a450c854f0ab615545588ab9155e0b9c37080e110861f9c048829e81d30adc29982e500a22aac2bf90d70a962abc55c8ab10e7e1b840708843107620543af87f3117a0454247872c81c313842718443072604c455640db954a271415b82530a661e344598769107601cc03a8a1905ca014408a8aab0afe435c2a58aaf15722ac4370872d0926138203ac5330a9e156c5588ab905ce427a039c78d10761da44598797154a2714129853302520e44557828d1432153c2ad855915622ae4555873f05ce1b84396841d09c212342b8402d85ae0b6c01588f5005e0b744e282d1154a0ae418f83170aea12c426a84c909ae464c55a8aaf12ae09fc039804d005a20cc0698033006a1e1c554875b0f122acc316865b07020faa039c05901fe1e443c28841024a286202cc0df02a900b616b82db09ae255c26a8ab504fe1d0c2648aaf05ba27148c984b10aea04a41688aa505720c7c18b804d005a01cc03a80590113036c07f40598f221e5484c8785062a211c42082e30a7a286454f805f155500b626b89570032297c8c981030f261d6c3fa8ab30bce4a22015c2dd05b60b5c4e2812905a22a9415c831f062e00ac4ab802d0aea12c426a84c923262ad4557874304fe038400b808b011200cc08187910f2a1e5c3c288411432016402d8a9f15560b8c24a853d062a2acc2b88201082e297c55485e70c5a2e5a070c27f0c7e036e06f80e102422862016c2d705b600ac4ab802f05ba271416882b9063e0adc06d88550116013400b802d14be09ec1c480a101d225621c4caa5138a094c31f80ff09721e3455787690721094e07080e71432153c55840e985b60b5c18f80db0116) (ReplayFast.packedGroup 6 0x4a445b88bd2132213c89284c111ea10ec553402d882a10dc219842b11ea2a9c555820b0b92150c8df402785b60b5c0158ab5005215dc20a857b062e009c21b8433085623d45538aab041613042e4802d0e3a18441e386490a0221bc220844f106e2abc19d853d09321a5434c8739157100b616d82d70052009c2158aab086600ac55a857d0aee15ec168831d0e3201bc280847d08f2113c1f28aaf00e6000429e80dd12ae00b40178ab880df0b6c16b802b156a00a40138433154e172421b88f5041615dc20a82dd138a04a41688aa5063a0ae418b83a30e7644f455c82e7212e09d413e8aa314be055c132402785b60b5c0158ab5005215dc2bd82dd138a0c7418b8aa90a3a01bc039844f0a021cec55c80b109821314553802712ad02c61c9844f05ba0b6c16b89c5155214743a280290afa15dc20a8129016212a419c83fd1556150c1fb40b185b60b4416b8aa505ce0b744e28aa90a3a1d14014841502521a5405883a51556150c86740b185b60b5c34582d1154a0b9c932802b156a00a42be841505ba271409482b9063e0c5c89e9113256e0eac359834703ea2a8c5538a9f04ea1724102909680e70b6c16b8ab5005215dc18b8aaf1aa201c625b87450052105416e82db05ae271409482d1154a0b9c039406f85ba0b6c16b89c5155214740158ab50e8a19040148577082a15ec09482d1154a0c7415c831f062e1c74308806f0e722ae417388a914be01c431c86050a02113c55784b700e71a6429f90ce80e316442ce859b0316000c4b3406f8c8215f42bb857b00de51ac2c4859b0906113c8b0406f8aee15ec2c686050e76140422786b480571d1432080290afa15dc20a857b05ae0b6c16e89c505a22a9418e82b9062e1a2488c86dd0d2a16d4015871d0b2201bc31c86050e7614042838ab9089e037c1738aaf0a7e4274554851d025222dc45e9099109e03fc25c80a11722255a037c6290b1d00ae18e80290afa446434a86890dba10542bd82dd05b60b5c4e2812905a22a9436f86eb0dda442455c92e30bbe0b9c2418aa70882113c55784b50a7e1cb445c88bd1072213c24c851d06762aa42158aaa80530b5c16d82dd138a0b44552831d063e00a42ae85670a36147428a8aad15522ac40158ab905ce01bc55a84d10d12446436e86950b86203c559909d117618ec32186470c2208249ae8a5f0dda1784884406f85b60b4416b802b15720b744e280290a2a2ac428d8aad28d21474554855d0a1a0c7c2b28a190a9e0adc26784d312ae204c017c27f154e2abc34c8aa505ce4c948ec888c80570b6c16b82dd138a00a428a8ab1062e00aa016c31705b60b5c16e89c50a2a2ac4015c54d1e4500a616d82d7062e00ac0588ab9005a0b6c16b80b1157200a4553806f1566109401582dd138a0b4415c831f062e00bc26584d9155e255c79180c8805f0b6c16b8073155a12c40588ab900e200a4553806f15661094015802f05ba27140948317156a172407485710fe61e5c41d80e1155e1cec16e82db05ae27141688aa50dbe1bac55880e724a1038616e82db05ae27141688aa505720c5c266895712b202e43a680e10dd62ac2074c2db05ae02c455c802b05ba0b4418b873b0dd62ac429d8a1901ee0482070c7391b721a54986888f1b02426414d80fe81b73c8c558407385b60b5c0588ab900560c5c791807281630b6c16b806f156600ac0148aa701c20adc06d84d1156a172405840db8056038415b84b100e20b6c16b8029154e01bc5598425005e0b744e282d1154a0ae418b80f5156a172406d86110e2a03a429f8aaf099a255c4ac80b91b721ca498688950c8503a6308812901d103d625881290996136455789590a7e02262b88797011101c616d82d700522a9c0378ab3084a00ac01782dd138a04a4168831d05720c7c18b85c300e2184438a85910e361cec15b8ab9096203d455282e70b862a9c5598425156a17a42da85b904ce2a8c34d82750d8e1fc444b875911ea213c6cc85430a8e2a7c3c581fa81eb12c409484cb155e14fc074c84f10ee190a038c2db05ae00a4553806f15661094015802f05ba271409482d1154a01c455a80e915720b9c07082b709621b44265871d155e1b7c29f918481c300ac01782db05ae00a455382dd138a0b4455282b9063e14b4294852515522ab455884bb01c103a618b873b0e7a1c5c36782b680e3170c16d82d700522a9c0378ab3084a00ac01782dd138a04a41688aa505720c5c26080db157201c439d873d15621c5c37486950b6a039c15b919101d20fac01981010f2242643ac8847261a14d44ab84cd155d03a65528ab101ce0c5c39d86df0e7a13040948aa911022aac91d8e790815036e16d82d700522a9c260802b005e0b744e282d1154a0ae418f80db056e14b42928aa901c22ac206dc2db05ae02c455682d1154a0b9c0148aa7098201bc5598425005600bc16e89c502520ae418f83170af2036c55784cd12ae256407a85430a8e2aac50c80e915461a6c868930d0416081444788f5153e426402e805901fd03d613f8129109246f444e8785041600cc06988f5002e022a06dc53f0d32213c45e88970e5a1b0c36f86730e3902c616d82d700522a9c0378ab3084a00ac2948b5f056e2abc269853f0d32481c4ab407385b60b5c0148aa700de2acc212802b05ba271416882b9063e0c5c5af8aaf09a6)) (q (ReplayFast.packedGroup 6 0x33638f82db254503260488ea68163165483f92df051e465c8cf4089a2d60cda03ec4c9056d01de16882b480e720b4410844d0b0a0e6a038d2c7222e1e22037c30d061e0c4c02cd2c501a500d698091db03a900be23e8452805b0b24386402b8a86106442740298252147c8f1870a804f1a2436e401b85b60b5c16e831d138a00a42be802700de0b6c16b8029003623d421d8aa7004e2ab421b8aa9064e10f4559874508620c5c15c831d05a22a9416e89c5005a146c2bb84150af604a4015857110921e5c41880ff0e9a119c06f8ab10882140c28286ed075500ae16d82d70052006c47a8431155615dc18b80708037009c01482d705b60b744e282d1154a0c7415c831700e6006c2b0802b154e10cc216843915522aac5598035224a150c29e853704161e4c55c8aaf15621d6c37586a90fea1ac455a804d154609d402c82e1113500ae18b82b9063a0b7416b82db05a22a94014802700e6006c4e2802d155a146c20a802b00b203fc3c887930eb220c4412863b005e2acc1058077155610ac5548035064e0f0c233846b0782184c33084dd20e617143234077805215dc16b82db062e150c29e85370a8a2ae45578ab114321bac354926b0e722ad4551869504ea4c92017c2b905ba0b6c16b89c5004e2ab428d82d1005201cc18b8aa50056016407f8793104a1e44418831d003600b4217843515562aa42a18537006a0c9c55c8ab1078611ac37586110ce64d72015c31705720c7416e82d705b60b445528029004e01cc00d8577138a01340158071155500ae215842f15522acc01a917b2249006e4e2802d155a146c2bb84150252006c0158ab30e8a0222015c06b138a2ab428d8415087210d45538aa900960c9c01a889d00222d2200dc9c5005a2ab428d857d005603744ab802f0e8a2d0c559801b08722a9a017c57d082a04a444e8571006a1e5c55480ff08660164553804d005e0c32015c9c5155a146c20a8129002e01dc5598745109615c43ad87970f1200ac07f407780d62ab44e28439086a2a9c0038aa900960c9c01a8c5080e70c744e2857d00df028406c8958805b2ab42be855f097612f425f84b3154e2ad44ab8aaf086610ec21c86a9155223d45598ab905ce00b489280a1026500b63c68793116618ec84e92c70d2a170c36d402780520b7416d82d7138a04a41688aa5063a0ae40138ab3087210f421a8aa711ea2aa4016856b098212d42618ab5155e255c34486af0e962e445518a5f01420b841038271214d00b616e82db05ae27140148027156610d4554851d085e2aac21e88f50aee105409482b9062e00b405091250f261e5c3ad806f0ae201c62a1853701b62ae2037c2dd05b60b5c4e28029004e2acc21a8aa9087a23d401a8439154e10543a18313156a01f4344874b003a297a016c2dd05b60b5c4e28029004e2acc21a8aa90a3a10f447a8035085e2aac0258439154e15f420a812905a22a9418e82b9062e00bc016882700de205c192836907820fcc2b88007168101be18b82b905ae0b6c1688aa505ba27140148415004e2acc21e88f5086a2aa401a851d063a15f421c8aa7005e00b42178aab0af604a44b384850d122ad43a185710a2e14dc557844f156100b63cb90fd020201dc015c04d00b1009e014857d082a0b7416d82d7138a04a41688aa5063a1d140138ab10a2a00ac21b8433085623d45538aab0a6e00b45578517096a0cec3cb88490e9a2044050802f06d20dac19285c912ce1a2455a402f802e006c06e8956805b0b6c16b8027156200a4015842b155614dc2198aa7086e23d416e89c50a2a1d1420a8129005a2ad426085c9109e21dc963402d85b60b4416b8aa505ba27140138ab1005a1d340508029005610ac5558537086e23d428a87450afa10542bd8129063a0ae418b868922321aa4243869515720b9ca4390c3219e03344ab402d85b60b5c0138ab1005200ac2158aab0a6e10cc55382dd138a14543a2857d082a04a41688aa5063a0c5c3c690991166211c2608ab522321aa434a9319157100ae16d82d105ae2a9416e89c5004e2ac407385150052105415c8317155200ac29a85370a762abc5558a19086210b447a8aa7006a082c080921b0f2601343ad889100fa006c4ab402b85b60b5c55482d1154a0b744e280271562039c28a87450052105409482b9005a2ad407e8a19005e00ac47a803500de04048638aae80570c5c16b82db05a22a9416e89c5005215dc3a28027156200ac55c80e7025210ec2188aa71556130444086df0e7501be3a28129006a040490d9099009a211c97684c512ad00be28a812901421d3484c8847098a02cc4ab402d85b60b5c554802b15720b4455282dd138a009c55885150e8a00a42be84150af604a418e83170d121aa436e8aaf005a02843a69099108e12d4553837f08ae120a016c57d0af6115c243402b85b60b4416b8aa505ba27140138ab101ce1454014857d0af60c7417386e10a7200ac55a868922321a5439688b7213220f43a684e101421104243402b8a720b6c16882d7154a1b8417382dd138a14543a28029082a04a418e82b9062e00ac050872f117a213c6db84b71dfd00ae29c86e105ce00bc39686950d3609a45514027805215f42bd82dd05b60b5c4e282d1154a00ac55a80270dbe1c443758ab905ce00b4554851d00e22abc22784830022121a017c51d082a) (ReplayFast.packedGroup 6 0x99418982e7046e17f4233858b18e231a488883b5050a1c0c99e83c111461b9c63181a7052a068a233c3b70736206483b905f02820ca40db8e5306be000c5e643278bfa0c4c22c8453046e0b9c1328097064e09942fe848b233a102604b8e54864f116422984a7283e116422984a709161624881916d22860edc1939077027e00240b58c610d4631da173c31302ae09940f285890122025c6968d370cc60b9c1248d21046e119c69985911a62121c26d84f309d213f469d85fd09061164229848b233a34ac253849d1a721b5c15b86c10b5210248818ba9064e0ddc57e44839a6e0c949ab933f1032120c695839d08a64d941f691a4890f34dc192845508ae1164514896726ae2d7c24186010bfa349494b8d3a890745b499f85a908d734ac2538d3888cf055c69682e71a42162c14287ad1106228c0a081a70362349490f81a31a760a54381937316de1a1a173c58b0b1246cc2cb8d331a6244441d285a905ce34aa226c3f70b0d108e0d7933a88431b9434b8682883f19b4331901a882f0fd43aa440b8cda198c81e440986ce05bc09f88610ba90a16400828487f7096443343f7901620041a183f389163c9419543c38eba13f490f82ad008603da1e0d0ef02820cf490543a58bf20ed49d3439186be0efc1c84395a702409a1c8c1b721dd0e261b3816f21d10dae40588010682489c1944347813e39b2189c09f1115099604f809704ca39b213ec09f012e396a132c27d03ca024404b815704ca0c4c2cd836b0bee0e242fb93cf068e36aa1c4d09509fa399a1b5c3130b360daa189c15704fa0b72132c09704fa055c1328e3d0b2a3972132c15704fa07940488097071238f42d1859b1cc62eb472f8d2d04ca425423d84fd08a6399c189829a8713055c13e809707120dac2cd8e3c8713055c13e8091012e34b40ab827d012e0e2484a8e3c8713055c13e80970712114c23d8e3c8713055c13e80971c7a122c27e85ab02ae09f40f280970b46398c5d68deb04ca399c8b685870e0641dc42e880b0d060ae409f436b82ae09f41b4c0971cbd055e27d815708ad0d1e3ae84fd243e0ab4239910d260d0c5633686631fd90c4e38185a923f631f213ec091012e09f413f8595061f004469842a389d206aa13fc0971c8909f604b827d04fe0794048809f012e34bc6948d2b1a6e168c2cd86631a4234cc11b85f9054616a4173cd39094e4d1422b42a3a2da453c83b81b7027e31240b78001175109fe0f28091012e16ac13f8d291a6e168c2cd86631a4234cc11b85f9229e06dc0068c4884ff025c13ec0111c89099604f80970cda198c7238e8f1cde092e23d875c83cb024404b86730b3e0794245824b04ca09f413f82a305ce17e4694912109b613f4725866d061e38ec2d5858720ea202c1de946327760d840008bc2861f17e42538e490b5241d41de800927750c3633686691fdd0b9e0f2824b0546055c13f859f05bb025c71e42b98b9e518a151c27f0b3e408213fc27d04ca092c0f2848b04fe0a8c1da85f904a6024404d80971a3e374c89084a709b6377c1cd881d23d90a8e13f827d04ca092c0f2848b0b42162c048809b012e347c6ea8dcb224213bc27284f91bc219b42fb82b91ba6129c24e90df1bbe31742d4920484ff09f4132824b03ca122c04b815704fe0a8c1ae9463100a417c19584590eba399c15cc66d0bee4672151c27f03ca092c0ab827d04ca024404b829b0b5219a40ab85a11a5a37ac89084fd1cce17dc90282a1801231aa14dce65094e393213fc27d04ca092c0f2848b0122025c1da827f0cda19a4129829b094e34ac1468e5885373a441468d3884a70d741299140851b11f43ae427f8bf2122c8ce827f22210a16410861884ff17e41da85a10b523a242538de91a56448426d839b103241dc82f87bd06522f142e38001027a06dc634427d8b263c0a13ac5af0b0d0996339809716f2092c0f285990b3e19cc048809b012e09942538d332762390c741912108fa055c3ae85a90cd2136c72f8e850bfa41d41db8267801231c2132c5990136025c6ec859f0b32025c721824b0122167c2cc81e50916099404b8e5304961d740f281570b32025c72f81e50916025c13385991d09099e336937084cb116423e8d8f0546366a0abc58b09f6055a125c599013e025c7358091013e025c1258d2e84a743cca31424b813e025c132824b0b42167c04f80971bda38fc0db83bf10e6000c5e4424b8ce6027c04b93c483cb19cc04f809703ca4f1404b809f03ca16846f68097013e07942cf8e3f03ca092c04b809f04a6099c0018bc910e60efc1324267812e027c0f285a11bda025c04f81e504a606dc04b809f03ca092c132c00918d9094e2cc8e6a849707940fac091013e025c69741e58b32167c048809b08ae114c01784db08b2092c0f281f51a82353c93d93e71a89092e01785990122026c04b8d3308ae00bc2cf85f7049613ec694845308b2115c26d802f20ca34b2125c02f1a3d07d626d8ef309f636549f38daa83cb35247798dbc83af115c0abcaf908a905561de918882670c1c3f041218a7e253a08bc2830569040e0eb949703a10406138814d04bd03f6095851b015a1dea07acad9003a17349d740e98a8e0154a0140e7a13a1f2c0f240e1a6420154177879881bb106c65540db88364c8482883fa81b30bac2a2811881a70acc12582f70341))) (q (q (ReplayFast.packedGroup 6 0x1a123ffc5730a464fd23fdc0c701c11fd61828b6081eb09c40a680f480eb180c387821922520ad437e86f90e6e1cd427680750afa192c36d407580ea19623f8c6030e1e1be432185230a9e03bc281438789aa0e1a3f7c64325de1cdca4047e7813e38aa3f2c6970fca29140278ae08fcb01440298a228d2f247434b89068fc321d446488c300aa2312060c9371262031c060892c8f97026469a40e993ee282c4d989cf13c20bb40744793811e37423c8c0110026091a3c5c60323dd1e1e30185990f0e163a3c4d42b0cb11e1e30185990e1e18dc34685d70f121bf437c86a70f0d1e263c9864705961664387868d0c0618dc2eb90b705161e243c886428f1310d4301878b00221e223cac0ad0dc11e4e85b86470b321c3c34686030c6e1e4c16585d70516091c00987948f3f10640144799946628c451b87978a7a10643a080288f2b148c21a860300160f8c27f878a8f270a2c30185990c864bbc17d82cb056a19342c787918d4e1b6c2ba93f48d3709c434d478d8a361464501478b8cb20c6c32982ae8f13148c27f800907c51e1e30192a924951e0e353858e8ef716ec253834c8ebf179427982b68eb30d7c99a426384c6098415a47558c1213e41d341b5986a06d467646e98dd246423a8c09f1c091d362d8905a8e97078c3a891868e8716fc0ae473f8012002c123473989f60ea420183fd08aa115c21084c70a560ada398c71d01361ca604b8dda8e3b38cc38dc0951d511c5e387910e8e2b325c04c8c648e23313c0468c648e1b018c9bf80648dd706dc8994681836225da139c30324d1097e0b4816f1ac106e634f82ed04e6030434081b904bd1a0634f8680815f02bc13c84690f06033a372c427108d1b8605f80c114691b764ed89f90d3e27fa364c2f514591b1e71780951d491b0e04b8d1e8d830bbc07446b3957a349a357c6af15860d9c1af8ef48d63080400c905c8d5f2f8c778816d1dad1aa65da8ac517550bc639f82f10fdd1a6e39f886889b314f429f8a888523136414886da85d3298417682e914d51a6634c949312291a6600e801912f51a5e49388e91196243417880bd01d11a2e8e38faa8d13198c11b92248d0f025c7bd445b9afe361c22d8d788d0b02b429c46839aae36bc11b8d7e8d030bb439840e7829a039a32dc6ef255d0bce179872c85ab0b54a2b421f887a087a255c5770afa12aa32bc3c5056d191e2cc9420843b16b40b582e683071b2c2c5858d25ee17bc10e81828c87180ca28463f89de15dc2b99157075218ae30283ea8c4b16bc90845eb87fa52d223fd2e508fe0ffc8d845e786ba4c6a195c32b21e6495a2f2c45708aa178625185df88e60ada2eec58321ed173e2c586908b971624348438fa212163c2dd838e8b930ffc1d545598ab2017c9b345c78b3e11e419983368b8b13ec0eb45a58aaa499a2d0d1c10659044e167811280bb10c402e45858b6a164c967420f8b7a510c10782b48ae3197c9ea456b8b7a525a2b3c09f181115960468db48ac302745c6455f8b76129c2abc45708a60d5497a854b0a424b0c15b45478fca0a7a29cc2730182033a29ac2cb26d514762a5842b056d145e2db85ef27fa17aa286c3710b6e129c1a945058b2e42c2280c5b527fd03ae32e80ea84eb197413a434187ea0d02271c45508a6139424f82b689bb03e407982cf2525135e27d833289a70efc941405d80ba4da2266c1af12ed1316140874924ca49745b044c38b7e057a260c25922b112f61b09173224d12de90f940d23b512a624a91f5044e423a24cc22b044e0b9a24ac16b0783450c8b6904120ee0f040a84493876e42b2247c09f1bad12363d38a1c890f19b49094483a3a2008a1fdc3fb06ba2db21fdcbdb1d710f06110813e872308dc1c84389877e452a173d0eb027d079604b809b1bb6079404b831302ae398215cc3bf036e479a0f2c09703ca37cc00782e684cf0d9c1fd42658cd2198c746425388ae114c26d845927cd07960f2809704a6198c743425383ca025c74382e7062609940f28097046e099c22a845708b2122c1e080090906121c3fd88030ffe201c3d7886b027e1a1415c83b704a639441c480031789094e1298e76857331bc15c8c68890f0cac19683b72865120e2c8809704ca0c4c11b826708aa1164233832d10061ebc0a0848718e50f0622a847108b206ac22b85890946129c15b8009078216441ba8467065a43fc3ff816310d61a1435f88b50be1119e1da9412884303cc93380f6878304dc19285a507820edc19687ff10d6120c8bc8e88878331bc63b90ed064f000c5ce4267846e0b9c1898265012e136c27e832727ce10842fe9063076e0f04133800918de4d5c40c916d073a16b42d483ed18c252a463b42678b22099a1e0c26509b60c9c04b831305ce08dc27e93e7084217f483183b708ce12342c88009078112360048c6e88cf099426d8327012e0c4c11b84fd27ce10842fe933f1ca910860ab8e850b2239f49ab941110324cfc8b6839d1cb216b42d483ed1c2252a47484327862613f411b82e704ca025c004832718f20edc27e84210b2239f41c4800317a5108627e84db1d0a17e4246432786260b9c22c800908a6136c11b8265012e17f41938467094e120c2468c7118ee444414287031106228c210448d876e0e6c40c90770282121e0db8e7e8907164473b4467812e39dc2c883c1812e) (ReplayFast.packedGroup 6 0x276434f89ee81a3191c2cc870f0d1a0a2c3c386030c6a011c9f686db0af215d437c864301da034416982b5055207443c88245102249ec080c101012e02548be8ea2820315842478dce81db190c38786030df2191c3c382d30b321a3414584ff22521e440e5881081bb03b408840d187aa432a023c70f0c06166431a83b10c8e1e1c169868d05161a5495b86cd059a037415a87350df2190c15582a90a6a312c17c84db0a4614740888143008e140c3fb83d9056e1dec3c881d1020610dc12286ab246200c4185853f1a6a1f8404a8aff07f63502023c6470b321c3c346828b0f0e180c31a86cd059a037416982b50e6a1be4154804701a1039e2598825114a22cc3b487dd106e1cb410580e7024e031c08c8805093604041f88ae681cf1d044da8a5b01ce292a105c741160e278c0738b12808f0b4c9188245008e074207ac20b01e90bce412887f115a27cc4e588df135e27a43ad80550402109c03c420585a60a2c15a82df0ce60bcc1028a4d16662cc458489f9024e1d04016820904e20b2488042f385e609c41c3872d13fe2bbc59c8b37059204043ef81291b310e1e45b88b9114e1f7c08089c90e162bb2179cb0f146a2b543608b02840b0b4c14582b505be19cc91880a1048a07440198041040a276c43f8b0c840b031c13888e9135a2944527820b10d906160c28a8b14e2284406380fc830b051c39688b7117a229c3d08825152a29d450a949f150e031c06c4147952e2a745448a9b138612cc3a080e7883600a2068c6470b321c3c346878705a60a2c30186350d9a0b3406e82b50e6a190c37c82ab0a9214cc2bb92b702860444291851d05f2312c29a82df0d2a184433986df01ce034407e80e90e5a2a5c4aa8a9d15122a6c25c812b070d03a645b88b9114e1e144128a9501d2254c3428a7481fb2a445088a650d822a02068c6950dbe051c09580d1002e007c00c838f141a245c489891b1232081434b40d184f603f40c280d10f0222cc3968a39263e289a0c2c4b9097e293207ec27b01fa061417988b90f0a034425c84bf1651061613d8b2d15ce2c1c25c931e81fb09ec0c280fd00aa04643ce87850fbe034408084b9097e2c2207ec9d115ee2bbc57a8741097e106c07e418585e61b0445c878501a212e425f8ae8828f051c496892f12661b0449e41478902051c4ae89930d82251a0a3c1290a36051c1ee818509662664360895e890304a44c4898b12b625ac16482010d350f7620d899f0d8225820c2c805219a26820a3c6a71291039e32385990e1e1a343c382d30516180c31a86cd059a037415a87350c8613c437c82ab0a921af42dd85330aee312c08885230a3a0be429a82a905be4adc34a86110ce61b7c0608129028e12040208087002e42d41f1804d127e0c9405e818501ce0f74353c94d12962514102c41b0429039e4cc899512de257c10280e687bb031c259896b12ea25c41c3c41b100906164b6898d018e251a05ec27b105e1b8452680bd1611051e3c3864705a61664387868d05160ad430186f905f214d432185230a3a312c15486a70fc2051c0e8818507ba24fc1c3803115fe1abc00f8ac7184d1a9e32385990e1e1a3414586030df2312c3c382d3056a0be415581110c86136c29a82a9076214fc122800903a114fe0338295034e07341858cd520d63332166c3c707a20adc27a87330c8503763c381bd06361664387868d0d9a180c31a80dd07b60f5c15b87330df2190c27b82cc8617019c3568ce70fc21f9435380ad061614fa356c06701820c4467480fb18851aa606086a9130a28ec4a246a98f2a02b459446a78fc21f94056804f9356236c02789c68a7f269402888d686231f8405687e486171f843f2805500a602b4469425f8d52097c56840dd8b321c3c346860301ba1e0c37c42158966201206ec5990c06163c18580dd0f0e085410681c903961664387868d0d9a1a5430186350c8e0b4c14586110ce61b7c35385bb0d5a1aac3218387102a13b4076851d01be0f8c123841501420c445998b25167a1e3425d90cc8623049c43d89bf13d227cc4ee89f91402272c5028271097615141758704861703743c381cb0b321c3c34686cd0c0618d430886df0f161a9c2dd86ab0c860e1c40a84ed01de03b428e83e314a6291c4d78a57147e295452684150e8a150c090c4bb005103762cc870f0d1a180c40a87830c8e1e1c16985990e1e1a3414581c9048e02843ae80df042e085410681ff0d9a180c95b86950c6a184433986df0c861fc427684f701da0adc28e87f7082a4ca440b84b3061603743f9853f05da048445b88bb114e20ac4128a43144a292447580530621037625981270a82031c4028b0114ea2c1456b8b11121e0cec02785cd01b90c2e259830b0a7e049c2a08805160a2b5c3608b148a7f1e644d4430b86161fcc17681210a7e12cc45b88b9114e20e424d882514860cec52448258a321c1a3f9ca5d10f626d2185c4b3024e15041758805022a03a43b4851b1ab60c2c3f94817902e150441280c705d604543ce87a10fbe22f40908a9102022bba412c9db10f62c3240bc9ad10f62942402c7410a32201240ac787102706f418d82cc902315e42be83e28d7b0a2c15a853505f6190c35e86db0af2514a1c3c38708665192407c5230a0615dc1f141cd85a607341234805908e229c38346e5825a12d437246858966)) (q (ReplayFast.packedGroup 6 0x184433986df013a00441f18033039e21fc16f81c91856040e36e88250a320bcc45688a7020618ec56c86e511c10726339887f00ce3aac060869919ce0bcc07387e1003e040a04ec7870e1e180c2cc8635028e0374023943d04da1a3436882b709ea13dc3d280db0c8e0a2c16981190082021c038858f0b72034408880590c2219cc0e69233101e004c08f80c11b5a027443d41478e1e180c2cc86350d1a011c368943d04da036c323828b0f0e0b4c08c8041056e021c038858f0b72034408880590c2219cc32187ef0e6e072c0e481bd042e0f8c003801105aa051a10bc70f0c06166431a868d008e1b44a1e826d01b6191c3c382d32921051e919811f0182025443d411f9a462aec69040ed8a26209401689fa805304a43a08029042a12d458f40878e8e153c3214041886e085c0208087056e0ad408f806880e3191c2cc870f0d1a0a2c3c381190c06011ca1e858f0b7203442ec86350da209b406d811100b218440908071056e14cc07640718c221c3c30185990c6a1a3402386d1287a09b406d86470f0e044402c858f0bb20a2c2dc80d1023204844b285c3082a15dc1e393f502661bcc033805316762bcc5888a59167e031c34f86c080a708240c2864910ee1fa40a38053052201c467a824502d233ba090cb1b160a2b9448f80f5165d03b602385990e1e1a34301858f0bb218d4368943d04da036c08880590b8603b4593892b16762cd457984bb0832007410380530ac61dfc03d40ed8e1e191c30185990d1a0a2c023943d0b1e16e406885d912ca18d4368826d01b6044402c85c30c22082420d812110ee1fa40c280ed295600440998063028e0a460298cda830b246c494890f12160cec0a68f2a81db082409088770fd221bc414841b01da051e5768af115be12cc00e856281db106c02983f90a160e4c076412d8dfa153437c412188361922088c6030b32176c2c740db8856147486b864280b31664387868d008e1b44a1e860300b22594a5b80bfa696190a02cc0470b321c3c346860300b217642c74059817e1c3c32386030b321a341458047287a4ae406885c30c6a1e1c30886730dbe04cc02c8415086e04843fa812701b62a0c5098a7b15162a542a2811081b7036c29e8541141d036e0968215150e2a6453f8a69293e0cec06d412d94e228445328a810ff62a32093c127025a2392090c059082a0a44023859902661c3c32386030d1a0a2ca1e92b901a2170c31a87870c2219cc36f86f90232037417482af09b206141558741028e1a7c4db8a6d024229c20a3c14715210abe5418a9714f62a2c54a8a930612150c088c4bb1009016602385990bda04cc02c82910e1e180c31a943d04da191c346828b257203442db86d10b861e1c30886730dbe0adc299854d09ee1be4088811905d206141f180330082073403380a1055e2a0c5098a6715264acc04b80e0855f0aac43f89c30d3e26da155ca9d0d3e29d202cc70f0c8e180c2cc868d0516011ca1e92b901a218d43c380070022283402c4291808e1664099870f0c0618d4a1e826d0c8e1a3414592b901a21e1c32192ef27ea0bec2bb87ef039e085c1f1800700220166919893f00b109b630187fe8267011c38786030b3218d43a384530fe103461368e4e80b3166438786030c6a1e1c34686470516184436f80d10df2190c06e811900b2019c673411985ee2d8202cc67300b103b601983e281a31c3c2cc86470d1a0a2c3c387f500ce180c31a86110ce61b7c16a805919cd02fe02385990e1e1a3436886030c6a191c3c382d3078e0f449d282b709ea190c97790a30e6e0aba02cc7e1242e12e415540478e1e180c2cc86350c8e1e1c169868d0516184433986df008e1b6c14893ed28da15f425880d10fea03b408c83d524f64e9408880bf00b204cc15542ef97722e7407d8ba882670c8c95390b480b304440b1803100b204cc095801f060e0bbc1f883dd0a7a1064402806f12550f764fa83dd165d01be095853d100a281c579851b015a014c03743f194022cec1eec85127661c2a177c92313fa2cd45988b2b084e1d041774307803e17342b38c208267058c018820b084e04cc49a898f132226344c1874505df14f40144133884e04b4099899d132a0f744c34133803a1734610809d17b901660888059041625ec4c0897d12fe25e409683f0817f085c04382b5060e01a202cc12b022212040998055163e245458e8b1716422b6c51e87450a3e016202ac51b015a015448c8b23164e2c6456e8a410e82016617780bf1e0101563a28059120a244c473841b05de015448b812b0a7a02fc8834059841209ec00c8a2108520162240c8d913d627944f489ed13ce0fc621483dd8a7a08521cfc981015a2c82155c3dd073e23b453f8a7b14fa29e428f82aa873f0fc41cf84270e8200b401488ad0c761914549853d15090fc647888ef0f2e23ca1eec9bb137223544de89bf138214f420c812d10090e7e5478a95150e2a6428d82aa871f02b4490891d124a245429e879e870f23840568922859b1c2c0568b34855714f4871420b919a230446488c70f2e2342076c5990e1e011c323868d05161b6c301863501da1bf41cf81198c8e1e1c16985990e1e1a3414587910e7e2042076c0d10b321c3c34686470516011c36d857527e5034632385990e1e1a3414587870c0618d402386db0df203b440980d08207) (ReplayFast.packedGroup 6 0x7dc108913903f501561248054809301245f340bf812a37f205ed4410bd102d60da81af03623102056c09f1ecd028e0d781b719f102761fa9012810f49d421c863880eb44dc31e4071899210ec15b406f8c0241c2033c45b08be11947be4059812e34d202ac187052500b60168f9522463b7a029c7cb1b59014613e8fa0809f240c0d781b118ad012661281b117f1011e12c8e888083026c6e6402d805a08d411b8d9e805b3be46aa402b8f4a115a00fd0211f05006638785990c061a343c380190432007c2c785d725d5007e3238787003208642cc870f0d1a0a2c16982b5008e14d417c802b003e10f43c585d70cb100ae3c385990e1e1a3400c82190bc64a2200fc70f0c06191c3c382d30b321a34145801904320ad4015801f0092011c17d864305520b7c03a86110ce61b7c32c80410af610542bb8695256e050c093858f0d5600b49b69231127e03f4074872b152e2a7426c82148093191c3c382d30b321c3c346828b0032086415a804705f6190c2eb86f4808f180c2cc870f0df21cd402085d70b1d010632c857d0db500ae18282f70df100a6698816d1a45007e0338787003218c42cc83370c8e0b4c387868d0516086415a80750c0619cc2c785d70cb215ec2bb857d0db61a5495b87350b761aac37c86430552136c01681cd26da48c40158029061634d400f853f19aa30c41db8cd0803f058c01887e1012a2bfc00f83fb17b100a60b1803100ce1d5402087e10fca00a4023816d1c15011e0518ba880531f84014831115fe007c550835d01790106678816d174d00b6169824508a607448db85028057019c0b180311cee309c00f87e11a2d007e00f8afe8053030405a936c80331664387868d0c06011ca1e86d112ca006409684af0e1e191c30185990d1a0a2c023943d0b1e16e4068863504da1b4400c812d056e0f1c37e84150df20e3418d82df0f0e0b4c06d87f500820f643a385d912ca044402c85c30c221b7c0149231048a114c07381d08053019c33982d5005204ac13d802b005a04840818133015a0154029801f125601bc59d402d8e820b2438588ad116218ec815809d0402081c484402b818201c2014c7e1005600a41038051115a20940168934805704844a6899d12ea265c4b180c70a8a0382014c20b119a12cc46540198e1e191c30185990d1a0a2c023943d0b1e16e406885d912ca18d4368826d01b61e1c08880590b860b4c30886730dbe0464020804f0142012405f80190e8e0bec379873d056a14cc0ff9231006200ac01487e1010e18ec028809d119d021e456883f01da266c081893b129a265c287844301c61382028c75b0c7601ec04e801d12fd00a6015812b0052021c028812101da22b431d809d07ba2caa028cbf100a2027407a814d01b1014643b88710efa229c03d86b101da01445124087870e027443888a701da0614090402b8ade15b42b4808704160e3c014802b11b9021e2138429083a2c6200cc0bf0c8e1664387868d05161e1c02780a1039a180c31a804905a6011c368943d04da036c08c80410b1e16e406885d9022201642e186110ce61b7c32192310062006420a8569056e021c27b84f500ce0f8c192830b01ba1f841058ce7083a1aa206ec56f014200a401586dd017a0bba015c56f015a1204212841907b900a634c801f015a120200cc0a100920a2c08c82d30c221b7c0148209013a00ac43c8871009a1efc45380dd0fc209ec123813702e61a6400f8019104a246a014c029040e08041c388c481bb153c17c80ef024500a607a802901b303744e6402984e205340148a01141206e449c402981b222ac3d981710d3202b44ca899d130e14f401440f592e22c2c05689de817f1664387868d0c06011c368943d12ca051c05f40dd95d602b44b040d9859a00b44ce402b8e8a037404e812910ee21c4453802d0242040c1cf8133015a146c01589a080e301c406c89ed11c6281c4e780f513c1051e2a993f2809f011c387943d0c06013c0a386430aa64fd20a3c04f0b321c3c3468603008e1b44a1e8965269504ce25f84bb1301040e5908b35161a249407a8aec81bb1924437887710e222cc3be88a70206209406e81208207237434c807a81bb282c4f082ed0a861cba06cc707104a15744fe89f1139203844d64071914a22b43b4863b00e20276104864880e327d44ef89b111c2014406c404f8b321c3c346864705161e1c16986030c6a011c368943d04da036c08c80410b1e16e406885c30c2219cc36f8071013a10542bb83c727ea1bcc06e804f02061b7441288ad0c76432c89481ff0c9228244ef869f1401040e38786030b3218d434680470da250f413680db0c8e0a2c3c382d30232010404e83c70aee4fd403886110ce6040a027c70f0c06166431a868d008e1b44a1e826d01b6191c145878705a6010409993f512ca1844339804f020721ec06f90ca81cf476c281404fa002019c80b8d1b07ea013a04ec5990e1e1a34323828b0f0e0b4c3018635008e1b44a1e826d01b6046402080710b1e16e406885d90222016430886730dbe0adc2998087028e153427a80dd013a001c01883e30066071c0e781cb05be040c10280e705e5040e43f8741020502763c3870f0c06166431a814701ba011ca1e826d0d1a1b4415b84f50a9a021c299864705160b4c06d8119008201c43a0858f0b7203442ec811100b2))))) (q (q (q (ReplayFast.packedGroup 6 0x129c1049314883306c418843f1876a177c400882120b20ca491f87c508c2118c20c8537171d0c461da85f907e2116418890f10e0208c496b46278b26442423e91210dda50f22e3c0911a8d12e60b19444885711e42e391d7066e1524a38436fa3220dc42ca86270c960dbc0158336824f0dc42ca8479097246e40938336849b10ac12645d18ba2475a31ec59b215118ee1db87088c6b0a64824419f852a069c0cf40af815e008a319c29922a518c61db91408c57025c6e6461783624122308c6691d5d17ce0468dda8bd71ebc15e45e9876e440a1a9d3e30f590d461a883528bc7060c13745df8bf2038a2edc1691715060e84582bc81d316d436591130306523c18c8283051203a435b92d70dd21cea280c30b22261bc4280433b867644bc1c645d98b5e19a49b740e78196039a2ebd1710281174625384a3093a167c23c84f508560ada2e6d38f22b1154e33a85d486a3154c1a8457f89ce2daa2b7c5fb231915b6227937c8acf025c710456384b2095c73240dd8a9203722b0c08d1c6901f62a4807c8abb4ed407c455b812e2efa1efcabd07be1aca2a9c49d27b1153678880971c01152e0488d3c853b06c40d78c9a852f0a7414b8f6f1d390a5e14c82971d8d0a767a38fc3053a3a9a1b6c377056d097e1b683fd04bd150631e85410be5151ea59947a8a8b0c7c0fd44e389c613bc22a4543885e46c22a0c59124a5142e2cf847923ae15fc19b412b8b36181409581890a1618e229cc37f066d09ee1ff827a8a170b6c99143a786de0e9a12fc3ab0b1a0d42055c0ab04bd123e27d850b07510d3627285d0805711cc2f0802b0ebe46ac1a6436f88da0dbc4d38336874f14e42f583a70416100c24745398872114c29c836d0a82115a29cc58d06a50a2e10d86db063a0a2c94d421b8b9614e43464025843610dc01f8025011510a614a874908511506236820a8a7f0f9c2c6944a8a730b5c391453388f21142087c52f021d149e26385de8873149c24e83fd0bc210e2293c4a3093a12ac1d3858d2376128c24e84ab04160ea21d3c5eb04160e9a28fc3750a3b082c15b8519a26a0ea2289c2b726a2138a285c4050e7101c6386807106a1140e7318e5f0e06399a27ac59f27de149498744f1a022402c381900e89bf06c43a5442b86da0cdc21591ba89b3402c77d81b7196d133e37f814723b912f62db83710b2a02f225cc3710b8d12d623c87910d2112ce0ea9301265512c6386808b223a0c6c68644ad8b6e470a255c3cb0cad126e2db90ae892b16442db864b233101d60218074891f174415b442d866e10b41d54487906a03fa1ccd2bb0a460f9a172c47900310b362329316857b208c16641158c02078c5f6825b29321dcc15e87b905ca20848ad83990a76144408a87a30f36027c2a341ff8b7e114c0ff845686f316dc97a837906a5120e2de9315094e07fc229448189f64d2222fc4eb075d110e04a8e4a84c719bc131443d812e31b221dd14d252110e622a820b89de082a1e8c3d1078e0ada214cf5908520a7414c8e9e885342ec74c4427812a3ac2212c25d211110760478eb48837024c6c14415980e02d604c8bc0814702d461b80a319d50de61bc82b685eb0bf417a831b062e51bc0ce417582ea05dc15a440b835e1ebc77144078b7e0fee93191ea87f306bc1db801d09990fc6091939f28790f8e1688692803b1f1c3e0876d100241dc01b8329003a04f21eec5f9197504a6094941b0bee40620f8c1e903e22d8462581a2847732042d88cc4839b41f442c40c38c02073442f9143049e030c3bb86a324fe0d5c11d43d990a641dc2d4836702de3a4c95e439f8cca17f442f438f82d616b40f1907a871b07441c3d17123010cee2d5816f06c2493c8c040bb8176008a197c1e519390b0e845888883730b0c0dc43238122315a188c5f920b20ed4823430b88ae16d410443098bfe0a4a183c5ff04b20a64a4c4301a3ae4c3c17dc48b09b639d2179c6690b5e45b2177c4ff01f10bb61af915e85d317f481842e78f5a1ee494c42e3876e4f5c5be42df8b664e1216ac16303ba1d0a169c1e5278d0b364018618859306dca2d407785ee01da098c52702620cbc31583ae855f15f42bb84ad09550aae16d863326010a4e2d8907d04b50a4697883ad07a20ada13dc407056d09de1b7849d06a5006e00d871e84db09b413b8acb0cfe2b4a13bc67d0cf62b32136cab7156a19e455642638cc219ac7e6424582c24e4c9c4831b04d108ee9e683508427084c32a42198b22164c9af42178f5e50d210ac2590b620812108d2a70e75083e06981a28417139415b42098d96140435d83012639081e11b81d0840b05a4173420183d6098c10741ff8a424b0ca5c41d182de04fa0e7c5250e49073632e8b6880cf19cc03341cb8bf241ba057c4bf015d07262ff8486837316ac25e41b58b5a12520c2c6630c2d05ce5608ac882e315dc8a4414d8bf64f920a1c66b09bd04ce25c8538825b19a4205402789a2009a095c59b295504a61c994a2824f152ca3a41238b264c9a090c2d10cb504662678a728223149492141038b7249da07ec55b284903d62fd90c881db1b2c2c9868d05ae4c9a074c6bb0aa61ada073c36102da120c8c040e383621eb43e3813d0282065491b8277040208dc11d82e30fd50386255946881bb132c15b40db886e447206cc5ad243103460db91ac818f) (q (ReplayFast.packedGroup 6 0x61601387310296025c6348c6d1de61d7414684a70936116463a8c7104760612106c1f703c6009c36e87310dbe06bc04f8097041a18044bb87c30f8e1f043b890410eda20044109077289204d411983f516e221648ad8057077609543d142339c7e3bcc71d84a71c91083601380970e1639820fbc0270e6207dc10683c3012e027c636420d812e318a0fbc073004e1c2c398809f012e07dc106814b0e62073c736420d804e1cc41068e15076e386c3ae828d08b20cb440187af1c3a2214711420d9c2a009c39883b7041a16cc70d8ef30eba122c22c87f9115d0836398814b1eba386c779875d051a129c24d84591c46502c0c28e1e83ef025c70c814b039e09f2039c02700e6025c6244073804e1c2c36e807303c6027c04b8d2d099a1f1c3e0876d1002208483b8d29026b06bc1db94a7028200e419683290a1e08dc11980ff097620d42344073804e1cc403980971a4a12dc6984073804e1cc40a5809f03ca025c0398d71026a073e27e8776826b1cc4156860b029612cc39891db243e069c15681dd0c1644246d892e104b21a0c09a40739a4a34ac2db90b280df25049f884f726cd009e68280270e6201bc039949509be0a747188009038702346c141979aca02347094073896e3d22037c06f004e1c2c398814b1f3a073c7d484fd0eba01cc3bb8f4480e711647d981e30dda1d6c40090591efe11e423d88fc804f34140e1806f0e161cc40398fb5096e3ed42d6816b0c06052c0fb942728b247d496d907b0f721ec43da81a7104241dc826813f041a3d240cb829505823f1433b91f30cea0bac37e8027295a1adc4a08d7e804f4acc0fe8a6315c22b8c147802685d713f47d542c1a5de44b485b420da8b247d43da904d0f6241dc2d6942702d641ec10686a9032e0a541608fc50cba47cc7d78ca1269a3622160c6030e1e4bbc85b87170df210d43c4420d9e863d3427e8ef30cba190c7a5407383861cc40e784b70b5a05aca13945920f647d496d86610f72069c2238449089601cc1d890b71f89073e03780991c5d070e037870b0e6233fc7ce84b71e821aa464a814d9c560024062c08d1af901be3b487550e161b74398814b03860ce4959806f0c160ab48ed921f09661ddc10684fd03f60c0c9f880c5199e3402062c4fd09b616cc7d5841b0bf2421c2248e7480df34142d986df28b205347a48fbd0d7a06c416087c317da01bc1dc88070ee222bc02b80c505d505367a4814d1f79070e3b48731029615bc30582ad23b6487c2598777041a070c27e81fb06060c149f881cf172a3e320e7c5b7095a073c37c456f9a0a1d543b4870b0e62471c2b78f93295a3eaa2b7d4590ade178c3bd802b1f551dee7de86bd03621f043ab9077235a1dec60382bd18011dee35e87c70b6e076400083ed27c6483c64845e39e863d1c7a6802b1e7a178c709456f9f223cfc7cb856f1c511da63aa87311a0a1da48e3877b0b6a42ba3bdc5b302963eac7e384fd1de61ddc2458643284e22bc7e28275901609d23bbc2ad23b6515490f4643a5de051c32147738b623f1a3b4c5910c0625947c9475ba10a1a023aac70b1f4115be3aa91a6829b078c2d9856f029a11248aa4755a0861af23a5c70b01323982328c0931af916ee793934e894302446694253987e4f04619424d8bf2094a015c5b7093616542868371049a11e423680b1005619448e691b886e7128425385bb06e51d1e04b8e188e8b0edc64e4253876a41a424582528e8738cc3a68fc68e7f0edc9b044a1a62a129c250917508a51cf60478d7a8e73023c04a8d2c8e6f025c5e34735812e31aa399c5f910bd1cbe2da92d08e5b166c19b472b8b2a0cda376c1e30f721f1c376463d8b7618f223bc5f908ed1c96945928525211c8e04b8bc88e174724398870b274a4f4c27f924511151c2e9e984ff274a49147d54707812e386a382c5fb10bd0aae9e991db0556487a37fc0991c250aae1558bee8deb16ec09744b3a656068c10681fb062e12ca379c35f06d51bc62db812e8ddf05a43e491ac8ddb47d40a68fb28dd30044692456f836215ba372c35f06d60b9a370c5b3272d1b7606f87308d9b116422a46c18b6216b481746bd83c6053226fc5ad02d617ec26f46bb8c124c441ea91b722d247940e386ef0a8106ce2fd81b2807f00fc38646b79f52325c68086a91e851ace21b870c8d6313e43588609075e4bc41a5840327bd1ac624e939a8d5f025471446ad812e385a354c1af29291a9e75b866d1d3d1a8e0ee81588c233ab4308866d1da51a7e3008587101645b442990770ec205bc1b09131004245bc1a093788d3748d4107454b8a963a5a149c66904b20a4a175c2eb0f45104e32e85e885074bfc8b281ef0506091413482ff08260bd205dc76510160d840b780bb23011a660468d3e824f049c2e84387870e449a34bc4cb0d191a5604b85f30022347a342c1eb238919fe0c0810326be0df40ec859328ee17b233ed2632165154e0b787ad10ca154c0e844e789ce06aa33dc5af1d7919e62fe82990cf2093c11787cd0f9e41dc826813f170247e233cc5fd02be49fc0b181dd027e42048fc465b8302513a32bc2b706ea0d42325d20322c6202422c881d17d1081e86e82068c9317cc69f46478af6141a322c757275103a6003837101d1188e761866d1d49177e0db86230279118e1af92ca88c33b3432f8ec88413) (ReplayFast.packedGroup 6 0x52b4146848b1e9a1edc7a544138d1610f479f4303a392009c3858fa91f1e3e741818d81001232642228f450c021cc4a56824b051a3ee47bf8fb70b62104a222c02723923ea421ec3c30e61106e0b5835d0b761e3a1aac08f1b010b7e2fc8fe285b33264116c0011811085665b8001183907d611f8b4f169a42fa03cc22d180900d63008f54804f009c398807903ea000c90f81a723b607741e182d90dde308a013c0270e6201e40fa83c305b23fdc2db94a5243e002410a803485b3027c0fa873100f2487c0d391db03ba000c20d80270e6201e40fa921f23b63e4c2db8009042a529498042158b6e487c8ed82ad0c16079c16c805f01ee04ec1aa84ed042907d616f873100f20f0c0fa40b5813e02d220dc6ef18190eee0498faa80cf116c033845d1f590b7e39880790786094a113c6511f3508561ba807c80f31cc4013870b00f23bcc3ae848b08b2131c1dd800304960a3410a82df083610f411390f904fd089e1258003044e025c5e142278142110406f8227012e000c0048b9c887b156c87c80971c29106e3ae8ef3098e139c1e0828d0496000c06f86ad0832106c04b8e3a8837025c0b4860108821b7c72b8b5916ae0fc472982030b4e42ba20cc09717890b7e01380790e623bcc3ae8459098e0eec001824b09ce0f042458f93181a43e47c1421589ce0f0424582df042a1cdc87c8fd8842b3fcc11b821485bf3dec16f8c04878316dc2518656842b025c10a43bb861e016604880588773024404b8d2a871f02345e0430f86063612182c08d1c4d0c0e0468e3285c735ec14dc08d1c5108565e3821505350b7e87c8f8a8527025c0488d2c851f02446cb427d818a38aa11dc0970122349203cc07900220952101c499078102d60488da480f30a3c12a80b5047601e404f829280f305a4050873101be009c026870b04fa027c383860105c61a842d9835f044e1234403876320820b7c3ac802300424c0c90a83ef0266080c3bc807885c705a42db8009087a0b0630082e28477027c39140b5816a460c7ee40b584aa0a3c7d580b50e960b042d986ff0c0208ec1db82eb80123272160c1690dfe180416085a70b62026418182eb235a1eb47c9800927c61c241db8c9a8607180430185911c52002488482e319410b0630082c1013208ec1da8e3085d7002414e42c18c06164404c89651c510a4e04b8e3e851f000c12a42278b66089c09a40ad815a1bfc7a14255a2fe32f2129d17f1afe0234716423b888a111c225906284670004627422d80023252115d04120ee4a62106c0110e7107de64a91f11f45051e2db857f1ac60d4208ac0951ca503a637b81470df901ce2fc8ffa80df000c602402780e601bc013809701220044665407380de009c38586dd0dbe01cc0748115012e024410640e9804e1cc407481f7012e159c1e184b71cd1073e0488d6a81d301cc03780270e62165404f8097012203a40e785b521661ba20e7c14b1ce200440e78d7481d3052c0748011039e35c2074c0e903ba476c7b340e984b221643d890771c36487c0d391ad000e00445d9407380de009c385873100e603a410e822b012e024418994ad002234e2115c669012e02441068601071e0c3a106c0111a5903a60f1870b0296027c10e802b041a08ac04b8e710c7a03a47358e6f046e1d6a115c02b200d083604b820d1cb5087604880111b390836300829280e701bc013873100e607dc10680a3812e0244374407380de009c3858731013e1654039802b0b6e42cc383407380e60f0c3504073802202446b4406f804e01bc051807304661c2c013806f19c21b74398821d013e02443988d15020a336a10ec09f043a19a43318227187a311c622828d1862094c2da8419215e3102113c1af045a089c910421d813e16cc0488135188501ce0378073004e028e04b8cde80e707dc119870b0e62009c0378ce10c0201cc051823b043a0414189421d845608b4113821d293a30fa11dc097036a3392051c4a104aa180404881b519b101ce0fb8731004e01bc039809126b604149aa407383ee08cc3858731004e01bc670818d047601cc2db82eb0cd242bc051828f076e025c11382c085d7025c61980970c0206bc1db82c1044a29dc0ca42c1a1e211643ae8ce2826b180442f85870ede1ebc400882102690a3e61e94ad188d01ce61d8d0f035e0edc3ae828d08b201cc688423b83ee08cc3858731004e01bc67084a104760956334809119ae52b466e423b8c02024466b8c31295a17a42d88cdc846701bc013873103ee33ec1e1935483ef027c0134073846e43c2037c07300de1c2c398802703ee009c36e86df022a009c30082930122025c39882331de6041423542338122025c04f80091a5d08a604f86a083ef027c04b80911a5a396c082c10503ed083625b83c3012e39a2037c073004e1cc410682ad23b60f0c04f8097012201bc697420d813e025c0488d25020a386c27e8ef31436155421041f789fa3bcc50d85a5128101ce0138091004e1c2c36e81f700e60834114860103c6025c637816b0b5a12a2114c1e30d52133404f80970f8e1f043b68801104241dc09a8e40841b1cd43548185812e3972039c1f7004e1c2c36e86df041a1cd403981158b660fd404b81150c02078c1158229209d01ce3858731004e01cc0fb820d0e6a027c0c28ca7194a3bcc14684a7093632b465780eb1951))) (q (q (ReplayFast.packedGroup 6 0x417c822937b065102be04b83b3015e39121ecc299035e41221d9c393282102be0488097090616fc220845d1a7234842d4916d0b0e1d8483b905f0e120ecc1db8c4900022ea41ec816f06ce0744057932c88bb002404b8483283e16fc2c384258c7631ca200c097008639da05fc0bf1bc6383c7088e0d177a16a42fe820685fb19a417e43f18bd230e217ec5bf283e11da15ec6010bfa3d3a0fcc6690cda40ca0bccfc3073e3f02082c1050cbe19747e741059f9619947e640eb9f86197c7df4043808603ac70580eb012e3c6a075c55f250e16dc0bc815d05fa165c0bd826905020a1c9158517038207e205fc6690cda3cea021c5c3008602fc22e80eb057a04146f242bd872600ac713410581d60fc422e84df0e620f0c70940eb87e21174241849b08020e4c015808d0e620f0c15e81051dda354c76d80eb051a3baa15ec4e91f0e35e4075828d1f0904161e184df057a359467b8bf30ede04143758c8287e31174241849b08020e4c01584ed1c62023439883f102f63e046058d83020a0214212445d83fe128c241849b072600ac2db809703ca0244859873108ba34946908d2909be34ca22ec49b08024d8c146845d085a12ea276c49b1dcd13a61e18f3c87e30f0c7a340bf8b86010c24d8393005616dc27480bf09d21b7c22087310786517c76a876b1e1e2dcc78c8b7507e20a3478e44e98dbe110404b81e501361dac5a88dff16a638246f190b31b9a0a34a2f83f11c1901d605b807480cf0c9403342098b6a082226fc5bf27b5135e2d5869e8857167c21544c38a02115a10dc589043512f623c84f482570f340954131886604c2246c23d2791043636f810c885b123436b43c5878a10b225dc5b728c112de23685e0860f16c418342918c0a0a42259c5ff23f1113e04785f2885f16d4a5244018b7219fa1f4c5210ad9038622780e08783135c247425f878a097a013c137004d038e2fd80e28643112c2ab818d893a0f02058c5b7016212f48e683210db1010e0c6804304e740b478d40438726010c28684008087010c39841e78b6e196a086c66d27ed010e021810b9be6012e04b8ee8808712cc241817b26c616dc1c981ff294a128c094867f021a0dd40f3924d091a3aac1f6842f07d210c42c986d30bda058c02184db089e0e7440c9077027e04f411881a70d2614c405c804b0029010e22a912108420054021810b056a27540f6819c821b117415b810d0029079e2db837528c249342c5842f24e617c40f6827302fe079c15a44b38ace3d221b7c5b7024e4644058836f0c1d12a604a8e0a8943025474542218ebe13a42f2418d8e620634110846b812e37ca110c18d044211aa200c5bf0801117600482b709d21172246c6d9185205fc261422184423c0a172c299035e224a110c4830b7e0e4c20081ff012e3a2c251848b26c6120c2df86010cda0794048848d08960adca308e451d1234d435f8679001244841108c7309b60b945b3448d8946120c24684e90942042421044a18cda16fc69b8495846e19e2246c4a326c60adc1ba84951d0e502473f447b846a23e2235d02d031911768c7842088b7025c708444b89d22daa0c6c18d1dd1103e71b808d1b110b5671c808d1b1506360c684831e3506360c682d51e363ed40bd944d0ea6040a200d19f2372128c96083e9081e10bc28580b085ab100416a8c0c880310043008f1b1f8e3f241cf825108163272224c40b10bd10960c6839307ca075464d88fb1a0510062df8f1a85ab0b541efce3300220c0e0468d8485ab3e0c2d382511e363274160c3f905aa0b02172c1af203e529a086c573021a13a421042519c6602340048d8481770d9c6794079880246ea013c0bb00f2009c78141b9812e024469840bb8606094417281b901761c2c69687311de60a34001848b175a0e345e343038606094417280bb0e1610f470c43038e1601e405d81b905ca09446968e4d0012157c635856329410b9605d82e51c4210f412842e580f216b40b586010405094618980788373024403c40bb812e01e603c85b31c66472438586df05ca06e41ef830302d610941b094791f06112434f80bb0f5a1ee44328553226222248fa85d50ba621343388251111e21142b486c48893003464a442583720b943458e330836111c20d8425000211160468bae884b001c5cf441b99220004600430383720c0a209c08d1b0106e617280790b6638cc8e480270e161b7c1ef8fb502d60d743dd8c9d000230340dc8fa1241a1a7c1f780bb0aa61ee4432867123ea21142e942e58d1601e4719841305ca106c9dc87ad011a02ec39884251802092c5d74425800e000c6bc441b88260c0e3458e33004e3dfc04684471b010b96209868b00f238cc181816b087a3cf420d8bf301761eb40688f4705ca3d2c00891f31ac9106e345843d0826001c79e44138d1601e41ef81af08264ee48b8841a88270f7c0d780791c66009c3858f9d076e4b64604808d000636021efc68b087a3d22181c68b004e10f47a24233990a00045fa407988261a2c1818e330e1611147c9807905d608cc0468c4f001a35e2119c08d02d608cc5d7855f06ce0f7c6c4920d0b9a219c6c184590032361a03cc079192a00240068d7d0abe3dec2128fa4888f092c398444588261a2c181816b27721e9c82087311f2652b43a1441388261a2c1818e33087a02346b287311de6) (ReplayFast.packedGroup 6 0x1d407b91290c9e020c21f4041823201020bdc2671c66046413393d11f6a3e0c7e38f1b04ba1cc40bd8fc50c3a3034001830282f73f1c12e8fb502f63e84a1381e727d22e2c046816d0a4236120f3cf831f6a1d740f384590b9a3032133c119012e39147108e0b1d1239dc398834b1d0e099c160434b9cee3a2433484f502f6503c42f908b09820b065e7827780061172132cef309fa1d7407b80b70a564dd210cc4db28cd084e1d583e7236e0f1c277820b09621274a1141ff8086101427c940482f7112c021848109f6123c1b6835121561152038c17b00e1079e225836d0902010c0008ef309fa1274251834b0692190c15b83e501020194109843e82f71634021840507ce0e641d586b109de1c3421b820b093a11bc1a7837b09aa12c48db821a80e3010c202812f2896162c251807109ca11d41d4852d27dd046602185bf02320e8413b807902f600ac1b7417b8232004418785bf0232174400383a1012e388473b940f04ca3a1c5e7941f040e004c6f94119823207fc9b185bf02f63d247d08e331f06086421681e7181a02341288d85193a003c1608ee8843316fc190873082f704640ff85bf012e39847108e890cd21cc4190817b1d0e3a2c10c84a71be508662df849483cf08640f341198b7e010c25d840528960464251807109ca146225dc56d1f423ed47c18fc7284e16a439885951f8a197425d45959f063f1c2d48e330b2a4fa425dc4bb0b2f094464e4595851a0c0a2b6c56d0adf025c744456d8ace19a404b8e611c8a39dca07941f097631cc28ec00908b90f6e300842086df0dc48cf91b906de0d4425b83210e5602c61ed80b083ff4d8c2df8043080a512c0ff84a30a39145e134811b01f10c86190804286db0db42ab417b8086126c9b1817b0e623bcc27e875d028e0634216852b0a5203dc07491290b1605fc28b436d89461274021836d06a115166b380911e790e9ea5383b720c10e8621c83a1074d0bde306947324ca0bdc2a280d28a5f3bcc27e864288a319943348fa687bb0f7465c44218ade4062201c5a9201905be2cf85d108f2475c25e849d09460d2415b816f05150ff604b8fa68083025c02043a1a65e4cc4201926e86eb3c4c04b8e0286133e9c0488daa83ff0ff41ba924c83ef07dc6be404383fe34140ff8e3303fe157c0218fa11f8e49049f48fc90742025412e8ea908420c247a4442180860c1c7d043a180863e841d08f1a860f055c240922283ff4ddc04b856d084207fc240873083ff49042af8e891d160c1c710809b2542376c1fe840303fd108604b856d1c160e8608c8730857308dc38182b883ff13ec24784210a5e4c1415b849d08a104660ab848f09f607fc873845509460e8408c924c87b317fc1ec457f812e3a2a2bac09b1d9915c677080971bd515be2ff8f648adb010c7304569812e3c4a062c0970189156e6f580271c0514c604b89a28a1b025c2534501811e377227bcfeb0cbe3fba13fc65d04fd11760488d3480871174719845d0086129e048800f1a69117604b8043011a011e0078d848087010c023804b8096009c6f9404b804e012a1d9c08d1be50dce30085fd1ee90b4e307858e850b197c6e442099bea37dc6f38df11bf216c4142857083f3117432e83b2808f010c280804703f20824253802f06e60b4a24cc2e91bc90dce25391d7005e0c14229837308b2303471994011b090ba60468d5285a7104c71741f9808e14040218209094e00bc23581f90371011e0238043286238cc9f485308307199471c8fc31f12060c3a640478086011c2d681f90ab63c2427b41f98b5a05ac24c8097072650440da40478086011c2db90a105d207e428640478a024fe433982d30086025c02342d38bea17e4169858e8ab717f478344f7812e024427b82591bed143604b850d036a080c0dc81690aa7000c5e545018abe154c71983930aa6504409685008aa704b404b9431008614c63b9885f211602347e3874d1dd236140b4852180063032286c5b10b5a39ea280c043008f13d4048804709ef34d46f985db00062f3a27ac5b11d1113b67e2865f1f91120e7dd865f1f6d11de33686631a390de62bc8575093a0de2096c12d0209119e0478d3a88bb3a4432f8e8c87671994747427f8cca371a0b7c3d7066d030e2d48f36815f05bc9f04043808609cc057873104fe030c18742fd9b06023471840c3890609fc14680c31f8a19747e340c3851a092c1e185bf090609fc7da81ff09160bf47138cfd1f0e3e1479e85a901850bf6241827f1f6a3f1c00483c30b7e16a423b82fd284e12ea17ecc9b065e180c873427f8906025c0f2809b0122439c3018e771a6a004413f8ddf1ba20bf46ec427f8b7e507c8738603216650a40048011051a0994722846708b902be0578273076609fa200d0c11a7d0ece24194310766002c200840f05aa1c442d486650976004c1824401801e0ece1d9830e860b0c146bc43b38022120c1d9840109d33e1c26fc6651f11100600484010cca3bb46848ca1076e1c940018c10880300246858eef19460edc392800318250ece7c1943109063f1c2d480090e8a117213fc0af00863ed2057c091012e09cc24185bf008609fc20080af0ba2001c241827f0766004469c8ba91a6e16a410380131a4109fe334866d1d2102be0488097015e09fc00583b30906003c69c8c490b5212ee1db845da2da)) (q (ReplayFast.packedGroup 6 0x9ca18858722da217c83b908b2532300431d8b9e80eb00a40698071007e010403c86070356052c0c380c11f42009c0208607029609ac2d88029286201d471780ab1c7101d601385b104ba01d433281051f123eec609941d005e05b41b3834914d901c601480090932003401f8027008201e48f281dd0012034c30385b1005201c404184ad286204b48b6885f20ee422c94c826f178101c6020807923ca077400480d30c0e06ac01f802901aa01c471540d5804e16c4a1880d51c5e2f0471c816d227d035601385b104ba3e0c13780750f7219943b28d8b1f7602bc60940d38052000c24c8041000e01e400080030c0e06ac01f8029004e03042db8591268607641be84ad09160fb40968fa1004e16c4a1880d31c4e482463240d38b62217c845825d0e9a12e45b340c19f42009c2d89431017e389c6328e390cca17a205fc413004e16c410b839f05a902ae10b839e80f300a402080ab00f202fc7d08043080a183495d83e709de455c35984b0817f3e840218007080a183495d83e7073213bc8ab83eb016302043864079805238cc014807900220ba401f825d072601e401580b10b6200a4013812902de04b403a4079816202ac01f802900f216dc05f8de51c622f047138c6506a6034205fc029007e02c412e8ee9072616c40148027025230340b481830bb501e61c983e5029609ac7c18e330296061c12e80791dca3b9c5f0816d076a29ba058c0b1000e000c01f80291dd20e4c2d8802702523e0c16a8665031902c60558003007e00a471982e904ba16c40588fb5004e09742d8888923a6422c0db839f194502c60138fb3058605e2055c029001202c4041800d0155020e041827c815700a405880011c6601c601f814b030e010c020800904d600a412e80bb080a07fc30692bb07ce0e6427782110276455c0d190df021e48f403880d3093a092418e834f01aa215c49f80c1128602ac4b940bb9afa30147bd90891f3902c60048029000238cc014803f05d209741c985b10052009c0948c0d0bb6199416a407984ba0e4c2d8802702524fa403acb8b0bb62afa01fc0290086010401f8dfd080e02c201fc0290086010401f84071e3500fe0148043008201d403c8043008200a401f80b18176046201fc0431e26101430692bb07ce13bc8ab803e80f300340218041001201e401480b10cba02fc05d8f1f028e3c7205dc5b7017502fe08c8f171daa3c647878d5f17d61ef494280ae8163010c0208079005202c478d85b70086010405dc1ef22ca4e4c134831713aa4afc8a8819c816304640588f171e323c3c05d8bea80f300a40218041000201d678d85bf00d5011e30681ab008d00a6014856e808f010c202860d27224aec1f3839900e900a604b84a700f216c412c8097008200a404185b70cd2011c24d8607283a504442f908b0fa602440a981e703ba069414a822f017e37ca023c0790b62096404b80410052020c2db866903ca024439890b30642504442f908b02a607740f380471bd6176c5e340478106504442f87d30f5e00ac023812e83cf000c69a412f845e0a540ce81a702820822023c0bf1bce011c6f840bf8bb62d2a03cc043008201e400780c30ed501e604b80290b6e010c0208e0b0a3a01ae0f7916527260bd4134402b805601e2014c043008202fc08c81e70d82025c0358029008617d4a08812f080a4aec1f38399035601d627784810e1a002c03a843707d500a600782590cd22e2c048800500522ea2035c09703ce010436080bf00d619a430381ab2822217c8458091040e39da035c09703ce096402186c1017e084c2fa94111e0a04bc20292bb07ce0e6427784810e1a01d4035843704160fac24e8001069e0d5c86d8bce842719a40f386c110be422c04b82590122081c6f781b90bb6154a103c669098206d45dd80031a41079e0218041023240b20dfc703047231f208cc0c3023106ae021840522ae084a09dc043080a455c95d8afb141a1c32093cf330bee3ce2061c0c324b504662df82828163169c058913b0506030e2c681ef25fe4594002939304d2275417f81bf00d22f9403040bf887a0102058c0c31e61010602080b11f8d010605880411c65011e8cd8cf307da0d5c09d4041808202c40418fa1008202c405f811900f2049c7c1808300aa09742d893e9031a30342ed808d008e3ba20c6c1d907da48240bdc0011939049e0588f4880f3010c1bc85b700f2088409341198162046478d40bf808602fc77984fd031a06ac18140bf8b6e010c2ab818d09ce025434c40b18ade02fc02080830b6e19a42d880970ace1cc419080b11cc2503c72280910b0e34d40048424824f16dc09380b0817f046481640b180860de42db807906e2467c8dc84b70e5602c41a8408380860de42db8405289604ec251851e80ab18042ff8fa6808304640bd804127a2020c05f83c1001a0154008816f00260f6c096885f0f5e079c7da8c9d27723ba20f3cf1d18fe357c8f88ed4817f010438e40839e9201060bd811900821b0404183c1000e01540b78013025a159c1ed80971d0e39dc5e782071be5020e0bd809b0d2901d6021840504be10e4003853f001a13bc258404182f6046402083c1000e004c02a816f012e381c05f8e0280ab010c0098011000e00341358ef309fa1d7424e84a3270612dc199930f08e60cc419a86d727b2015403c858d099e) (ReplayFast.packedGroup 6 0x3e6407a880b011e362c0178003091628bc609428b8b5e3e4a104c02910be102c3d58f911936081c100c0011815076e2c9858f0bea0204064c0c901361842064c0290192026c15e40c990be026c20587ab0192002463d4081805213ec100845508ae07cc237855d023a12ba00fc10b0212007c04085b91fb2060e23c845308f2162425e81db05150206085801f01023f6406dc59f0b1e0a0c30740818216007c2c9858f0c1e08247ec401f8212071c00f85b901023d5424085a70052101c0c18f831fc60d4475940818b1211e41a6807984360a2c36a9238803f042400f80db05ad007e03c8109038e007c2a240798212020416b807907b604240148407030640dc0e3800306621eac7c043db8212020416b8029080e060c81b807910be1ebc0e383a3066200241ed43a39f0230048988f7e85af167c2c7859f08f24c3c8eb83a327de0cdca4482d709920c7436d85ce8103164c2018103289a02040f98268880f40dc7f78fd51f0e3f9414c839f0cda185a201c10901b6071c1ed800906623e0a1f9c1b10c690f6e00a801fa24213ec00f4183861a137a06dc5930b1e11e40c1800d000e0d3413d83db0752036c299855509550f6e1d1853904150f2614e81928783100c80b40bf817e401a039c0731fe100d601a8f50871b3d841c68bf6875f3d440068c86875b180480b43a1a84e3e821cfc5af1fcd0cd6205873e856b1a748004107a8860cd466082b52252041a1ccc5af1ee50df62d7901686f733141fc8c2a81f703dc07d80f8820f041c07b43798bf640921b8c1b10c8a1c121a8c7050eae419a15ec67b1d9504c62ff8448821347241a840b9a22a00441d481312172009495a83351982042405c8c4b01ed015615e805486df414c7da405580aa3d0217fce130bfe38e20b0c3730841022e0f7905524b210c4045406182c228ac17f8060840305849c992fb0a2d05fe100815c8213042408383eb056a10cc0bf92b880d3036c2ae92f103e6022a030c06900c22f940ae42f983de16342dc911b24f20be218dc0991d150c660f7860d0e9244ec93c85b905f30acc18c831b24be0be48b3436d978e074472e43678126026469d43658cde19ac7e443639f920d4e0488dc2819303246a443519cda025c7d5434f9f9217fc7a4434b8b5e16ac81743499d0a39f45e991311c490cd62dc8684807f40dc01f8f6c809f013c6b781b718990ba67f485ff1ea900fe81b803e859b0b3417483ae86633fa46c88f5527323f8a158d42d1c4103ce6e08f73206a4e6481d404580020cc42c683af075a011407b80f30236017c158831f063a09a40c58158866300044e9824503e60ac407b80f9008a017c1d443219ebe3e5c8028da127323ff205ec59301790c468bf86a485eb40a47d8865f1f59060622f83eb07550206a268181020602041438383280d0ba608d805f14550b3e8a28068804b0194012815c811701845f2808b23960562166c0f909ba03cc1d682cf0b1a1b2415840db80d2018c06d83a88587017c26e42c1838e12041fd42af805209aa0ddc1ef27f6446c8f081bb0b1a046c9c982b4850b134435a427586ba0fcca31425983f60962135c60d26b1099e40084d284bf0f242e441478c0e04640c492e5079a051c27280fd08da0e0439641db8996086a0e3c60d223607bc89d947324f212042dc82b306320c6c92f82f90316076c03f9258821f0d7c08740c78c1a4c440e383d523ca031c938425985ee08e698081db0e920c6c1594221a3624b94109c12b0a8610420fdc60d062e0c7c0fd927884130034035420786be11320ffc2752709079e8c5849883b3180c22b84550c8603a42949374835713ec22a8457098e12bc2a8863e82fb115422b80b708e20382040d44d050e16e4081818102fa17bc2f880810b2246a20cad3a527a606361f683b12369038607084af0aaa03ca0c3c5b9215d060e2cf857d070202f636880bc82f313ec9874119879a0d3408c416f89b64c3a0b6d1b723ca0f540e38540828f04ac2a18652827704442a0412f88e2138a08cc50b236104161ae81052339043e1b58586820b3c9c8ef40fd8c0a09ec1e883aa803336fc6e180191b7503ee89b80fd0df503660db831081af0abc1a740d58cda19bc7ef40d3876e18042d494b10b0e41d48ea88010a1e14dc94f84e106c60d9484940cb835e0652061c029062503062fc8fbc817f17e481240bba85e3ed203cc0791fcd02ae7b28efd20324054a0490128053157c0144083850a371203cc5a91fc101d607d93bc808f19947f64043812a119a020c6011fb100fe2fb8f74805708f41664029805200ac007840f0056004c02180410056030c13580470052002c038803f1f420014007837901ae16dc0238e33001e09748f48f8307ca303464e83b712d2032c6c2403f808200a40158043018601c40028047001e00fc715825d017500fe02180410056003c01480c3001601c40028305007e181c0e081a103ba01d47178bc118ca03641db843a80eb09bc3dc841310020974606929121120edc627403f860a38cc209825d00ea2e4c01f844480eb360c8448c0a80e3003c3b5402b80523f1c014802b1dd100fe21d91588057010403c8607035600fc014802700e20044015816f025a3e8401385b1286202fc42f82171c5d01c601f802700e2034c02080790c0e06ac2d8802900ea16dc256812d1f42)))) (q (q (q (ReplayFast.packedGroup 6 0xe946b640ab803e0e4c084818301b5017e016810901be007c1b9810b0052110402f80ab0142002400880031fa2400434e916d026a417c7fc8cb10f7a2e82055c0bb01d20fcc079405f803e00b41b9810b0696017c004800310be1ebc3ab809701560fcc2118ba309ae32fa055c0030691017e016834b02160d8c14c80aa805b042400f810b0052017c01686ad073208ec0048f7500cb3dc46458f6d05920552016c05f0b72042400f810b0052019401680090022000c6ac806103ba25dc3e09077028208dc7e98c1b07f232d2016c02d01d24cf4079c0911b3503a60488da280cb007c02f85b9021601940748009000601840ee81c90356502408d40e9821603cc14c85af01570dc40488dba80cb0dcc0328009000601840ee80ab209a412c2d7903a815713343408cc280cb11ec81d82f3012241dc82b8dbc80bf007c1c985b90b260b4a00fc7310212007c02f860300523bcc3ae84fd0a5e03a4263871301c205f4244800d226d017e00f805f1f42007c02f80c9021200a403280ab01f20fec0af85b90052025c72e8e4d020a38f207cc01f00be3d9400f805f0262007c02f80c902c204240148065021602ac07c85871016217c3ab82dd02b2108c65d4159a03a3fd480885e71ccd03e600f805f01f204c6004829281f304242dc801f00be00a4032810b019240640988cba81570424014801f00be019408580c9015608dc0ac80f920ee45b40afc097282105660b081590022073a0acc237001a45b483b8091028206bc0088c528157042400f805f021602ac086c0971cc502ae2cd80c900524c3c008847923ae001c26d848b0a9212bc26484cb0e5a1a44346862904621c0438c949b096a0a04144815903de0584055838d1eb502ae18482990dce226483b809706d9017e084924100bd01e62ff8fc880bf01a402f810880d301e4084405f8e62181427d848122ae4c44166800300d2017c030407985820c6200fc0ab003e01e40858fa1021200a40328663021a217c21e93ca821b042401480650f5e0da411b80f90cc6415c0af8d6b001204320afd3b70c2a0eba055c01f0ce604b403c810b1f4204a4084802900ca217c3d78673046e02ac07cc1ef028204fc0d381630342163497f407982124904084802900f2057407c8fbc82bb0a2c7e340f9821201e40e38f490ce604b4084802900f2042c0e3803f10be1ebc825904d0b0e06c40d9814121b2058c11880f91d52442c7cc81b302c606c48858371246e362c0ee8011000605742148c130b1a1bca07cc109038e19cc01484fb090205740af81f303d609a42ae831d050e047438f81d325d24a3413640798212071c01f8029021601e407c8ffb023716bc81a40f9807e01e4339812d1eda08dc01f885f0f5e04fc0b187d301f20a5c117824f0d46413a07cc85f0f5e04fc0b1848102ba025c0ee81c91d0901e6014807901f20e641988f5e81f3169c11b80290362026c99c8141057a0a543d484fb01f2413408d9105145501e611b8673025a217c3d78141036206dc04880971a4a0024631401f803e405408480291ffe042492081c7025a042c7e28109248200fc03c80971d0101e60d581092482024403c8587100206ec1a88d730012000c64684d317f906ee0d5810901223dc442f924107e63b446e384810012102c66441ab8b5e40e203cc09103560fcc03c41ab9eae00446b940799fda00446e3401f803e042a022c35f1de61d7424584590bb9007e0228755003d011600f870b008a19a480b4045803e1c2c084802900ca007c3858109008a17d49e583c303de446c0d09279055245449e14045803e1c2c0228109005206ac03c8ff0835710f408440798212081c42f87af0b0e2004825886300f23d8c5fb8001190e0efc9d681b725ba0ca43108f6102c60d5c320947c80f30424398820710be0a343ae845923be01e42dc809108162ec40008c52808b0424014804500cb0df47f84045821210f49e5885f0f5e01947a88f63008a003411a810da8ba321a032c109021a01941468730821b042403ac4790eba1cc2032cfd7272a3632022cf51002235aa00fc1090216007c0228065025201d2064c45103763e9203ac5b9005201d422c847d01923e2c7d28f9d08a24cfa064c5b90b4e00a40dd91df051e01e6103835d20160e2410a40758b12115422980750a4a4fba032c5b90212071c01f84810b4e16349a484e500ea1164237827b04160eac12f83b1086e452c19680650c221ff40ee809b209a0f249fb40758b1201e2022c01f00ea01140848283078204a4014860f0b1e07947c58fa51f3a0d74228844c808b01d40858045003d02ee1a5869d0641011608481c7007e01147a48109038e00fc02280bb27d20822022c109064a071c02280c9005206ac7bb8f5f021a0d2c103809117fe000c6ba41ab82120c940e38045019219a416b40c9a06e0322022c109005213ec02281aa80eb164c2c780750c1e07bc0edc10301021cc20ddc4510cda4072040c1ef2726459403092fb037501d6084810b003e071c0ed85930b1e17d4014808107b63d3c7a38f3f27ee3d3474b86250732081c3b68bf3000600046b2807519050f6e1ed810d0cd23dda1edc5930b1e17d416bc09b05ad0cc62d78f5c85af00a415e8e9b0a96081c0018bd483b70424085801f038e076c2c9858f01023f1c2fa80290516082430886651f3e) (ReplayFast.packedGroup 6 0x395c2ff82e480f3200407140498d5e3a8201dc04900763e4a034c73d1d410126014803b1f56471c01dc0c3081100ce1e693d2804b16e48e1401d803a007c2de80250cfa3d2400e803305d60122019c109003e01a4012810b003a00cc02484470e6213f40018107007501a60848025003a49047158069192a00240624069803a007c0848025021606bc034873124823bcc27e8003020e122c60283871f3901a60848025003a490413e402d992a181464d4025804a007c00e85bd005a01a403c808b003a3d24175801f0b7a4bfc0b1801d01460ed471980b300023614606835f24fa4a0a059c01d1939028e00e830480f30074034802d004a042c084801f0b7a01e4045cf4907f63ef203ccf4925fe058c96e85eb1f0501a600e8025003e16f47a4926324463e82016c0250216042400f801d001a01a464e80110b7a00b403c819707f6070a03cce1307f638c2016d4310b7a0ef40cb92ff02c64b742ef87ad10420b54381802c80d3004400e802500d2023403c40699afa01a46b240799c5601a47094025821601e40128109003e00740248009193a18042de8f83066a102c22c88230432115203cc011009300741874025804a007484d4025803a3e8400e810b003e04240458e331d52510c2de804900f213ec0ab8d4d08ae115424f84590606002400182a3016602dc14e827b056e03dc1d480b9086a0a541d8802503ba06443e387c1100241dc196813d0746058c95c408b8212007c00e8011011613ec324408b9a9a115c22a83330a4e0ffc1d4401d8e62042400e83c30ace042400e805900120a341258265052a0a9c04b8109003e042c920940f014606bc045832f295d028e2de90d521a609840b1817e811706bc0d88c7080c717ac96e401d803a00f604b8276803b042c00f85bd0212025c04881e50b1e17d401e857f0cda022c69a8009003a0fec97f8e7f02c6028c2d58bcf18e639141c8806281471ccc2c387af1002208496e861918cd00765e78c731c8a38841db81af003a108a045c091012e02060088d34807b042400f8097021600f400480111cc201a42de94431c42012473f8bcf18e6391413380f4807b15fc084801f0b7a024404b810b288634b40348e21009200f469940639c8a39fc6398e8701b239da02fc0911b79012630281d709ca13bc07e873b0afa127c14284e2807b4e6469a403b981a3e0c64e8fb5076e06bc439402d873605bc7e2401f803e04240168731000200a4779875d09fa000c07d84c7095e03841538573245d00b600f8731021200a4779875d098e12bc07085550aa2018c01d8170803f00b408480291f264fa4084805f005200b40ae801f286207bc01e8001000e040c00180d2807b042402f8029005a057400f9431007a028c024800d181a081c7c1403d821207bc04082450b1a446c0d080db24b200f404540db80520474077928e810316e404040ab9f3219947cb405fa7d200b408480291f26017c016801f021202ac003800100060e4c02a802902ba034e2c388010606389c717863118c902ae0168f49003e00b402f810b1f6a135c606405f805a042402f806b80523e4a02fc731021600b400f8109005205742dc839300aa217c2c3875710163d247e38e3322ba02341f68d85059e00240ee84cd193900b6084802d0052017c05182830b1a446c035805881470be4141406b8012000c0be80ef0115017e01681ef0b72076a024c5b900d500b69fc8109005201247ae801f06e600b4084802900920ad4085885f0eae00a480184230122017a030c09718d10126016801f02160d2c024837310be1ebc2c388011ed2028c7aa86311916000400480608147001c008806197f64e8c6b840498e62007c1b9802d0696217c3ab810b012e0124211809100c200040048ba909ae34c2030cc6f1892135c193404981be007c1b9802d0092042c084844120623fa45cc903b1736135c0698c2d0002331a024c10b003e00341a5885f0eae001c00880971d16108c0488ba909ae3152016c109005200b402486ac80bf36740048cb2809300b42dc801f0216042401480491fa202446ce8009000601846598c1903ba0fe2024c029043900b600f802d06e60e642c388010122028c7aa8d710012000c6458bfb06be4a7a016c731005a007c2dc837302160424024805f053202ac004800300c2077482785af06f60e7a055c0db0532216c04881c90fa236fc0ee82372682520a02fc0df08820d4c7f4903b014200242d78135198d012601685b902160034003801100c207741b181c9096606ac2d787c1198a370483b91f0805b1cc4084801f005a01242dc83730216037c02f829901560024001912100c2136c0ee908d03920cf42d7839f074e3312055d0c50156036e2d78530815711040488207026a2edc032c00118b1017e1b98353000600bc7f4848b2076176461640498b2216e48e1802923ae11e49878549095e1324265872d0c521a32016c731021200a402f8f5d005a017c00f8373021604241cc8587101601240048f7500ca000c008802f09163db47b483a523022fd2024c01f06e600b402f839922da417c42f87af10b621ac08580ab1eea012405dc0911add01269d58141073206dc05d80db000201241d281d1046501266b68f53009249847b540db836e013c6468c89037e323a05dc00d00c902ae02f802d003e02ac7b685450122)) (q (ReplayFast.packedGroup 6 0x16cc8b6907700ae32540d791ad00dd015e0508057006e327203dc25304ee0a1c13f807b04ee16cc0008207181901ee2d9916d20ee07dc03d80578b66450c820904b209a161c41087751016078c8c683f5024a0d045b8909104b62e1c26681ad0352015c288853b06b60d641708271168e2d14333407b8b6645b483b85870eda32740528036807343046a540378b6645b483b904b209a161c410876d035e45bc90483b7006e00e4a3380cb235a05040b283ef00f6039428a82c5110e03fa052c1af076e00e40528140851705e405b42878442042c01384ec850b1c643168791051217c2141c0fd09ca0a4211ad1ad1819011e27b8235008d0a06013827f8442042a13bc3df1f0509d619d8fb482ff197c6e140e78442354c76f8be11bca039c77240f381e602640bf426d8bee370a135c5f71d9909a660886651825099e97c933309ca09ea132c08f0c21098e27d91ff0586455a130c5c508c108ce01483ba80d301a40488232822f497408b425f8b66367211ac6730469092e32f87030bee4c5a122c637078e194a11ac65d09ed07e61f482850911020e041808d03f108ce04d8d428443143410ec00f061d08665d7808f17ad0856302848123dd034e069858684170c547c4865f1f0908268e691cf25f107fe72c85fd1c9907ce72585ff1c2907ae04b82b083b73afc2fb8eba81a7034c37941d5981e197c60941d38cc619b461741d1a4aa1964923857b0e424a720e7c09f00f107265ef8c0c838f18041db874f28cd070e0008c0c837f00a45ae41bb805216cc20441b3876e3cd4a5341ab9f2600a4204416d82da0e820c8c0971f05060e2d98f9282ff38842fd8e7e82fb0b7c7ec4171804e1c2c77e416f8c023b720b6c097281d057605f815b813e006a0acc0951cb103d620f80f480c3018464940318bde25440184155a1f64cd206ac0971f1502ce0598f8a817b15f405e408384fe020a051c0d5014504d623b8d06816f02dc02741318c0a05b200ec01d0031007e00f8018824b0fd483940dd8232167c23c930f0b1e0f141a6821b01ba475a08dc4410235047676f811b812e041e6f680291bd1040e2bb83ea81f700a470b40f386f23d9a074c54f024903062d5835d0c9500f6401880d04e900660858019007a000c187404186aa3a9201ac041006900f601e80188177468c64b404f889e1002022d4311f41006e0608fa080330064682803b01760fd400d80e900321cc4606804f1f060d7c02294310926165a022c3c3008a061ca13836e81771cc4027801b003202ec7d040e19f6217fc7a1401b80760064074801b018230347de839301c1006e074801900761cc400d804f181a0ce407992b109f6448418740f986ca3eaa051cf890cd63df200dc0e900321cc401d801b0d16028c60640f59f46197c7d340a3867201e407983ed2562455c7c18fc51f7a3f2427d860d01461c0c1d48f490ffa0ec40d8903e81e73e847c184fb06be115422b8459091643d2071c26305e901e67e485f71f79006e07186df01be303400d8fab1f063f147de8b89170a3d2403c82ec81df16f48fb40ed871e2eba074c01907bd038e9208fa081b706bc64a40b981323e6a027c0190d15006e0278fa080334ddc00d873100760c4c05c801907ea025c04881e501b6169c2c18d35051a448423e84db22b6206440f882320ee1f4445087571d16180414c84b30dce07743808693046208bc0ad813e81b7180402c8025805e0bec8904019812e03bc0f28091012e00641fa80250b0234d4017912108fa122c26d839d1036201c19f80db06be2f3a06dc5a7270e0e7c06d8f54804b34d4017912108fa122c26d8e750bea17f40128c2d067640c200cc6730b3e004423c875d0122006418085a70b5e16ac6da8d711b82036ea5280d8803317f42fc80188173006c1898731017213ec890805881b31b2c34680ed2911017e2ff8c2c80374ddc01d80e30e620c4c00d80d90cc6024404b81e501b6016411b8e8b00be002463940db8c023bcc2458d350022451c2d3858f0c06036a06cc0971d0d006e04b8e2100760c4c07180e9012e079404880ef07ea006c040941101b216f48f580db9cfe2f3c06d8e4481b32f3c72280d91d1103be21e8e2081d300ec0718313012e02440748d3700220fd47238bd11d1e0d7c2fe8493001231d2074c43d1ee1038e00d80b9812e398200dc7310076006c18980e3017203a404b80ef046e13ec988924101e6028c40187af028206c473f40f397a650245e640ef89f64c449208e4b2812390a074c4fb26224904074809717a2028c3fe904d1d1e18cc74040b981c6490405c809701de08dc92080f30146200c3d78141035e31ca079cbd300be2e72077c23718ce017c72540b981c6490404b80e901de028c3fe904d1d1e02e463a40ef812e2f42074c0971c8d038e19c809704d6388205dc6050b89028e27d86cd26a5013e15586bb009d017e2ff80a2809f4f4c1e984ff0c120a94156930a80371cc407182af0022092401d83392482088400680e9046e006c027805f0bfe028c191404fa8120d4a00dc011017608dc00681d500224904048804f1aee006c3818ab681d3004404b80911a6d038e04f8091002236b2070cf831f42036e1fa835f217903662d781fe81a717d410340b98bfe108a05bc09101361b0a024c307009102ce04b8e4c8147108c0d790828117) (ReplayFast.packedGroup 6 0x9fc01380548047008c01d80df04fe009c7cc827f01be009c014831b00f100ee0118021003609fc0138ff50052026480440238042025c2fe801b1f1600a405c4021803609fc013803b004207fc01480230bfa1f9c72d402384fe009c00d80228043006c13f80270042008e73380df1c710086002835f003609fc0b480450bea16042fe85ff1c322d6c173880b0eca20049c287590042008c9a983290a7a12fc0cd8785019e04cc13c82048077006c13f8027008a38f42fe80da8037001413f85f50b02006c173803b0de6017c72280450102017e00d810f008a002c04b805f002202640378d7e80bf001413f801b012e16042fa82e700e600ea00dc10f04fe009ca1c8085003600142fa85810de6017a00dc00504fe05a42c0801a80bf17d413f8027010a17fc02f801103e602640728fde810b01146b8810f04fe009ca1c801104fe009c1748085000a09fc0b480270bea160437987b902a2095c1a7408584fe009c158407984fe009c7d8404584420ecc0468045012602447164045812200a4013800b053601e4022806f069d01e601380050bea1604022834f00e600142fa858104420b9c08540738de63e0a036c00b0bea051c08c404d9e9217fc7cc40439e1617fc790403f9f1217f47bd4017875a3dca005c00b0e1600fc00b85f5024e046403c8091001e013201fc03f002201b403985f700161c2c021403f80da01cc2fb80050b02005c00585f5007e0b9c04286f30e16110a036c06d00161c2c2fa85c5024501ce005870b00e6048c036800b002e00142c085f5007e0b9c04286f30262023c008800b0e160132042c06d0052002c38585f5010a17140ed408580da00a408a806d0052002c38585f700e6056475f407380da002c2fa85c480db002c38581cf072901361368dba807f0884005870b1e09006e3d687b9235a063c0a74017802e002c81b924101e5005e01f80ad2482002e9e5816702be04a407f800b1a2607bc8ed801a80170574039815f01fe059c002800b06c205b42dc900c8017057402681fd00e605940af80ff028a059c00280170bea056c05f85050caa05bc1c5800b07ba02141f2806d1232244c4888613013905be0b3812907860834760416d82ba01cc0b28129000a0d7c0be85a32165006e760809b00350576014815c82cf05942fc8fbd012e02440078d3282cb17d408c80ff02bf0a04094414d842e00f20a3c14503821674a3992650332050c03b8177029209040e841438b3a0704924929c826317142138e42824b3464123404b82c600c2002c6dd024a00140258729012e0c1c1a34125800a012c7548e3301320c1c7d5404b80960114025815e824709ac76240398b8a00e208cc1230031012e11080050096049400c8119021504962fa812302323b62091d26d003d04660138f1b013e10f479740ffa7ba3cca002c00504420464013816f000a08840b8811881cb17d42e28ecd012a0ac202fc36700be36cc69d85c5012a353a02fc367011e02346f085c51ce50016002803f0e1603fa002c0ff021249040728005021200a400e9438800b03fc002805f0b3a303404f8c2327d612040e4411983d60d3a02fc05f17f503fe07280ff0c02048c08780050231048e3008bfa823300747ae410f8052042207fc16d0e8e0e8207cc10900520074076d39d1eb5039678687270c023cb42ff92411e71037e06f8221004e11aa06fc5fd0afd036e69d80111c95031e0b58169182d02ee9d282ad23b6156417740a99c0200a43a840a588fa164c31380d8814346849d08f2880ff00bc23e86ab0b9501be8d892e5248204640a3821280bb479409883d5262246dc2929271018e01fc02e40678b0247fc0c6915680af138c2378512806f00b4014868a805b3e4c13b827f00ae019c01b80a10ce601bc2d98253000602941c981b1035e00b40878b9e814b16cc8b6907701fd01be03780a18012094a037c7310b6601bc0d7871480df037c8b690772096227c82685870eda04f40a081932092059c0b281e1057601bc050823f16aa1f543eb87d90fc61fb4178829f0e822dfc0a18b7a80df089c05d80a503e900de01b827700ce06a40e1827704fe00dc033806e806f16cc13b827f00ce00dc0548d05082e0532054c5b30152463420b80da81530fc467f403780ae09dc13f85b300ce081c0e18037035e327201bc037000616cc8b69077209641343399049032604f40a082bb03c2077c0b381f5011a1c442f48e2a806f16cc103804d01da2e7c60280a1006d01ee88f902280cf094413f802701f209dc13f805700ce0c3c89084fb0e61019e339807b00ce028489084db193a3e840d7844120da071ca0c948b06b6146c15f80e5090e11a2033c06700f7009c07c40679b0a009c03380ed02d2118c388861b103209f41b186e3294d019e38880670f5a2004410808d036638aa033c1af004e2df49dc814102c608c403383b7014a02a42d0406781923e7439784c325ae048c1c184a516bd015e13b827f00ae0a1c03d800904fe09dc143805700f616cc2c38801024a019c9a98001159d049603d85b3004e04940d48001043106a62d980d2824b13ec00080d32622304c6078baf0c3e302a03dc5b3061e45b483b8587100201bc001807b035e03fe8d6841480f7327c64b82ed173d01be18785b322da41dc00180d3173e06bc11a405784ee09fc143807b0012))) (q (q (ReplayFast.packedGroup 6 0x1d602880751b2101965db80651b5101d603a8019008600a412f8bb700ca36a401cc60d00710196042806480eb00641108d5d004e05fa031c27b0161010e0288019044235740138dc31b22010c030c66d1b09010e0148d9d04be010a028c0190052097c1108d5d004e004c6e18dbf0cbe017c83b8007176e05a447b813e8033014404b8091003234d2028c30f0033003c030805100120062028c273021200a4028406184e60424014801d019602ca00cc2730032042400881190b1a4bfc0b180290c0e007403084410052047406c809700ea018c71d40d980523de40318f908197032c13940d388de1a442658452809b08dc02640cf819e4cca068c60d03464d2406781110489033e97c860d034204ec0d1402d89ca16242be812f0059032e30682210231031e32f83d881870984071406f805201ba05fc30d09d102ee0e981d4817308842ad40b78cda0f62043d041002d01f630686e4806f1834202803707cd01d6704801d1ca5011616583e28083010404d85c6807f14d42624037a5f214242918102805b07e4271401f844200b476d4013802600dc01f801f0022065c002876a806f00fc00880290296007414d8036807f004c006801f002208ec03a8299008a0ec401f801103ce024404b930f1a5a312426d9416808b00440148013008a014600e8b82808b475c987854908f2167c19b84c9005212bc8eb84790b3e0cdc98780070026122c00f8075002200a4022844b00fa0dfc028876b01ce001479f8bf306763d12028c66d03ce06e4039876a808b475c23c859f066e13249878549007e01d436f850701861494a1e403f80220a2a01bcd5f003a35ea00fc037003e475a01bc0750dbe183406e401f88f2007c9a38044803f00dc03a86df0992004c215801f007d011601b80ba807f00dc2cf84790052112c0bc930f08a61524257857d09920cdc1f080b90b82507201bc0750dbe167c23c8011005202dc22a844b09e6001c229801309b6122c24f810b056e031401b941d0c0e03bc1eb85a70d561dac39685470d220d5c04387010462069c2eb8343018e04e43d387a92082227c0a781dd034a0a54022866d05c500de23c859f00ea1b7c05b80c500520044009810b08a6122c003844b001a0144973868d0d26091c97986ab0fb60c5c18f82cb031600fc0ce92ff03ba00da028c4790b3e01d436f80b7018a00a400880130216114c245800708aa003489b948902420c5c16d803f033a07740f78037806e1dac02880cb012e02fa065c02900ea001c009810b00a2001c6068013021611e4229848b0b3e09d2028c0c7029e01443d8866d20ee300c7c880d11925031621780d8816f004405b40c380ea1b7c2cf847900524c3c32380888183181c38c869a817f2f3c19d8e76817700a42574075802201d41b140b98b3e0e04368872b0d1a0a1434840a18f5e019a01bc029037e0282002c005006d00b6002802c816b001415c402b800a00aa056c00501a50096002802481530014060409f800a032a04ec00508990266002906c810b00142f44081800a080a03cc0050bb501de002868880e700140da4071800a452a036c0052401019e002885e80bf00148b64055800a412a028c00520f50136002914e808b00143734043800a081a01fc0f701d203c201dc0050b66055201ac005171500ce00285b320f5008e00285b3039900860028586803700148704017800a450a005c105000b001400b80970016509a00bc0052852002e00d85f50016046400b401b804217d400581190036026404b843d1e29008600285fd003617d400581191c22025c790400b800a0e4c0059411012e0082005c00b0382487c3984021a862001200bc01b1c15001600280290d16030c002c731004200cc00b80050841005e011802101f100160198051001600ec0198023004200140c38ef30eba15ac806848b01da00d400b845906c20caa01dc0330046002c2cd803b295e004c00f403b80420582019c00b0bea00cc1e691ff021100ce0118021006646bc01d8f8d2482013201dc09704524904a1b4033800a17d42c0801d0066025c04f803b00ce065470d85ff1ce500ee0f992411c7d00ce01980990076003c182403b800a17d42c08067032a0382019c0050b02389c0ca82fe8047008401f801b004600a439340238036153400d8023007600cc6fd801b0bfe116a019c01b0c56006c00580050b0200cc9208195143d00ee00d870b0085008e00d84a880430084011803b007f006c1ba403b8bea046400985f5001604640e0859d028a008401181a10346003c0f6819902860b4403b817502924b2412085bd022209f400580b5018a0764a0840238bea008c03681190176003c05b40238046006c3b58097007600447874023803601c46f14021803600142fa8137023200847018dfd0152024469180111bfe026c04f8dcd00ce3812010c0210022008c04b85f5026e046400d8f0f0077006c00285f5012a026474a8f1500ce00a478840238bea04dc08c801b0ad100862fa813702321dac00dc045003600840088023018a34b2011c045004209fc01380110bfa037c6c54021807617fc2fe80230042006c343801b000a09fc2fa858106be025c7a082e7101612441fb8f9a8077008400d827f004e0ff4011801b04fe009c00285f50b02037c01d82e71016200401f800506be0e5a01dc0df0036) (ReplayFast.packedGroup 6 0x8e0058009000d002e00a801904420124013803b1f42013c00580f50046012c278900f006200ac0048da68063403c26c804c804700640248027001603d4027803f002a008c1ab809c804700540248019004e002c07a8fa1007600fc0288563006a008c03c816303ba1cdc029858d0b1617b410f803080a700642b180670fa6043411b804d033e08ba028c01900923e84005804f004e00ec02882571cc6399c72f8091016a0a8403a405180320124013800b01ea005401a81631f4216d401d81e50bde1afc04b8e630a0601da005c04f1f4200ec00c8049004e00fc00a800b0b260144064866d018a0294185849f08b211d47338dab0916129487c82b704ae307c1c18585142d014601f8049009e006400a809d06ae002c7d0803b004e00a40488039005e11f405291210a9212bc2bc80bd0da2086a005c03f00923e84027818500320054005803d0f5e422c83c82232719013e0278fa080773e8400c8049004e005402a803b0cda40440b5808080770144029803f003200ec245802f012200e202ac05300a2181c00c8049004e00fc00a91130192027402880131fb1014e048835700a2014c021802f08fa44842a480190092009c3038051222603242cc803f002a00a42b184af006a008c368816303ba1a342f8862f0341014e028801300320124013803f002a014c3368017208206141ae91771c79014e7ed835d2021014630380190092009c01f801501ea005c8208fa1009640540268097034e06840ee88590ac610bc72e404f85ba004401b404b80e60062024c2210ae100fe01f80291c9a00a406a803f805200fc02440338066006201fc0070052012c01f80030831012e11080291dbe088408d403f802a00b600c81690101005600a81bb0031005600c85b300d500360a68018800f010c11083b300a200640038043001a013c01b8183005a18343858221029600542cc91ef03ae08542e084ef05061b4423780d30d1a114c68c812505121324107862f0be10056003806f0032010c006804f006e060c016814b00ba18343858221025a019c3d78053282a055c8ab91ff09f6120413184dd04f651cc02d8217034e00fc09e801500963eda029c00700de00dc00c8043009e060c385802d025a01540d39473019e07741d8805280970e14025405380a6006202ac03f00ca3e52029c05300aa1e4c12e841c80ab01c400b846520820154137850080ab023c7674053810e054a01fc0a121b100b60218007001a013c306870b005a01bc0c491b125ca0f341ff8211007e04ac06792ad0ca619340e2805301fa13ac0804053879a06241c086cf0e5a48a4a3481170d7100b60218007001a013c306802d287e014c0eb84ef050615f402b405380a60c42016c0370086001c006860d005a1644884402d809e1c2c01680e3009e00b402f80531f2a3e3c2468f78805b0064306870b0b8a075c2778211050615f424f802d09c647ac26880d10d72069c0e2824f24ba0acc3a491d303ba120c0118f8e807f46c41ff859b079a1834a0e943f08fe4ab419b80890c72132426a81bd0b9600fc35c404f812208ca006c043006e024c7d582af009d001e006800700aa0c44157806880ab00a412a40378122010a003c00d008608841d9860d00321c2c16380290de21bd4202840d0d82024402f801720ee410494c8c0d000e000401b818106ee035a019c05f0456005a006c03300c2015400680430442042c306870b00da01ec889826480f7023c311406d8032183438586e1011e1a9a031c60d0e16088411c820e80830064385822102960962019c06100aa010c00c8221021616cc306870b0296017c00b8067012241dc4039041042e4a6401981fb05ee069c0a082310082164c080870b044208e4069868f00c61b2c1164063803216cc30681d709de4cdc97c83ed00020d146088497178100ce00c8221021618342d9805f20ee010c033821720be02440308055001a00cc0a08231011e3a7c75281010b260116306870b01a6099c1d892a5288e0cb2019c0190442042c30685b300be41dc00b90412532010c033821720be0244010806100aa003438581a7014651cc932820f05b2106c0ee81e90b260dac019820906ae058c2f886d1008a11649a88485065a0ec4133406180aa003400c8221021616cc306870b00860184031805f002e024483b90412532019403680a3083601ec30a82008147023c0db8ea680f73244651861f193501b67df8c0f036e000464f40658b66017c83b814121b2023c480406380aa003400c8221021616cc306870b0296082c09680e300fa075c2da910901761394277821103f200b4271806303f60bdc000823880c300642d9860d0e16018410586e10122120a030c60d00321c2c0338091042e3edc7dd8f7f0c3e3eca02ac60d0b8a0142029c0190b66183402980670122024c10b8fa880a70064306870b01461b8403d4051808602441dd400d80860244006801304a50036110810b0086003402880910ac1014600c85b30c1a1c2c048808f0186017c83b93b705f9003600c822104921c2c30680cd0086042c2d9800d047a024404780c300be015400b9077113e41040a09299034e014417e92650e06092c03680a7079e0f2c08989d6801b010c048800d193d01460038c128087014c01cc019044235740138dc30072010c02880190052097c03080651b21)) (q (ReplayFast.packedGroup 5 0x602c800f0136025c6ed802900020ee400080970882041c008800b0002002404b81e5005231a471d80031046200c0d98e4d090213ec9f5912101163962005c001012e001c07d40018002001c2b34001812e00740008e0a80071ebc3ab948d044a027a000c00d0b66007404b80290002000c0048011002637d45dd8c5f1bce198c1af80ad00360edc0054013812e009c040816917a22f4c0638b9c8007025c04880128003025c0488001000631246908d37035e198c026400d8b66025c048800d000600040f38027189202dc1a9400d8b66007404b8091001a004e0f3811f010100362d9810b051a002404b808102d22e9405b8bd280173cb40028091012e37ac05c8e4d1a5a399c2d98009016e31aa003c00b000e000c01b400784fe002c0038015005a2f3a005ce33000f002c04b8007002a023401c80110322021417580388017006413f8027002e002c2c9802108fa03149f4400b8046025c014800b00262e0c13f801902d6003401e86070ece1ebc7de8043015e4b740bd8c0c80271594005c023012e005c00380292242000c26d800b1f1e30241af809900123262005c0172242136c0018023012e002c003802902e6026400981cb0012326a009c007002e448426d8023001600a40098003012e05cc04c801904fe009c30391ef001a02ac649807f23ca090c0f84023812e002c7c14017812e0a1c00c40138016006413f8027000e005401480170ce6198c32f820b025a04d47cc824d07ea004c7e14017812e005c682806b000e00540128021811a010a00bc00b003209fc0138007002a00a4105812d026a025c7ca824d07ea03ac009c0a9085e120a005c08d0022010a003c2210216002c003801100260084306803f002a3e0c71980170e35004e005870b00260c1c011865f09421182011c00b0e16004c183846100260254743401380161834011911300260c1c010803f0c1a006436386e11f05008e010800b00321c2c01f8015005601f401182688057002c385802b008e0044041402b80161c2c00980be804300ac010800b0e1600c4017820a8063002c30681d709f6004c01090208057002c015802f8022001a015c0210016183400a802b00663052015c00b0047000c00340218016183400c870b007e005403e8021000e000c0e98bdf002f005c403915723fe13ec1f683b1068a3bdc038402180161c2c30680210cda075c27d85748043002c30681d709f613bc2728023007e0064370801500fa005c0108097100e2004003802f08fa122c1a283ed25f200ac001803100c634640228593179500c638580fd0b32030434b402b80321c2c0a582f7008248d41e885990d2d) (ReplayFast.packedGroup 1 0x21200a40d58001000600a4003801f1e36087400e4003800e000c00080051e91000e09b801d1e36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28506 : (runProg 6 (evenMask 217) (s28506,get4 s28506 0) p28506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h75 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28506 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3639,(R (R Z7792 u55 55) u119 119),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u32 Z1206 32),Z5179,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,(R Z6829 u89 89),Z2010,Z2010⟩,⟨(R u49 Z2700 49),(R Z7323 u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z386,Z3847,Z386,Z386⟩,⟨(R u96 Z1440 96),Z5390,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,(R (R Z6967 u55 55) u119 119),Z2179,Z2179⟩,⟨(R Z2967 u50 50),(R Z7389 u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z695,Z4809,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5670,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,(R Z7121 u89 89),Z2342,Z2342⟩,⟨Z3158,(R (R Z7548 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z1025,Z5019,Z1025,Z1025⟩,⟨Z1858,(R Z6509 u89 89),Z1858,Z1858⟩,⟨(R u49 Z2495 49),(R Z7242 u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3432,(R Z7692 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3668,(R (R Z7819 u55 55) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨(R u9 Z1257 9),Z5225,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2044 48),Z6863,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2757 u50 50),(R (R (R Z7339 u55 55) u75 75) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z459,Z3870,Z459,Z459⟩,⟨Z1490,Z5423,Z1490,Z1490⟩,⟨Z2223,(R Z6990 u89 89),Z2223,Z2223⟩,⟨Z3020,(R Z7435 u89 89),Z3020,Z3020⟩⟩,⟨⟨(R Z773 u75 75),Z4883,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),Z5772,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),(R Z7174 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R Z7587 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5056,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1900,Z6722,Z1900,Z1900⟩,⟨(R u113 Z2557 113),Z7263,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3739,Z289,Z289⟩,⟨Z1348,Z5273,Z1348,Z1348⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,⟨Z2840,(R Z7356 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4733,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5467,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R (R Z7023 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3054,(R (R Z7464 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4923,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u33 33),Z5955,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2408 48),Z7192,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7635 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1128,Z5086,Z1128,Z1128⟩,⟨Z1946,(R (R Z6768 u75 75) u89 89),Z1946,Z1946⟩,⟨(R Z2626 u119 119),(R (R Z7288 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3517,(R Z7725 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3793,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1395,Z5328,Z1395,Z1395⟩,⟨Z2150,(R Z6919 u75 75),Z2150,Z2150⟩,⟨(R u49 Z2901 49),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z621,Z4764,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5559,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,(R Z7060 u75 75),Z2318,Z2318⟩,⟨Z3121,(R Z7514 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4975,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1828,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1828,Z1828⟩,⟨(R u48 Z2459 48),Z7221,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3351,Z7661,Z3351,Z3351⟩⟩,⟨⟨Z1159,Z5136,Z1159,Z1159⟩,⟨Z1971,(R Z6795 u89 89),Z1971,Z1971⟩,⟨Z2669,(R Z7306 u75 75),Z2669,Z2669⟩,⟨Z3579,(R (R Z7755 u55 55) u119 119),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3645,Z7802,(R u66 (R u65 Z66 65) 66)⟩,⟨(R u32 Z1219 32),Z5189,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R Z6833 u89 89),Z2021,Z2021⟩,⟨(R u113 Z2724 113),(R Z7327 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5396,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2188,Z6976,Z2188,Z2188⟩,⟨Z2984,(R (R (R Z7393 u55 55) u75 75) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z704,Z4822,Z704,Z704⟩,⟨(R u32 Z1630 32),Z5687,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2346,(R Z7126 u89 89),Z2346,Z2346⟩,⟨Z3181,Z7566,Z3181,Z3181⟩⟩,⟨⟨Z1039,Z5034,Z1039,Z1039⟩,⟨Z1866,(R (R (R Z6519 u55 55) u89 89) u119 119),Z1866,Z1866⟩,⟨(R u113 Z2506 113),(R Z7246 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,(R Z7696 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3680,Z7831,Z184⟩,⟨(R u9 Z1266 9),Z5235,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2050 48),(R (R Z6878 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2768,(R (R Z7344 u75 75) u89 89),Z2768,Z2768⟩⟩,⟨⟨(R u9 Z469 9),Z3875,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1507,Z5434,Z1507,Z1507⟩,⟨Z2236,Z6996,Z2236,Z2236⟩,⟨Z3031,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4892,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5817,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),(R Z7178 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,Z7599,Z3223,Z3223⟩⟩,⟨⟨Z1096,Z5061,Z1096,Z1096⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6748 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7268 u55 55) u119 119),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7712 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z293,Z3759,Z293,Z293⟩,⟨(R Z1357 u89 89),Z5290,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u9 Z2099 9),(R Z6901 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2866,(R Z7360 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z565,Z4743,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5483,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z7035,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,(R (R Z7483 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z931 u81 81),Z4931,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1799,Z6063,Z1799,Z1799⟩,⟨(R u112 Z2428 112),Z7197,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7639 u55 55) u89 89) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1134,Z5108,Z1134,Z1134⟩,⟨Z1954,(R Z6772 u75 75),Z1954,Z1954⟩,⟨Z2645,Z7292,Z2645,Z2645⟩,⟨Z3525,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3810,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5338,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2159,(R Z6923 u75 75),Z2159,Z2159⟩,⟨(R u49 Z2908 49),(R Z7377 u75 75),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z634,Z4777,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5566,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R (R Z7078 u55 55) u119 119),Z2328,Z2328⟩,⟨Z3133,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z992,Z4993,Z992,Z992⟩,⟨Z1840,(R Z6359 u89 89),Z1840,Z1840⟩,⟨(R u48 Z2465 48),Z7229,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3372,(R (R Z7674 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z1177,Z5151,Z1177,Z1177⟩,⟨Z1975,(R (R Z6802 u55 55) u119 119),Z1975,Z1975⟩,⟨Z2675,(R Z7311 u75 75),Z2675,Z2675⟩,⟨Z3613,(R (R Z7765 u55 55) u119 119),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3654,Z7807,(R u66 (R u65 Z70 65) 66)⟩,⟨(R u96 Z1235 96),Z5201,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),(R Z6837 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2734,(R Z7331 u75 75),Z2734,Z2734⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3860,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1458 96),Z5402,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,(R Z6982 u89 89),Z2204,Z2204⟩,⟨(R Z2996 u121 121),(R Z7397 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z721,Z4859,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5703,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),Z7142,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3191,(R Z7579 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z1064 u17 17),Z5040,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1870,(R (R Z6586 u55 55) u119 119),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R (R Z7253 u55 55) u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,(R Z7700 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3710,(R (R Z7839 u55 55) u119 119),(R Z192 u67 67)⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6884,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2776,(R (R Z7348 u75 75) u89 89),Z2776,Z2776⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨(R Z1514 u89 89),Z5438,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2242,Z7004,Z2242,Z2242⟩,⟨Z3044,Z7448,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4909,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u66 Z1753 66),Z5839,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2390 112),(R Z7182 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3236 u55 55),(R (R Z7619 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1102,Z5069,Z1102,Z1102⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z7276,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7717 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z309,Z3763,Z309,Z309⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R (R Z2130 u97 97) u121 121),Z6907,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2885,(R Z7364 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z590,Z4749,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5503,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z7043,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,Z7487,Z3092,Z3092⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4946,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6241 u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2432 112),Z7202,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,Z7644,Z3320,Z3320⟩⟩,⟨⟨Z1142,Z5114,Z1142,Z1142⟩,⟨Z1958,(R Z6776 u75 75),Z1958,Z1958⟩,⟨(R Z2649 u50 50),(R Z7297 u75 75),(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3559,(R (R Z7737 u55 55) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z357,Z3827,Z357,Z357⟩,⟨(R u32 Z1418 32),Z5356,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2166,(R Z6927 u75 75),Z2166,Z2166⟩,⟨Z2916,(R Z7381 u75 75),Z2916,Z2916⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4793,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5575,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R Z7096 u89 89),Z2333,Z2333⟩,⟨Z3145,Z7525,Z3145,Z3145⟩⟩,⟨⟨Z1014,Z4998,Z1014,Z1014⟩,⟨Z1847,(R (R Z6388 u55 55) u119 119),Z1847,Z1847⟩,⟨(R u48 Z2471 48),(R (R Z7234 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3384,(R (R Z7682 u55 55) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z1188,Z5165,Z1188,Z1188⟩,⟨Z1984,(R (R Z6814 u55 55) u119 119),Z1984,Z1984⟩,⟨Z2679,(R Z7315 u75 75),Z2679,Z2679⟩,⟨Z3617,(R (R Z7772 u55 55) u119 119),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3661,(R (R Z7814 u55 55) u119 119),Z158⟩,⟨(R u96 Z1242 96),Z5209,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6852 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2744,(R Z7335 u75 75),Z2744,Z2744⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3865,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1484,Z5413,Z1484,Z1484⟩,⟨Z2210,(R Z6986 u89 89),Z2210,Z2210⟩,⟨Z3005,Z7424,Z3005,Z3005⟩⟩,⟨⟨Z749,Z4864,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5764,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R (R Z7163 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3202,(R Z7583 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z1070,Z5046,Z1070,Z1070⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6697 u55 55) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2553 113),Z7258,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7704 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3719,(R (R Z7849 u55 55) u119 119),(R (R Z272 u2 2) u5 5)⟩,⟨Z1317,Z5257,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R Z6890 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2783,(R (R Z7352 u75 75) u89 89),Z2783,Z2783⟩⟩,⟨⟨(R Z508 u73 73),Z3883,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1519,Z5442,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z7011,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3048 u121 121),Z7455,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4917,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u48 Z2404 48),(R Z7186 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R (R Z7629 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z1122,Z5078,Z1122,Z1122⟩,⟨Z1932,(R Z6764 u75 75),Z1932,Z1932⟩,⟨(R u113 Z2605 113),Z7282,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R Z7721 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z334,Z3769,Z334,Z334⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2136,(R (R Z6913 u55 55) u119 119),Z2136,Z2136⟩,⟨(R Z2891 u119 119),(R Z7369 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z614 u75 75),Z4758,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1559 96),Z5543,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),Z7047,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3101,(R (R Z7497 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4959,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1819,(R Z6259 u75 75),Z1819,Z1819⟩,⟨(R u112 Z2436 112),Z7209,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,Z7651,Z3333,Z3333⟩⟩,⟨⟨Z1146,Z5128,Z1146,Z1146⟩,⟨Z1966,Z6783,Z1966,Z1966⟩,⟨Z2662,(R Z7302 u75 75),Z2662,Z2662⟩,⟨Z3566,(R (R Z7744 u55 55) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z377,Z3832,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5374,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R Z6931 u75 75),Z2170,Z2170⟩,⟨Z2958,(R Z7385 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4803,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5592,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z7113,Z2338,Z2338⟩,⟨(R Z3153 u121 121),Z7536,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1019,Z5013,Z1019,Z1019⟩,⟨Z1852,Z6427,Z1852,Z1852⟩,⟨(R u112 Z2477 112),(R Z7238 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3394,(R Z7688 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z1198 u119 119),Z5172,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2001 u55 55),Z6823,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2687 49),(R Z7319 u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,(R (R Z7783 u55 55) u119 119),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3641,(R (R Z7793 u55 55) u119 119),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u32 Z1209 32),Z5181,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R Z6830 u89 89),Z2014,Z2014⟩,⟨(R u113 Z2712 113),(R Z7324 u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,Z3848,Z389,Z389⟩,⟨(R u96 Z1444 96),Z5391,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R Z6971 u89 89),Z2183,Z2183⟩,⟨(R Z2968 u50 50),(R Z7390 u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z697,Z4810,Z697,Z697⟩,⟨(R u96 Z1606 96),Z5680,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,(R Z7123 u89 89),Z2343,Z2343⟩,⟨Z3163,(R (R Z7553 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z1036,Z5029,Z1036,Z1036⟩,⟨Z1863,(R Z6511 u89 89),Z1863,Z1863⟩,⟨(R u49 Z2496 49),(R Z7243 u89 89),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3670,Z7822,(R (R Z165 u2 2) u3 3)⟩,⟨Z1258,Z5228,Z1258,Z1258⟩,⟨(R u48 Z2045 48),(R (R Z6865 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2759 u50 50),(R Z7340 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u9 Z463 9),Z3871,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨Z2226,(R Z6991 u89 89),Z2226,Z2226⟩,⟨Z3023,(R Z7437 u89 89),Z3023,Z3023⟩⟩,⟨⟨Z774,Z4885,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5775,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),(R Z7175 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,Z7590,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5058,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1905,Z6726,Z1905,Z1905⟩,⟨(R u113 Z2558 113),Z7264,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R Z7709 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3741,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1349,Z5275,Z1349,Z1349⟩,⟨Z2084,(R (R Z6897 u55 55) u119 119),Z2084,Z2084⟩,⟨(R Z2861 u55 55),(R Z7357 u75 75),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R u9 Z524 9),Z4734,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1530 32),Z5468,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z7030,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,Z7478,Z3073,Z3073⟩⟩,⟨⟨Z920,Z4924,Z920,Z920⟩,⟨(R (R Z1789 u3 3) u33 33),Z5963,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2409 48),Z7193,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7636 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1129,Z5087,Z1129,Z1129⟩,⟨Z1950,(R Z6769 u75 75),Z1950,Z1950⟩,⟨Z2628,(R (R Z7289 u55 55) u119 119),Z2628,Z2628⟩,⟨Z3519,(R Z7726 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3794,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1404,Z5332,Z1404,Z1404⟩,⟨Z2153,(R Z6920 u75 75),Z2153,Z2153⟩,⟨(R u49 Z2902 49),(R Z7374 u75 75),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z622,Z4766,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5563,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,(R Z7061 u75 75),Z2319,Z2319⟩,⟨Z3124,(R Z7515 u89 89),Z3124,Z3124⟩⟩,⟨⟨Z989,Z4977,Z989,Z989⟩,⟨Z1830,Z6315,Z1830,Z1830⟩,⟨(R u48 Z2460 48),(R (R Z7223 u55 55) u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3352,Z7662,Z3352,Z3352⟩⟩,⟨⟨Z1160,Z5137,Z1160,Z1160⟩,⟨Z1972,Z6796,Z1972,Z1972⟩,⟨Z2671,(R Z7307 u75 75),Z2671,Z2671⟩,⟨Z3589,(R (R Z7759 u55 55) u119 119),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3649,Z7803,(R u66 (R u65 Z67 65) 66)⟩,⟨(R u32 Z1221 32),Z5192,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u119 119),(R Z6834 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2725 113),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z405,Z3855,Z405,Z405⟩,⟨(R u96 Z1452 96),Z5397,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z6978 u55 55) u119 119),Z2189,Z2189⟩,⟨Z2989,(R (R (R Z7394 u55 55) u75 75) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z705,Z4824,Z705,Z705⟩,⟨(R u32 Z1635 32),Z5689,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2347,(R Z7127 u89 89),Z2347,Z2347⟩,⟨Z3182,(R Z7567 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z1041,Z5035,Z1041,Z1041⟩,⟨Z1867,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1867,Z1867⟩,⟨(R u113 Z2507 113),(R Z7247 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,(R Z7697 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3684,Z7832,Z185⟩,⟨(R u9 Z1270 9),Z5236,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2058 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2771,(R (R Z7345 u75 75) u89 89),Z2771,Z2771⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1508,Z5435,Z1508,Z1508⟩,⟨(R Z2237 u75 75),(R (R Z6997 u55 55) u119 119),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3033,(R Z7441 u89 89),Z3033,Z3033⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4899,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5819,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R Z7179 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3233 u55 55),(R (R Z7601 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1099,Z5065,Z1099,Z1099⟩,⟨(R (R Z1920 u69 69) u97 97),Z6750,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u49 Z2578 49),Z7271,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3760,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1358 u89 89),Z5291,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u9 Z2102 9),Z6903,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2878,(R Z7361 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z567,Z4744,Z567,Z567⟩,⟨(R u96 Z1546 96),Z5491,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),(R Z7037 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3080,(R (R Z7484 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z936,Z4933,Z936,Z936⟩,⟨Z1808,Z6175,Z1808,Z1808⟩,⟨(R u112 Z2429 112),(R (R Z7198 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7640 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1137,Z5109,Z1137,Z1137⟩,⟨Z1955,(R Z6773 u75 75),Z1955,Z1955⟩,⟨Z2646,(R Z7293 u75 75),Z2646,Z2646⟩,⟨Z3543,(R Z7730 u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z353,Z3813,Z353,Z353⟩,⟨(R (R Z1410 u75 75) u89 89),Z5339,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2162,(R Z6924 u75 75),Z2162,Z2162⟩,⟨(R u49 Z2910 49),(R Z7378 u75 75),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z637 9),Z4782,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1578 32),Z5568,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z7083,Z2330,Z2330⟩,⟨Z3134,(R Z7519 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z993,Z4994,Z993,Z993⟩,⟨Z1843,(R (R Z6385 u55 55) u119 119),Z1843,Z1843⟩,⟨(R u48 Z2466 48),Z7230,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3375,Z7675,Z3375,Z3375⟩⟩,⟨⟨Z1180,Z5153,Z1180,Z1180⟩,⟨Z1976,(R Z6807 u89 89),Z1976,Z1976⟩,⟨Z2676,(R Z7312 u75 75),Z2676,Z2676⟩,⟨Z3614,Z7766,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3656,(R (R Z7808 u55 55) u119 119),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u96 Z1236 96),Z5202,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u119 119),(R Z6838 u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2737,(R (R Z7332 u75 75) u89 89),Z2737,Z2737⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3861,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1463,Z5404,Z1463,Z1463⟩,⟨Z2205,(R Z6983 u89 89),Z2205,Z2205⟩,⟨(R Z2997 u121 121),(R (R Z7407 u55 55) u119 119),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z723,Z4860,Z723,Z723⟩,⟨(R u32 Z1640 32),Z5704,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2351 48),(R (R Z7148 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3192,(R Z7580 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5041,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,(R (R Z6588 u55 55) u119 119),Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z7255,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3713,Z7842,Z247⟩,⟨Z1312,Z5250,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z6885 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2780,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u66 Z500 66),Z3880,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R Z1515 u89 89),Z5439,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3045,(R (R Z7449 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4913,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u66 Z1756 66),Z5841,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2401,(R Z7183 u75 75),Z2401,Z2401⟩,⟨Z3249,(R (R Z7623 u55 55) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z1104,Z5071,Z1104,Z1104⟩,⟨Z1929,Z6757,Z1929,Z1929⟩,⟨(R u49 Z2591 49),Z7277,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R Z7718 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z310,Z3764,Z310,Z310⟩,⟨Z1369,Z5299,Z1369,Z1369⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6909,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2887 u119 119),(R Z7365 u75 75),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z591,Z4751,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5506,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z7044,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3093,Z7488,Z3093,Z3093⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4950,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6243 u75 75),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2433 112),(R Z7204 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,Z7646,Z3322,Z3322⟩⟩,⟨⟨Z1143,Z5116,Z1143,Z1143⟩,⟨Z1959,(R Z6778 u75 75),Z1959,Z1959⟩,⟨(R Z2651 u50 50),(R Z7298 u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3561,Z7738,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z365,Z3829,Z365,Z365⟩,⟨(R u32 Z1419 32),Z5357,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R (R (R Z6928 u55 55) u75 75) u119 119),Z2167,Z2167⟩,⟨Z2946,(R Z7382 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4797,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5582,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z7100,Z2334,Z2334⟩,⟨Z3147,(R (R Z7527 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z1015,Z4999,Z1015,Z1015⟩,⟨Z1848,(R Z6405 u89 89),Z1848,Z1848⟩,⟨(R u112 Z2472 112),Z7235,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3385,(R (R Z7683 u55 55) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z1191,Z5166,Z1191,Z1191⟩,⟨Z1988,(R Z6818 u89 89),Z1988,Z1988⟩,⟨Z2680,(R (R (R Z7316 u55 55) u75 75) u119 119),Z2680,Z2680⟩,⟨Z3618,Z7773,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3663,Z7816,Z159⟩,⟨(R u96 Z1244 96),Z5211,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6853,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2748,(R Z7336 u75 75),Z2748,Z2748⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3866,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1485,Z5414,Z1485,Z1485⟩,⟨Z2214,(R Z6987 u89 89),Z2214,Z2214⟩,⟨Z3006,Z7425,Z3006,Z3006⟩⟩,⟨⟨Z764,Z4866,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5766,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3204,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3204,Z3204⟩⟩,⟨⟨Z1083,Z5049,Z1083,Z1083⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6699 u55 55) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2554 113),Z7260,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z7705 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3733,(R (R Z7851 u55 55) u119 119),(R u66 Z284 66)⟩,⟨Z1325,Z5269,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6892,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2784,(R Z7353 u75 75),Z2784,Z2784⟩⟩,⟨⟨(R u9 Z516 9),Z3884,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1520 32),Z5454,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3049 u121 121),Z7456,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4919,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨(R u48 Z2405 48),(R Z7187 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3261 u119 119),Z7632,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1124,Z5080,Z1124,Z1124⟩,⟨Z1933,(R Z6765 u75 75),Z1933,Z1933⟩,⟨(R u113 Z2615 113),(R (R Z7283 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z7722 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z335,Z3771,Z335,Z335⟩,⟨Z1378,Z5309,Z1378,Z1378⟩,⟨Z2144,Z6916,Z2144,Z2144⟩,⟨Z2892,(R Z7370 u75 75),Z2892,Z2892⟩⟩,⟨⟨(R Z616 u75 75),Z4760,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1560 96),Z5544,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R (R Z7049 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3103,(R Z7501 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R Z984 u81 81),Z4971,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1820,(R Z6263 u75 75),Z1820,Z1820⟩,⟨(R u112 Z2437 112),Z7210,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,Z7652,Z3335,Z3335⟩⟩,⟨⟨Z1147,Z5131,Z1147,Z1147⟩,⟨Z1967,Z6784,Z1967,Z1967⟩,⟨Z2663,(R (R (R Z7303 u55 55) u75 75) u119 119),Z2663,Z2663⟩,⟨Z3568,Z7747,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z378,Z3835,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5376,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2171,Z6941,Z2171,Z2171⟩,⟨Z2959,(R Z7386 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z676,Z4804,Z676,Z676⟩,⟨(R u96 Z1602 96),Z5603,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,(R (R Z7114 u55 55) u119 119),Z2339,Z2339⟩,⟨(R Z3154 u121 121),Z7540,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1022,Z5014,Z1022,Z1022⟩,⟨Z1853,(R Z6503 u89 89),Z1853,Z1853⟩,⟨(R u112 Z2478 112),(R Z7239 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3395,(R Z7689 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z1199 u119 119),Z5173,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2002 u55 55),(R (R Z6825 u55 55) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2688 49),(R Z7320 u75 75),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3633,(R (R Z7787 u55 55) u119 119),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3642,Z7796,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u32 Z1210 32),Z5182,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,(R Z6831 u89 89),Z2016,Z2016⟩,⟨(R u113 Z2713 113),(R Z7325 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z3849,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5393,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z6972,Z2184,Z2184⟩,⟨(R Z2970 u50 50),(R Z7391 u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z702,Z4816,Z702,Z702⟩,⟨(R u96 Z1607 96),Z5685,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,(R (R (R Z7124 u55 55) u89 89) u119 119),Z2344,Z2344⟩,⟨Z3168,(R (R Z7557 u55 55) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z1037,Z5030,Z1037,Z1037⟩,⟨Z1864,(R (R (R Z6517 u55 55) u89 89) u119 119),Z1864,Z1864⟩,⟨(R u49 Z2499 49),(R (R (R Z7244 u55 55) u89 89) u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R Z7694 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3675,(R (R Z7823 u55 55) u119 119),(R u66 Z179 66)⟩,⟨(R u9 Z1260 9),Z5233,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2047 48),Z6869,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2762,(R Z7342 u75 75),Z2762,Z2762⟩⟩,⟨⟨(R u9 Z465 9),Z3873,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2227,Z6992,Z2227,Z2227⟩,⟨Z3025,(R Z7438 u89 89),Z3025,Z3025⟩⟩,⟨⟨(R Z775 u75 75),Z4887,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u112 Z2377 112),(R Z7176 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,(R (R Z7593 u55 55) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5059,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1911,(R (R Z6727 u55 55) u119 119),Z1911,Z1911⟩,⟨Z2574,Z7265,Z2574,Z2574⟩,⟨Z3488,(R Z7710 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3756,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1353,Z5285,Z1353,Z1353⟩,⟨(R u9 Z2090 9),Z6898,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2864 u55 55),(R (R (R Z7358 u55 55) u75 75) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u9 Z528 9),Z4737,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1531 32),Z5469,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R (R Z7032 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,(R (R Z7479 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R u66 Z923 66),Z4929,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z6057 u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u48 Z2410 48),Z7194,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7637 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1130,Z5089,Z1130,Z1130⟩,⟨Z1951,(R Z6770 u75 75),Z1951,Z1951⟩,⟨Z2634,Z7290,Z2634,Z2634⟩,⟨Z3521,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3799,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5333,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2156,(R (R Z6921 u75 75) u89 89),Z2156,Z2156⟩,⟨(R u49 Z2904 49),(R Z7375 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z624 9),Z4768,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1575 32),Z5564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R Z7062 u75 75),Z2326,Z2326⟩,⟨Z3126,(R Z7516 u89 89),Z3126,Z3126⟩⟩,⟨⟨Z990,Z4979,Z990,Z990⟩,⟨Z1832,Z6319,Z1832,Z1832⟩,⟨(R u48 Z2461 48),(R Z7227 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R (R Z7663 u55 55) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R Z1173 u55 55),Z5149,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1973,Z6797,Z1973,Z1973⟩,⟨Z2672,(R (R Z7309 u75 75) u89 89),Z2672,Z2672⟩,⟨Z3591,Z7761,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3651,(R (R Z7804 u55 55) u119 119),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1229 96),Z5196,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2026 u119 119),(R (R (R Z6835 u55 55) u89 89) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2726 113),(R Z7329 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3858,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1456 96),Z5399,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,Z6979,Z2192,Z2192⟩,⟨(R Z2993 u121 121),(R Z7395 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z706,Z4842,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5691,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,(R (R Z7133 u55 55) u119 119),Z2348,Z2348⟩,⟨Z3184,(R (R Z7574 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z1042,Z5036,Z1042,Z1042⟩,⟨Z1868,(R (R Z6554 u55 55) u119 119),Z1868,Z1868⟩,⟨(R u113 Z2511 113),Z7249,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R Z7698 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z186,Z3704,(R (R Z7837 u55 55) u119 119),Z186⟩,⟨(R u9 Z1273 9),Z5241,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2061 112),(R (R Z6880 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2774,(R (R Z7346 u75 75) u89 89),Z2774,Z2774⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨Z1512,Z5436,Z1512,Z1512⟩,⟨(R Z2238 u75 75),Z6998,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3034,(R Z7442 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4904,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5827,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z7180 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R (R Z7608 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z1100,Z5066,Z1100,Z1100⟩,⟨(R (R Z1922 u69 69) u97 97),Z6751,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z7274 u55 55) u119 119),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7715 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z300,Z3761,Z300,Z300⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨(R Z2104 u33 33),Z6905,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2879,(R Z7362 u75 75),Z2879,Z2879⟩⟩,⟨⟨Z581,Z4745,Z581,Z581⟩,⟨(R u96 Z1547 96),Z5492,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),Z7041,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3081,(R (R Z7485 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z941,Z4935,Z941,Z941⟩,⟨(R Z1812 u97 97),(R Z6189 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2430 112),Z7199,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7641 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1140,Z5111,Z1140,Z1140⟩,⟨Z1956,(R Z6774 u75 75),Z1956,Z1956⟩,⟨Z2647,(R Z7294 u75 75),Z2647,Z2647⟩,⟨Z3553,(R Z7731 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z354,Z3823,Z354,Z354⟩,⟨(R Z1411 u75 75),Z5353,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2164,(R Z6925 u75 75),Z2164,Z2164⟩,⟨(R u49 Z2911 49),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z654,Z4789,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5570,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,Z7090,Z2331,Z2331⟩,⟨Z3139,(R Z7520 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z999,Z4995,Z999,Z999⟩,⟨Z1845,(R (R Z6386 u55 55) u119 119),Z1845,Z1845⟩,⟨(R u48 Z2468 48),Z7232,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3378,(R (R Z7678 u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z1185,Z5155,Z1185,Z1185⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨Z2677,(R Z7313 u75 75),Z2677,Z2677⟩,⟨Z3615,Z7767,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3658,(R (R Z7812 u55 55) u119 119),(R u66 Z87 66)⟩,⟨(R u96 Z1238 96),Z5206,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R (R Z6844 u55 55) u119 119),Z2030,Z2030⟩,⟨Z2742,(R Z7333 u75 75),Z2742,Z2742⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3862,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,Z5406,Z1466,Z1466⟩,⟨Z2206,(R Z6984 u89 89),Z2206,Z2206⟩,⟨Z2999,(R Z7412 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z747,Z4861,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5707,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3193,(R Z7581 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5043,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1873,(R (R Z6658 u55 55) u119 119),Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z7256,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,(R Z7702 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z262,Z3715,(R (R Z7844 u55 55) u119 119),Z262⟩,⟨Z1315,Z5251,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6887,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2781,(R (R Z7350 u75 75) u89 89),Z2781,Z2781⟩⟩,⟨⟨(R u66 Z502 66),Z3881,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R Z1517 u89 89),Z5440,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2247 48),Z7006,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3046 u121 121),Z7451,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4914,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u66 Z1758 66),Z5848,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u48 Z2402 48),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3250,(R (R Z7627 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z1105,Z5072,Z1105,Z1105⟩,⟨Z1930,Z6758,Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R (R Z7279 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z320,Z3765,Z320,Z320⟩,⟨Z1371,Z5301,Z1371,Z1371⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6911,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2888 u119 119),(R (R (R Z7366 u55 55) u75 75) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R Z612 u75 75),Z4752,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1557 96),Z5525,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),Z7045,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3094,(R Z7490 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z967,Z4951,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6249 u75 75) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),Z7206,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,(R (R Z7648 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z1144,Z5122,Z1144,Z1144⟩,⟨Z1960,Z6781,Z1960,Z1960⟩,⟨(R Z2652 u50 50),(R Z7299 u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3563,Z7739,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z366,Z3830,Z366,Z366⟩,⟨(R u32 Z1420 32),Z5361,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,(R Z6929 u75 75),Z2168,Z2168⟩,⟨Z2950,(R Z7383 u75 75),Z2950,Z2950⟩⟩,⟨⟨(R Z667 u73 73),Z4800,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5583,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,(R (R Z7103 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3151,Z7533,Z3151,Z3151⟩⟩,⟨⟨Z1016,Z5000,Z1016,Z1016⟩,⟨Z1850,(R Z6407 u89 89),Z1850,Z1850⟩,⟨(R u112 Z2473 112),Z7236,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3388,(R (R Z7684 u55 55) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R Z1196 u119 119),Z5168,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1990,Z6819,Z1990,Z1990⟩,⟨Z2681,(R Z7317 u75 75),Z2681,Z2681⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3665,Z7817,Z160⟩,⟨(R u96 Z1245 96),Z5214,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6857,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2750,(R Z7337 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3868,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1486,Z5417,Z1486,Z1486⟩,⟨Z2217,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2217,Z2217⟩,⟨Z3007,Z7429,Z3007,Z3007⟩⟩,⟨⟨Z765,Z4876,Z765,Z765⟩,⟨(R u96 Z1648 96),Z5768,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7171,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3205,(R Z7585 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5052,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6715 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2555 113),(R (R Z7261 u55 55) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z7706 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3735,Z7852,(R u66 Z285 66)⟩,⟨Z1327,Z5270,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z6894,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2785,(R Z7354 u75 75),Z2785,Z2785⟩⟩,⟨⟨Z518,Z3885,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3051 u121 121),(R (R Z7457 u55 55) u119 119),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4920,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1771,Z5862,Z1771,Z1771⟩,⟨(R u48 Z2406 48),Z7190,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3262 u119 119),(R Z7633 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1125,Z5081,Z1125,Z1125⟩,⟨Z1934,(R Z6766 u75 75),Z1934,Z1934⟩,⟨(R u113 Z2616 113),Z7286,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3510,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z336,Z3773,Z336,Z336⟩,⟨Z1380,Z5312,Z1380,Z1380⟩,⟨Z2145,(R Z6917 u75 75),Z2145,Z2145⟩,⟨(R u49 Z2895 49),(R Z7371 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z617,Z4761,Z617,Z617⟩,⟨(R u96 Z1561 96),Z5547,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,Z7051,Z2306,Z2306⟩,⟨Z3104,(R (R Z7508 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4972,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1821,(R Z6265 u75 75),Z1821,Z1821⟩,⟨(R u48 Z2456 48),(R (R Z7211 u55 55) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R (R Z7656 u55 55) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z1148,Z5132,Z1148,Z1148⟩,⟨Z1969,Z6787,Z1969,Z1969⟩,⟨Z2665,(R Z7304 u75 75),Z2665,Z2665⟩,⟨Z3572,(R (R Z7750 u55 55) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z379,Z3839,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5378,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2172,(R (R Z6955 u55 55) u119 119),Z2172,Z2172⟩,⟨Z2962,(R Z7387 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z692,Z4807,Z692,Z692⟩,⟨(R u96 Z1603 96),Z5614,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,(R Z7118 u89 89),Z2340,Z2340⟩,⟨(R Z3156 u121 121),(R (R Z7542 u55 55) u119 119),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1023,Z5015,Z1023,Z1023⟩,⟨Z1854,(R Z6505 u89 89),Z1854,Z1854⟩,⟨(R u112 Z2481 112),(R Z7240 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3397,(R Z7690 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z1200 u119 119),Z5174,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2004,Z6826,Z2004,Z2004⟩,⟨(R u49 Z2698 49),(R (R Z7321 u75 75) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3644,(R (R Z7799 u55 55) u119 119),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u32 Z1218 32),Z5188,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R Z6832 u89 89),Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z7326 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z403,Z3852,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5395,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z6974,Z2185,Z2185⟩,⟨(R Z2971 u50 50),(R (R (R Z7392 u55 55) u75 75) u119 119),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z703,Z4819,Z703,Z703⟩,⟨(R u96 Z1608 96),Z5686,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,(R Z7125 u89 89),Z2345,Z2345⟩,⟨Z3179,(R (R Z7563 u55 55) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z1038,Z5032,Z1038,Z1038⟩,⟨Z1865,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1865,Z1865⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7245 u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3436,(R Z7695 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3679,(R (R Z7829 u55 55) u119 119),(R u66 Z182 66)⟩,⟨(R u9 Z1264 9),Z5234,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2048 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2763,(R (R Z7343 u75 75) u89 89),Z2763,Z2763⟩⟩,⟨⟨(R u9 Z466 9),Z3874,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1502,Z5433,Z1502,Z1502⟩,⟨Z2229,Z6994,Z2229,Z2229⟩,⟨Z3030,(R Z7439 u89 89),Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4888,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5784,Z1723,Z1723⟩,⟨(R u112 Z2385 112),(R (R Z7177 u75 75) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5060,Z1095,Z1095⟩,⟨(R Z1918 u97 97),(R (R Z6744 u55 55) u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2575,Z7266,Z2575,Z2575⟩,⟨Z3489,(R Z7711 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3758,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1354 u89 89),Z5286,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u9 Z2093 9),Z6899,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2865 u55 55),(R Z7359 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z531,Z4741,Z531,Z531⟩,⟨(R u32 Z1532 32),Z5470,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,Z7482,Z3077,Z3077⟩⟩,⟨⟨(R u66 Z926 66),Z4930,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1796,(R Z6059 u89 89),Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z7196,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7638 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1131,Z5107,Z1131,Z1131⟩,⟨Z1953,(R Z6771 u75 75),Z1953,Z1953⟩,⟨Z2638,Z7291,Z2638,Z2638⟩,⟨Z3524,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3800,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1408 u89 89),Z5334,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2158,(R Z6922 u75 75),Z2158,Z2158⟩,⟨(R u49 Z2907 49),(R Z7376 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z628,Z4774,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5565,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2327,Z2327⟩,⟨Z3130,(R Z7517 u89 89),Z3130,Z3130⟩⟩,⟨⟨Z991,Z4985,Z991,Z991⟩,⟨Z1834,(R Z6357 u89 89),Z1834,Z1834⟩,⟨(R u48 Z2462 48),Z7228,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,(R (R Z7669 u55 55) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z1175,Z5150,Z1175,Z1175⟩,⟨Z1974,Z6800,Z1974,Z1974⟩,⟨Z2673,(R Z7310 u75 75),Z2673,Z2673⟩,⟨Z3596,(R (R Z7764 u55 55) u119 119),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3653,Z7805,(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1232 96),Z5200,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u119 119),(R Z6836 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2731 u119 119),(R Z7330 u75 75),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3859,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1457 96),Z5401,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2199,Z6980,Z2199,Z2199⟩,⟨(R Z2994 u121 121),(R Z7396 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z720,Z4847,Z720,Z720⟩,⟨(R u32 Z1638 32),Z5692,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z7138,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3189,(R Z7578 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z1046,Z5038,Z1046,Z1046⟩,⟨Z1869,(R (R Z6556 u55 55) u119 119),Z1869,Z1869⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7252,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3452,(R Z7699 u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z187,Z3708,(R (R Z7838 u55 55) u119 119),Z187⟩,⟨(R Z1276 u17 17),Z5242,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2064 112),Z6882,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2775,(R (R Z7347 u75 75) u89 89),Z2775,Z2775⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R Z1513 u89 89),Z5437,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R Z2240 u75 75),Z6999,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3035,(R Z7443 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4907,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5833,Z1749,Z1749⟩,⟨(R u112 Z2389 112),(R Z7181 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3235 u55 55),(R (R Z7614 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1101,Z5067,Z1101,Z1101⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6753 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u49 Z2589 49),Z7275,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,(R Z7716 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z308,Z3762,Z308,Z308⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨Z2110,(R Z6906 u89 89),Z2110,Z2110⟩,⟨Z2882,(R Z7363 u75 75),Z2882,Z2882⟩⟩,⟨⟨Z588,Z4747,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5499,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),(R Z7042 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3086,Z7486,Z3086,Z3086⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4940,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6191 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2431 112),Z7201,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3318,(R Z7642 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z1141,Z5113,Z1141,Z1141⟩,⟨Z1957,(R (R (R Z6775 u55 55) u75 75) u119 119),Z1957,Z1957⟩,⟨Z2648,(R (R Z7296 u75 75) u89 89),Z2648,Z2648⟩,⟨Z3557,(R Z7732 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z356,Z3826,Z356,Z356⟩,⟨(R (R Z1412 u75 75) u89 89),Z5354,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2165,(R Z6926 u75 75),Z2165,Z2165⟩,⟨(R u49 Z2913 49),(R Z7380 u75 75),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z660,Z4791,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5571,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R (R Z7091 u55 55) u119 119),Z2332,Z2332⟩,⟨Z3141,(R Z7521 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z1005,Z4996,Z1005,Z1005⟩,⟨Z1846,(R (R Z6387 u55 55) u119 119),Z1846,Z1846⟩,⟨(R u48 Z2469 48),Z7233,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3380,Z7681,Z3380,Z3380⟩⟩,⟨⟨Z1186,Z5156,Z1186,Z1186⟩,⟨Z1978,Z6809,Z1978,Z1978⟩,⟨Z2678,(R Z7314 u75 75),Z2678,Z2678⟩,⟨Z3616,Z7768,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3660,(R (R Z7813 u55 55) u119 119),Z141⟩,⟨(R u96 Z1241 96),Z5208,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z6850,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2743,(R Z7334 u75 75),Z2743,Z2743⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z3863,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1483,Z5407,Z1483,Z1483⟩,⟨Z2209,(R Z6985 u89 89),Z2209,Z2209⟩,⟨Z3004,(R Z7423 u89 89),Z3004,Z3004⟩⟩,⟨⟨Z748,Z4862,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5761,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R (R Z7159 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3194,(R Z7582 u89 89),Z3194,Z3194⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5045,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1874,(R (R Z6660 u55 55) u119 119),Z1874,Z1874⟩,⟨(R u113 Z2552 113),Z7257,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z7703 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3716,(R (R Z7845 u55 55) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨Z1316,Z5256,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6889,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2782,(R (R Z7351 u75 75) u89 89),Z2782,Z2782⟩⟩,⟨⟨(R u66 Z503 66),Z3882,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R Z1518 u89 89),Z5441,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2248 48),Z7010,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3047 u121 121),Z7452,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z883,Z4915,Z883,Z883⟩,⟨(R Z1759 u97 97),Z5849,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2403 48),(R Z7185 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3253,(R (R Z7628 u55 55) u119 119),Z3253,Z3253⟩⟩,⟨⟨Z1114,Z5076,Z1114,Z1114⟩,⟨Z1931,(R (R Z6760 u55 55) u119 119),Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z7280,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3503,(R Z7720 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3767,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1374,Z5302,Z1374,Z1374⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6912,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2890 u119 119),(R Z7367 u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z613 u75 75),Z4754,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1558 96),Z5530,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),Z7046,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,Z7491,Z3099,Z3099⟩⟩,⟨⟨Z971,Z4953,Z971,Z971⟩,⟨Z1818,(R Z6257 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z7208,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,Z7649,Z3328,Z3328⟩⟩,⟨⟨Z1145,Z5125,Z1145,Z1145⟩,⟨Z1962,(R Z6782 u89 89),Z1962,Z1962⟩,⟨Z2659,(R Z7300 u75 75),Z2659,Z2659⟩,⟨Z3564,Z7743,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z375,Z3831,Z375,Z375⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2169,(R Z6930 u75 75),Z2169,Z2169⟩,⟨Z2956,(R (R (R Z7384 u55 55) u75 75) u119 119),Z2956,Z2956⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4802,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,(R Z7107 u89 89),Z2337,Z2337⟩,⟨(R Z3152 u121 121),(R (R Z7535 u55 55) u119 119),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1017,Z5001,Z1017,Z1017⟩,⟨Z1851,Z6425,Z1851,Z1851⟩,⟨(R u112 Z2474 112),Z7237,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3390,Z7687,Z3390,Z3390⟩⟩,⟨⟨(R Z1197 u119 119),Z5170,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z1998 u55 55),Z6821,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u49 Z2686 49),(R Z7318 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R (R Z7778 u55 55) u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3666,Z7818,Z161⟩,⟨(R u96 Z1247 96),Z5217,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z6862,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2754,(R Z7338 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3869,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1489,Z5418,Z1489,Z1489⟩,⟨Z2218,(R Z6989 u89 89),Z2218,Z2218⟩,⟨Z3018,(R Z7434 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z770,Z4881,Z770,Z770⟩,⟨(R u96 Z1649 96),Z5770,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z7173 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3206,(R Z7586 u89 89),Z3206,Z3206⟩⟩,⟨⟨(R Z1090 u81 81),Z5053,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,(R Z6720 u89 89),Z1899,Z1899⟩,⟨(R u113 Z2556 113),Z7262,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7707 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3738,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1330,Z5271,Z1330,Z1330⟩,⟨Z2079,Z6895,Z2079,Z2079⟩,⟨Z2786,(R Z7355 u75 75),Z2786,Z2786⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5460,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z7022,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,Z7460,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4921,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5871,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2407 48),(R Z7191 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7634 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1127,Z5082,Z1127,Z1127⟩,⟨Z1943,(R Z6767 u75 75),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z7287 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3515,(R Z7724 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z346,Z3774,Z346,Z346⟩,⟨Z1385,Z5314,Z1385,Z1385⟩,⟨Z2146,(R Z6918 u75 75),Z2146,Z2146⟩,⟨(R u49 Z2898 49),(R Z7372 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z618,Z4762,Z618,Z618⟩,⟨Z1572,Z5549,Z1572,Z1572⟩,⟨Z2312,(R Z7058 u75 75),Z2312,Z2312⟩,⟨Z3105,(R Z7513 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4973,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1822,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1822,Z1822⟩,⟨(R u48 Z2457 48),(R Z7216 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,Z7658,Z3339,Z3339⟩⟩,⟨⟨Z1149,Z5134,Z1149,Z1149⟩,⟨Z1970,(R (R Z6789 u55 55) u119 119),Z1970,Z1970⟩,⟨Z2668,(R Z7305 u75 75),Z2668,Z2668⟩,⟨Z3575,Z7753,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z380,Z3842,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5380,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,(R Z6960 u89 89),Z2176,Z2176⟩,⟨Z2965,(R (R (R Z7388 u55 55) u75 75) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z694,Z4808,Z694,Z694⟩,⟨(R u96 Z1604 96),Z5666,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,(R Z7120 u89 89),Z2341,Z2341⟩,⟨(R Z3157 u121 121),Z7546,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1024,Z5017,Z1024,Z1024⟩,⟨Z1856,(R Z6507 u89 89),Z1856,Z1856⟩,⟨(R u112 Z2487 112),(R Z7241 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3399,(R Z7691 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1201,Z5177,Z1201,Z1201⟩,⟨Z2007,Z6827,Z2007,Z2007⟩,⟨(R u49 Z2699 49),(R Z7322 u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3637,(R (R Z7791 u55 55) u119 119),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28506 ok28506)
