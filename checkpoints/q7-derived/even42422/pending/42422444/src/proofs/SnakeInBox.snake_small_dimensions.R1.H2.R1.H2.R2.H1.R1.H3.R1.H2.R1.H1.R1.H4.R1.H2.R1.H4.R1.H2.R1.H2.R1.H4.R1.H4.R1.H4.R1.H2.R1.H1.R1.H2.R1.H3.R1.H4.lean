import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34549 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 3408249) (lf 945840591525789722) (lf 22541666230281)) (node (lf 133603213615283) (lf 9371765739143089799212) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948553) (lf 17247289366) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 765688905285681164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 98966516727957) (lf 8043708236831480463376) (lf 107759522054182) (lf 98966516727957)) (node (lf 12416622745) (lf 9372062977818008420398) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 141298653020198) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 127550328324110) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915351) (lf 6715371533333206204444) (lf 9224471008630530801706) (lf 52228882915351)) (node (lf 12819325111) (lf 9371900864724097204300) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1044942876494856260) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711701987074490430) (lf 115456103563278) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128655344124075) (lf 9371765731446508404766) (lf 1108015258624966764) (lf 128655344124075)) (node (lf 15638143177) (lf 882794047046451212) (lf 15638143177) (lf 15638143177)) (node (lf 8121032777) (lf 127550328258568) (lf 8121032777) (lf 8121032777)) (node (lf 3522861) (lf 765696601867108374) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155085) (lf 3506557) (lf 1062939679260983332) (lf 1155085)) (node (lf 134702591025331) (lf 9298113870836938735660) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055538430163) (lf 135250735710230) (lf 133055538430163) (lf 133055538430163)) (node (lf 16309182643) (lf 1062926485121449996) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 6862900447727854010392) (lf 1126015363751493670) (lf 119309428007061)) (node (lf 103916399648923) (lf 9371846809433940754486) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 134151224066086) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979451) (lf 1044925280483049486) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1098976173398802482) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9298239990318203011150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 141300801060938) (lf 778329) (lf 778329)) (node (lf 3187075) (lf 1126035154961088526) (lf 3187075) (lf 3187075))) (node (node (lf 103915460059277) (lf 8043708244528061857822) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 90170758299662) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 7382286344) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522881) (lf 909820588183601174) (lf 3522881) (lf 3522881)))) (node (node (node (lf 3154255887) (lf 6641530507245635469328) (lf 7748542328248197529636) (lf 3154255887)) (node (lf 9002857884217955877012) (lf 9371765740242601426990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1062938033081122842) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 9224254819355742208012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6107389979) (lf 8043591147639215128600) (lf 7453286339975785627690) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 9372080996614564446262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1157552658992398378) (lf 122610245001371) (lf 122610245001371)) (node (lf 138005018534075) (lf 801734195516096526) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 125356406571173) (lf 9150566931048665137180) (lf 945866979804856394) (lf 125356406571173)) (node (lf 9445588753034933305504) (lf 88520619204628) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 127554154250344) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 1044916484390043668) (lf 3178773) (lf 3178773))) (node (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 10805428238) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 945866977925742600) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195219) (lf 115456103563286) (lf 3195219) (lf 3195219)))) (node (node (node (lf 114910844559501) (lf 8043564121643404345360) (lf 1062942977795899430) (lf 114910844559501)) (node (lf 1107989974287311026) (lf 9298086850338686091310) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384979) (lf 1157536165915082788) (lf 14564384979) (lf 14564384979)) (node (lf 69826975031351) (lf 81366410756110) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069837) (lf 6346391615862070296604) (lf 9224281857446180896810) (lf 51129237069837)) (node (lf 16980091067) (lf 9372062984415078187066) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 1157540564901183538) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 1107983372787269646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1044936280432255140) (lf 7895990176750040891422) (lf 9003056058540317540434) (lf 1044936280432255140)) (node (lf 125358554316997) (lf 141303082745864) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906676933) (lf 137449758998638) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 8560199058696801173524) (lf 3195173) (lf 3195173))) (node (node (lf 11879702701) (lf 7896107275837910876200) (lf 11879702701) (lf 11879702701)) (node (lf 122059751022794) (lf 909808493555621908) (lf 122059751022794) (lf 122059751022794)) (node (lf 8855504637150434525356) (lf 76968364195852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244397) (lf 909811792090546202) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1188989886728896521) (lf 3506553) (lf 9076843004048964386842) (lf 1188989886728896521)) (node (lf 133053390684339) (lf 9371783753541599313964) (lf 133053390684339) (lf 133053390684339)) (node (lf 1728595) (lf 107762944606230) (lf 1728595) (lf 1728595)) (node (lf 1153054011597390000) (lf 6272586616372495335436) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 954862087519273109) (lf 9371927853336512643088) (lf 945866977925742630) (lf 954862087519273109)) (node (lf 16711622809) (lf 8043618184630142189620) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 141300398063654) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 84664945688590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696838159) (lf 6862963500321660567580) (lf 7748542335944778924082) (lf 34636696838159)) (node (lf 12819292335) (lf 9371927886321861476428) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 141300398407748) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 127550731649038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 1044923633632083980) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 801722100888010760) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 1044925280483049494) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 1125990074983694372) (lf 42333143965709)) (node (lf 134702322573477) (lf 9150666019036560490540) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 738678859909857306) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 1125976880844161036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118759605141657) (lf 6420223625954293252120) (lf 1108013059601661990) (lf 118759605141657)) (node (lf 105015911276715) (lf 9150512902146787754038) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072629275) (lf 137449758998566) (lf 67626072629275) (lf 67626072629275)) (node (lf 1702428837122097210) (lf 1125990074983677966) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1315079681447624741) (lf 7822257242551085383708) (lf 945863681269973060) (lf 1315079681447624741)) (node (lf 1564833) (lf 9150666041026793046100) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 1157562556744679498) (lf 729169) (lf 729169)) (node (lf 3416479) (lf 81371242610708) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577741) (lf 8855401012569777553438) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625468997) (lf 141298653020174) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 909820588183601160) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 909824986230177814) (lf 3227973) (lf 3227973)))) (node (node (node (lf 43433863553039) (lf 6641539514444890226704) (lf 945846089083928612) (lf 43433863553039)) (node (lf 65424767508519) (lf 9297996778346138517550) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1098966830100152346) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 909804097925365772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120409073885339) (lf 8855256894083166552088) (lf 7453367404769078444074) (lf 120409073885339)) (node (lf 4094124085) (lf 8855364999165921312826) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 141298653577258) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372081034555501002938) (lf 1044928579017981966) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1324087980348211239) (lf 6862945487022662680606) (lf 9003056054142271029322) (lf 1324087980348211239)) (node (lf 1459212463857270853) (lf 88520081375240) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105553) (lf 1108013062487457896) (lf 2105553) (lf 2105553)) (node (lf 3211543) (lf 7231889370199221420052) (lf 3211543) (lf 3211543))) (node (node (lf 104465417232554) (lf 6715425583125804515368) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306960629901) (lf 141303619682318) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1107996566926999560) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342675) (lf 127550731649046) (lf 3342675) (lf 3342675)))) (node (node (node (lf 936845490254913676) (lf 7600878292670588829712) (lf 1125993373518610470) (lf 936845490254913676)) (node (lf 135252682399922) (lf 9150539919346505515054) (lf 135252682399922) (lf 135252682399922)) (node (lf 16577650899) (lf 1157552658589745188) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672215) (lf 945837291111350286) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86322065875085) (lf 6862900449926877265948) (lf 9076743933653255077930) (lf 86322065875085)) (node (lf 12684992669) (lf 8855365006862502707272) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1157554858552557618) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 1098986069003108366) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1044936280432255140) (lf 6715425577628246376478) (lf 1098993765584846930) (lf 1044936280432255140)) (node (lf 1761487) (lf 141303619682312) (lf 1761487) (lf 1761487)) (node (lf 15369543845) (lf 1126035157578367094) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 9224281845351552991252) (lf 3326245) (lf 3326245))) (node (node (lf 11879686313) (lf 8855364989270316662824) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1044923634168954900) (lf 7583965261) (lf 7583965261)) (node (lf 8523751535) (lf 909804095508955148) (lf 8523751535) (lf 8523751535)) (node (lf 3408241) (lf 84669777625114) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 352269) (lf 3244411) (lf 1107970178648227866) (lf 352269)) (node (lf 64324987412517) (lf 8043699245025388494892) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 127554154201110) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846332147) (lf 738667307253137420) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 1098989367538040870) (lf 47832447049751)) (node (lf 34638576050203) (lf 9371864822732938641460) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564270233) (lf 141300800765990) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 1044919782924828686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999903581619609754) (lf 9371729701549977747484) (lf 9076707909254282559538) (lf 999903581619609754)) (node (lf 17114325167) (lf 9298276018015710412876) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 1126007669787672644) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 129749754937358) (lf 1056895) (lf 1056895))) (node (node (lf 90673421238059478307651596) (lf 9150422816960100646942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129206509478091) (lf 1098966829160628236) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803273) (lf 765696601867108360) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 93461307244566) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552868493) (lf 5829855753602429288464) (lf 9076563786369625047076) (lf 112711552868493)) (node (lf 134702591025301) (lf 7379517380278345973806) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 1157518573057687578) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675407238955171892) (lf 765688909849247756) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 7895963151853741735960) (lf 1108015258624950310) (lf 32437673631771)) (node (lf 138001528610987) (lf 8855401025763917086774) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733439131) (lf 882798996258062378) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 111055640772622) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 99517413531813) (lf 9150422815860589019164) (lf 1044942873072304196) (lf 99517413531813)) (node (lf 1548449) (lf 9150666042126304673878) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 115459526344786) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 6936768500368374268044) (lf 9298140884738121613342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 141300398063630) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126029664986939562) (lf 97863917256712) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3408201) (lf 107759522054166) (lf 3408201) (lf 3408201)))) (node (node (node (lf 43433863667727) (lf 7895918111459421437968) (lf 1098968476817408036) (lf 43433863667727)) (node (lf 65424633258023) (lf 8855337970971087274030) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 1125988427864424474) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040562678857908) (lf 1044912086746726412) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952629915) (lf 9371864807339775852568) (lf 9002893906963499352106) (lf 981886983952629915)) (node (lf 4094074909) (lf 9371900854828492554298) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675162) (lf 1157560355573907498) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1107978974740693006) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 9297915704756752678942) (lf 1098989367538335818) (lf 22542605918217)) (node (lf 117111747322053) (lf 88521021014024) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 141303082762348) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 765693307895758868) (lf 3490073) (lf 3490073))) (node (node (lf 12752126127) (lf 7379517376979811090472) (lf 12752126127) (lf 12752126127)) (node (lf 8707854109071898132620) (lf 141304022384654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 1126027458379579400) (lf 139104396091565) (lf 139104396091565)) (node (lf 3318163) (lf 134148204118038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 46732801155093) (lf 9297978747454954586128) (lf 1044932977064558630) (lf 46732801155093)) (node (lf 3825541145) (lf 9371909855430677545006) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 141298250924068) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 1098959680723648526) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103914386137229) (lf 7822131141761518780444) (lf 9076843012845057409066) (lf 103914386137229)) (node (lf 4228341807) (lf 8855401035659521736776) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1157559256599134258) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 1044946171204288526) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1342104577880981547) (lf 7896017198347805163550) (lf 1062977062791118952) (lf 1342104577880981547)) (node (lf 48933166948361) (lf 725160913262510092) (lf 48933166948361) (lf 48933166948361)) (node (lf 860199) (lf 1062926485121237000) (lf 860199) (lf 860199)) (node (lf 3326247) (lf 1044916484793237524) (lf 3326247) (lf 3326247))) (node (node (lf 16174686377) (lf 8855401018067335692328) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 88520619048980) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 76973196034060) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506545) (lf 6567806586843004485658) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 614415) (lf 3391869) (lf 882795691481808932) (lf 614415)) (node (lf 93091568025198314593337364) (lf 8855364991469339918380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605361361107) (lf 10805428246) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 882782497342275596) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 8043483061248158040088) (lf 1062964968028782630) (lf 13745439023113)) (node (lf 67623924949019) (lf 9297996782744185028662) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978131) (lf 141302814277670) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854497302006923448) (lf 90162503909390) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270365) (lf 8043591149838238384156) (lf 1044932977467654194) (lf 270365)) (node (lf 516153) (lf 9150548944137946316878) (lf 516153) (lf 516153)) (node (lf 17114587343) (lf 1044946175029739594) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 135247849963534) (lf 2105599) (lf 2105599))) (node (node (lf 130304007577771) (lf 9150485867354883948574) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860593524939) (lf 1125988426924900364) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117024664621449416) (lf 93461307244552) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408193) (lf 127550328455190) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112161729937549) (lf 7822104113566684741648) (lf 7748515306650433257508) (lf 112161729937549)) (node (lf 6936804533563976614036) (lf 8043600166933097791534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 909815645750247450) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 9224173754562449391628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 50031738724379) (lf 9371729699350954491928) (lf 1108019656671526950) (lf 50031738724379)) (node (lf 138001260109979) (lf 9371927874227233570870) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066955) (lf 1157536166317735978) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 7382286350) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967590600869) (lf 8043699236229295472668) (lf 1098986069003452484) (lf 98967590600869)) (node (lf 2105529) (lf 9372063002007264231514) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1157560358258262098) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 765693303332323348) (lf 3440913) (lf 3440913))) (node (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 115459526115342) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1062957271447273480) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 1062960569982205974) (lf 3244363) (lf 3244363)))) (node (node (node (lf 82208726765350394861289480) (lf 7379454313390888255504) (lf 882798990016725030) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855638) (lf 9371864819434403758126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 801730904430362660) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 1098955282677874700) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944730714125) (lf 9371909843336049639448) (lf 8707773023381373927466) (lf 15944730714125)) (node (lf 8389107741) (lf 9298140900131284402234) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1157532868319674418) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366109) (lf 1044932977064558606) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 89464347826477860678565896) (lf 6641611579735509680158) (lf 9224471026222716846154) (lf 89464347826477860678565896)) (node (lf 1026937276964864197) (lf 97867339808776) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443580645) (lf 1157562559026380908) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925))) (node (node (lf 7583703085) (lf 9150404808059149271080) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 88520618459156) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307497500845) (lf 666609712007069708) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473761) (lf 738675008666370074) (lf 3473761) (lf 3473761)))) (node (node (node (lf 99516339658901) (lf 8043681215233716191248) (lf 909834881834975270) (lf 99516339658901)) (node (lf 12416639145) (lf 9371927869829187059758) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1157560355171254308) (lf 5973385241) (lf 5973385241)) (node (lf 1117028513516011702) (lf 2550317070) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615939724) (lf 9150296715071022415900) (lf 1098971775352291370) (lf 8117414157133615939724)) (node (lf 8523341879) (lf 9372081006510169096264) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1157562555134066738) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 1107996566926999566) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 129205167055019) (lf 7896026205547059920926) (lf 1108013059601711208) (lf 129205167055019)) (node (lf 14027399365) (lf 1157515273583230988) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 93461307047944) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 1098959680724385812) (lf 3244331) (lf 3244331))) (node (node (lf 168228903354419) (lf 9372062974519473537064) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 1107974028952256532) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385)) (node (lf 3277173) (lf 801725403449671706) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 40133852274697) (lf 3424633) (lf 8707908122574102265882) (lf 40133852274697)) (node (lf 102266796671155) (lf 8043618180232095678508) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 93469293232150) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 909804095509020684) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 116558702772373) (lf 9371873810140984098832) (lf 1098986069003108390) (lf 116558702772373)) (node (lf 16711622837) (lf 9372080992216517935150) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 97867339808806) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 129749620015118) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870927) (lf 6862945485923151052828) (lf 9224480015829785559082) (lf 34636696870927)) (node (lf 12819325103) (lf 9371909871923351961676) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1157552660737228868) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889951) (lf 1098993765584617486) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1417261) (lf 7379535385880762466334) (lf 1108019656671527022) (lf 1417261)) (node (lf 128107132035269) (lf 909815644810723340) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 129749619949576) (lf 7047028777) (lf 7047028777)) (node (lf 3162419) (lf 84669777526806) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1946296333) (lf 3539325) (lf 90167335764004) (lf 1946296333)) (node (lf 103915996995749) (lf 9371909854331165917228) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538446547) (lf 141303753916438) (lf 133055538446547) (lf 133055538446547)) (node (lf 9224480056519836713138) (lf 76973196230668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165808427156) (lf 7600770210677578252312) (lf 1062977062656868390) (lf 101165808427156)) (node (lf 138001394393267) (lf 9371864823832450269238) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 141303619682342) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 1062939679260966926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 9371765730346996776988) (lf 1107983372787761202) (lf 1319065)) (node (lf 1564861) (lf 9372026966613175435342) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1157559258209747018) (lf 778321) (lf 778321)) (node (lf 3219847) (lf 882786895388655636) (lf 3219847) (lf 3219847))) (node (node (lf 130304812884139) (lf 9371873817837565493278) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 10804838414) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 134148203528200) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3547567) (lf 1044928579017981974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5301739535) (lf 6862891436130552741904) (lf 8560199067492894195748) (lf 5301739535)) (node (lf 9002857885867424645268) (lf 7600896323561772761134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 1157554856941944858) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 7748542315054057996300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10404369013426501156891) (lf 9297969744653746339864) (lf 8560090984400371990570) (lf 10404369013426501156891)) (node (lf 9224227824150619963546) (lf 8043681238323460374586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356763) (lf 1062942981353209898) (lf 138003676356763) (lf 138003676356763)) (node (lf 138004481663163) (lf 882798990016725006) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3154452519) (lf 9298140883638609985564) (lf 9076743951245441122378) (lf 3154452519)) (node (lf 1613893) (lf 17247879201) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 141302814326888) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 81371242741780) (lf 3277077) (lf 3277077))) (node (node (lf 61026049810471) (lf 8855220874082240544808) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 8657944590) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1044946171204288520) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227987) (lf 1098993765584617494) (lf 3227987) (lf 3227987)))) (node (node (node (lf 96767761850508) (lf 8855220860888101011472) (lf 93465870680102) (lf 96767761850508)) (node (lf 1107989974287311026) (lf 9371873826633658515502) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804250415315) (lf 945846092506480676) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672243) (lf 765693303332175886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280084) (lf 6420178592157042720796) (lf 8560235099588448108586) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 8855355999663247949896) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1044932980890206258) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 909834881834975246) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127555161366692) (lf 8043564129339985739806) (lf 9224416987425234813010) (lf 127555161366692)) (node (lf 14430101705) (lf 10805428232) (lf 14430101705) (lf 14430101705)) (node (lf 15906676901) (lf 141304022384750) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 909808495971876884) (lf 3227941) (lf 3227941))) (node (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 909815645347594260) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 765688905285615628) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309933) (lf 945840589646381082) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1188989886728962057) (lf 3539321) (lf 1062934181837635610) (lf 1188989886728962057)) (node (lf 133053390700723) (lf 7527172396562072010796) (lf 133053390700723) (lf 133053390700723)) (node (lf 50033618231379) (lf 111061479538710) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011328954544) (lf 6567734521552385032204) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 30238650343447) (lf 9298239956233342550032) (lf 1044946171204288550) (lf 30238650343447)) (node (lf 1531963) (lf 9297996781644673400884) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 111055640772641) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 765696601867108366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52231030431767) (lf 8043555121041219354652) (lf 8560199075189475590194) (lf 52231030431767)) (node (lf 12819292319) (lf 9150666036628746534988) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1098986072023400516) (lf 14967070935) (lf 14967070935)) (node (lf 1153061709118423230) (lf 1099005860212703246) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 59926672416805) (lf 7896044219945569435678) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107537483) (lf 1157554856002420748) (lf 6107537483) (lf 6107537483)) (node (lf 66527500509225) (lf 1098959680723648520) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 90167335747606) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 6567806592340562624548) (lf 42334217707533)) (node (lf 134702322573461) (lf 9298239971626505338924) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 88521021112346) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 6567806579146423091212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454292) (lf 6641584554839210524696) (lf 1126027458379579430) (lf 972878685320454292)) (node (lf 105015911276699) (lf 9371873831031705026614) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 141304022384678) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1702429936633724986) (lf 93461307244558) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 160531650773029) (lf 7896044218846057807900) (lf 9076743947946906239044) (lf 160531650773029)) (node (lf 2105535) (lf 9298239993616737894484) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 1157552661676752978) (lf 1056857) (lf 1056857)) (node (lf 3449251) (lf 1098959680723664916) (lf 3449251) (lf 3449251))) (node (node (lf 103915460010125) (lf 9371909846634584522782) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 97867339808782) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 1044928579017981960) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 909834881834975254) (lf 3260741) (lf 3260741)))) (node (node (node (lf 3154370575) (lf 6715326490739862650896) (lf 9002956954059747770404) (lf 3154370575)) (node (lf 34638307680295) (lf 9371783754641110941742) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1157559254988521498) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 9002920912068589207564) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073901723) (lf 9150404799263056248856) (lf 7748515309948968140842) (lf 120409073901723)) (node (lf 4094124077) (lf 9371873833230728282170) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 1098971778372239402) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 1062942977795899406) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1384489) (lf 7379454321087469649950) (lf 9076843030437243453514) (lf 1384489)) (node (lf 178125984563269) (lf 10804641800) (lf 178125984563269) (lf 178125984563269)) (node (lf 1712289) (lf 1157560359734657128) (lf 1712289) (lf 1712289)) (node (lf 3293463) (lf 7453250299084138692628) (lf 3293463) (lf 3293463))) (node (node (lf 104465417232554) (lf 7822230227550390878248) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707854109071898132676) (lf 135250735710222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 115456103563272) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 1099005860212703254) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1220629) (lf 7822239221555506102288) (lf 882803388063301670) (lf 1220629)) (node (lf 3825655833) (lf 9298113871936450363438) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 1062939682818326564) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672183) (lf 1044916484389896206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386186389) (lf 7379409283991684235292) (lf 8707908131370195288106) (lf 103914386186389)) (node (lf 16980091053) (lf 9150512912042392404040) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 97867340300338) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131228) (lf 1107993268392067086) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400875) (lf 6862999530218191224862) (lf 1108000964973805650) (lf 1400875)) (node (lf 14362984648) (lf 135250735710216) (lf 14362984648) (lf 14362984648)) (node (lf 9003074085041038983332) (lf 1157562559697469558) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 945837292990906388) (lf 3162407) (lf 3162407))) (node (node (lf 11879686289) (lf 9150512894450206359592) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1157552657516003348) (lf 5436448785) (lf 5436448785)) (node (lf 7584210991) (lf 945832893064790028) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 1098962979258679322) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 614413) (lf 3309947) (lf 1125984577426145306) (lf 614413)) (node (lf 64324987412501) (lf 8855355984270085161004) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 141302814277654) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662547) (lf 738667312084975628) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033067543) (lf 6641530511643681980440) (lf 1107996566926999590) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 9298113875234985246772) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 115459526115366) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238713) (lf 84669777526798) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999903581619609754) (lf 6862999529118679597084) (lf 8560235103986494619698) (lf 999903581619609754)) (node (lf 17114325151) (lf 9372062994310682837068) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 945866983227408458) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 1099008059235991566) (lf 1056893) (lf 1056893))) (node (node (lf 90673421238059478307602444) (lf 9297996769550045495326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314784459) (lf 1157559254048997388) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803241) (lf 84669777526792) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 97859890626582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 9224137738959569895460) (lf 112711552966797)) (node (lf 103915996881045) (lf 7600878309163263246382) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 801729254693158938) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641320661) (lf 9224137725765430362124) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50029859676187) (lf 7600842268271616311320) (lf 134148204118054) (lf 50029859676187)) (node (lf 138001528610971) (lf 9150548930943806783542) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 909820588183601185) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 115454224154638) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 125905692598437) (lf 9297996768450533867548) (lf 9003056050843736145988) (lf 125905692598437)) (node (lf 2105533) (lf 9372026971011221946454) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 141301337931858) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 7748371182666264117268) (lf 3211529) (lf 3211529))) (node (node (lf 8707709976289488486564) (lf 9371927861033094037534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 111055640731662) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1098976173398310920) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 1098986069003108374) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1187857) (lf 8043492064049366286352) (lf 1107975676206366756) (lf 1187857)) (node (lf 65424633258007) (lf 9150485876150976970798) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 1157562553523453978) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 9003056020057410568204) (lf 2023543) (lf 2023543))) (node (node (lf 119859250954395) (lf 8855392002071987912728) (lf 9076680883258471776298) (lf 119859250954395)) (node (lf 8389107765) (lf 8043744288718243676218) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 1125993376136511530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 1125993373518610446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112241189) (lf 6420241643651337650206) (lf 1107996566927294538) (lf 57727112241189)) (node (lf 125907840344261) (lf 90170758299656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1157559260491448428) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 9002776801278559600660) (lf 3522841) (lf 3522841))) (node (node (lf 12752117930) (lf 7600878305864728363048) (lf 12752117930) (lf 12752117930)) (node (lf 8707854107422429315212) (lf 88520618328084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 134148204118024) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375457) (lf 135247849963542) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1243039678521868309) (lf 9371765723749927010320) (lf 97863917256742) (lf 1243039678521868309)) (node (lf 8120639529) (lf 8855419035764380090414) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1098968479837356068) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 1107966880112607246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121506572181645) (lf 7895918118056491204636) (lf 1062942977930657834) (lf 121506572181645)) (node (lf 4228341791) (lf 9150548940839411433544) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1107983375673507890) (lf 14832804045) (lf 14832804045)) (node (lf 9445872510601273245884) (lf 1062960569982205966) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102816082665643) (lf 8043591150937750011934) (lf 9003074085033454960744) (lf 102816082665643)) (node (lf 57729259970569) (lf 88520081457164) (lf 57729259970569) (lf 57729259970569)) (node (lf 974959) (lf 1476509704) (lf 974959) (lf 974959)) (node (lf 3424553) (lf 9003056024455457079316) (lf 3424553) (lf 3424553))) (node (node (lf 16174686353) (lf 9150548923247225389096) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 141297177182228) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 1098955282677088268) (lf 8523735119) (lf 8523735119)) (node (lf 3539313) (lf 7748398207562563272730) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 352283) (lf 3416479) (lf 909817289648685092) (lf 352283)) (node (lf 93091568025198314593222676) (lf 9371873825534146887724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970954121427) (lf 17247879190) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577880243) (lf 909804095509151756) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210772) (lf 6198817661073102192664) (lf 115456103563302) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 9371783759039157452854) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398212635) (lf 141303082745894) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854496202495295672) (lf 765702099425329166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270361) (lf 8855247889082935050268) (lf 9003056040948131495986) (lf 270361)) (node (lf 516145) (lf 9371909873022863589454) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 1044946172882255946) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 137447141654542) (lf 2105597) (lf 2105597))) (node (node (lf 103915460059301) (lf 8043699237328807100446) (lf 103915460059301) (lf 103915460059301)) (node (lf 128656686547147) (lf 10804707342) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621449384) (lf 107756703236104) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440961) (lf 7382286358) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112161730035853) (lf 7895891089861657165840) (lf 882795694300626980) (lf 112161730035853)) (node (lf 9002857885867424759972) (lf 8855256906177794457646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 945844442769276954) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 7453367388276404027404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959676955) (lf 6715425574329711493144) (lf 1126034055449444390) (lf 3959676955)) (node (lf 138001260044443) (lf 9150666024534118629430) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356819) (lf 945849391041364010) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791643) (lf 134148203528206) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1026919682631073957) (lf 9371864809538799108124) (lf 1107993268392411204) (lf 1026919682631073957)) (node (lf 1450145) (lf 9298276037806919712880) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1157562557281550418) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 882786895388786708) (lf 3457297) (lf 3457297))) (node (node (lf 8707709976289488437388) (lf 6420241649148895789096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 127554154201102) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 107759522054152) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 111058056986646) (lf 3457357) (lf 3457357)))) (node (node (node (lf 82209907429036952849072140) (lf 7527028265980833103888) (lf 909820588183601190) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 7822347324439237607470) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 882795697723179044) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 1107962482066833420) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025429) (lf 9372026936926361485336) (lf 909820590599782442) (lf 33537051025429)) (node (lf 12685107381) (lf 9371927876426256826426) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 909824992068845618) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366077) (lf 1062947375842476046) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104984289445) (lf 6715398556030482104350) (lf 9224480033421971603530) (lf 128104984289445)) (node (lf 116561924391109) (lf 141300800765960) (lf 116561924391109) (lf 116561924391109)) (node (lf 15638241477) (lf 141303619682414) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 882786898207604756) (lf 3473693) (lf 3473693))) (node (node (lf 3288670225) (lf 9371765736944066543656) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 141297176592404) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127393965) (lf 76967290454028) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 765696601867206682) (lf 3490145) (lf 3490145)))) (node (node (node (lf 117108525703317) (lf 9150485859658302554128) (lf 945863679390810150) (lf 117108525703317)) (node (lf 12416639129) (lf 9150666020136072118318) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 93461307244577) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371592886) (lf 93461307113486) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615890572) (lf 9297870667660967264284) (lf 1107978974741250090) (lf 8117414157133615890572)) (node (lf 4228243487) (lf 8855365009061525962828) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 909834887673495620) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634747966) (lf 1126010965704917006) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102266259734699) (lf 8043600158137004769310) (lf 1126027458379628648) (lf 102266259734699)) (node (lf 14564270277) (lf 88520081588236) (lf 14564270277) (lf 14564270277)) (node (lf 8121098345) (lf 97859890429960) (lf 8121098345) (lf 8121098345)) (node (lf 3391789) (lf 1107966880113344532) (lf 3391789) (lf 3391789))) (node (node (lf 168229171789875) (lf 7600842279266732589100) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 1125988427461771284) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 666609718046916620) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309941) (lf 8560172040397571784730) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 40134926082057) (lf 3449251) (lf 1044919783328120858) (lf 40134926082057)) (node (lf 1089973376620331187) (lf 9150422824656682041388) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 97867339808790) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 76973196099596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116560313385109) (lf 9150566924451595370512) (lf 1107993268392067110) (lf 116560313385109)) (node (lf 12416524441) (lf 7896026217641687826484) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 141299189956646) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 7382155278) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 8043537106642709839900) (lf 8560172053591711318066) (lf 52228882915343)) (node (lf 12819325087) (lf 8855419052257054507084) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 1062957275004371012) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889919) (lf 1108000964973576206) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 24741897609229) (lf 7527109338470707314718) (lf 1126034055449444462) (lf 24741897609229)) (node (lf 128107668906181) (lf 945844441829752844) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7382089736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 90162503909398) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5167751181) (lf 3359103) (lf 1098968476816818212) (lf 5167751181)) (node (lf 103915996995733) (lf 8855419034664868462636) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 137449758998550) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1098955282677284876) (lf 2007157) (lf 2007157))) (node (node (lf 118757994471572) (lf 8043492068447412797464) (lf 127550731649062) (lf 118757994471572)) (node (lf 103916399583387) (lf 7896134305132256542774) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 135250735710246) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 90167335747598) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1125997771565678642) (lf 1319057)) (node (lf 1564857) (lf 9372062995410194464846) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 1107996569813041226) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 945837291111366676) (lf 3318163) (lf 3318163))) (node (node (lf 130303739125901) (lf 8043735266125826129950) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 17247289358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 135247849373704) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 93465870680086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 25840603766799) (lf 8043483056850111528976) (lf 909817292064899108) (lf 25840603766799)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 88521021702170) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 8560199054298754662412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102815008792731) (lf 7379517368183718068248) (lf 801734199542693930) (lf 102815008792731)) (node (lf 9224218816401005428890) (lf 8043699252721969889338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855819) (lf 1157554858015686698) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134042) (lf 909820588183601166) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3691323431) (lf 9371927859933582409756) (lf 8707908148962381332554) (lf 3691323431)) (node (lf 46734412161093) (lf 141303619682337) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 1099005863232700520) (lf 2105561) (lf 2105561)) (node (lf 3293461) (lf 1098959680723795988) (lf 3293461) (lf 3293461))) (node (node (lf 61026049810447) (lf 9150368779262130241576) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 17247879182) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1062960569982205960) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277139) (lf 1126015363751493654) (lf 3277139) (lf 3277139)))) (node (node (node (lf 936845490254913676) (lf 9371729694952907980816) (lf 1098971775351734310) (lf 936845490254913676)) (node (lf 135252279746738) (lf 8043735274921919152174) (lf 135252279746738) (lf 135252279746738)) (node (lf 16577667287) (lf 1157540563961659428) (lf 16577667287) (lf 16577667287)) (node (lf 136905775538391) (lf 801722100888010766) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280076) (lf 6641539521041959993372) (lf 945849387618811946) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 9298077857433082495048) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1157552659529269298) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 1044942872669356046) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127555698237604) (lf 8855220868584682405918) (lf 1062964968163213394) (lf 127555698237604)) (node (lf 1695945) (lf 17247879176) (lf 1695945) (lf 1695945)) (node (lf 16443547845) (lf 1157560360539963508) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 9002920916466635718676) (lf 3260709) (lf 3260709))) (node (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 909808497246945300) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 801717702841450508) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3285391) (lf 1044919782924927002) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 122893) (lf 3187075) (lf 9003074042152501477402) (lf 122893)) (node (lf 1482805) (lf 8855337969871575646252) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 115459526115350) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818463007429755056) (lf 693631315811188748) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47830836387863) (lf 9372026932528314974224) (lf 1062960569982205990) (lf 47830836387863)) (node (lf 33539064422427) (lf 9371783757939645825076) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 111061479538726) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456473) (lf 801725399422943246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 104464343359642) (lf 9297933718055750565916) (lf 909824988646293554) (lf 104464343359642)) (node (lf 17114325175) (lf 9298239989218691383372) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 1157559257807093828) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 1108013059601661966) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 59927477723173) (lf 8043618172535514284062) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486237360290627659) (lf 88520082178060) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835899593) (lf 93461307113480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391797) (lf 1098968476816801814) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 7453250307880231714852) (lf 95118293082253)) (node (lf 101716973625493) (lf 9298276000423524368428) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 141297579245594) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407239156768852) (lf 7453250294686092181516) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1269787) (lf 6715371531134182948888) (lf 129749754937382) (lf 1269787)) (node (lf 138001528610995) (lf 8855392018564662329398) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439179) (lf 801734202965245994) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140467) (lf 97859890626574) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 160532187643941) (lf 8043618171436002656284) (lf 9224317900536851087428) (lf 160532187643941)) (node (lf 1548473) (lf 9298276022413756923988) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1062964971585765458) (lf 729121) (lf 729121)) (node (lf 3482023) (lf 693635713857699860) (lf 3482023) (lf 3482023))) (node (node (lf 130303739076749) (lf 8855419026968287068190) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 141299189956622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 93465870680072) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 945863679390810134) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5301854223) (lf 6862900443329807499280) (lf 1044925280886259748) (lf 5301854223)) (node (lf 34638307680279) (lf 7600959373956556062766) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 1107974029354909722) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 945832894944395276) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102265185861787) (lf 9371765728147973521432) (lf 8560172049193664806954) (lf 102265185861787)) (node (lf 4094124061) (lf 8043735281518988918842) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 1157559256062263338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 93465870680078) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26940786663461) (lf 7895963155152276619294) (lf 1062960570116702282) (lf 26940786663461)) (node (lf 178126521434181) (lf 17247092744) (lf 178126521434181) (lf 178126521434181)) (node (lf 9445732885817342951584) (lf 1126027460996972648) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 7748398204264028389396) (lf 3408153) (lf 3408153))) (node (node (lf 11812593834) (lf 8855247895680004816936) (lf 11812593834) (lf 11812593834)) (node (lf 8117504253868195217548) (lf 141303753916430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 1126015363751493640) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539285) (lf 1126027458379579414) (lf 3539285) (lf 3539285)))) (node (node (node (lf 29139004497941) (lf 7896026197850478526480) (lf 909824986230177830) (lf 29139004497941)) (node (lf 3825639449) (lf 9371900848231422787630) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 1157554857613033508) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775308983) (lf 1062930883167813646) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121506572230805) (lf 7526983236581629083676) (lf 1044928579421143082) (lf 121506572230805)) (node (lf 16980091037) (lf 9371873840927309676616) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 141299190448178) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 1126007667169984526) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 32438747504683) (lf 7600869293167915466782) (lf 1126015363751723090) (lf 32438747504683)) (node (lf 1646665) (lf 137449758998536) (lf 1646665) (lf 1646665)) (node (lf 909417) (lf 76966753566728) (lf 909417) (lf 909417)) (node (lf 3211559) (lf 9224317874148572020756) (lf 3211559) (lf 3211559))) (node (node (lf 16174686381) (lf 8855392010868080934952) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1062938032678469652) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 1044912086343335948) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457393) (lf 1107970178647638042) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 221199) (lf 3342715) (lf 765702099425345572) (lf 221199)) (node (lf 64324987297813) (lf 9150503889449974857772) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 129753177489430) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 765688905285812236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1252047979033116695) (lf 6715317487938654404632) (lf 1126010965704917030) (lf 1252047979033116695)) (node (lf 32439015923739) (lf 9298239976024551850036) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150562459341049888920) (lf 141301337702438) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136904835801273) (lf 1107970178647539726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122058542678175) (lf 7379508363183486566428) (lf 945853785665323058) (lf 122058542678175)) (node (lf 9371806279240076607646) (lf 9372081008709192351820) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587351) (lf 1157540566511796298) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 1108015258624950286) (lf 1056889) (lf 1056889))) (node (node (lf 97318390292645) (lf 9371783745845017919518) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 1107974028415385612) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 90162503909384) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 107756703236118) (lf 3350935) (lf 3350935)))) (node (node (node (lf 94568470151309) (lf 7526956208386795044880) (lf 801730901007810596) (lf 94568470151309)) (node (lf 134702859460773) (lf 7822239238048180518958) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530389) (lf 1157522971104264218) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 7453286323483111211020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 7822203197156533583896) (lf 135247849963558) (lf 3959660571)) (node (lf 102816351084699) (lf 9371909859828724056118) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 909820594022334506) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067163867) (lf 127550328455182) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 125906229469349) (lf 9371783744745506291740) (lf 1062957271581818948) (lf 125906229469349)) (node (lf 1515697) (lf 9150666044325327929434) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1098993768604794962) (lf 1827025) (lf 1827025)) (node (lf 3326217) (lf 738671710131486740) (lf 3326217) (lf 3326217))) (node (node (lf 8707655931444491223180) (lf 9298239963929923944478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 111061479538702) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 909834881834975240) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 945866977925742614) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9346855575561) (lf 6420223621556246741008) (lf 1125990074984284196) (lf 9346855575561)) (node (lf 65425170161703) (lf 9371846805035894243374) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 90170758316068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 9076842996352382992396) (lf 8523817079) (lf 8523817079))) (node (node (lf 119859250970779) (lf 9298113859841822457880) (lf 7748542331546732412970) (lf 119859250970779)) (node (lf 4094009373) (lf 8855419042361449857082) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 1157562554597195818) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727732084797) (lf 909824986230177806) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241161) (lf 6862963501421172195358) (lf 1126010965705211978) (lf 57727112241161)) (node (lf 125908377215173) (lf 10804838408) (lf 125908377215173) (lf 125908377215173)) (node (lf 16242262244) (lf 1157560360003092588) (lf 16242262244) (lf 16242262244)) (node (lf 3244315) (lf 7453286327881157722132) (lf 3244315) (lf 3244315))) (node (node (lf 7583703087) (lf 7896026211044618059816) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 738678859507204116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 135247849963528) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 137447141654550) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1243039680132481045) (lf 8043618164838932889616) (lf 1098976173398310950) (lf 1243039680132481045)) (node (lf 8120639513) (lf 9150566940944269787182) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1157559255659610148) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371822294) (lf 84664140349454) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 121508719730829) (lf 8043492070646436053020) (lf 9003074050948594499626) (lf 121508719730829)) (node (lf 8523341883) (lf 9372026963314640552008) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1157560356110778418) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 111058056986638) (lf 2089087) (lf 2089087))) (node (node (lf 129204361732267) (lf 6863008537417445982238) (lf 9224435013918372233320) (lf 129204361732267)) (node (lf 12101532535098593321028) (lf 725164211797442572) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 909351) (lf 84664140283912) (lf 909351) (lf 909351)) (node (lf 3457321) (lf 9224416953340374351892) (lf 3457321) (lf 3457321))) (node (node (lf 1466419) (lf 9150666016837537234984) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1098966829697499156) (lf 14027448521) (lf 14027448521)) (node (lf 8523735087) (lf 1107962482066046988) (lf 8523735087) (lf 8523735087)) (node (lf 3178869) (lf 765696606430642202) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 614427) (lf 3441021) (lf 945846087204519972) (lf 614427)) (node (lf 101716973740197) (lf 8855392013067104190508) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 134151224066070) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846315731) (lf 945832893064986636) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210760) (lf 6420178589958019465240) (lf 1098993765584617510) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 8855337975369133785142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626341195859) (lf 10805428262) (lf 67626341195859) (lf 67626341195859)) (node (lf 2056315) (lf 801730896981164046) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 9297969746852769595420) (lf 1062947375977168946) (lf 270353)) (node (lf 499761) (lf 9371927887421373104206) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 1157552661139882058) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 1108019656671526926) (lf 2105593) (lf 2105593))) (node (node (lf 95119232770189) (lf 9371864810638310735902) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491853515) (lf 17247158286) (lf 128657491853515) (lf 128657491853515)) (node (lf 1080992018976014504) (lf 111055640772616) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473729) (lf 134148203528214) (lf 3473729) (lf 3473729)))) (node (node (node (lf 918828892453732493) (lf 9297843639466133225488) (lf 9002893903664964468772) (lf 918828892453732493)) (node (lf 9002857885867424759956) (lf 9150404811357684154414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1044923634571608090) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028021) (lf 8707745985290935238668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107160603) (lf 7822230218754297856024) (lf 1126035154961088550) (lf 6107160603)) (node (lf 7010609527555859234970) (lf 9372026953419035902006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066907) (lf 1157540564364312618) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578791611) (lf 135247849373710) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125355869667493) (lf 8043735265026314502172) (lf 1126007667170328644) (lf 125355869667493)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 1062977066213671016) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 909808493555662868) (lf 3490065) (lf 3490065))) (node (node (lf 1433647) (lf 9297933724652820332584) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 141302814277646) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 1107993268392067080) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3539277) (lf 1098989367538040854) (lf 3539277) (lf 3539277)))) (node (node (node (lf 82209907429036952849072136) (lf 9297915697060171284496) (lf 945849385739436070) (lf 82209907429036952849072136)) (node (lf 135802505322675) (lf 8043708253324154880046) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470487) (lf 1157532867380150308) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 1125976880844750860) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069845) (lf 9372080980121890029592) (lf 9002920928561263624234) (lf 51129237069845)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1157536166854606898) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 97863917256718) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128105521160357) (lf 6862972508620426952734) (lf 8707908153360427843666) (lf 128105521160357)) (node (lf 125358017413317) (lf 127554154201096) (lf 125358017413317) (lf 125358017413317)) (node (lf 15638241445) (lf 135250735710318) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 9002893894868871446548) (lf 3490077) (lf 3490077))) (node (node (lf 7583703081) (lf 8043618178033072422952) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 801729254290505748) (lf 14027448523) (lf 14027448523)) (node (lf 9298240007368016167116) (lf 693631310173945868) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3514795) (lf 801725399423041562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 117110136316053) (lf 7822338300747308433424) (lf 1044942872669356070) (lf 117110136316053)) (node (lf 16711622839) (lf 9298239972726016966702) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 93469293232166) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 107756703105038) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 17044242358287) (lf 9371657643955939688476) (lf 1125993373519167530) (lf 17044242358287)) (node (lf 8523341871) (lf 9371873843126332932172) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 945863684692525124) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 1044950569250865166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128654538801323) (lf 8855256897381701435422) (lf 9224471042715391262824) (lf 128654538801323)) (node (lf 15638012101) (lf 765700456734605324) (lf 15638012101) (lf 15638012101)) (node (lf 7584161865) (lf 111055640576008) (lf 7584161865) (lf 7584161865)) (node (lf 3457325) (lf 1125981278891261972) (lf 3457325) (lf 3457325))) (node (node (lf 168229171806259) (lf 8855220876281263800364) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 90170758299670) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991999184944) (lf 9224038646573628030988) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3342709) (lf 882790196742488090) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 1188972293469110281) (lf 3473785) (lf 9003056027753991962650) (lf 1188972293469110281)) (node (lf 133053122248883) (lf 9297996777246626889772) (lf 133053122248883) (lf 133053122248883)) (node (lf 8855378520966094717072) (lf 141299189956630) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011597586608) (lf 693631310979350540) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 116560313417877) (lf 9298140877041540218896) (lf 1126007667169984550) (lf 116560313417877)) (node (lf 16711622825) (lf 9371765743541136310324) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 107762944606246) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 135247849242638) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52231030431771) (lf 9297915703657241051164) (lf 882803390882021426) (lf 52231030431771)) (node (lf 17114325179) (lf 9298140910026889052236) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1157554859760517188) (lf 8523604055) (lf 8523604055)) (node (lf 140204310257855) (lf 1062977062656868366) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 59926403964965) (lf 7600896314765679738910) (lf 1126035154961088622) (lf 59926403964965)) (node (lf 1044953874766045380) (lf 1157540562351046668) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642281) (lf 135247849177096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 765702099425329174) (lf 3277107) (lf 3277107)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 1107975676205776932) (lf 24740957921293)) (node (lf 99517816152213) (lf 9298140892434703007788) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 141304022384662) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1107962482066243596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320454292) (lf 8855148807692109463576) (lf 1099005860212703270) (lf 972878685320454292)) (node (lf 138001394393259) (lf 8855364996966898057270) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694811) (lf 141303753916454) (lf 67626072694811) (lf 67626072694811)) (node (lf 1702429936701104186) (lf 1107975676205760526) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1351717) (lf 7527109337371195686940) (lf 909834884250943556) (lf 1351717)) (node (lf 1564849) (lf 9372081009808703979598) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 1157560357721391178) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 1044916484389912596) (lf 3350935) (lf 3350935))) (node (node (lf 97318390243469) (lf 8043744273325080887326) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 93469293232142) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 801734195516096520) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 1098971775351734294) (lf 3195205) (lf 3195205)))) (node (node (node (lf 43432789811215) (lf 6420178585559972954128) (lf 9076707901557701165092) (lf 43432789811215)) (node (lf 31339772796951) (lf 8855274920576303972398) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 141297579835418) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 8707773006888699510796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194837147) (lf 7896026202248525037592) (lf 9002812842170206535722) (lf 120407194837147)) (node (lf 9224227823600260169882) (lf 9371864826031473524794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 93469293789226) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034555501134010) (lf 945849385739436046) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3691372583) (lf 6715371534432717832222) (lf 1044946171607187530) (lf 3691372583)) (node (lf 1459212463857270853) (lf 137449759055994) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 1157559260223012968) (lf 1777825) (lf 1777825)) (node (lf 3326229) (lf 1107966880112754708) (lf 3326229) (lf 3326229))) (node (node (lf 61026049777679) (lf 9371729708147047514152) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 134151224066062) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 111058056986632) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293523) (lf 1062977062656868374) (lf 3293523) (lf 3293523)))) (node (node (node (lf 114361021759633) (lf 7379517363785671557136) (lf 1107978974740693030) (lf 114361021759633)) (node (lf 135252682408119) (lf 8855392014166615818286) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967038163) (lf 1044925284308811812) (lf 14967038163) (lf 14967038163)) (node (lf 136905775538359) (lf 909808493555515406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736230924) (lf 6715326497336932417564) (lf 9002956957358282653738) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9371864833728054919240) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1062947379399721010) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245805) (lf 107759522054158) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127555698294953) (lf 9371729702649489375262) (lf 9003074072938827055186) (lf 127555698294953)) (node (lf 1761481) (lf 134151224066056) (lf 1761481) (lf 1761481)) (node (lf 16443547813) (lf 1157562559563251828) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 9076707892761608142868) (lf 3309861) (lf 3309861))) (node (node (lf 16174686383) (lf 9371864816135868874792) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 1157540562887917588) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 882782497342078988) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375473) (lf 1062934181702844442) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 221197) (lf 3219847) (lf 1098962979259269146) (lf 221197)) (node (lf 29140480991253) (lf 9150485875051465343020) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 141301337702422) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577896691) (lf 9224065668171392303116) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 9372080975723843518480) (lf 111058056986662) (lf 47832447000599)) (node (lf 67624193450035) (lf 8855355988668131672116) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885001) (lf 111059332055078) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 945840589646282766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122056529404058) (lf 6862972507520915324956) (lf 9002920932959310135346) (lf 122056529404058)) (node (lf 12819226783) (lf 9372026965513663807564) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 1157560357318737988) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 1126027458379579406) (lf 2105473) (lf 2105473))) (node (node (lf 59926403915789) (lf 8855274911780210950174) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 141296640311308) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 7382155272) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424565) (lf 1125990074983677974) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 765702103988781092) (lf 112710479126669)) (node (lf 134702591025317) (lf 9371756733043346669614) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 765700457674129434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039931916340) (lf 7748398199865981878284) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 2080612379) (lf 7379454317788934766616) (lf 1099008059235991590) (lf 2080612379)) (node (lf 105015911211163) (lf 9371900852629469298742) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139091) (lf 1157522972178006058) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140459) (lf 107756703236110) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 160532187676709) (lf 8855274910680699322396) (lf 8707908145663846449220) (lf 160532187676709)) (node (lf 1548465) (lf 9298140915524447191126) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157554860700041298) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3514795) (lf 738671705299648532) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884109) (lf 9150566932148176764958) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 107762944606222) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 909824986230177800) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 1044942872669356054) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5301985295) (lf 7600770206279531741200) (lf 1062939679395774500) (lf 5301985295)) (node (lf 30239992635415) (lf 7822320302841473335342) (lf 30239992635415) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 1157560354500165658) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150688575524852891828) (lf 8707908114877520871436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 119857371906203) (lf 8043618169236979400728) (lf 882798992835510314) (lf 119857371906203)) (node (lf 8389107771) (lf 9298113878533520130106) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 1107978977626996778) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372076526007534436538) (lf 1098971775351734286) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 31338833174565) (lf 8043537107742221467678) (lf 9003074068540780544074) (lf 31338833174565)) (node (lf 178126521466949) (lf 10804707336) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925349) (lf 1157562558757945448) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8560054943508725055508) (lf 3424537) (lf 3424537))) (node (node (lf 104465417232554) (lf 9150395800859894513704) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707800064226900869260) (lf 137449758998542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 127550731649032) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391835) (lf 1099008059235991574) (lf 3391835) (lf 3391835)))) (node (node (node (lf 46731190542357) (lf 9150404794865009737744) (lf 945853783786012710) (lf 46731190542357)) (node (lf 8120639541) (lf 9150548926545760272430) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 90170758905892) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 81371242594318) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572230797) (lf 7600770212876601507868) (lf 9003056036550084984874) (lf 121506572230797)) (node (lf 4228341815) (lf 8855392028460266979400) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1098976176418750514) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 945866977925742606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959791659) (lf 7822230222052832739358) (lf 9224471030620763357266) (lf 3959791659)) (node (lf 44535120437257) (lf 88520081391628) (lf 44535120437257) (lf 44535120437257)) (node (lf 974953) (lf 909804095508938760) (lf 974953) (lf 974953)) (node (lf 3309863) (lf 8707908119275567382548) (lf 3309863) (lf 3309863))) (node (node (lf 11879653521) (lf 9298113868637915480104) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1157554856539291668) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 1062926485121253388) (lf 69826572574767) (lf 69826572574767)) (node (lf 3482023) (lf 1125984577425555482) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 352271) (lf 3375485) (lf 801730896981180452) (lf 352271)) (node (lf 93091568025198314593337380) (lf 9371864818334892130348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133605092925651) (lf 141303082745878) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846348531) (lf 801717702841647116) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1044950569250865190) (lf 1253401)) (node (lf 67623924949035) (lf 8043618185729653817398) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 127554154201126) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 1125984577425457166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 8707908135768241799218) (lf 1318945)) (node (lf 516157) (lf 8855392031758801862734) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 1044946171204288545) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 134148204118030) (lf 1056881) (lf 1056881))) (node (node (lf 97318390292621) (lf 8043681222930297585694) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398221003) (lf 1157560353560641548) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835670185) (lf 90167335747592) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375425) (lf 111055640772630) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112160656195725) (lf 7600743184681767469072) (lf 7453367401470543560740) (lf 112160656195725)) (node (lf 134702322458773) (lf 7896026214343152943150) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785989) (lf 882794047985975322) (lf 121510330785989) (lf 121510330785989)) (node (lf 134706483601589) (lf 801717706868277260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6107144219) (lf 7895990173451506008088) (lf 137447141654566) (lf 6107144219)) (node (lf 138001260109995) (lf 9298140897932261146678) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139035) (lf 909820591874850858) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067163835) (lf 129749620146190) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 125906229502117) (lf 8043681221830785957916) (lf 9003074065242245660740) (lf 125906229502117)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1157559258746617938) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 9002749779680795328532) (lf 3408145) (lf 3408145))) (node (node (lf 8707709976289488486540) (lf 9372026940224896368670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 111059332055054) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1044942872669356040) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 1044946171204288534) (lf 3539273) (lf 3539273)))) (node (node (node (lf 44531361882121) (lf 6715371526736136437776) (lf 801734195516096550) (lf 44531361882121)) (node (lf 65424633159703) (lf 7600977388355065577518) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 141298250334244) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827109511255) (lf 1062926485256241164) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 8855401009271242670104) (lf 8560199070791429079082) (lf 1286173)) (node (lf 8389107757) (lf 9150566947541339553850) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 882803394304573490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 945853783786012686) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112224777) (lf 8043555122140730982430) (lf 9076897073632771997770) (lf 57727112224777)) (node (lf 125908377247941) (lf 17247289352) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1126029660020228204) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 801722104914788372) (lf 3391773) (lf 3391773))) (node (node (lf 3288702993) (lf 8855256902879259574312) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1157515274120101908) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 137447141654536) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440993) (lf 738675003834531866) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1243039680132513813) (lf 7527172381168909221904) (lf 1107983372787269670) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9298140893534214635566) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1107975679092113444) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 90162369576974) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117414157133615939732) (lf 8855148809891132719132) (lf 9076861027243566923818) (lf 8117414157133615939732)) (node (lf 4228309023) (lf 9372062992111659581512) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1125997774183022642) (lf 14832803997) (lf 14832803997)) (node (lf 69827243729007) (lf 1098989367538040846) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 129205167038635) (lf 7600878300367170224158) (lf 1099005860212752488) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 738678858970333196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974887) (lf 2550251528) (lf 974887) (lf 974887)) (node (lf 3522857) (lf 1062930883302752276) (lf 3522857) (lf 3522857))) (node (node (lf 32439284441139) (lf 9372026945722454507560) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 1157559254585868308) (lf 16174948559) (lf 16174948559)) (node (lf 69826438094895) (lf 666609713215078412) (lf 69826438094895) (lf 69826438094895)) (node (lf 3228021) (lf 9076563780872066908186) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 614443) (lf 3473789) (lf 1044925280483065892) (lf 614443)) (node (lf 101716973740181) (lf 9150539918246993887276) (lf 101716973740181) (lf 101716973740181)) (node (lf 133055269994707) (lf 141303619682326) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846315699) (lf 1044912086343532556) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107194376) (lf 6641539518842936737816) (lf 1108000964973576230) (lf 84628054252200188107194376)) (node (lf 103916399648939) (lf 9150485880549023481910) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905947) (lf 17247879206) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 909817289648668686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 9003074055346641010738) (lf 1319071)) (node (lf 466993) (lf 9150666037728258162766) (lf 466993) (lf 466993)) (node (lf 778333) (lf 1157554860163170378) (lf 778333) (lf 778333)) (node (lf 2105585) (lf 1126034055449444366) (lf 2105585) (lf 2105585))) (node (node (lf 130303739125925) (lf 7896134291938117009438) (lf 130303739125925) (lf 130303739125925)) (node (lf 128657491869899) (lf 88521021014030) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117020815994978472) (lf 127550328455176) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506497) (lf 135247849373718) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2080514063) (lf 5829873768000938803216) (lf 9224254832549881741348) (lf 2080514063)) (node (lf 9002839869819446395028) (lf 9297978763947629002798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 1157552657918656538) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205941) (lf 882782500161093644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50031738740763) (lf 7896017195049270280216) (lf 7231925411090868355114) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 9372062982216054931510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356811) (lf 1044928582843695146) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578660539) (lf 137447141064718) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125356406538405) (lf 8855419025868775440412) (lf 8560235117180634153034) (lf 125356406538405)) (node (lf 2105505) (lf 88520082333708) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 1157554862176436328) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 945837291111497748) (lf 3522833) (lf 3522833))) (node (node (lf 26941189349415) (lf 7379481348182792060968) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 141303082745870) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441399271468) (lf 1126007667169984520) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3162451) (lf 1107996566926999574) (lf 3162451) (lf 3162451)))) (node (node (node (lf 82209907429036952849055752) (lf 6715398548333900709904) (lf 1044928579017981990) (lf 82209907429036952849055752)) (node (lf 104465954169010) (lf 9150512897748741242926) (lf 104465954169010) (lf 104465954169010)) (node (lf 65426781003799) (lf 909817295487451172) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 9224470992137856385036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 6198817663272125448220) (lf 9076707904856236048426) (lf 33537051025421)) (node (lf 12685107357) (lf 9298276008120105762874) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 945853789087875122) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 1098976173398310926) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101166882300068) (lf 7600842271570151194654) (lf 1044950569653698642) (lf 101166882300068)) (node (lf 125358554284229) (lf 141302814277640) (lf 125358554284229) (lf 125358554284229)) (node (lf 16443613413) (lf 141303753916526) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 7748542319452104507412) (lf 3178789) (lf 3178789))) (node (node (lf 7583703057) (lf 7600959370658021179432) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 882794047583322132) (lf 14966972619) (lf 14966972619)) (node (lf 9298240007368016167084) (lf 738667307118739468) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539297) (lf 882790193923670042) (lf 3539297) (lf 3539297)))) (node (node (node (lf 117110136348821) (lf 9371864802941729341456) (lf 1062957271447273510) (lf 117110136348821)) (node (lf 12416622761) (lf 9372026949020989390894) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 93467145748518) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 111055640641550) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 6641584557038233780252) (lf 9076897056040585953322) (lf 34636696870935)) (node (lf 8523341855) (lf 8855392030659290234956) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1157540566109143108) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186097745982) (lf 1062964968028782606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128655344107691) (lf 9150404802561591132190) (lf 1099008059236008044) (lf 128655344107691)) (node (lf 15638077641) (lf 801729253753634828) (lf 15638077641) (lf 15638077641)) (node (lf 7584161833) (lf 115454223958024) (lf 7584161833) (lf 7584161833)) (node (lf 3506477) (lf 84664945688598) (lf 3506477) (lf 3506477))) (node (node (lf 102816619602099) (lf 9371729710346070769708) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 10804838422) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 76968364261388) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3252619) (lf 909811794506760218) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p34549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc38c871d157e1c7c55e871b15820ccc1958127035a28040a081d905ae064c113877d057e1cb454d875b254e189c557807d00fe2334491811b255313a407352a79ace333414b8cf0a54b154c2a780210b661c6438e8abf0e3e2af438d8ac10e1e151429f91a9024e06b450085e703b20b5c0c983c70efa115c3968aaf103e189c27086e4a3531c6438e8abf0e362b0419c833304862a1c3148c7517ee083c1038cf08a031c6438f8abd07d21c6c56084e500421c7455f870f0a7e0cfc19c83330c96140411c91a9124600b407b8873023a077c10580c9018a4a5455c8981119a141423f852f0fb21cb43f6923ba53a17fa8d4c4e50e1e0ccc195811905b21b94410872f0eba039405682c30415140638e871b0c96192438c8abf15821c3c29f853700d646a403e807f099a23344918ab9023611fc16c923f2476140455a836315554a8694f80210af201ac38c871d157e1c6c560871f0e1e28042ef82d70aa619dc95092a30c92192c03e807f119a248c08d827508fe13a434380e723de2002951cd650ae6356a950c7190e3a2afc38d8ac10a920cfc19e86270c522abc543807f00ce00d294fc7190e3a2afc38d8ac10e3e152429f833d066606c42ef85e70aa6169c2cc83cd06a21924557862725254a7638c871f157a152429b833d0656073c1f08a410be22aaa94cd29917260044666529b80d221ca94cc719066614fc19f80fb12462e4c5fb80d91896151419c9295119a01b40378a87155e08f422882b5252f188410552958a8a0cfc19c80a6a52733345c98719067a0ccc63a81b1030a2802948cbc90e32152419f833d16d2019c02a8872a50f1874943528f8c3e0ae4105528d8aa2082a8d1c5670c2a468a945c29723754a2615c80cca50f1c6c38c86c50992464a942c33d06560722941c215025d4a062518410a4ff0a5c0fd527d9992007c690527b8e3e1c6c2d485dca4f3164c34d523b89be13fc91f490d83d248ea484c909059e0b2c486490992120b5c499523fa47e039a93bc32b0a6e044a93ac52f0dfa20943e95265824213c493252738f1a086a938c1e303a149be2258084a4ab4954267526d8ad204fa935c55d027d49a630f8206a4cf0124023889ca4cb14342a652638912114292bc50d17ae495a930c35109e60f32306c71f0c192f5e27584ed06c12f565eb8bd50681497e4518045116549763cc8320a4b70824310861508a149660d58140a4af0fd41bd854ca4ab107420f861d09a548d691a8320a4a704c40b45251826200e2927c5b10aa9493630d8208a497097c104861b04cd4926104825ea48f185c33a5245852e07f2921c7310fbd49063958802a47f14bc3ab881b0fa948f640d877aa47704c40af5239824213ec01980f8a46f206c3e547db8e5e1f6c29752358f2e209641388248e93203c3a4523386fa059a3aac7ff0ea9317662e8c5b068148c62ad835ea45f165c34d522d8b4a1782915c56902812de65bc8b77068148a60f482e3026206c2913c123240215141a05225900a1e3a911c6170aa9488630891faa43f04c4171823aa40b1694902521d8b4a486e2ab8554a433158c2b483ca8147048c051410d823e043290bc48907f60d441c34bdb97b22f6c1a0521589f21bca44dc11f0246226a656ccaf195a0d02909cc7d19020d02908c3910aa948260409209010d483e2099195a32a1d22906c2852411482e1a98554a41312349005207844e0202902c5610aa9480e30f85548923048c24880a8a403048c05451ff823e0c1408651fd8aea38da8fdc5ad0aa947e62d78554a3ef16bc1cf51f58c3247d28f9c5ad23e547d623484228f27209c3c951f3856e06028f8c71f0ba60ff40f686088e031c4438051ef90361d5a8f6c7170c0247ae19087ed0fde1e728f4c6190845479e3e188118ffe20428f2c3a1006d478e1be836aa3c3067401a51df830600d28eec5670aa9476e30d8554a3b3186c10351d788221f1e3e386310e4a1fea8eac2370281474e2348678a39b1c7c38d8719164e17bc5904ba98386071c5d44a7f8e3e1c6c38c8a8314fe16d452c51bd8a920cfc19e91b780620192598c71f0e3a2cc2393c7270f5d1dc63938770a32f18742aa4abb8e3e1c742c4858b15752cc62c4858b1661465640787c08f731ffc3dc51938e361c648cb9193237a1b128c9d1970e361c648ca91cd0aa21b1c8db82b72325474609691cf8e4e1da28e6d197237a15528cfc71f0e36467a8e5c3b906c147268ce87bea37f1c7c38d91be8e8320343a04aa78bee17bc55351c78c52189c8e2c1fb238746e420851c18fa21f1a3e2c7e50f8946fe0cf85dea32b46548dec6172321467e1db85dca32b467c24b91970e3a1c6c38c86c7051646f41229194a37b464438e87190cea11648dd85751a6546ee20981fd23731f1c3e88788a33f18748cf51b78aea33b28dac71d0e320ce4195825f0ced46ce0388bf6a363093c61151af8f0646b6406875ea35708440fd51a98e3a1c6c21f86488f0f1f943c351a78cc22a028d2c65f1649468e38e871b0452192a8d0c71f0e3a1c644fc89f50bde27128cfd19b2321467640687a4a3371c7438c84690ce946661a883caa32f16b48c951958cee46428c9d1930aea311a8c9c01b0aea33223bcc7ff0ef146462bb85751abd463e2dc85bb166d1db6407876ca31b34cc8c5c5751929462619e833902c1) (ReplayFast.packedGroup 6 0x1c3c2a485450a7e0cfc199806b08ae03dc31289230d0e149c06c88030b6e16d43958a0115461ce41ea803110e6077c18ec3f100bd038e1f180e30aae2d7c38c871b15821c7455f80e30aae0f8c2af8d470c4e2abc3148a870ac2151429f845700fa23342b18549067a0ce495240e3863a1c6438e8abf0e3e1c6c2a2853f0a6e17741f480e308e611dc23d847f156a2abc55088cd06a21134227807d0c96183c23640e387d21c7c38d831d0bba0f8c2d987190e3a2afc560870f0a8a14fc29b875300d60c7c31286270c522abc543844d00fa01fc1a183b706a223344918aa1023613a416c83750e521d5c40c80e30dc602b42678ab9094e12a468a43758e321c7c55e83ed0f620dd218fc75300d60f8c2d987190e3a2afc38f8abd0e362b043878549067e0cf494c8923023213a416c85270dca0c7c40c88210e521cbc3f4875d0c06039c1f8802125354a663a9871f0e360c742ee85df07c616cc38c871d157e2af438792990d0e200c39587eb237a21cc950c1df07e2180a94cc27504de233403c8a868ea70fa438f871b063a17742ef87190a7e0cfc199875325324a7e491803301f54a661f185b30e321c7455f871b15821c3c2a2833f0672149c948c275236f02ac46647538e321c7455f871b1582151429f86250c4e1144557452785b213a434386e51002140640d881887d31c7c38d831d0bba177c1f185b30e321c7455f8abd15821c3c29f833f066614044ed827303ba46dc035875325221a1c40088030e521cac40c87eb0c06149c1f886e510e60b6401883e8a52346dc03587190e3a2afc23f929511991d4e8db806b063a1c6c38c871d157e2b0419c83330c4a18a45438753047946de38c871d157e14044ed827308121c7c38d831d0bba177c1f18ac10e1e151419f833924c22abc8db92910d0e18a45439299237a21cc00088cd253b01f405552998e3e1c742cd8b5ea5231c3c38d871915821c7455f83e3081214044ed827324c22abc18e8473156a105c2aa51b78e321c7c55e81dd0e360c742ee85df07c616cc3878549067e0cf4401872b0fd6180c1f891b710e54986313847709c21a1c217923710012a6e54d834ea3531c7438f859a97270d1c54dc7af0e4f473c097412998d2340c39381288efb1d9c3b4c7d10f591d4e31085548e4f1da4393834e8a031c7c38d831d0bbe1c6438e8abf15820ce4199832b0a021554310861d243e2a1c3148753254e4a823a9c31d0e3e1c6c2ef81a525222e4a280c6130aa91396398875287d303ec49143e38e321c7455f871f0af62af218ec7190e3a2afc38f8abd067a0ce41f4831d0af2161c0b489da863b1df419983e9067213942a7871d0aa61c6c2d485a52352192c11c86490c4a1c642d385b30e3e151429f8a9b0b320c7422783c70bce1404551431d80421894199832b04160b0c05687190e3a2afc38d8ac10e1e151419f83390156233408d827508fe1a1c40088030e521cac3ab88190fd60c74064892309d20b64072431d8e321c7c55e871b15821c3c55c842309ba0d8c3728aab063a0f8c3014a9ba53a350a3bec54f0e3a154c38d85a90b4a13941f491a90c92169c38c8abf0e3e2af42a4853f0a6e0cf419981b1253e179c1e6926108762a84266858515721d6e6a78d1d094634aa1f4c7190e3a154c33b8abf0e362b0454d83e90c4a189c3ad8aaf24761df4949cd4b0ae6350a3bec7190e362b0438e8abf07d2189c55786250eb62a6c2d3854f0e3e2af42a485870b0a276c3be8aa0a477169c2a7871f0e3a1c6c2a4859b0b321df609892610bcd0fa61f481270b4e16a42d987190e3e2af438d8ac10e1e00840d68a0103b20b5c0c9877b0efa1ca439687e9103e1b94293923a87d32a6c27285a50b4e16a42a9854f0b661c6438e8abf0e3e2af438d8ac10e1e152429f833f066603ec49184e905b21b9440c87290fd24a648d18649256249842f38aa302620fa44ed81dd0b0e180a54dc4e50aa6153c38c871d157e1c6c5608a870c9618a43ad929889cb153c2d987190e3a2afc38d8ac10e1e01ac949812715362a1c0a0862905a609bc2e4821b15461e3c272872b103a1b9254dd293255a1d6c2d285a70b52153c38c871d157e1c7c55e871b15821524199832b044e0afc54d92a70c4e2abc95892610bce04c44ed859b0b0e4aba958c71906560ccc15f8a9b0e3a2afc38f8abd154216642c292af99ca330414b8d4ea55b154c2a7871d0e3608dc32552a1857e2a6a949c7190e3a2afc38d8ac125264a8454386290a9e154c325867725454a4e2d385a90aa6153c38f871d0e36152429f833d066606c42f383cd2526112c32452938b524ab494952a18b4e16a42a9854f0e3a1c6c9508649255a4a746ad52a18b4a169c2d4871b0e322b0429f853706660cac03e807f119a248c95082c309a62a6c55c80b90d46314a956c06b0b4a16a42a9854f0e321c7455f871b1582152419f833d06720ccc19586270c522abc543807d00fe08ec10588cd12460b0c08d827508fe13a416c80ad01c61d5c394874d013e4a8494f806902d221cc00089daa5431c6438e8abf08fe09d4035811b0e362b0449184e905b202b407187570e521d3404f8549067e0cf495085c92557019c01b52a18b52153c38f871b0e3215242a2833d0672179c95083c7254b0e1c0b48aa1000a276a3add2a500d616942d4854f0042)) (q (ReplayFast.packedGroup 6 0x179c2a785e28253035c0c185b7004e00f45c5410b8e3a1c6433b40e38ca2154432640098e3e1c7438d87190e1e151429f8ac1157a2afc0048aa107da11ec2c2834502520d24466811b04ea0c7450081d90b6e180c3f5872b0e9e1ecc071809f07d20dda071c0e300421c641a488cd00122a842a4833f067a000c94d40e38e321c7c55e800915420fb438e8abf0b0a1c6c560831d140216dc38781d90c061fb439687d90f3a1fac395874f0fd21ca43bd87570252038c6a98629150e0b5c1a488cd04ea046c1a2847b06720ccc0c98127048601ac03f809b0216248a18ec71902520d1438f8abd0e3a2afc0048aa10b0a038c38d8ac10a920cfc19e8339066610c43148a87063a2a8c2da8d3f0b46090c0dd807f2555168e38f871d026e04c42d143e9868601ac22b431d8e321c7455f8349119a09d408d8009154211ec38f8abd07da0fa43918021006600c4491887303be0c7439b87390e761ca4395872d0eae1d3c3ce87d902160272391c3e90e321c7455f871b158210c43148a870692233413a871f157a0024550858508f60fb407185490a7e0cf419983d503760d0c093813106ee276c3db81dd02b21cc43bb44318e321c7455f8349119a09d4094871f157a0024550858508f60fb4071871b15821c3c2a4853f1aa61a1c2da880715461cb43da83e906ee10c41a183d487d31c641a488cd00122a8400191bd10e50d261a287190e3e2af438e8abf00122a842c2847b01c61c6c560870f067a0ccc1a48723252a01ac03e807b150e248c169826f0d0e0fa440081bb0e52049c9394723868a1c6438e8abf0e362b043148a8700fa4a521a4c129068a1c6438f8abd0e3a2afc071871b1582151419f8339140216dc6a98629253a2a1a094c71f0e3a00241a481288863008438c871f157a1c7455f80091542161423d83ed0e1e09d434388030e560fa408d8739124600b443981df00bd0fa601087190e3e2af438e8abf00122a842c2847b0e362b043878527086216d44398031154504a63128345084a1c6438f8abd0e3a2afc0048aa10b0a11ec071871b1582152429f8d3f0b6e16d45008aa307d20f540108031006621cc491843104e609bc4ed8a87026204a21f4c7190e3e2af438d8ac101c61c7455f80091542161469f85b5154616dc5008625068a11ec2a2833f0672112c1f48021006200cc4398923252210c21f4c7190e3e2af438e8abf00122a842c28beb0e362b040718d3f0b6e28042a2853f067e0cf419c8333037603ec49191b7024e1c6438f8abd0e3a2afc0048aa10b0a11ec387827500da1a1c543880702621cb44ed877503ba00140ac43458e321c7c55e871d157e002455085850e362b045578627068a0d7c91885651a8d0d1638d871915821c7455f8aaf0c4e1c7c55e80091542161407185490a7e0ce41a28aa307aa008439183e91aa616dc5008031006621cc49192990f611c8e29f854901c61c6438d8ac10e3e2af40048aa1068a2a8c1ea80210e3a2afc2c2833d067234fc2db8a01006200cc43989230f6209cc13789db24a62a1a1f4c71f0e3a0d262ac8598868b16d41a28d06863f15941b040098e321c7c55e871b1582002455185b501c614dc19f833d06720ccc1958367022a489c60b8ab5130202344664009863e1c642a4833f067a0ce4199832b0012276c033922710e600044664009867a0ce4004857902cd00261f480e30f96354c1d08d3f0b1e00241b680e30e3a1c6c3288649041a185467481f90f061c843d2834b06fa341a004c0e307d2052c1d0836d084a0d4468383490f4a1e9c39087230ed61ccc18f836d01c61c641b28009177e326c555804902911f2e07187190e3a2afc38d8ac10a92151429f833f067a0ce431286270c522abc543835108ae01fc1ea8067121a00d21f4c0e30e321c7455f871f157a1c6c56085490a8a14fc19c85b7254a28048de887307d20f541c38021006615e449187cb086218a455c47cb8e321c7455f847306ce2ad2218c71b0e322b0416c84e90e3e2af41f881df023a1c7455f870f067e10c23d8c71b0e322b0416c84e90e3e2af41f881df023a1c7455f870f067e189c23b84318d0e200440187290e561d5c39c87d701ca016c29780ad020a49dc4c043e98e321c7c55e871b158216dc50092a50e3a2afc38785450a7e0cfc19c833306860d44557862708ee13841ba85790d0e200439487cb086201ac05588cd00de4a7a1bac33d0672059a18fc0e30e321c7455f871f157a1c6c56085490a8a0cf419c831f0af2161c4ed8b61070e05a42db85b50ad22804551813106a22a1c328862916d1042e38d871915821c3c29b833f065613a416c852f01ca0c8408580ad0222260218fc0e30e321c7455f871f157a1c6c56085490a7e0fa42db85b514022a8c95287b106ea0f540108031006621cc491811d03be13a416c831d0e6e1ca43ab80e501ce0c7c23f83e311994a9638c871f157a1c6c56085b714021c7455f8339253309cc13789db1573243454347b18e321c7455f8aaf08ee1c6c56086270e3e2af41f485b5154616dc50080e30e1e0cf4199868710061cac39c8b5f237a2da4439855903be194418e81bb0ea704c42cd431d804200c4439811d06390fa60718b6087c7151419c920086eb038c38c871f157a1c6c5608351154616d45b0431f815a038c38c871d157e1c7c55e871b1582) (ReplayFast.packedGroup 6 0x85e3be812c83bb15648d4417583b22d840558c6d0e320cf419c817480d302ac0ec871f0e322c3c38d8b1506660cf40dd8a170b6e01a443f8b8b16c201545df417582be326c0a889e682531cc439f40c581561c6438e8b130e3e2c3c06289e70b0e31a464c815116bd03168c480ab83b21c6438e8b130e362c5438f8b0f0156279c2c380c5142e04f42db855d1a7d0316094819d0e3a1c64589871f161e02ac4f38587018a33040ba928514b105d638e871916261c7c58780ab13ce161c084cd43038a2ef2062c71d018a04dc38f80ab0b35031638e871916261c7c58780ab13ce161c38d8b15152204fc31485670aba351a055c12903b21c6438e8b130e362c5438f8b0f0a8a0cfc19c80c50c52189c5488b010262285c2db8b61007601fc0558bef11a2026460b40c58e32031443f80c78a920cf419f8066818b04a402992510e3e1c6458783f103be04740948021024e1c74589871b162a1c3c2a2833f06722a44169826f018a2344055806b04361e343c787290e561cdc3cc875900b60c8406392a91275031e38e871b0e320cfc074807b24ee038c4ce81031895031638e8719162609bc38d8b1505a61c7c58781df023a049c387853f067e0ccc23f810900d601b449d80f703ba1ca43c68819042e0314190879b0e56200c0ba40c583ea1c6438d8b150e1e149c4ce80c5018e2b1c584828f09ba1b82293c33906560bdc12f800883bb1c7438c8b1304de1c3c40081758d0e15e41ba41098e3a1c64589847f04de1c6c58a82d30e3e2c3c1f881df023a04a401081270e1e14dc19f832b04361e3439487370e9a1e6402d809b0642042408a899c8253076438e871916261c7c58785450a7e0cfc19c833302ea161c4f3812903ba04c40998a910a4e03ec49d80ab11a201b45f985fb17dd149e38e871916261c7c587858515ce07642bc85490a8a0e1c1b0844b1aa617ec6ad41dd82521c6438f8b0f00d221fc0ec871b162a14fc19f8333142e16dc5c58d53004e159c49d91d501f504a638c871d16261c7c58781750b0e279c034887f03b21c6c58a853f067e0ccc314862715222c040988a17025224ec03f80fa80d3152419f833d00d105d60ec871d0e322c4c38d8b150e3e2c3c29f833f06660774548852902ea04c42938a17127616dc07d8d5300fe189c580417582ea15748d4452982ea1c640ee8a910aba1c7438f853f067e0ccc11b80fb1276166c293c71903ba2a440ec871b162a1c7c5878549067e0cf40988a1700d204a443f447b8862326a0eec71d0e322c4c137871b162a0b4c10681750aba1c7c5878549067e0cf419c832b03ba468c325860f00d2098443f8009023a077c1f8865d19ea329c2ba824b23d9077638c871b162a1c74589862903b910c6130834984a200220eecca30aea356a0bac1d90e3a1c64589871b162a1c7c5878d3f0b6e285c0ba8567026e351c3148a9082eb0ccc0ec833d0e321c7c587871b162a34fc2db8a17036e05d46a386d31a9e47ec30b929282eb0ccc0ec833d0e321c7c587871b162a34fc2db8a17036e05d42aa86250e321c6c58a81d91a7e049c38e8b130a8a14fc19f8339066618443098d4f03ba1b5c54880e30692112c07d8beb127601b405588d0869310941378d2b0e1e151429f844f1a0601ac1a7821b0f4a1e3439087290f7e200420784730d0d07763098d2b0e3208dc5f58637063e2c042148d0282eb1c6438f8b0f0e362c540ec8d3f0b6e285c0ba8a7f0bd6350a0ecc71d0e322c4c38f8b0f0e360cf4199832b032607640ee83490abe177493d85a5036248a42cd91a313ce0afc2c392af158d0d260ee820d03b21c6c38f819303061c6438e8b13162a2c3c2a2853f067a0ccc1a48627160210c40d8927b0aa2155c2b0844d08f61a042c2919b1a1e2e4c63c447b98d22a6c68144318e321c74589871b162a189c58081d903ba1c7c38d8193026e177491d871d0e322c4c587813113ce161c2a48545067e0cf419c806916be21fc000929d11a10d260ee81d90e361c7c0c987190e3a2c4c5878349026204dc4f385870b36351a0eec1d90e361c7c0c987190e3a2c4c58a8b0f152207743148349033e356c6668719067a0cac0e58ca3038629621a4c71b0e3e064c0c1833d066606c463a927b0aae15846a38d0d0b0a161c1a2c34b05af1df409541dd8e3e1c7438d855f0c96154c2ee41d98e3a1c64589871b162a077431481d91521077638d871f032606b438e871916262c3c19e833905ae05a44f385871a8e157c2ee855303ba192a16bc71b0e3e064c0d280210b661c64587870f0a9214dc19e832b0af2155c2ee85a50b4e0b5c49d802d10fe04740ef83f10c061fc4397873d00b6073c1f08a5900922bf216bc7190e362c54387853f0a6e0ccc195811909d20b6437288210e5e1d7407280ad0586134c56380b91611077638d871f032616cc38e871916262c54587870f04e607742c382d7005a24ec27482d90a4e1b94294881f0c060c7639687ec85af1c7438c8b130e3e2c3c2c381dd04e616cc3878545067e0ce443f803707e2180c3f5872b10061a1c23b847f1602234403f80aa83b31c6c38f8193035a008438c871d16262c542a4833f067a0ce419986250c4e090c580806b00fe01f449d88d1023213a416c80e708fe09d43ab87290e9a027c0ec89e70002019c43f41d98e360ce438f890d0327))) (q (q (ReplayFast.packedGroup 6 0x27ae67c824f184d27a65928a5f0bde2c7a4ebcaa50cb22c62439c71f10e501e64eb8c0100f2094c642487393e22cc457840c58e3a1c6403d80c510e6162457b49e78d56479c20949e38b0e162452949c394f6270c2c58a5093bf0cac19c8261178a2e945e68bad0dee0d221f6c3ed1a95276e2f8871f0e322b242f78aca93731c7c38e89b915762a742c38a9e93af01e41288257180d26e638f871d13ae27642c289d08863334419e832b06720ccc9098431195926de52386a114f926764f489eb0b0a277a439c71d0e3203144fc465f8e3a1c6432f43ed9a86304c67286f707d9197e439865f0cb2195c51b465f8e321c7443980090cbe29c2398c33906560984398800892cb16144f949458d4a1a8c054493b8da61a0456f49358e3202a453c86a31495218e2f68863008e2592491c9fd0bda27ea47ecb8f0312354246eca030d42289a2f8c5f70be201ea430c8dd10a6014443048dd808e01244b148db960e2c142db8a1091a3293457685ef15d1223608c806f04e2027a31ac6350c86155243fc1eb00c921ce51e91a714dd209e20281f300cd0bb617686f090330fec276854c8c031c5c300480783aa17fa401c64709ea1bba400c71b050618f434b40fb824203ea3f6c61b08451fae16c86e28fbb15841ae47cb8a6214d41e840e7823a00a427380e68bcf09d423f852f0bce026a3dbc6170d8d1ed638f871d07c70df41f142d785ae0d323d8cbc9177a1a045e647ad8b521e9e2b191be8f4b18648cd4799877200da19fc25f0c3619d2054c71b0e321e6457c833f0a92151429b833d06720cac033888f0152045446e89b900062d3402287a48f330d9438d8719164e1e64063888f067e14dc19581151372011c5e2473d8fba1cf23ccc71b0e321e6403d47a583a22a0a3ccc7250f311e6e0ef83f100b51e662f88a828f23131c1ce478f88960d7a3c6c60f0efb15642aa477b8e3e1c743bbc3650b311dd62b391d48ebb1f743ae475f8c1e15523acc6150aa91d5e2b285548ea31d440bb85548e771cec4a28935017e23f239dc73b132a02cc56d4751867a0ccc2b3855f03751d3e3a7875105320a6c657475199aa0a5467c474f9862314c14b8c348e9b157c2ef473fa3d6180a39dc0b9016226ca39bc29923751cc664c8d4b04a23392397c56906c11cb62b4835e83b3046c274806d03b11cae61f8681189d1ca6402874e8daf1e6c19043e38ab6166203dc0c700f61c6438f888d07c61b5c46d4725867a0cac0e846d78e3e1c6438e8537067e0cf419c832b022a059c0af89b70aba1b5c2cc8b3306ca02345918047173901ee38c871f111a0f8c46d89f700f6000438f87190a6e0cfc195836516462d3408a8047136d1c8e08d809f00be1c863a788050e711b5e38f87190a920cfc19e836906ce2c8c0338af5111a000c0238b4c8cbb071464f465b904e1e42328c7dd0ea1076616c80e6818b1c7c38c80c50b0a0762062c71f0e32031457a464d8a5e016c2f187d88bcf1d3c40287d68bc71cb439d45a38ac20d8223dcd0908e715b4681440b881e46e40fc43ed84a6002218fc3390656097a10cc77d069907766748d5506720cac23d41d98b1627da0bac567027d044668783a31a4d03162c389e2815708dc904407b8e3e1c742d08719167a236c4fb8af50b1600145af407999ea46c4653406988960c7a016c0ab067a0ce40af80c503ba102c38f8719161e1c6c58a81750b6e285c0348473005a21fc1f881df023a0764074806b07da07d401080c50af21c74589870f0a6e0cfc195807b160211dc31382190d0e312c5488803101201e4395872f11a21ce43a8809b00b603f4088899c88e701a4139c549067e0cf495541d983b202ac38c871b162a1c7458985450a7e0ce41998243252a114454888d1160218a48d941d987da07d405581d90e321c7c587871b162a05d42db8a1706660cf40d980c50af21c74589870f0a7e0cfc19c862104e6156c1b0843d252a090c4688a91041211fc13a82b5043203dc036893a84e71c641f681f500d21c7458985490a8a14fc19f833d0b46279c13984731602115c955807b80d603142bc871d0e322c4c38d8b150e1e01ea2d1c0ab0a4d01ee03d807f11a22a4423f82188a4f0cf419c815e843318a416982190d0e1e3440d880088e702ac38c871b162a102406285790e3a2c4c3878339066649840359295048623440388a9088171c7438c8b130a8a0ce413a920111a10fb638f8719161e1c6c58a81750b6e03142bc80ab0e3a2c4c3878339066608ec548862904de31d4678820f17ee149c0a583ed08124984580843d1a1a0b5c1a743ed8e3a1c64589871b162a02ac19c833304762a443148c7519e2083c5fb8b4504de0b4c0348021018a15e438785450a7e14dc69b83ed160611cc34388010e521d5c40c849d089a2c04270840b01ce1b84584893b0d3a03a426843ed818a11641f6849d8ab60df41ae43ed8e3a1c64589871b162a02ac19c833304762a443148d370a4e052c5a28c7504de0b4c38f8b0f02ea16dc06285790e1e151429f8d0d089a2c04095847709c21d7c3b386870e421c9440088030f7e1eb4394872b08260d2c40c87d707da1b8424e852e8a4f1c74062871f0b420d9c29345299a46128c6b345278e3202ac19c833304762a4438e8b130e362c54314871f018a166c2a886751606196c6b2428f869e) (ReplayFast.packedGroup 6 0xbf433886a1238e46ec59a850707e220ac380467185fa194c38f871b156e2cdc33883f1165e1f9428387e7104a1c02443c71d0e3202a459c86290c4e470c0fc4885a4721e9469986171ac6128c29f83890a6e133438f871b0aa2154c2ef85dd0e3222148de8888910b154438d871f0aa617742ef838924721e9469986171ac6128c443861b19da183c6ad853f0a6e133438e91c7237a2212443c53f0f4a14dc30b84cd0e3646f4443523b8e3a1c6c38c8a7914ea29dc8e3c6a1238d48e66af8577193d286e0e281c31749248e38f8719124520ae3f2831d105528662f8871f0e3a1c6453d85ed150127fe0a98c9e9247286449189fe943317c438f8719143217bc50d4a558b4e0efc1cd4a51938617c42c448d18e3e1c6446885f114a217b452a4a9d8ac22a725afcb651a86055464f4b57a4722d7c0a98b56a47305440ab8c98a46b31c45b28151193d48be2d3839aa453155c8d4522784fa1a6290fc4eb09a546de30f91b6a42b0ba40db51ed83ce18228f5c48909020daa8eec37b06bd2ec65d78bb10a99304e8e084129823304c608834098a7184462951d58dc2140492e51cd88be103a8dfc5970c9d46de113820895932b240a051b38aba15528d8c4c916c1469e0338038a34b07a40db519f85c607841a04b878d9e1b1c2778c16970b2e1c5c28340a337109c3184d67884e3d1267cc1ed0c1132be36d84dd0f41025622f8094990348d437f4c6d84fe059a629c229040d08be0ae822f02e9312e2128497082130fe1ff887e986b1da41a74c3187460d3a613c6cf0d8a0b843794c1785ce1bca603c27d0d2d2a1e543863084d3094c0fe426584d20c941324bef8aca10ec1b04beb850e1a5a25dc4af097615325d6c6cd0de60c8c3864b938aca0d725c5d1ad16312da621d841e96c318742114b45841a07e259ec3fd0c112cce15c87f896630fdc3044b27819e0484077854c964b1a5c2d04b238856103a58dc6110ef91b2e1298b00812b095c04a46c98d96154c3644b1982a204aa58ac3f306b92c4e2b99022961f187c5814b098b3a16641438b07890a1a5a581c55b0aa92c0610881f895fb0a2c122820a95f3061c0974a8785162a1a57bc25303f12bd610981f895e70ffc0334af184660502576c6ad0aa92bae3178ae98fb21e0a573c3c506c12b2e1858114959308340fd4ac7892e1fe2560c15702552afe8e08766957b083c4464abb8856084c2054ab988522012557c211111b07e4431d1af025d20b63d4881b8fbe16fa407c6110ead20363ed882c900f187c15c8208900b103c8e4834e8fff18448ee47f981d2034a3fac0e9010d046608c923e8bef17dc43145e78236179a3f7d26724bd1fae23c888c8fcb1c5c40347d18e261faa3d1c71d24f11e5638e922e8d0f1c5434346858e2a1a12072c11901c91bf638886fc8dff1c4437f46fb8e221bea02cc11d00b11a0e38a86828dbf1c4c36f405f823a017a02dc11d00b517f638b85fc8c071c5c301409f8236027a04dc11b0135027608d809c8dc31c4c37046e58e261b9236ec7130db91b8e38986e28bff1c5c2ff47818f461e023c5c7950f151d1e3ca87468e6b1e5439a474b8fa21d2a3a2c7d10e891eee3f787ba8f6720143d947cf90361f3a3f0c7e50ff11d0e3f287428fbf1ffc3f04733901e1cca3ecc80d0fe914be3ef852e8faf1f6429747d58fae14ba3e9c7d50a5d1e7e3e9852e86431e7c190479d8f3a0c8202ec11d00b927ae2d589ea90071c6c40142ed8e360bb243fc12510fd1e6e08e879a95571c5c950490d84fe2432551c71b24292a8613f921e953f17c48e64063824a018a033c12500cd03de09080f680cb049403240f9824203e208ac11f0229182e38f860a8c131c7c30446078e3e181a052c1230149029e09180a6953b169c8cf46f38e361bca34dc71d0d351c3638c870c8d331c7434c46978e3a1a5a087c11f021d044e08f81128e171c6438547098e321c22378c71b0de11bbe38d86ee8ddb1c6c37646eb8e361baa413c125104d2a4617492388ee720143b94a878da21b323d0c3210a5e490c3d047978f2e0c820e9c3210f461e820e6c1cd064e074a537c6610be2197a4ebca6f193d1986330871d0e32275a541c5a9034a05fa53fcd430ade357a4d1c9a3232529c615d87b78e361c643db4a6f99da09446af4a01892e0e724f5c71b0e32132c30b86c493471c6c38c82bb13c61b2a439c873018925e64f58caa90db25e4023886c9107268c02288828cc31c7438c8661234a0022330c6570cc22aa24cecd27003e3342437c97f008e21ba4ccc6d30c5921ee4cc804710f5162638f899d0b12162c2c38ae88b131c7c38e8b1f0b122baa439ca0110e52966263839e949b29345194a538c4e29b2526c71d0e32298c32c8a5e8f4f152429f87a7033a0f5250bc71b0e3213143624a018cc226e24f1c4cb23252786432804712cd275e4eb8b1a93871c744e1499d8e3e1c744ce49c589961b124e1c9c313c627142c289be8cbb19740e081c71991197632e8c8090e71c7443989e093e31b4c054496590da01144bc48738e3a21cc598896493c321cc579858713c10fb6195833904c201e44f889b907d9277e4ef8bd093fb129c56d49fb8e3e1c6c03d8b370d422b524fcc62713d9234638f871911a127de2da802c93871c7c38e89c293e7327c676824f183527c66558d4f1372)) (q (ReplayFast.packedGroup 6 0x34cc213888706991cc63d2875a80f3075438f871b0a9214fc03c85a90f5a15542ab856110560f340c981830e622e3c6908d0918e2350c1d2841902561d9c3b4834b110f0dcc5b2482b8b5206940be473183aa01e42d485550aae29d203cc1d50a92151429f8537067a0ce4398927d110e01e42d288b902be48a41c385550abe11341f0882b14a2296c5568d02917301e42d2927d0f4a4a1c4bc4079910e0cf419c80790aae057c8d44079a4fa01e42b68d4e910f49f403c81d50ac615542d284168bfb158c2aa4419829627fc2fe4079a4fa1a7438f871b0a9214fc29b832b00f21bdc1f080c7022a20ac20c85ed0bee29f45e6869f0f4a133453944198d3a1c6c29f8537133a29843d2869f099a297218fc71f0e3626da03cc07903aa0c7c20c87a50656152429b83e1022a221c0ff8009018e220e4418ba5179a095c5ce488786560ce4133820691071c6444189e114c5220e38c85f11105106619581d50e3a1c642a485450a6e0cf419c841907c20454900806704ce20ac33a8a6312ce22e44328367008e23440018b4c886314043e944198a6e075438e87190a8a19dc23681d50e3a1c6433b853f0d3a14dc26687190a920f844158a6f14f2349c2518d38863f01e40ea820b063e0ce41958266863f1a7429f8537063d042e2ba921280f31a7403c810b0fce10c2085c32b06660ce419e8079195a32e434e82bf03aa1c7438d87190a7e14dc3d2810b0cea133465e824508b2128c4fd91bb08261f243c581f9041a106444392a70abe192a20cc5ef083101e634e833306560afc0ea871f0e3a1c6c38c857300f224d43d2810b0cea091422c801f19ba3454945869f0a5217a453e493580f233d414b85290e3e17a452340798d3a14fc29b8079063f1e942668529126901e618f80790011271e50c871f0e3a1c644f4475b8ade15b46af47318f6a17d62fa8a1b1a8517d62b68571193d09262f68a7c83ab075412485298bea17ac03d43498ada351a12ac5730ada352a124c2490aa21c6c38f85530bba1c7438c85450a7e09540548a81146a0d243d2860f14721c6429f8537076e1ed42668a790eb61ed438e8719150201ec19e8339138d0d2638e871904aa2a0403d8249067a0ce41a48d0f0f6a271c6a54349946a1c7438c8255150201ec12485510e361c7c2a985dd067a0ce41a483b70f6a14a439889c78b0e059c4e345298e3214fc29b86150c42133453c8a2f0a5234da517c71d0e322a0405486290d0228bc6a7820112690d2638e8719150202a42a2853f069218543108a399a1a1134529434999120ce419582610692336212ac255146b185c4ef81d4946315cc6b249df8aea25e62b98ca68bbf0aec0c0425583aa105c0ea82550c361bdc2ba8ca684ab0ce4195825f04a910663508a76882f15d46554255849207542a8871b0e3e154c2ee871d0e3214fc29b82550f4a183c33d84170bbe25e42f48a7d14f61a7c20c8a7319b20edc266497d871e13322efccf1183e093c65144198d3e471c607824f1929105e38f871d0e3628f451d8a3f0bda28cc1b18599146216146a78d2b1a8e339434f91c684ab1c7c03c82548493075438f871b0aa2154c2ef85dd0a92151429b8339065646f408a9201049218743d2862104c601e44ef80090bee105c20c8a3307c20e3c1b4841c883300242a28339240214dc19581150e3e071c55385ef18020da44648ab0882f1884195833904c601e4004861d0e3e105c20c8a3512ca071c2f78c0111932324046897c946b002438d8a3f1472197c34f8d6a849309241a181d50e3e1c6c2a885530bbe177438e87190a92151429f8537089a28d452189ed14ce29a45358a5b14da0f841c7836514ca1664527869f0b0a353a4f6c5490a8a0cf419c882b033e057c914838713da32640e38bbc93db1c7c38e80c50bde2ca44f6858b15dd290e29f83430a8a092422683392402075438f871b0aa2154c2ef85dd0a920ccc5218085010624345489229070e2ab44e1882b033e1c3c11d4aad9a56109c6a34a358a7e0d0c2a28249089a0ce490081d50e3e1c6c2a885530bbe152429b83330656185c30f826308da01e40048a351486021411d8aa10f5a48a441583870cbe270c6a54a35955a17bc51a4a43948634dc2148bf69487109c2168be68cbb19745214a5b8e3e1c645368a670bda296a32ec71f0e3219745254a758ada286e2ba8c98911315cc69c48859a721bdc69d482b867a0ce4199832b1752286c90947e799aa1bdc66847e58ae635aa387c2b5030119762f68a468493183c30a86110686075419c832b0492099c03c80090a92151419e8339063e057c914838713721972124c60f0c2a18440ea87ad00f2092232ecd4f0dee352a124c71f063e002412482558bd228ea124c65d13bd07562a8871b0e3e154c2ee81d51a422a7468482550492327c67683a10e1e15dc6af470f8f4a185c3078d331ac6356c21386d5869e1ebc3d5878b0f8a07f44a284108ce3084414742498492327a2fed2291a85095664f89f30493186c8c841d5968616cc38e87190e1e14fc29b83890ce2327c4f9861b0c3e18546af8d631ab6092431084cd1a66128c12a87e500f602a453c8b3903aa1b5434081d30fe617f23f2c6590e3a051c53a4671871216cc38f871d0a7e14dc91c86530f4a185c30d860f1a66358c2668ced1ab6128c91d8885110e) (q (ReplayFast.packedGroup 6 0x1574684844d1ab631c4213840f14421efc31491ad025d10364da893b13820d1c20685690aca31c46ad875b081e1efc8d68ac116c91d6e2bc833d0672189c0b0875a881b26d449d85510e3a1c6433b824513820d1c0ea871b1a12271c2b38c71081a109421480e317e61606106822b111a33b2206c93b1a1207544da89c1068e271c2b38c7113b616042a7893b1a1226d42a887190e3a19d44e0834700f2354438f8a0d069a0d8c3d487ab0fbe1f142de840d0742125c1cb49db8b0a161c16b49c79a121c7c2a2853f089a356c213857b14390d1e03c893b1aa226d40ea871f0e36151429f818718e215a42b3855d1a1211346ad8d43084e271c20787bf233a15ec2c08b2b0b760d1a4e3c71f0e3a1c6c59685b71651270649d89b50aa21c7438c84590cea357c22f8c1a937b35540c38c78936b24ec0ea8d32927726f42b6893a932b05fc1ce828b092e1aa249dc995136a060c3f2854f0bea15642ae89c10da631d40c3893b1999270629f85f50ab215140ea855b089a1c7c38d80a90aea17a459589db084e3222124c0a90e3e1c6c1248a60936b26543f289b500f617ec05486d30aea276a39bc4a70e6d26d64da89bd83aa462a4dac9bd132a1f9438f871b067a0cac4da89c1138e1a7c4f0c5290bd2073c53e49c78aea1c7438c85510cea11644e385bd0b7e17ec36989da938326d438e87190aa226f433a84590fca27044e385e90b79276e64c85591945271e60987e29383271c4ca854f094e27042ba8c2c938f26f44da89950fca1c7c38d89c7128a1a7c2f48a2b15ba05cc2948a7c938f154438c871d0cea116420987c30fbe16fc38e87190aa219dc122867508b21b4c35091bb19e215642fa49c1867a0cac0e8870e936b153c1d0839b137a1c7438c8551136926f64ca87e503aa1a744e089c5110a1bdc38f871b0a8a14fc4de8d650da609542ad8d0f089a109c2f48b2a938b01ec2da80a8938315cc69c89c1137a35924e0c6d30b7e1f8c3b482550ab6343c213834e932b265438c871b0aa2153c3628416936b0da433a4995882e278c4ca8c2d002a2e924cac5510a9e1c6c38c89c4931746ec67447e580f215d464d47a783a2060223dc16b015a1c6429f853706660cac34e84a7053613441618adb0bd227ea0eac98b0a9e11ec3d287e513161e9403c81d50e9f15cc6aa41d583aa262c3d386f700f602a42da874f00591e9e3d3854f08f6262c3d289950a6e0cac08a871f0e36308c62780fd1382359436980a90bd226d23d3c54f0f4e1e424e0c7a5137b156420c499580f22efc5e88bcd0dee01ec05485fb0da62ef42ac8bc893172f142a787a70f2200546234979931625d404788a091071a7c4ca47a783aa1d3e1c7855106d2108a0eac54f08f6102429b833d06720ccc1958a5902261d3c16187a5073626dc0b987a703aa306c6238979178a03f4133815f246a327c12b89468f4f153c2b487a683ab271c29b832b022601e438f833d06720ccc0dd803104ce220c0ea86590dee2a9c5e885f71499220e19c832b04ce220c00449b78a9e24ee392817c8e9f153c23d874f137a1e9403c8cc519921d444db807b0ab217ec660474f92760cac2a78a5908f60ce40b5874f251a1e94133493b92761c9432e49b799aa1d444f88ccc9277153c23d84091ac625e449d89b7199226f63928180927701e46a8871d0e36159c2ae8d5b1276350a4dbc0791aa231c40c380790e3a1c6419e833302d606cc5048655140919764ed865c933b0ee41cd49799abe1e9469949678e3e1c6c57185b715c91ec630f871b0e3214fc29b87b08b0716042bc871f0e3a15f42c1837513e924d60ce813c8b1315e41ba858891a31bdc6ad48b9826206ca443c21502590f360d283cc8fcf1e9429f8537099a29c426747b78c1e04223d8c6c70d8a0ae426747ad85762a0a3adc71f0e3626f42c38a2a8ea31f9c66447318b5217f22ecc33306561edc4f582bc88f7187450b41d583aa2f32239cd2b2376339220cc75b25250d262ba8ca280f31c9403c41d5802a313a084c55f0aa901e6398855700f2157c1a48d5a80f31cc42ab847300f22a740ea871d0e3217643a8847b021233246af84190f4a19d46998459084e103c3df91ad233a1eb409541098ada01e43a88a9d0e62155c23d86250e3e1c642a2853f1a9604243d2844d155a29b42f48a668f5b176403c8a9d0e62155c3a8847b0e3e1c6c19e833906660cac0c1818503260e841df834f172e109c3d28b848ea3194c39885570ae629fa084c7310aae11cc0848cc08bb3075403c85a70bfa31c42ec857318f11cc603c85a703aa15522ecc1d500f2169c2fe8c7106720ccc54e833d06563174312871f0e3a1c642a2853f0f4a19d42268c65084e15b42948c6914b6155c1b1859888e701e42d381d50f5a15542ab873108e615b463444738e6201e42d381d50aaa05f40c0855710561d441a4873100f2169c0ea85550aae2a742ec84728e5746ec66c45d98e620cf441580790b4e07542aa817d0bb20e740c085570ea21eb419c88870f4a131c0b48b5723421ec400a872a910f1cc403c85a703aa15540be8557030220ac3a88a9d0a8a14fc2268b57110e15b45564887867a1eb419c815f0e6201e42d3817d153a27b44e0473180f2169c0ea855502fa060c2ab818110561d443d68a9d1a1231c46a18d5b083204ac3b387690e62) (ReplayFast.packedGroup 6 0x31e8e087fa80f72afc208402d8266155420b80c7128a1624369869f00f616dc004802d072201e419e83330656072c491865d03660afc8d183488b1302a438f871b067a0cac4f042498bd202a2063c00902661c7c38d833d065616242aa858f0396031c8d185f104920e5453b85ef166d092654f82488be3105c085c6d30691031e19e832b039604cc2aa810b00f20ccc0d980c71246061c2ba8c568b1f002438c833d065600b41c88393163a17c40e58a7882170cf419c83330656042a2c5c6d301521c7c38d85e915b916268da89de863f0c7c03d40c780120e441ca80c6842f085c1a64417882e358a2c1c621084515fe28482ff24e915f636180cc8a93239c04688948a4f18748fd44198c2e47ea1bac939133602c456243478992033a19fc8e112ae02e44aa4135882a133a088c5ad057605fa016c9c50059031e38f871b018e284451385b51449031e0c1871f0e36463c09a40c58c420822004c00902661c7c38e80c5067e0da41b385990afa3262062c009174a152419e80670a6e0cac08a81330e3e1c7419c8267194e031c1b483670b320dd464c85830b1203144dc865910f5031e0048ca706720cac1338ba5068e04cc38f871d0222166c2938365018d04460048ca706720cac1338ba5068e04cc19e81670ef6031e33083d9193d00261a3813300f21c7c38e85490a7e10642cc87b506ca0d9c063872507960cfc0048bcd1aaa357c08881c707b2295a004c33906560cfc1338537022a198432f8a6f18362f1412b800912c910662a4833d00ce10641b283670ae215fa2c0c94713aa0234456400980121c741ec886f0cae357a2bfc33906560cfc1338537022a1c7419e8333177a30446a5866104ae0024436865710dd10661a3841900322ef220cc419067e0da42bec5830b120cf419c81670a6e0cac08a872513b6270c5af8bc500a2252a293cc9910e6329a239c24f03f10d5603c89bc86a716b42ef433f8e3a1c6419c832b067e19ea1a3cc910aea34820eacad90162250a09ac71f0e36236a099c133068e163c1ba413383aa04cc690872b0a4e0d1a099c347026615742934133868e0cf419c81330ace05a2099c34703aa01e42a4853f06aa15a490c81350266350c69f8d471a060e8c01685e90af904ce1a38355026a15240ea853f243204cc2b4807908e615b46a88d09074615f42bf858506a515fe38e871b162216dc50a457d8e3e1c7438d8b0d161618a454744738ada356a1aad189068f0d1c23980a90bd211cc1aa81d50e3e1c6c2a4853707c22c82239c355131615fc1a381d50aa201e438f871d0a9214fc2f983cb0b0211cc2b585a10afa162c3d2836515f51e960ea85730221162e38f871d0e32151429f86750f4a0d8c2268b1f15f62c5c1d186271a1915f62a481d50a7e01e41e5857c88e715240ea853f00f217cc1e5898b068e11cc2bec5b50bd200b2239c5590b0215240ea853f00f217cc1e58355131615fc2a8854f0e3e1c7438d8719067a0ccc4da86c50d8e125c14584190cea19dc3d2857d0fce116412287b1074606cc2398b0b13ca2bec509858b06c6259a4dac5590b0217cc4c58347083201ec2ac854903aa14fc03c83cb0e3e14dc3d284cd0ada340c6a783a30d3e2c122c0c98b03aa0d1c4db89b51a521b4c69185590b0126de1a381d50ae6349a2f9c1d5068e156c2f98580936b1c6438d854f0aa21b1c14586c5092e075438e86750cee1e9422c82451a2a1ec48dd8cdc8be715942ad898b068e15b42a8854f0e361c646a386d31a9e1b1c00f8cc10576464c64c435593160d1c1aa83d90be6156c4db85fb177917ce2a481d50a7e01e41e5898b068e17cc4e089b4938f49043ea4355868e0d542f9c5f301510d560ea857f18c20f5c4c583470e3e1c744e3855b0aca347469185fb13b60d545ad815713f227d24edc72514a1271e4c5834703aa01e42a4853f079626dc4e0c5ed13ed26de1a389b58be601ea4c5c079068e1d3c03c81d51a3e154438f871d0e3219d433b87a508b20914697898b1ab2128c20987bf233a15b469f855b0ab216846838d5306da109c1a6498b80f234bc0ea85510a9e1c6c38c86c50d8e1ec424b828b13151d6e3c381f88aff01e41a3855d0afe15b469f457f868e15fc3ad493b884e2caa3adc1d50e5715742c0c56d1a3915fe2ae8569068e15b468183a3083215240ea853f243200b42b4855d1a06159c38f85450f4a113455685e915fd15f638c871b0a9e1544363828b0d8a125c0ea871d0cea19dc3d28459048a33fc3d8872a881b03a401d4347868e17d21a9c96714150d1e38f871d0b42154438e871906ce327c33a919083ab154438f871d0e3224ec0ea8c9f232217d433a83670b4107560ea81330a4d075649d81d5136e33220eac93b081a0d4c6af89c1068e075438c85450a6e11b432a8a22881b0d4c3ad841886a727041a380791276354438f871d0e3610345168a290b6a28543ad8d430afe0d4c2be8a0e8aff01e449d8d51081a26d43ad8d4313820d1c38e871f14521c6c51685b50aa21c6433b824503aa151429f8d0915722fcc2c08a1f081e11343df8567235a31c42bf812a8b0326d449d871d0e3610942138d5b0ace038c2c08c708eb727041a389b51276075438e85450a7e156c2ac8d09089a356c2138a1e881b26d449d89c1068e075438d85450a7e10346a1855b0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x255636486cf0c221bca4a2c5690b5e21ec0a0813d02fe0b6c468493b86821bc449cc2e102fd248e2d7872f873615a4397839d06ba122428684eb07ea04ca241c50b090524760cf85630bc922560ce893510e622540a048ff8da618c2218c4310dc123f60de817c918705fc0be813d028221ec16d88c2912b0b6c44a48e18576034a46dc5ad05761b32468c5af0e3205f4461c303112b078c085488989f603ea442c4f701f521ee0a0827f027921ce0ce893504fe050240cc4010c151f9e27981328fcb08cc19947b5827a0b8c09f43d387e60f821e7c3d30a7a0f3a3d8c6770cfa121434d47a58a321c2a39ac7350f5d1e5628c870c8ef7026400547778b2e05a23b5c4c516c11d4e0c082dd02f9120e241823e8ea316a42aa474f84fa489c34d866702110a9e153817e8e57069401c4725876a0dec099471f84f21b5238ec30b0e37145c08a47198b5e05fa36ac1e905ba042a32ec279021518ae61580d917b118a608f8121056a03322fac1210246481a2f9c5d9069d177e2268775089d16e608f81211756003400a8b7f186606740d285b902e603322ecd1c9082116e6673801919b616bc00a8c33066215042ef8cf70de20494090801919b600345bf8799002a30cc08f80cf098e320c66f8cd718b2151c19b8541067615dc2b88cf319c61e342268cef16b2057c21386d302a227ba2c7c2bf0199162e5c5876a8a9b048409180828a8b188420f453f87ee079c305410f8a2e043a29bc4810a5b144c099452b8c3e0822294c3050a22032c08944bb85d203da032c06503ca05f223dc5ab0739105e3368c06882b120420a846c87db1494295852d0d420bd48ea4355850e1e52072c4e90a0247bc91e86e301ca0a6c0c8426f84de18a43414349876e48ba1a0c2eb0bb61bc219ec4930512029a19ccb1b0de50cce0788080865722ac4e5806f11fd0c7e262839c858f0f1c1ae42c582fa0c0c0bf427389da13cc2104261807600dc0f5806684ab021c041828124010026004919e849300245934241801212ea11fc00910310776004925682db0024932413380121532085c009068102a61628323058d00b6120832d047d00260858009005a16ac09980a90bb24644653410b801200b42d58133015217648c8810a826700b4099800923f6185c0b685ab1346329a0b6c02d001216ac4d1810b8ae6327a054c009005a16ac099920280f30e84500402d805a01e43079239005a01e430789de80f305b4054841700f2042c0168333065609540ee82bf0c360924369874e84930cac085833303ba00b415f861b082e05b40548a3104a9077620b816d01520954085802d03ba0924953861b1461092620b816d015209540ee8079021600b43698cc5052e092212ac079069235420eec16d02161c6419e832b03ba33340e58ca30386292a0eec71d0e3205b457080a903ba102420b8079005a151429f86d30c4e18a432e8ad1151a114403f80d3092e4714124cce90c36277a0b6c16d0bd209520b6c261005a05b430d810b06660cac15f8249082d0986294825586660cac085802d02da186c15f860f03ba102420b807902661c7c38e871b0a8a14fc6a88cc91ab633b4369829715ba2b7c2bd8d430b3609541308ace84ab1c6c38e8adf1ab600240998079084a109c3158d091516472c55088fd140d05b691c8529082e0ccc195810b005a1bdc0b68d650c2a0afc2f48249867a0c7a0b6c079082e1bdc6aa810b0ea20774204871f0e360cf419586d308f6313c124828b0bd209cc12a8a2b02da0c7e0e5831e84ab01e408581330e3e1c7419e833303661d4c12a4273805a077420486250c46002403c8d55082e1b4c08585450a7e0cf419983ed24b6113419c81b7077203a4139433982661c7c38d8a2b02820d52124c02d03ba1024312862300f2105c37b8d550da61c7c38d83390402092456e433983ba105c37b80791aaa1b4c12a833904920fb638f871d0e362cec54a862b16550ce631284090a8a14fc130c7b508990776016841700f207741f686130c320ce41308d510dee355219cc8d11ac909860ee810b005a0fb430c8751082e188419c82970da6098219cc72b19d90986199832b021600b41f68621057e18640ee871f0e360cf419c8add039609845248a990bde275a1f6c1dd082e01e4085802d06660cac65e8d2f1a661c94307861b1a6e0afc67082970b150776016841700f202a40ee860f0c3234dc3698d2e83bb07744448d3283bb00b403c862103ba00b430980a9082e1b4c95143498da6356a085c133001200b42a9833d0656074429f810b0c4214dc38784d10b1e47da085c0790be6042c4ef923902170fb43bb8409005a105c099871f0e3a151429f833d0672183c0858d5b13e61b4c2fa859b0f6a057c2268d09084e1b541d585b9033a2e3a085c02d0c1e0fb420b810b08121c7c38d85450a7e02a42fa87b5089a0d242ba85e9127632223bbcced0aea32121f6c009005a154c099871f0e3a0cf419c8333065607440c082c1231a186452c83650b32059c1f645b98e3e1c6c51085b916551cae37b8cf48e4b2214699467b83aa26c2330ca93118601bc48e465f816624ca016c009026647e4016465d80f2310c20b87190a7e14dc69784d113f900b601680790be71f946a8402d805a332400b8bc48be30d941ae458f8e3e1c743bb85f48b130d3c1c8c7690ff5) (ReplayFast.packedGroup 6 0x14de18081410e3e05d2139c3f30c3a09cc30e8b610a6e10824d5c433246126a62148410933f1d0c3b249118946236620891e70d51235e1a4850d0739228e12d822104090ac62d783230562262c4aa486d994a15c46a4486986fa156c2ce48558a9615041e58a068047215420485410a72008c26684cf023e048450482bb0199008e011838f024a04844348ba3001a00dc5bd486980460e3c09281210aea2f0400680371719012e025800d0cc300545ba404b96de003c5cf4043845205d2011c6610046010c4348bbb002a30f43148ce3066e0cc419d8329192e097c608824f009521a62b8856d1939213e14581fa808719841cd83a100462154092812106620cec24b85490f32295442780350366159c4348017008632fa434c49710aa19841cd83a1024a04842a48799109e0cc419d8a55006a06cc2b380231776010e2b785550c1e010a330c125024216bc1c980370a9315245be801716dd16e608f8123156226a404588d6809f047c0918ab51356022c46c4023809e198429c88550812125c01180430ab2150458d855509a218542dc857717fd16e6092811f02420cc4194845f08261f243c58035019a0a2c15f82690b711c8622f91ba808710245e58015189a005c66786290a8e14e419b8125023e0ca4091846d04c630840258869009a010c390808f106121a6092811f024600fc0488720809b047c09188a3011e267a025c125023e012c434803f12ed012e092811f00860134425402390aa10242a38539066e049408f83290046003400a8017172a2dd45be862916fe11b41318b7308be094c4364023809614e41948b6f1796003c5cf84cb0e122f3c011886586760ca40e84023824a04845e086f71222008c432404b90aa125c0de804b16de2f2c0078011173e2e9c2658181179e0a2c5e086f713ce117c5cd466190aa013c330839b074210242a38539092e11b41b58a0514260df45c889b51701284e42a8409001e00440068b9f174e132c31486228cc30e6c1d08855024a048424b8799109e295409281210f3247843304a1182be283630485a0809f0e6c1d0878d009e2c0c2aa8a050aba155c505866190aa10242a38541089a0cdc09083310246125c3308d0b178e00546248629047602245fa89f5885217ca330c54106621bcc42a84090a8e113429c83370242152c0918497136a2ec46828c5b002a30dc26586291a2227d411d86d3042202243308bde94170cc419d81b3141d213e50589b51996005c5e3404f87360e8442a84090a72047c09083310a820ca424b861b0c2e1344027884f0b1d282e2a385390a9615045d880171961213e09281210f3247848ef84090a8e1504226812302420cc430d8337047602244fa811f109e0dac1b680cd0516282c6858bdf18b6084c4314a0b936a31cc650834516cd213e20485470a82113409181210662186c19b823b0112116442749f599de26d466b486b8da6475a427c4130f7e46b48ce884f1a162f7c9418c5a909f0d3c55c842717e9013e30d839b0742013a2a4c011001a2e9a027c11f0242282c0278b730a92033414591bb03fa11643c4836b0ed20db41be834b170115261278b7a809f00345cd804f049e2e8a027c00d17362f1c20485470a720cdc092811f0242152c2a083290246013c22c836b06fa097c5d8844d0a92109c011886a809f047c09089f52375012e092811f0096013c020884e94172dfc0068baa940b152c2a08b030aaa155c1ea4855940a2154007800d1415215642a8a0516de00545084a0b9772131c5cf486d90da2a924fac28b0199215642a8d310aea324a454c6d3085a0854318485590aa00545004855940a131c5068a0b024a04844fa8337024a04848f0833b02be2d4461485af07360e846158151173e049419d832902460744622817d038e060c454885500060d12506ca05024a04843cc85470a72152c2a08bb119fa00542638c36868b05441a24a0b941a282a508c33706620cec1948b85098e2dd2507c125024200d2506ca05002a005c61784c71975282e5028bb9174e131c00d8b9e940b2814504ca09003e00645d34a09996a005c5da4a05824a047c0908a05176a003400a8b831872478462f80cd0c520a2c66d81250242048c01a818310c60834107808117c5281e0928121006d218e43181fa940b0064500cba30aea2f024ffc575188927f65a7815117f927ee4fd8cb5003630e24fdc01d003e30ba4fcc6890c9527de00f8011170527d61c7803693a31ca436b494b8ab21a242cf48c58c2a081a457c11f0246252c04588ae90cf049409189d1118a000443349f3835a0502428c22724d504d6275850b026920ee06684f101f51c86428808b107506e66468257181506d60da832f037102760ef83f10c01017613a847f013a1c8402e49f184f2078c0b341138c42044c8ff820a82271884185871d0226144421149ef894e10424f6c39d07ba0f7c13089eb89e213420d3c1a70356042a4f4c1e50071279620789e3a3920d32401c2e71005278637386c693bf16ac91149db8e8e1eba4ebc40300cd272e1df81ad007127160ce817e8a3b0c4c28e8112938713bc37849c1861a1c2a4dbc19d136d26f62ae84189373159c3af49b782fa05fc1628894927713e449d49b5884e17ca4d1c19d033e0f524c5c5af12cf0c44183818092cb123c245872c92af16bc18483010301)) (q (ReplayFast.packedGroup 6 0x11bc09083310a96150419d87170e221c4c5a38ad50e76075435783390c19056605a88450df21fb409188cf024224b40928875023e26342378547066e045c198854106760c8492e86d70e7a194412c85010ee62b0c41489dd00021fac566880b0de61a6c0ea85790b2213a43e8815915aa049c1f885b700be280c01081ba905302d442286f90fda049443a846f148620a41f88ad4908b047c4c6812105fe0bdc39d866b152d1be609080b5125a047c4c683310a820b4416c8a890df20752414c123119e0484496812510ea047c4c68547022e0c8492e86510a020964561835510162b34271847900de1e84080809a84b3194439e847d04b1202e312863b03aa13a437047ed824a21d40ed81df13ba290c56a47778a8e047c138826d129e25cc320835485e7151c19b811f105e208c37e86530d2e189431d82f28cd314e419486690e191bee08f812105de0bd44bd86d98cd61cea10dc27103b6000419086d90e7a086a37cc63d0de5027608f8121016219ac39d812510a60fc41668547066e045c4008699180e1fcc4d886c90af218946b486e1103e208418e87db0df20272335c539065219ac38644e18df614e419d832909c11bee19b83310a820cec37886f30d5e11dc37d44e18e1a1c2c0e586170b5a1b32179c6e11361096600183ef013e086e06c805e816b02d43808337024a047c08b81210662150419d812311ea2114179825912861bcc31284e10c7a18ec48c8089127a0b24136807108f22d0436c8905148624fc0ef86d70e52489404f821b0006049c3bb89368db300040ed89d1013d13862a08331024209644a186f10de6184408f88f505e61c042a5833b128209d423f84e10c1a24fc36c86af0fda0b2448c86450aa91fb60908125108a077c23f82750e2a189408b81d3101615ec34346fb8ffe058236cc121024a211419d854b04b2250c380894104ea11fc270860d127e077c38a854106621bc43798611023e23d4179846f022e1b3c39d85ad0a121a1414681d3105e195632a86fc8d0b331c65f85fb1985138609089410e2a150419886f10de61844312811f11ea0bcc0928845022e152c19d85790ab21a1c304880b127e077c0e982cb0592242c48c84770d9e16b445c859a88ef14e419486af0f1a1c3212cc11f024223d41798125108a1c042a582cf04b2250413a847f08ee1b642bc84e10da21b2423f82750e2614e408b832903a6202c34246d98da209d423f84770d921c4c0908125108a14e408b854b06760ca4306893f03be074c40586d90d0b1a14329870c8db3048419d854b0c1a15ec49f44778e2604840928845023e23d42378539022e152c19d83291aae11dc384873b0a121b642bc860d127e077c2fd8c808db3047c09088f50a121c4c0928845022e196c49f81df07e2074c3d0880b0db21a1a32dc54b0676182223bc7130242049442281170a96194c23b85790d0a202c0e984e183ae077c4858cf9127d11de329846f1aae1c4c0908125108a151c08f81170a96150419d860d1a9a24fc2fd81df0b0a161c2da85b703a624dc4828375121620bc40586fb0d0611dc137873b0c4a24f448c8aa106a2113430d820b0ce61fb212cc2cf0e261b4408f812111ea0bcc09288450e0211bc2a38337022e152c19d82590d921cec6ab865b0c1a1a6434d8d4d127e194c31285fb03be1bec414882f0a02074c370826d09c22464320893c8cb711bc0908125108a2db40018001126e165c48242598a720ca438682cf0e261b4408f812111ea0bcc09288450e0211bc08b854b0676194c331866b1242022c1358c250d9a18242d6893f1806077c14a87970cb60962237c53906521a74385846e9263049408f884d03be263a46ec11f0242264405989308cbf047c090865e914b047c0908123112e02cc45048998f36036404d480d928202c44d747f3816213a44d84701823e048409188a501622262300c71504ea11fc4e3868488df1504198869d0de2049408f81210a961cec4c9869f10ea28fc23781d703be237467c8ad488df0484496854106621a743788ad909d20b6408f898d0a120bfc09188cf024a21d438881170a960cec23781d3105e1c04329860115aa183432a8ad70b222b0c1f7847d0f41180608b81d30fe6048c467812510ea151c19b83f1013a1e842bc847f0d322b5a237c11f131a142417f8123119e049443a87110a8e0cdc08b827104d609d413689dd152e2b5c5448a4315aa0fc430086991452194c3368acd0e022b4c237880c8c0315e42cb860115861fc423e87da9487152c19d85930c1928fe08f81210e761504198869d0de2264c34f854b067618242f48ad49327047c09086a50d4219ea34fc11f02421a7c32fc65f132528f601b81ba947328e43634a3b877226741ce81dd06b928e630f820b0a560c3451ac27704cd28c60f081ba945f28bc79b8429207913c627884ba945f109c2158f308c4f0a84104447788ee189c3414a2d8b5e0e6a515c033111128a614186410d35289e246844c944b1104223813294470edc1ce4863830e218a510c6170b4a1b3a50fc39d07e60e7a50ec5a50c221b9c3664a1b89da0f4250cc3f70c15197615a8227040608242a985510e1e05fc09f81e10612066c32e4a17856a1c6250aca59098e154c2114a13841209dc1054a0987720e624f3c20f025e07ec0c1828b02fd1c7e2d485631185) (q (ReplayFast.packedGroup 6 0x24bc2c982d512050ce602e8a1d0c4a03442d98547066e049408f8121024602e405f883f1122040439d86a50a060bd419c88fb059e1b7c40b881f104a0c7437e86530d3215e455588f70b260b5446f4339823e048c09088910c7618f404488f111ca01c45fd42fb823e048449f80b113590bde08f812101a214e419487090e76151c19b86990e0204942c9859105ee0b44000800510f10bde08f8121120a02c44a742d580020b465b68b6b0dee2d8a146c0d1051a2b5a164c0d1023e048433d428d823e0484406426f81a2047c0908a9712ea02cc48f41f784221f1c20741d58b4a175457640dd8d9a1b2430b879481a3047c09080d101b905663568b02825316a40c04045824a047c4d08881008a2972083c61b243504162d38103877e0e72080c53906521c2a07fc5590d12166206fc5590d12166a02ec121023e034402e80dd988a15d461540db8e1602d605a86a30d4226ca05ac8831319026e61e856d1889017605a81210136017405f8125023e02e441f865b11ee0fc40ef8717024622442378547066e0cc42a5854101b61bcc47d84dd059e037439d86c905ea355c6b085b50bda17ec47688ef1a9a037c23c847508fa11fc47888f311d623e41a886970b1a199490883ca81bf047c09181211122151c08b879f0f42209413582750dfa239c47c8653180d0376090809b00ba02fc08f80b901ba23942a083310de623ec16784dd016a049441f865b11ee0fc40ef8717024622442378539022e152c19d83290e1a1c2c06f86170d9a1f4c3eb85ab0b5a14042f186e30b6a16dc476833f07a206cc010813100be000446f40dd80ba047c04d80bf017204842a083310de623ec16784dd016a049441f865b11ee0fc40ef87170246224429c8117065209b406e870d0ca6037c3ea87a124820bbc13788e70cd623e206fc121023e048c448847508fe23cc33488f881bb026c02e80bf023e048405c854106621bcc32d88f708de1cec36485e91ac1036e05a81210136017405f8125023e02e441f865b11ee0fc40ef87170246224423781170c4a036c47d84dd059e1b8441087db08f211d423f88f111e623e4320866911ca1cec13683ec81b7189405a81210136017405f8125023e02e441f865b11ee0fc40ef87170246224408b83310a821bc430880db0c7a191c32288f911e215548fd827508fe136435787d50fb61cec92082f50d0e0c842bc828d0d09036e2a083310de202d4090809b00ba02fc092811f017220fc32d88f703be1c5c091889108de045c19d832911ca0b2413680db0e76255417a85ad03a620bc37f85ef039e238a06dc121023e23942a083310de21844092883f07e2048c4488539022e0ca438686af0ca6155431a863911e2022447c84d900e22fb430085fb17e102d604d805d017e048408f80b90246224429c83310a820ca427f85030942127c479873b0e1a1c2c339866f016a239c2d585550d9a1bcc321864511e22394044820500e207dc5ee40b588d2344a02ec09b023e048402e80b711d1017604d88a5024a047c08b81210662150409180b30a0a210c05a873b0e22196c49783f100ba1bc437989550c4a16ac06d88dd0c7618f449489130112136423c80710fa62f8c91b84a5085d036e090809b0166196c4978505023e02d439d8711024a210c1f885410662017437986250de225542d588a504ea11fc2a780db0af6045c68c86870936271a06dc67f024a0484421892f07e2045c2a585410af2166434388090fb6136c26c8927233224a202ec1250242026c05988430cb624bc1f881df023e02d439d871100ba1414452846f022e197c36484dd1aae35842fd8d4d01b6237413a847f0f421f6c36d88090d0d036e092812110862db40018001124a165c48140b58242026c059854b067602d4304892e816b017404d80b30a720484194870d0e16194c30b80db11ba037426e89330d5e02d206ec09b114a11fc13a8125024202cc42183f103be1c5c02e8505022e0cc42a0833b0c021e843ed85871012240c34186250de6197c366890905a616b445c891281b714e4194870d024a0484059884307e2077c38b8505114a0cdc08b83310a820cec3358669123e24ac045826b182a11d460c85fb18221a243798c1d195e197a05ac1210662150426e84d9126624a431a86f280bb0494090809b0166210c452811f06360bfc08180ff05f60bdc39d890f123e196c335892f11ba0fc402e800109c2240a04dc0b50a960cec04d860915a9026e09180b5119e056456b847f04ea0ce4090892d024a21d408f898d022e0cc42a0833b03be0fc408281d50de21bcc30880dd01360b4416a80db01be2a2450187230c8a00044ee813123f606ca06ec123119e049443a811f131a048417f810301fe0bec17b873b00ba291454b8477000227c44ee409b82020fc40ef87a106420374070873d0ca21e6c07e809a8203077c080410583be11fc13a82d902520406083810502020c8439e8651113104a616c84e907e2077c23f82750f4214bc08180ff02521e6c06c85e682b30ce405a8123119e0484496812510ea047c4c6846f0a8e0cdc08b83310a821be40ac827104d609b44ee8a971512290c3358ad50e760fc428484310de61a5c1aa81d50ca62b0c274847d0afd10c609188cf024224b408f898d022e1894320863d159a0754271847908610ce605a811f131a) (ReplayFast.packedGroup 6 0x49441f871500ba045c04f833f013a02be26e84db11f6176c476409d81a2048408f805900b602fc08b80290e2a02e4092883f0246224413a809f067e01c439d805d0a720ca404e88fb0b8e175c576870a813f0b2c0eb81d2813b00a4068805900b602e408f8123024202fc448827508fe049441f871500ba16cc08b82cf0dc6074c41081df03ae1f6c47b833f07d6174c47640718052034402c805b0172047c0918121017e224413a847f024a20fc38a805d0b66045c352850305ea01c447d84dd059e1b8c41088230fb6074c1f583f103ae23b447b85d3067d01c602d82f500b2140c352802901a202e408f8123024202fc4488275024a20fc38a805d0b66045c04e84db11da173c2ed88f7067e077c165807103a6161441788eb0dfe1bf42f6865711de0d8c479409d80ba034402c805b017202fc02f82f50a061a94014811f02460484448847f0e2a045c3cf88250ca9017e0908125023e20fc1f583f111da173c47b405b80b2034405b80d1013a016202bc3370676059a014c05901a201742d98547066e049408f81170242048c02d80b309be02e442688a1132200a402b83550d361e8c4c18579015e263c498847d0e2e2aac3f882590fb609ac28186d904dd015e014805901a2016c059811f017226442a5833b00ae24c42c9860a80af189402d80d100b202e4059811f1322015c32f82d909be01742d986e5103e0c7440b882502422874080873b0d3e140c0148125109a151c19b805f06321bf432986990af2164c0578603131d017e312805b01a2016405c80b3023e264402b865f05b2137c02e85b30dca208c4108121143a040439d87110052045c0e9805f05f209ba02fc711023e048c4508125109a151c08b833b065209640e9898305fa165c4ae81cb0b521d3a014c05901a2016c059811f0172264409188a1024a213402e8121129200040148a1d0202015c39d869f16d900a6068805900b602e4091811f01662284092884d0002076c4c8805d0b66151c19b81210d2e1a6c057809f00be00840138029067e26142ed85c9140a197c33186670cca185c05a89791849027e08f8125109a0cdc2a3869b015e15e409188a10002076c13885410e721cf439487b30fe21fac3018989131e16444c1847d06ee0fa404f40af87e20fbc4c785911305016e068805900b6027608f8121017a23a202dc0590182034202cc12100b224b4068811f017623d202cc0d100ba16cc092811f015e1c040588853013a038402d831905261bec146847f01ca0b243f987d1103a207c39485e301ce027c06c801500b1039e06880af0162047c09288530e020274070805b063201742d9829301ca1fcc16487d1104209644cb881f063a0bc44b182ef12f600044a789f10af2165455582fa81cb0344057870101620274070805b023e048417a873b05e2258c177897b0522049442982cd00ba16cc07282fb01ce0cfc2eb853906760ca40ecc70b0e1a10640e540e787e2009c0c8877f247a1cf43f4805f0c0600042bc89f1129d039608f812510a614e409083290b9e172c2e8899b007a1c2c386802908322df2070c125023e034405780b110a6017409087170e260bec4d885cf0ba2266c01e8029167d0276092811f01a202bc058885300ba14e4090832903ae077c19f82fb0b86174404e870b0e1a036e30b86cc813b049408f80d1015e02c442981df05f6017409081d7067e174c4cd80290ba21fcc16485cd0b860b3438085b3066e0cc436480b50fa22e644108a83035a1d7466980e703b20a542aa806b12e633dc30a824280b7047c06880af01620b34380811702420cc42a0805b0a42149423a847908fe11f44d389a5051a265c33487770e76074c179869d132618ec377405b823e034405780b10e0201742d9812100b609ac13a826d12f60a344b9866b0e76036c16487f30d92264c3e88821102e20940708507134e19b417b809d05f50386092811f01a202bc0588853022e1f6c1f886fd05f6194c17b40db80ba151c1988541100218f451086ee80b7049408f80d1015e02c442982cd0e0201742d98547022e04842a5879d24ba0c843dd831d04b2265c072821b00b6036c3d087f309ce138c1ba89a50b9e0d4417d83870af201c206dc0d1015e02c408f894f132e01742d9854b0676036c2ff82fb0b2a182a06dc51f023e034405780b1024a214c02e85b30a7204842a5832907b626841f083890b4e0d8c4d385070e761c2c38686170d9a07544cd80290759016e08b80af059a497407281d310461e742f18125023e0344058885300ba16cc29c81210652038402d851f004e00a419f83750bb60b24371869d01b50396092811f01a202bc0588853059a01742d9812107d60fc41ba82fb0b9e174c164833f004e0392070c79d0f42178c070805a8207185c90e40af81a2047c057898c80e3077c1f8873e80af047c09080d100ba287419c80710166040439d85030e22049442684df114a189408b81230c7618f4044898912d611e4037826d00ad01c60688339114a017450e86250b66049408f81170242048c42188e90202141439d871105aa18ec31e80891252244c26c847904da01c402bcbfb0952129c5f1842f0b4e040c3e6923716e213943e98057013d0b5608f812111d20bfc2828125108622942a383370cbe1a7c26e86dd102e207c412831d0dfa194c34c85791556)))) (q (q (ReplayFast.packedGroup 6 0xddc24f44a987d63aea1bbc377084a15d42a8841f08d212862bb8f1886ef10242a88eb906ee0cf224fc375093e15d475d449f884e15d4759447d87f200e21f5c5751e2d0dd678b84271e01016e23e805b07d615d41ba855708dd0dd67588ba3068615ac75b83a3186215cc3d48ebd0f7211a41ba849b803a3a2223ec05b07d63ae477a847d0aae11fe2b88f0888fb2f041a1856b1e220e8c61885770f523c643dc8469003a0dd474943eb80b6086e199847d0aea3c5c5e085770ae23c64784846904360e841d983bd1b0a0fac0a886711db911f675d8eb9174615cc2b68ebd1d6a11a42ab8eb704360e841d983bd069e1eac3f083eb1d5a084431886d30ed63afa1f5c5450b0612e41c791eb0265086e23485510a9e0e741cd821b095a12e41ee81330d1a19d41f4c9c10cf10cce2298e9880b70ccc02d845302da15d474285751dea3c5c1f58edd0aa215c478485571e220fa400e83d71d25016e02d833308eb15d4742405b866611d402d816d8aea3c0202dc5510a9e15dc2ba85711e322f0478b8f090aae3c4402d839d073e287c1d083bd07be0d3c09987af08ca1a348e7878b0cea19e41f28d85061a3b7458c870b249a061c15b8ecc80b715442a7849708221efc3e4919d0f160d3c1f283a11dba0e6c92683dd00b60da413086750d1a05b223cc1e103a111de246808088eb0ccc229c5751d490cce74c8ebb1d723acc199845288e719fc317445388a611be2b68eb488a73ac42a8854f0aae3adc18f8c310f5e1eac3c587c50fc200742088e89092e201c7568211150e46aa199ceb906660cf62b98ebc866739e475c8eb31d760d0c2a8854f0ada3ad42ab833d071a10c4226853308ca1a3424686750cf20ccc040830d0e16091437980e91d12114c1ce86cd07420a2c1a787af0f16006c8d58eab056e3ab2229c49700b6104410487c91d5a1e2c580443189d613cc1ce433d9d7215b475a8ba30a9e10c419e87f5010a021c74480f301e2114c1ce839f143e00cc1ef836502661a3405081e708ab006c75541e782fa0b140e881e711a21682229c5510a9e125c20887bf233a0d3c1d0839b07be0f74099868d014219d433c830d00b6492219ecd770aa2398410a8099117a0cf4051827b0cf110c62a78459081e1efc8ce834f07420da41cd442f8da60a6435444179df23af4782840f0f7e46742b88c311e1a155c78a4415830623f21f8c4c5043609cc1cf4377884a0dda1f7ceb10ae23bc21f6ce990ae23a821f4c3a318621ebc3d5878b0f8a007c1f683e91d810fb600e84111d16128c4038ed286ef0ddc75943eb87ca1e241c5c76923820d3c1c5841087d308441478145828a07e21f2c21108e50f6e3d587c5082200742518e9687af0ad410443ad86da085c0a88d7c871b115429d845286ef11a420f43758aa2107c21184eb092e12f41c683d706d647ac1bf813286ab04bc19f863086831b4c2df433f8fc21d9219cced507463b6a190ce7f07463a0a18fceb11d7e3adc251831d874626d218dc34f051e1ebc0a891cf1b062be46bc4319852e218a178c2f11d8d0c5e8d78b1885ff05fc16282c085fb0e841a740bf834202fa17dc3bd02650be6268802885ef084417ac299094e4712179c1e500690bc60c38efe85df39a42168f0285db47ac22642d9a4021244243836a85ab14cc26842cf884e10a473842cd8c3e28e2164c5af1329046e08d8600858f159c29b42a786062252149c3790e4902e61f980b88523184c5b4428d876e235a032c87f00c909d62d38a2282cb15943c7416382ca0cd40b14271870a26aa137c19f0e3d09b630a88a284d709ec05342598a16105210dc5ab063d077e15a80d483b716bc1ce405d8ac6017202dc30700b507661748a2a83af122c51441d58ac627ca0e9c48f06a90726242841683231584163411789f20d02080c5af0301039e2b4835c81cb13f417640e186e60d3206dc2eb01a313d437840bf8b5a0a9a05cc53d0a860fd41ae835b0aca114205ac327066a097a057c4d70a62135204fc6150c9d027627786ee80e307840e4405f85c21acc377405d835a04f202dc6bf00b3143c385402b8de6487437740298a72047c090832900ba0344038873b00521c2c38685a501b500a608f812101a201c439d805900b602fc05c805d013a017c25085230a3e00a4091889104ea049441f87150b66045c08085a50d5a07542aa88ed0bae0cfc01e802b17060eb438c87bd16fa0a4404f409d8d3a040202fc11f02420344038873b0052016402d80b9024602fc448847f024a20fc38a805d0b6614e408b8329013a0c5c05a805f11f61b8c41087db07d60fc41f288ed11ee23bc2e080dd0e15017e02e80290e2a034402c805b017202fc08f81230242224423f809d062e01c439d82f111c602d402f878105220c6c092883f0b6614e419d8329015e23b4070833f0bae0762070c02b032102be2e285db015d02d608f81210662150426e84db09b223ec47688f10b8a075431a86ee815f0cec194817f0395027608f812101a201c439d802900b2016c05c8123017e224423f871500ba14e4194809d015e0cfc165805f09ba136c47d88ed03aa1c2a02fc8230b66047c08b81210a5e1b8c02f88fa815f0484092811f107e045c057852f07d60fc447685d311ed02be08f8121015d027601480d100b2016c05c811f0246048405f889104ea) (ReplayFast.packedGroup 6 0xc8418d83a100e219cc1aa85a10cfe0dd4097812d030600ec03f80f3182e10140a1815114d616ec6c144058bda3ada1bac7670eca1da43f0862f0a110d561b6834d0f5e1eac25491cf0fc218c409785bb1d6e15d478841e781ea03241a1856b03920b342c985b70476282c0d9810b02be1a140798c1703ce16341b582f107e60f2a178c1b308fa172a166c0f5068615ac19982cd093e08342a7832106360e841ce8355092e19fc254862f0ff61ff48e091cf025e1044178431b869e0c6c3d78eb70c723aaa1aac39b0ce60d942d04321841a052c2ff8654859b0ccc1a1856b039203242db823b01ea282c10681b30216057c34280f3182e079c33f858d06d60f741ef85cb095204cc1d0868d06720d3c1c8862e83cf08342a883db00720e84166820b0cf20ab40f342cd841a153c0ff825d059a079e19c831b1d763adc75583551d7d03d606481c9041a15442a780f5064a0cd413f828304ee087c33c81e706660ce4190837487b7209c033837f0b410ce6350857707b50c863b287870ece1da41a7850706422bdc19c41e7868615ac2a783330ba20a2c0f38375825e060c0e8817c83cf1d9c3b287690f0e19ec0fd85ce81eb0d0c06485b7047603d442a837481eb0d0c2b581c9019216dc11d86d7066603d431484e5142d03d636b85b7041a0d0c2a780f5051607fc15b840507420ef4203810b032e127c254834f051e1ea43d588110fc211cc2a8854f0cf2079c1b2839f092e105c2bb81511b0d105e75d8eb70c7a3afa203c547063f11342a640f58dae153c0bf8181032e0742064c343039208342a8838d05de00b420386db066a0cb419b8281050609dc0d9820b0cf2032407a928f063e15dc78a8f1d1d4e194479040c98366105c2a7868501920e7c1ce8365092a1a7a20bc1b301e9101e0e4802d05de08342a8854f0d46090c19a828304ee082c33c828b056e0ad4203831f0aee3c1478a8f1d1df23c843698910880f0bbc199854f080a0e841d983bd069e019c07b87af0a0a00d2202c9ed073507261a1856b0bc61acc20b836906ce16dc331840501e6072419a827f050606cc2d088270db200e2202c08323d6113429e84f304c1072624f84170b6e08ec2f186b30b260d9c1b4834310aa11642b5820d0d060e840e484050216195433985a1090a1a5c235840700c204cc0798260880f00dc20380f3026519ce0f681f30071195648681ef007101c603889e8880b0ab432a41c98476164c1a1856b041a15442a7820b0392101419382670ce62e1c32ac31f0aea195478b44058366057c2e58039080a16822c9ce9f003e3a6a20bc6b308b2154401685930dba090c192828304ee4a3c18f85770d4a105a36ec2e505b6082c38e80cc8b2700b42f185510db60cd419682770366082c07ac6850b2614f407a46db8b6e090a359c5e308b208342a7833306d20e6c1d0849f0d0519ee2a7834f069a0e841b6867b07351a0e1a787af0f56473c3e2812f081e0bc22f1c343041a178c19986b30b6e21541ba823b064a0cd434146d987fa0f2a341c49f08b2153c0e8817d03061a0c09745d18a9e1e9a20bc41707b7174478243758a9e087c36b810b032e18040cb83db06ea05fc2ba82b7063d1b5e2a8854f0552082c184818087b7065c0be817f03ca0adc01c831f074215d41a78f0107b63bd2359c5e308b215442a782ef005a1a8c1218325050609dc10582b7063e15dc20b86a588d61c2c33b431f9d760c7c75946a3853e0b8c0bf45e3868615ac2a786430d4a0da41b3839b0766178c11d833504fe0a0c50645e38c86153c1cd8aa30aa2087c35986a30c52285c15a85e30e1d1ace2a8854f056e2e1c16686ad8ce6082a352c6430aa2153c0168243066a09fc141827704160adc15a86a307ba0d8c50646a3873e0e6c28584ed09a11a8675d84271d651a7e1ef82fa8d0f0794342c03515e600ea341c7670eca1da48e08787069e103c19083391d660f94781467b96621682338c2e3036519be0b68eb28cdb08ec17280828cd70a0c34d46698326209c01c46638502121c900465f803a3a4a32dc37302ae085a328c6d306aa18c476287fb0ed230c22dbc2e505c616dc32846559d9a3c6c7888355830e0d52328c32f05ca0b8c03380348c8f0e741cd850d09a11916251886a86ab1b4c1aa464385c60b6c38c463d8da61aa22dfc12f0b7e18ee3ef87628c73061c393460388b219e2300c2b502fd17fe1d0828e8bdb061c75545e7a372103a2f1c20b0baf0c2400440f181e2068401a45d1884e3c722e7ced7084e3b7a07ac0f509f6172e0d991a68b933c742168e728b8f0f2c13045c5862219da2dbc03b07fe00d22dac30102150bee1d982fa897712ec01c42ef859e0bba2c9c2df01ed14b61cf8a1f0a5916460fc808f00e915fe5428969011a22ea2bdc57b12e2022c45f457b8122023c44f4537806e0ba401c451f883e147c211452f861e0452292c5250ae615bc78445259e1a15b478c452382460484040452183ca019a26fc4df1ce2083c76f451f89d6115a284cf1318623bda283cf1518623be2282c1830e4d140e09685018eb61d9227ec0cd09a506be0d781a9021513960cb810a89c71bd433b44e183060a2c38c44df8422085473244dd8bb20d3226cc1f909af2ba431841f78422103c0fb87bf235a467409785bb069d135603c834e86ef1b4c46c405b80b6)) (q (ReplayFast.packedGroup 6 0xbd2495c5751f4924a62ba916c924f15d47fa49258eea1a24414887e89bb129c26e42f98652150419882c105f1248638686c48a13142409547358e6a0d3248fc0151db924662ba914090d7085443549138ada425a488c5150e15243e40585750aee454a405c80b211d242e485890d8aea15dc87d490ba0c615cc8334909a0b624162ba90da920710a43ebc4110fae0d3a47fc5770aea45aa40ec57522a92036406881d202113868e7878b025e13840fd48fd8d1221fc32584f5089d140628085e291f715d46d848f98aea3d4247bc57521c902f605e809491eb438430890dc91e715d487c48f18aea43ea477c5710e7123b62a98689248e1abc32547118e2219d2475c68901fe167c474c1f11661239e6468e1b136e416a472c573204d0dde21383768faf125c3eb48df974626dc6f048dd89ee098246bc56d1c3d233e2b6905e917f15b483844e38d12091427148bd83362bc245dc4d1073122e622f85e704d1229600f88a380323aaa2c8c4290b21228600c80131bc12266813860f20492256307887e91232f044db8df0910715dc7bd4881801e00546f8487f8d12193a3bdc19d0ee903861b9815501c21cd639a877a90f315dc86f48758ae23dc2431c19d0281214e30786890ce921162d681808b23084c2c848438ae6427a41fc689028220be327882981b6192a412c37f0c11208e2ba901c904316ac901481f8c3e47ea40ec5771fd1205e10988fe902b15d47bf480d8aea15cc7f6480b8ae6424a404c30d04bd2006183870c8fe726dc0ce8a0e8fe3007c00c8ec68fdb16ac3ae441b8862106a3f5c5ad21b51fa684a85ad20b51f8614a829920651f7e2d59196880b07ec8e284050f111f6e0c181108faf0e840ed4089824615041988121066e151c5fa844d01111f567ce85591f311f462ba902e8f9b0b6c11e47c78aea41223e2c5750ae2457a3dcc57122151ea63dc90a687871ea484b435587860d523dec5751ed51eee2168f4c8dbb1b742af855721dd1ee62b690b28f671ecc78385591e251ece2af85571e151ea62b6909a8f4715d42b891708f3f132c1ce479d80b637a23cdc1230662048419b8089847602223cac00f1bd11e3e82287818aea406a239c09908e51dfe2ba8571228d1dde2ba8ffe8e7b1cf42b8873e8ee71ddc2b887728eef44642ba90708ee715b4839475d8d3e12fc25981c88eb715d480b474f8aea443239fc56d1fd11cf67f285752009164655c834f0f5e1d1c3c585908e771cec2b68571211d1cee8458575228d1a7e1cf869f07391ce6876857520bd1ca62ba8e508e4b15b485347238ada418a38fc5751b2d1c5e2ba8e9880f30d3c03c84108e2b15b42b89022817b02f420947118cf20c343d2470188ca174237fc42b08211bf613e869a8df745442ac91468b9f173c2b2855b0ac245ca37cc53302291b96372855d0ace3f2a372cf890ab23e3236cc6d90abe155c7e546e18dc2157c2ab90a68dc705bc0fd46d98db23f1a370d0a30ab242ba36fc0191e0d1b76875855921e91a2e345855f0aae4582345c68b22b91b662ac8fce8d671acc2ab8559229d1ace8a2855f22911a96352855f0aae446a352d1170ab2447a351c6a30aae156480646a3a00e157c801468b8ab2459a341c7410f050ba6174817e882f159c2b185510a9e132c08882bb073a066c20b46518852194233dc429084e3dca339d1af03f51956830818f1c2919462138f528c77059c09c4639874230d2301c7fd115117b6265839e8bc7083c09645d18aa21a2c33a45cf8b9e44dc2ab91328b9f15642af912e8b97180c20745c9841e0c622dec56d1e51164e369919a812f025c049458d885a13522b5d0a90ada42d20fbc42703ed137621384dc8a1318ec2de45078852083c1474485842a10ac2424505842601d2272c78b102913563698a92893f2afc443449b813208542158157090b01d44cf888688ff10a41a6447d856e05fa239c215085a01d44ed834e882f2a8c366400b8852055c04c837301c21cd4005440787720efc2b540b7816e01da202c76909a90f6e1cf839b092e0e842f943c98902113a1d6c035007213ec07b4375832e05fa1aac3c902650ce6286921e80e3007c00e8e8a80b7016c038855706350c860a981511b010c6e0f382cd8aea11fa0f3ceb5019315b475c4071819215440388425083e11a40f382cc85e703a404142cd8aa2109420f866305e215dc2e48ef9010603a416642f19d7a086e2b98eb883cf154420f846108ce10842a784ad0cc607241988121066e020c12141c985f604cc1ee839a80e303240f38333068615ac106821b0aee0ce423482f303920c6c1b583a10b6e0bc419a807104850bce0648551041a079c199821b067211a420f83430ad6153c190807f06aa065c179817c86ab08343428183121a04bc3b383750ed219fc1a783db23c90ce677c8d871e2a0e8c0a8828e864315442a7802d0d46090c1418277252e0ad48e98ef9059b007474a421b83ce0ccc1068ebb1d6e3ac41d18c3106361ebc3d591cf0fc204bc31881830da63afc088849a83cf086c06441c986da0c6c1a682170f5e473c0978405075a05441d18d82828715dc2ba8f1881eb3bdc2138eee81930d0c2b5820d0aa207242db80f501920cd413f828304ee06cc1ed867900720ce41d0831b0665032606480f5068615ac166859303ce127c038c327041a) (q (ReplayFast.packedGroup 6 0x22405d83e5012a02f40608295003a416a060c0950e42129400d905a817b0b4c04a845f04a61cdc08c409588be02f43c48269012a030490742d38b562c6a05dc559244202ec22f82530e6e00542bb8ebe817702ec00a8ebc81770b4c05d44138aea461a169c24f0ab248842d7842f082616bc20a81fd05320b4a20ac1510f0a1e0c3b691ad0292105458c442f802a361a169c0151e4103d6169808901ea109c1f2845f1172103c00a82950f821d2404a8eaa87cb0f9400d906687cb006c47842f7884e0f9207ac2d3084e03d4044816b0b5a0bdc22f85e71172103c402801505161f043a48095085e2c4c2ae800f003a239a217c7191d32067c2ae88df07563ada17bc2f7082700547538bcb0aba26dc4d242f7884e138405dc01d002a3be204ac0bb01290b4e04482d3002a15dc75d42d3802a3c7207ac409011207d431182f705a6109c00e8413085e15742aa845d01ea006c870445d884e02242d3845d09c622e42b9829521f9138e8c38575217911762138089094e0a6438988d9117215d436990b0885f1f8445c801b2061104e00e8427081207d4311890f23f200542ae84131d510b4e044801d085e1174204808903ea188c169855d23f10bde04484e3084e007417b85e722b6006c88184e18b5e1382271c1270112007421782d308bb117422f82530e6e006c880445d803643fa217d15712f64562169c409011207d431191f90b5e155c21782d3230910be04484a7053210bc39091828113007404440c3a40214ec07c408981860224271845d0aba1e3a271c45d0ab2049c00780150f39117630b855500361a743f485750fd502264ef80890aae07d422e83eb8c2e150c23283810d1a19e433a80b50e0a0faa22ec015003613a2044c5570c2e07d422e80890aba16ac00a8ba10eba138a044c5570c2e07d4044845d8a8611941c0868d0cf202d44ab83eb84be182413c85a0811315642ae85ab03ea10241a1845d0852109c044875d07d61a84355c00d1c490fae00a83ea88bb16ac00a84e1178e1d7422e44e98b562e9c3ae800f1bc50bf63b482fd0bc9138610884e108b71f243d7807887cb0f943c48769238201e207ac40908b6005407a445b853227bc00a87c90f1607f41278eb088270a644f780150f921e2c0fe824f1d320bdc75d40c38d561f0c35580c308b615642ae854f05a713a416987c90f5e01e421384128d57030c35585590e26109c00a84a88d57030c2ab8559085f15d42178299094e005446c84a90da63ada061c0c30d561f0e00a8f1a8d57030c3558755802a3bd2355c299094e1c4c21284270eaa1aac00d90f88eab47e430780151e2d1c4e14c89ef0f921e2c0fe824f002a3ae2061c0c3002a15d475f44138aea42ea061c41301851aae307887f135e083436881fb0d531394354445d801e37ca209c575084a07d42098459085e183c344887f0cf219d413b8808885f102400a86a088270a64253840908261cdc3e187c9049e20443c586a903f61b44106801513ba1a82061c0c3085e116c2bc845d09d315d408c445d8ca647e400a860f1d7e093c08d8f1e88b715d484a442f85ea0834253829911b21b444ee80c3001e00542ba8213125a424417a820d094e0a6446c86d113ba006c2ba89e920ca16bc46f40c3818610ba169c2d30aea40a2169c4e1002a084478f40c38aea030a08cc01b20d1030e06180151d7d030e22e845b094e0a644f782f511b21f0c3df87c90e260b4c3aa919d0f1607f4048800f018613a41a7834d07ce0462271c00f1bbd10be45d8575003610bc82d909505ea08340a0800f033a386a217c40f0f86006c2ba881113ca27b42a985af20d210bc25382990e6e1aac27189f2885f41a483084a7085d27b622a8015001e237a4f2c9e508ab005422a49e58b4e103c3e4878b033e05fc1458ac8917715d445d90952036129c14c82f505ee236410690910da2277630789f8917715d4056840913d22794402836d074227b44ee868901fe23ac3c6859f03e226b429e8535117527762ba89dc93e715d400d906493db169c3db89dc93d315d400a8e9893bb005475d82f71d7d27462d687f28f3f08f409f47938da2060c2f2462f8b561e7a2f6c5ab0bd9176614588b8853b1e4c14e4591a11a16a482d44e78946176208dc42904262aec2c88af508ba1e243c187450ed21f6403b8075069a18bc27383e70235271e1fe89b291fb1a2443f88fd0912150c07f89c18b3e26ce0f886088bb3176461849b18b4e1e324c6c60f23f1017e4c68a83020a13bc02f498d8b5e06944c649af8c1e1a24324472184a61c824d6c5a70c1126ae30d91f8934f006474949a5801e00546fa49a18032003471a499f8aea3ab24cdc1ad0ee9265e2b68ecc932b0fe44c9c1ef00cd24be2d3892e932341cc4c7c57320ed26361df85e4931315dc8744145828a178a05ec45f0e96470405e49858aea414a2f3c45f084e179c36549838ae642ca4bdc25308be1cda4bcc25308be102a4bac6112439024e04c809292e7133c014497198fa15d4663496b91ee41724b4c5711df9258e30788fc92ab16a43db494f8aea411238ac715203e25262ba904c928715d46e349418aea36b249fc57522f524f60088de88f37151c2a0844d0f35233e2ba88ce926f42b4499c56d214524c62db823c925f0f741ef8133077612d41ce42f7884e0bda496c20f0852) (ReplayFast.packedGroup 6 0x11324fcc5470a72047c198854b065200a412482bc93e7092416149ed93d22b9c8ee813293d3110c224813293cb0a1c335c1e902cd074e4b281d306fa19ac93649dd89e61142243c55b0b3d029e24380a6895f1bb437984af09ea237a3e9c2810fd1121e243848d083d1f3e24084f5026514ae1848303064a0c8c12182390c2a082a227c44f17261142151c2a30a5512ae3e987cf095526de2b1813c935f0c0413349a58ad204f24bdc19d02f525060f49214925b13dc228492583fe237c03f80d2923b0b9407d48fd85ca22122dac2770b69175e13b84150bae47ca476c25b043e081a07cc081010a13dc07c48e98c2a08222bfc20d0fcd15ee2bd857e91cf423483c83ab1c35237e31084208fc310c43f048bb87ee47b245cc5a9123922462d7817c90ff4a5c51a80c485d30ba406642d589d60b542284809901241ec841842b1e7520264048d671e7d20262168429213902be062852b015d2016066830b04151fae0cd822302fe153c0a047e98c42081a094c12903750b1e30a8229040e0b1c10444838c26107c2b2848287f300dc1fc82608fcf026403a45e18bc2177417587e389ea1bba3f0c4810a591f5e27584810a1604ca241c48306bd1f4615f8305019d120e1b0848308411eee1af835d09021f9a3c7c3b906b91d6686781c720b1179e21387ba85ef078417b44d98ab21d6202fc05f09b2179c3b8c0170635179e2ba85770bce1b6e00b8f188bcf02542ba83eb0f1a186c2aa855d002e016a1f5c0171db9017e02f85e707d609a22f3c5750b17005476643eb8aee15d426c83eb0a9b005478c43eb8aea0fac3c689ab0aba005402d43eb812a247a02fc4d90aea15dc04a854d00be0f6c213858b07d6448c3c691208a9b15d42bb857122321cf44779179056a153430d89570415017e04a857509b215dc02f877112e2242c7fa878d0c3605bc2aa84650d1a15743888679100e0ae42f3825b0db51dc62ba857707d6116c8e787710f1e20346ea82b5142e27140c18b1920a51e3e30d89ab0aba1b5c2a68d931fb2054458c812d030608340be8207037a09140a4454d856a1c3c1ba81d087d71094213842909d215341f5880d230608ac3fa43eb8f1a186c4d5900f07ae1b5c50b870f043e002202fcff9224633ac862878d02de11941c0868d00be0fac2aa44d989b21e0e2ba80110ebb005c6f844e99ef61e347bc44d989b205d62ba817489b315d444085750aee0254274800d1e323b7426c8e9289d338dc72d8e0d09b31c3c4d58a1703c21b5c0e84317884e116a0bac75d1c61046e11b8174812b15c426c8317012a093c2bb857509d2046c12784270b4e16ac2a783e50022005c7888f1b1be23a4c73787d10da60a5c106863115d207f2274c4d9062e02542ba85770b4e16ac2a9854f049e005c18d8f171e323c6c41f829709d2083411b81fd0f0639ba26cc3170f1e109c2d385ab0b5e153c04a824f07ca15dc2ba811b1fea43f48798f510da63b340068e310fa2083426c47d181d204fc3cec7f5241a02023c7c5a70b5616bc2a9854f012a093c20483430aea1ce448590f91b5a1e3c49288fc8f1f083411b81f91ea21e0e3c48429068302643a28074862f0c5c00b831b012a157418b85750aee0f9400880171be21e0c78c8bc106823a4a3b7c0e90d091cde788800d1cad0c5e2ba8577012a093c1f283171d9a1ce4485858b12e23fd42ae811b1ea20d040068e30868305bc074854308ca0e04346826106d616642cf83bf11d10c5e2ba8095049e0d0439b8427062e1dbc3c4800d03f207f4106828b030227140de8e510292052c9354737812a15d42bb800d0f1e1fcc2b3855d22ed0d062ba85770e6e3c647848bc1084e15744de826f062e22444618f1b1e221f8c0c183ab06811e3e72c89b91cb51e0e2ba8577049e1cdc08d8e6e8e6f15dc2ba87368ebb003476647379e2e3c643c68f0887e316ac1f8471f8ab2277234fc559135d11f62d587ea80e3006403844158b5a11f2146c5a705190fae388855707d5017e2a8859f00be23a42cc4095812a105400b8332882b025420a85af0fa110563e883e5049e15d47ec904d18de3a940068e1302de10548288427062e1e240fc8af5041a3cd423bc0e908ee1fd220ac78d0aee414a18bd1c10ed21f5a17bc0d503930c3c0e8416f8392130434f4095849e02541f281510a06083410780db0aea005c008816f05ee16ac2d38f1b062e3c4217bc45b084a105206dc24f05ee05442818211041a1c7c2a785530b56169c2ba857721f243b476690fb10fe277427a80db0de20394006832f0d0a38c238fc24f05ee054428182110b1723bc2ba890b0f1a43e220ace6f1d261fd46f84317852e061c18b81fc85ef05442d7841503fa0a2c080817f037a060c2c5814882df473c3c58b1902de07f204ac2f71b2a35dc04a80171b3102566cf85af017a368c3c680951b490bde17b84e9002e2502274c5751b090bde38f84e90b5e0bdc2d785751ba61e342bb8dd48e4703a40664721850208ea389c55911d9072634f84b503911a862ba8df08c4715d476645e789961fe2274c5751b9d042630885a50211138e2b6856f2169100620090a889c345f44aa917488bb15c48a5442f8ade10062b990a487cb0224134c01506350466391905e81eb15c476440c1880233e205ec42709c102ee2ac9220812b15cc6d0408981ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5461d4585980a30346048bfd183a07dc60a4457804614e42a3846d0006055406d855b0aa2115c210441597562e7c5dc8089175d05562d68b1b0a820cc406d85510056151c29c82b7082a00a436384c50d5a11b206dc5470a72106440f400380062d542b88b5c80070cdc194805701b60cc419d88550006224c5ff41378a72152c234836b0ed60f8202bc33b0652011e0e891f28007015c3ff83370652097c00188af119a0cdc194825f0ffe16b42a383310a960cec0238c9718aa094c65283730c2e321c8fd880f0ac21a6c650823b0c1a08444e68585139d000e09281230005011e092811f049e22744a38857008e274a001c86710ae000c45640db80ae0cdc09281210a96150419491e1122e245441a83d507a249b4460813704be036c420811f001a2dcc5c48b7516fe055407e824f128d20d607388350ae2036a41ac12502462e246808bbb1a7a01541d58877106a216a48bc19f136d2456092812123c22d240068b4a919b338c2b88c82918f0cdc08f83310246090c1038c0519de31645ee82150af5230615d84cb005122ce6248c1d1a160f9469a489f8422140a40fc52708d910562d6854b0a82187c587881f243a0f2c2ae812502420cc419d8a3d0829227619b8125023e0ca409181f5049e097c456894710ae023400189d506c6219a449c571182120d60028834826f04dc20a486d84a63292430c61f056e082a09bc137103d1ffe3ff8a1d192d21565d188418ae22eea2a4c3d90a911ffe0a8815518cd101e092811f080d1f762b085e48f3f06c450741b986620ca426281b900511bde2a383370a960cec2ac85570aba1a5c5084523836200f222bc5ad0a8e0cdc198854123f62c6c2ae823b0a46115a35ec21117e914061078500837306e415e46598a4e0b022fec11f0242033a195c121024610f4041431f876e1f72059c3370662148c18f8569047502c617c841913be07fa037c37d246100060fa8331066e08f42a0854708a20494090833b024602c4214842b1a162d9c037889310820004001832b24662452037c539024a047c0908541024601bc06c889f172202cc3cc84cf118102c608f8121122e25bc05980b123890c7e2a38541063d17de2b2880f244216ac0ff42f98a720be22e6c6170b99170e26680ce8b1f232c4638657119915f62bb886c84af093c12b8cf28a93070466344fd811e024444e41d38a720cc42a0832903a506c60d88bc10362005c66344079466217c023895a83ff14e419885410652101a0dcc11f02420cc419483470b1d06c60d881b883a70b0c2698028837315d45d141b186760ca40e585390a960f840dc84fd03fe06c42a48029008a0ae42fb4043866e0cec919804303a5152629c811f024215042a480cd099d06c630d81b10a8e152c234836b0b06170c35e8057070e1aec02181d30ce907fe0dc84fd0c3614e42a583e10362047c090854106521c2c2be846906d619f433a858309a61af4066854f03fe04fc2cb80568afb0ca429c811f02420cc42a0865889fb15f427e45cd8b4a17f22bec5390a960f840dc8617066e0ca412f85cd08d215f235ec1b106620cec35e457d83620cc419d857d0d7b17f42aa81b70ad221522bec539023e04841988541067616940db89f90afa133a2e6c6170362151c19b836b0cfa19e42e1869b0ffe1af435d80288b870cc419d921d06fa21540db41b98a72152c1f081b10a8e0cdc198833b0372182c67c85cd0b8617f437b84fd0c221874236836b06fa1654501879e89fb14e408f81210662150419482bf09fa00a237bc539023e048419885410652188430f8659899a00a406782c28bef15d46468c93094a30aa2a4c5390a82133c15c84cc83730ca429c870d07b2152c1f0833b039606c42a38337023e048c13381b91166257c5318a33011630845ff86590dee094452f8c25180a314c34b43d9866e0cc419d83290a9106e619b832904ce049408f83d90bee34940dc8a408a9307140e39212809b03f408f804d12ed0116092811f10c201120d8c54906760cc450381b082af08540ab832a8c7f14e408f81210a82033c06682bb0999152602f8331067606cc0d883c719f6007c6584407857a25ca1e6cc37002a2eba06dcba3001a2dea02fc0db0046017a06dc5490686152c2a083cd0795017e08f81210a9200a406781770686152c2a089a3030628340d2805f169600545a8405f823e048406791f700520cc42a5833b06520da430480db0582160c51189ff00be15d460c405f80be00545dc40db86760cdc0af836906ca05ac1d08329056e1dac12f8a211416185c33c80db17fe30ac64183e51925036e1d08a29080e18fc29189fd1456036c00a8ba081b70d141b980db19c528ae6148c3d06e60d12514c3370652097c1a185790f1a1e6c4fe8a291852036c61949fd97fa27f46028bd30a0e3032514c3430f360cdc198823b023e048c2bd801509be2e82510c3370652097c2a38a2314422c6c5924a2194420dcc5dd80151879288e5d18015185528861a2886717fa095c63b4a1d82ae055462a4a0d823e0484067804a94170cc419489df23b60b02502d1db10fd1526502854889a3033426849f38052151c29c811f0662152c19489f2940b281401185470a72047c2a582490036005c5cf4a058a8e14e408f854b174e008c00a8249185d280e2a381210a82048c2918083046e) (ReplayFast.packedGroup 6 0x18540378641040d023e3ff8b5d16a6054c5aa408d842e047c09185808117022c048808f1135022e10b811f024622c4045894c809f151c19b8699065214e43868217011a013c51b8ab313aa17bc2c38d40811b151c19b8699065214e4386811f011a256c4c0897f0bde195c6ae408d8a8e0cdc34c82170246023406d858f115a161c6a4404d842e047c091804d119216e2025c217023e048c0258154804f0ca429c80430e1a0cdc133854708da085c01383d90bde2f2c5dc845f009d009e5c68c45193a009c5e0404d842e047c09185b90122023c453404b842e047c09184fc808b010c1988329009a0114161887e808b011402680210656010c29c83370662150419485af09a6012a022c62100420cac19b8331008a1d5c121404580860cdc1948044809b00841958043066e0cc4194804d0097237c21d804a809b1884010832b0086151c19b8331098a01342a786c30d6a02bc121843b0c9201bc34c404d80420cac021833706620ca4407804b8486011613387e8808700842a38337066202c430d804500960cac23485830522010c12180c50d861afc581816a808700842348583009a186c29c854b0ad2476c35d867500860f841b5404d898a237c23d802106ae2082025c0450162186c010804b009a16ac581809a809b02c402285390a82133c01482b713f5012e0108125024201343cc804a809b011405885390a82133c01482b7002a006c5d340458162186c29c83310a960ca402681b909a20b0c8ed91f902f20f840e58c51187630e40228b9e83a7008419b833b02ce49b20dcc1d30162013429c854109a6186c8fc83290a7202c4026854109a61c2c19882c3018a186c0108329140a11a41ca85450cea0dac1be81d682c30ca419882c3042e0cdc090833b02462dec5ed8b550c56161404c889681b30edc2d385dc809b0084092812102c21e64026832b037203642b8800f18550136010856902c201342a7833106521344161886502f9074e05884690b0505860b081cb802a00745da4161987200645cf40d98042156c19b85690676058419885410ac2159437981211a8a34f46a68c3d16ba2fa436987ff01b2241a0dcc0210ab60cdc2b4833b02c215941988243042e048c5b88b8916f62ddc5c88b49042a054c04c88aa82af0cdc19d8169066208ec090812316b231646718cef02ae2f7209ac33b0a96183419b812106620ca46358c2918ce31bc6398bd516f217ec10980d9123502c619b80210162159409a855b0a8e1a6c2a8832904be19dc29c870b008f011c42a413586520cc415e8406816302c409a83370652097c30c8539065211a48fc867d03721c2a013c33b0652072c10b8125023e048407e8549108e238c0138952826b04d417c841903fd04d61948539066215040fb82bd005204d42349254826b0cc419481f7057a00a40e98619066e097c09a867d0d7615520fbc5390a8207dc29384d283ef0cc419486590051015e5f48bf50d022fe2010c11f0242015c010405f8a8e0cdc19d869702be167a011c55f03ed0086010802300be283c02544578c3a48721e6c4a313e9008e08f81210046033c1e6415592c2022c45b402180422ebc503800d17010086010800d14010086010845702aa2dbc317866088af115c2be87a70afa008409281210bfa06c4291803d13ed15f622b857c8bfb047c09083470c7d15f601180130bfa30e222bc0ad02aa012a0b5c69b0ce9008622b80210afa05aa22bc1550f3505ae010816b08ae207c3148a0716f9207e01087a70f35148e09281210a462df23d3c15516e900860b58457004218a44b840218042012a3cdc16b08ae32c431483cc82d7004400b8b6f02d6008c4f946f790ca0402356c1d10201161663e8c2b053632a2268c0290a72047c090854109a1115e0448456808b14e42a0840909461334022457d802a2dba22bc32906620b0420344158cc22dba203c0230051085e60c857517fd05560aa8a0683ef18543a841c786da085a0aac05f141d04de36985be8113047c09080578046033a023c547066e1a6c044833700ae0ca412f800106ce011a044c57d0111036e465808d15650226044833700ae0ca412f85470d360004092811f02462ffc64b8ca11906036c65282530d0221bc465897f155202341b18ab281b7015c6418bff066e0ca412f8419008e11a406d8569192630ac1f28c8681130cdc02b832904be0004092811f06620cec091823b01122ffc6508c55190608442bd836301b630ac07e896d109201240e88958811302241b3800081b70cec19481d106a5022619b80570652097c2a3869b008e15f2026c12502420cc419d85610f3206ea023c6170cf1000e12b8003080e071c6224003824a047c12b804d01fa101c024884a80030cec19480470b5a0cec19487a705760cdc2a385ad00062c6c0008697024a048419d80890aa2167c0af91e10095022637b91fa80030cdc000832904be000c1b585ad0a72152c19d86170cfa2c0c0e883e103ee05f41a986bf03b6017c1e64001800605542d68b1b01b6116422b813703ee0aec2ad85570aba16143cd8415000202220fbc5ad06760ca43d340898f36151c2a0844d066e0cc411d811f186633bc66b8c5919be2f7407e8427042a25ba000c55b0002005461b40018ab622cc2ab8089042207dc5f68c41000234b2044c55d18c6022461441f783ee)) (q (ReplayFast.packedGroup 6 0x439a063c40f018e18b2336c3af0099198e8db8227013649a2330c6890a9e03fc0f8c59f03e2057a023c3dd008d193e11b87750236279432743078cf219dc1838910810303a4040465d8756063c416834e86630cd4583854f066207c42cf46598846108432bc467086e0132328c42b042a475a325c569044e026c103463f885621aa278c03709e200e203bc07701ae213c069462b86be03fc1fe81208c53146c29741b987fa06e228bc51707b11836293839a8bfb13cc02645fb845623120e5c2272499025e3c281cb0e92025a2fbc301061603321aac355061e03322fac0e9241117c66bf8d731af60f946ba45ef833a16b40be8111017e0eb40f2868500ce14f407b45e782b604f22eec21d0011163e30f858e8baf1864234851e82d30b6c0b445bf8a1a0fcc02645b9832a259c025448f891e1a5a2cdc59f104a166a131c37d0ab611a430c836b00de098c21145b58d121564307871106c623aa2cac6890c1e225427a864a81370c040a0813f04f2026a135c1f90d061f9a053c0a7091a09ac3e9458f856e09de10482770415118e30c8421083e12b4231804c86cf035406782df11110a26263817905120d441b3841c85130ebc1da835f0866013423383df06d5021630a85650c9e059404282890921161e0828a550a1a0efc18f85610172168c2448bd7009909de13b81010e32255c0044585850a059a2c0c35d06be0fcc0d8457d8cda02122afc3ab031e16fa2a5c0cf07b2034a2a4c0e90ff20f64067454786fe0daa2a0c32f066a08ea29cc4cb11c105e62a884c702f2108a296c663010505e62a8854f098e05e4210452781d20fe2291c687006913f6262842089a70824509800889a3187c947816b07ad133e0f289d689270ab4367830d0415120e28683e088f70b04054830302f9113e37682eb12710a4e70482931c1d10fe21b8361086e1544210443b8602026a20ac0a905820c0c415440b8c2610fc20f440783e2165440c43f18512124c90043d9860a04521cfc7a5057607321cac4f307f6013204ec49305121a5a015c02b0d6202721c9c69b02c6059c0f4877486af146c1e9435585b60c0c025433b832a02bc09c43398866013219bc5af0bda132c15d80dc8663153c584416f887605ba195c32f064607440bd4329a166084483942fb86fe013210cc219025d0be65179039209610b479942e98bce432c2158f4885a3194486842c79eca083c88742bd830a3882153c8d71c450a6e2b88948852b0a4c71c82951c1d0a4e14d82971c1509ce1978335047909be264928f124a201a131c50d09d610cc026804f1629097e00f82598022386a12bc5110a2e160a120c5ad0e1508fe15a820a842f0a9417441ff83fe36cc10a8d8883ff08441078d8a83ef0fcc0eec38306b9074e20f83390845073e196827f01f1072e0408083041a1094205400180020b1a0dcc0010f7506c600089e8835f00043e741a7800227b20bcc0010fc105de000852c82df0004241416b8002175a0b4c0010b690586000816e82af00041aa4155800224ba09ac0010fd904ce00083f0824b000417d4123800206ba090c0011449047e0008a3a8217000432e40db8002069a059c00104dd02c60008272815f0004468409b80021b52048c0011185023e00082a6811b00044a2408b8002248a044c001052501b6000872e80130004004405f8002090202bc001047d013e00081dc809b0004099404b8002042a022c001008e01148f14047875e0e6a022c7d7073d010e1db85610be20d22014c3b70b45009e2b2875e8043156c025400181120002001c46923610006022802106620ca40018029057a0b04013837d0001009e0018021066201141948029057a0b042d6880f008d000e1948043066e011413181230042151c29c81210662150419d8003004e134c267832b0c3a013434c880f0aaa08f42b48169011e013c12c815700be24044ec88ad139201b402b405f842e095c436404f81160232026cb030041009e02f85390a8e010c262846d004202442a886c10d62009c025c37d06ba0e3c1b540278a72151c02184c508da008409081250f320ca419b804504c60cc42a5833b0c16013406c86f7039e06dc0b380270096013a048c00300be14e42a38043098a11b40108091071e011401085470a820d942fb855506b602cc227409186d6482c1cd405f86520cc402282c106761ab4010804505f20cac29c832900861c2409081250f320cdc13182170676073c50081610a92095c42f8a41082a015416840038652010c19b804504c6008409282170242153c2a9805f0f320e542d591f90726073417c836106560964500800302c1017e2a9854f0652010c19b804504c6008410b8539023e0cc42a585410246134c26791fb0b4a0cac0d8805f14360d841ae8bef04b20df411e81410af6231c09a820f0d79017e2a7855323f61e7a022c043004201140488337065215a4133805e812300840228569013615540218547066e152c19d8091028204f411486972466059c07385990b82182204dc0450bea00842a385410c2a187c310845109a201bc10081d281230cc41948177058620840d8405f8a7215040149297099e208426840458042010c2a38539066e0cec194804508da099c0af809100be022e0458216812314e42a3846d00420cdc19d832904ce057c046805f811e156c1be805f0b3e) (q (ReplayFast.packedGroup 6 0x47d40e9841f0cb2487a2e0c46900b247d207fc5f906da03fa21fc575200105ae0b5886086b315d47fe405f96060df42ad85c10c0a10fc02f83588d7721a41f186bb17d521fe2b0875090ef20443fb46778aae1d420b5c61f056e05ac104464b8ae2402228ac20d24fd072e30d864b0395121e108850282b3183c344878d0cc2121c192827904fe145433b871f02b21c2a324c32d241103463f080d10e3d08e632482390fc11dde3bb8fe08a070544127850290df159c3f945fd87e617f2436c251049e3efa1d2cd711b720e946e2485f85b60afa394c72920f1212e2ba8fd28dfb19d437e867c85d70bac0db89c303b51f762d387dc8a7f0de443580468327179429f819288c70cbc0e842e18c32118c25c842081a30b84068434987ee0d2229fc5570a7d17862b085a70bc10e5e21f83968c0f28641a486068cb314d442546578a6214cc22844378426200a02fc4370cae017c32c81d306d510fe219837b06b50e5e42f8047072e0c341ef843e90bf0d8c2a9841f10d60de442f842290d7153c1ae48678ad224d2432c4ed09e61072290c3ff0a41217e219830c85cf045c37882e72455216e13982e3036d1c2630c87090e21215e1098849849e09aa35ac6b50e991f36915887b0f9906ee19381ba86c7118423384b306c60e5c2a7884886c7119c23084b307ba0d8c32b835a9093119c23084b310920de41ae484988ce1184259830d07310e5e023830d072d039e1e080e6906314f42a1845106f20d7a3abcc270eae2eb23c9c46b0f251d361be855b038519b60da8a31108912ce1da866c877728b425981da876321242d3883110ae0e6a0aac3b10b4e05541cd43b18b4e0eec1d8874d02ed215e1ee830c90ab11a43ab443f887e0132429c42b0426475a428c093232a2c8a427c5711dc9021e04382d90105212e299850b070e0daa186c4b9061921261dd83b10099211e2bb912a9083211c00b801b10821cbc74680951ce9211e423801508aa3b0476380951cf5211e7f88f811fe602547ed4841802e006c74747bb9f4e431c04a906485b30a0416c423582a204b20c2c1851bc61eec74d412986120c041938323025205ea06bc235009500f606b803c8f6708ac474478586be27741ae4729a10e128c83d46dd802a3782359c6dd0d651b8637086e38aee15d472d46e19c4e15cc71146dd8ade1e1219cc4b9095a0ce42a244af80fe2212151c4af05ce0a8a042c22b01091b661128626818b237c94b80c501a6249447e46b39c3e15dc72a46a5a39e1e2c371812e8d47084418c468b8e52387a2e7c5cf0d6600643d945cf8b9e1a8c00a87b28b9f210436e84d30d4a05e434585cf0db21b82420c0170f65079635e81e50edd1b6604a86d889a715442a786d709a520de0d0832a806300c461f45db85d6176c51840098502002241ac55104f60a041034833855223b40254831943e0e741dd804c905b3a2400e8eb08ca33c6c78886d3094e19423aac01d0ea920961dc862e8ce7083c33985e2903f15d47ca46ff8aea44a224fc49f0dfd20662ba9106901f15d481d47598aea44c22ccc98b0e1507162cf89c70b31070e4e08598838307040e18eae83831d640e081c5210114b62968086861b12b402640598d12214c33c830d00b10a56232836a85270a541498e2b053238ca402c1e103ca0eb2401c29710031b4c26b409b8412026c8ec443b8aba089c0e5885123b210ec0a047ff887a48c2277c0e90a92033c29a851b04c20dac8f1921686ab0c9c1aa402b89de00aa3f7c55912c51ab626486ac8b73066c2dc40a78c42029a1cfc303073d0cee19a833a87270a1c1c9407b885601ea042c44b01091fb61558804880f15a420346878d0e16fa2cac5590b2913f630e84fc83ef156c0fb40d98ac203623f5c29f0fd51f862ac8894887709e421d45bf89da16fa1cac48907291926344860f0ab2192417388948a2b19e428a8676880f06441e381ad00ba0754203922d134a168c0738803080e064a3ebc04b01b6056c4d244938c3e124c49047d386ba18ac07f86890a6a26cc24347cf8b5e26720c4c1cd03ca0b140e84185831206140c38dee8f7706140c78eca8f4f0cbc07b41c383863b9a3cfc25104a63e6a0e1c1c31d851e6e2508eb88f2f0fcc3c9c46500991d7e3af8d848f2315c48bc47858ae2389a14ec29d0f2d017e02f8b608ebf054475c47578a2a2002305c1ed0c151d36276850b00991cbe7448ead1cf20f9475740518fde20dc4188051106512ce28684b307ba013238dc46906d5135e26b81fa8cb3196425e804c89a70ad438784d302fd03ae07582a1019914b6296841e8e1b16ac26283968313377c0c48ea28d5f084426b91aa87eb15841db8349051a0fd20acc6af02b1106e2d7861908d21dac3888709095a106a384c3df07ba013424584628def19443c9807a87eb0d841ae83f5036101ee03d92828dcf15b47cc408f8ac62a0c047882a8dab0e944da46c38c360ad413b46c1856a080a35fc4c114111af607480348903131c3c883990aa60f7c1ee84210846152c24084f700991aee1be855b0b321ad6245806e81130f7c1ee81b10b0202241b046b18dce1d32356c2bb06a60354187871a8d331a647958fb308523f0a34cc6991e4a10b47d646998856109c79146878a6614ec4be46818616012a0a9c15102a636aa174c15102a6373a168c2e905a2) (ReplayFast.packedGroup 6 0x3d3a0a6c14d029e15c4188913e829f053c134414d8d3a115c15d83530ae2345c68d814d02be3d82004c019005e1254430802b0012053c1888919041e04440c1812f0ece47044d4849705ed053e34e8cb3196e053486a85770006437a0a6c20f08520f9c3b387890bc604bc0a7814d04950026058802f092a2184004826905760d4c188815f1ebd09a67a590d504a303a426491b1068e145c3fc4009805e125443080b100560a742d682bb06a604441ba800902be08440fa80bb058d00260c1802b005e1254430812f111a1d9c12891c104d21fe43918471092e0c3c2088009084a0bca134c69d17ca2f847b383e7084a09a43f0848f8a56074214ec29d091d0f9e3b491c1069e0d3420783e708210a7610890dd0d3a23d423e877c849707e40fd824b0539123e7d085031b5111c63fa8c4b0ff10f9e27f84db08e20f9c25540b1802e00ac017800d0ae2006405882111ade140c70143118d5a46c206ac83b01a9057e3fc8723098614ba015c5710d2a00ac2ba911881ef00bc3bf402b8d4200bc24a88610bb616b415d8353022203dc17b81e1034207441928311163600ac0af86c70aa2185c2cd848f160e167445d836a8bb71a542ed86cf003e3b02367c0190bb51a8634a86a085ef0aec1a982f702211a862ab85a524461a662bb857522451a562ed8019003e00bc24a886109a2188a2edc02f087e00bc24a88610aea4434268801721b516f610785028a7311a48fa85d7083e150c24191ea8a3309143d845078aea449a22ec57708b9125600a82cd002a00bc00e84950b5a05ac58d8ed51dee35f410885031cfd125600d8ec488fb15d423e44578ae2435a21fc5751de90d66212806e8547185c90242698852109c7b241ff8aea3d8a096c01d002a1e52058ce2d1c8a02ec725402f826600ba04ec5ab1636115c151402f805e1f1c099802f02da00bc04e80b1087e005c01988f6816300bc09683370c5e132c2f680b103fe005c0088dea83ff3b1c0068e2e825b00bc04e8133087d00be01782690a3218bc1dc880f005e146415c8269006604b40ff8095002e39da0ffc02f0a320ae41348033025a005c74e412da05602547c3402f84d2146431783b9005e1b3c15c862f07720e842f684cb0b560f7c2a4812d163607fc0a88773012a141c2de8f2683ff23ec04a80171ae504b60ff8151002e04b20ffc40903fe0d6404a86a50d32116a1acc0171af500be1348519006618bc1dc86b90a320ae431784cb0bda09a42d5803307be07342a58549005e0d9424a81510a722c6c1ac816306e626fc42c8041132d14e60a887bb062e473c11a88870aea08447ab44959b4e02546c6434b86960d3c1b68425092900ce31785390066044228cc269008e1a5428c8575002e3a4a28cc5190aea3fe47fe8537812a3e0a1acd0c3012a3e8a15cc4cb0bda16ac15c4337899618bc15d83530222176c19b83110d9109a634a83590f4e18bc1db83b50a6e215413480170d41215631783b7076a14dc0088845801a188a3d3c7a70022249c39e83bb8fbe0eea29bc4cb0c5e0d4c08882b10a6d14662c7892686b30d642f684cb0a320f7c42286b90d9f005c362451986b2146404a86cf1083005c23a46cf8bda132c1ef88451cf6003470043598d2a0d6428c8695012a15d47c145199082226c2d585ed09960ae400891fc8573187c15c88550a321b3a44dc5ed09960f7c42288551c5600347604855a51e0ae456580d4908b0aec1a9852f01a9210634a88410022005c6ee48418d2a2104705858f1c11210634a800d1d16163c74647a78aea38323c8c575218919b62ba8e928a6f176c19b44938916114207bc84502fe07840e883230cd9011e1dc85ab008e03dc19780670a6d03de07b81348777124c1dd4695813a187600a8332877712cc1dd40458ab6011403745f184c21e9c033457d8852225422d42cb8aee3b42134c5751c6102b62ba8edc813b02b430e8269026a02fc07b82cb013a1d5a07bc5430a760ee41bd835b04c2110c07b42cb8c3a0b2c04e858f0ae215d488c83e51f91027613485ab009e210413481350c3a163c1c085ab1636150c0c982cb002a016c2f892230386027424586950af91d660c4817c84d309a430e8493077612cc3c8875884d31e4413487df1083005436247df8a86010c35a47918c3a163c1658015001e37941f28dda8be3102405680150be2054409647598aea003c71f47578ae21d62386c57509fb15dc89d412d8812137c17784fd02591b362bb85750f21187600d88ef0c3a16ac02786b9059618742d5804f1636102405680151082016c410404581120112362c5751dcd1ae62ba90ce8c3b003c00d80151bc5064e2d58105077e2954541882b034a1ae40c9404f877226741ce855b009e0d722eac7670f12279a27ed1cf08b5131610884bf884e196a249c3df097e47da165c5750d890a8e27e876b0c3a13142d591f508ce0b2a0d7c7df0ed6119c26291f509fa16ac2498635054606bc2ea83dd0e191b1609984f5802a3c02165c75709ea1b3442a86c4853b0b2c14e42838d2e301c1418206912f063c54d473f8e7e3f9244ad1cf0f16279a1c8cc31072218c22e0c6190b812186430877700323a22449c16f08d218648fa841f0866487c434c50f0df921862ba89a70eed05661be81588cb3186c183820a8c0b10a427345f98c3219da0e9c4690c32)))) (q (q (ReplayFast.packedGroup 6 0x20ec26391f504ca05e42408017106616bc8fb91f9143e0da41ef8613068e10742a5848d086a00b40ec88910c5215ec108820f1eb920ee00a85751fbd20ce2ba9058901f083c79e443380b210cc21f8059101e20b60068e48901f01642ba8805801a386a23ac059121d10ce02c8433087f10fc758443380b20c4448791f50fba005443084bd08ea10cc39d447588ea114a3eec059002e24223edc01b0e630054762412d825a2182188c133001301643d2800900061bda004c05902661e9439883110012411c2bb901a80131e94004801720b51e9675880091d3d1cc609986f7802a2182073c37901cd1b260f786848d8b15d46c7469b8ada367a336c213204919ae79782111e89188e37986c8896319b4744443383a618642e0853883a7098c0e9846902de098c30c91f5083e12f421983470dfa0de438d870b0e220c9434d44758c3211a420f843502ae0fca229c0e90a4e103401b871b032e275a0dcc52501c305bc0dc40c9917e41ca02cc6f700b2000c0648019003a19b202cc6f70c32032400c805901c21cc400f862281c3032402c80190dee0e24009801d003e18642348575063637c47498ecd0b82098c0ce80e10a710d5e00c814285f704fc33581408523005c48541d7827e25040a040e187e6103205dc22d24d5016606480590c560064229405981920e2423a86210dee11a48fa8545003201640e984bd03ae0fa41ab82910d8a032405d84690a8a1094064801f1d92398c0708d7880b311d431086f704c60e248fa846900b214e425883890a3e0bec03844b188ea188437b8263071247d4234854500b214e4258847086af11a48fa81d3097a0fa42a286210a720d5c21987110dfa1a6c19287a480b311a402c44b18c4212f4258405f8d76017c0dc42fb85f612f41e9852688eb006437b84750b820c6a37bc0190ded1f4e2bb8984835306a44eb4475819202b4064801908ea093c2ba833309521d7c44f46f782860322295c5750ae23f221fdc57710950fde00c831a815b006405641b986fa06e435686bb06d60fdc29543f390ca0f2c1fd83f306d51ace15a810b03be1fac41d451f8026006400f8de289c7006400f8ec28803138c20043e98a8a1884327840b086a1a6c1f486fc86af18842c1854506d613ac25e91eb009a0de428f41d39126074a120c3890ded075e26483d7047e075c12e82410ce909c600986b281930e240648271000611c2138c27100321492064c357003203223e6c55d249d1eee6d090b31e8610b43f347b1802e39e23d6c0191cf11e9e34b81c48f2f3abc3cac0151fbd1bde00c882c8d9f3aac363c0151fb51ad600a8fe68d63006475b4271803e09c41c484710622228a2cec5690f990bae307859c822f045c17546ad8a861ad22f0c3b70bc11a8614f88328a270cbc40244f98a261e5a04dc61b01350d561928354839f0a140e742e789f20b9a19dc32f06751a561db87dc8a7f16943584289851212021d7c3af0a7d12be17284ae8c9f186c476462b824e00222edd10f0c1e44422e3c42b0ded16762ae883e8a2f15643e944838ace193a1b3c55b0c550d5e23e82718a2e09c40dcc26302de1aec23381b884e309c428b41b986fa156c0dc849c84e30df43ff826307120a448f1849d07e60d5c13884830a5606441b384708a571aec3a68b31066a1a5a28bc38908e20e2424a84690c3247a42e0841f097a14e421a834706fe1c6c1f985271141137e4c190b889b7090c171832a8993134c2aa44b1856a0f5c11f807f15960332255c0191d5d125600c82f088fb006475a4471803a21821f8c57321010bee2a2858306d6122425e84b105f50d4e2b990bc868f0134258841d09ee152a177c0191d590a7629a85c6846308c424840078132001a128c7db10c103064a580c101bd071e1c58766829b198410681c681ef054424f40bb8ae23a02058c019001a38ea015c191078e02ea004c14d001203dc058802b0aee007c0178ef91afa056473f84871ded03de07b814d81620b3207bc02f00560024058855b092a21842bb80f7049e188c08884192442060c5578f1c81ef156c73d84191d0d02ee1c182608163005c00c80f7005600242ad802f0aee02c486f8dc92442455c10885031f7d02c623e9222801302c40178009003e10fa058c009016202ec427802f092a21840a680f5062225a20a6c02b005e1254430825101ea057c0a642518ae2092e0098dec829b15c40a28e6a817702c4004802b005e125443080bb1d8616b4088818316363ba4557824f1cf902ee015802f092a218405d824b029a09440af8ec6829b0a742d6811106221eb40c18e691dfe083c1d18b1b02990a7676380030595092e125831104d3004c6f5424b8026378a05dc02b005e1254430840903ea02ec0a2824b01d2057c134820d04221fd404092091d9e48341f883350ab225d42cd415f8576057c1a942699af2140c73d41458852083c1c587670f120512125ce630b5a04443d68b1b030639b426f82ef07462a6a05dc0bb0422092a05dc0131bc602ec6f9424b802635b42818dda829b0bbc54d40b1801200bc24a88611dc615c47788ec506223bbc08881830b5a2edc5d9869d163635f477b8b19084e0f9c3b34009802e00bc24a8861016200ac004801921920aec1a981110306057c7ac8abd049e3eaa004c02f092a2184058802b001200640a6414f8ae2) (ReplayFast.packedGroup 6 0x13221bfc3c70322069441584cf00710d8e29d853309990d6e2d78323065e07443a9435180660cda1a5ce99001a38421a3ca2d23ee130425943398b4e1eda190c5330a95041e2d3810686230fd42c3430d8d22070a185c44b0b450c1e215881685cb1a2418342e1877203a4293879904c22674201886a85af0d941ad413384b604ca149c41909c10a463a387e685130d5c24a428380323ae2134c0191d7d099600c8eba84c700640018f010aea000c00c8eb28443407400187c683b3000c72641d79c3a003475941d3866a1dba0dcc00312d506d600188f6835f08343f741858032004c6f24179803209a20bbcaeb03f503f63ab80fc82df15c47874163803e004c70a415584be416a099c221040d03f684080e18ada41f204ec00f0eed0166335820f0cd9012600f800980361dda001c003013a0124004805902de055204ec09d00120164406409d8092000c26380e10b05016600480fd002a1e6a004c059000601240b7800908d202748fa8545000212b425c870907d247ac2eb40fd802a0c42024c0490006058c0c280fd0962000c0b1841b009204cc00d8ecc8267000c0b1841b0aea115207ec0fd0265058e024879b0622012600180490512061440f4049802a000c024841b02ab203407ec0030b5e0024263848102f2296450f87f307be152c27d80b307a9015e2d788910e320c0c231847a8093012400a8133102a3e0a024c059000604cc0aa80490c3211a48fa841f095a1c2438d91eb061a0dfc39e4049826605542348619021a000c02c81cd0152002407e91f5083e12b425c87090e3647ac02b830d07360dfc201854f0092003c14984f1006e102c03f86fd05f60c94385404992ba261c024884c821b1474086830b0cf9055640f813380060024263848102f2038450a8423083a0f7c30985fd0a9610d40ec887b02820b9411e40e1800605e424084c7001211842338155024a152c27d81770aa6108425781d680b304cc0014051801a005c70a400380b210fc028800303a601640d791530fba058c00480b301c106be2bb8059000601440e9829106fa03840c8880480a301640288003035e06d42ba80150eee243c23486190b8217e41f9853908a620b20dac059035e005c48241af80b2014400b905b0006243c23486190b8217e41f98539001a386c229805e8007016423a800300bf00543bb405180b21cea004c0510012017c1cb8185076e06e202fc00900a2016402f82631df215dc758405f80b20fbc004c0510012017c0d781850fa506be02f800900b2253a02fc00900a2017c1cb8185076e0384366405f801218ac028805903a606bc0da91110c42017c22e41b58c56074c02c81b506fa37243ff886d02a214047b341b58c56074c02c845c835f15dc004416f875e0d8c19c858280bf05bc02f414f802a3f5a004c051029e00241cb83b7030a03842b5418586c60e5c3b583b5075e1c2438d835105c100260a7805100b200240e9909282c715b48a5414f80a2058c144814e82c715cc02c908e80a3099421980510506058c753809d07d9058e2198051068e058c20d814282c70a0c02882650866058c26384810b0647d423084671da204940088df482c70d1c21981cd04ca01440d7814308d247d404e8545095a12e4212816306421c241f4871b23d60db41c3840300ae0ec42788185036a0b5c0e089ba868f0a0c028843306960d1c20d8ebc8697131c8fa8ebc868f014422a8e888507194c028814300a2086a053c0151fb10146219826500a20274053881e829f15cc21741138b4e486a062c57521f9029e04e8621098e12040bc88df0b06118423381550a960e5409281c5095e03141418693040e0aac133409d813a11a48fa8545095a1c2438d91eb068d014621982650c420d2c02885af0992106c05380150b5e132432540a7802a3fb2028c265086606bc1a5856f0a56014426391f50d9901460e68113002e23c423491f50a8a12b425c870907d21c6c8f580a7029e0e1c2018051013200546c8456f869610cc2b784c723ea005c833456f802e1b1a27ec571127d128600b9068885f00547f4434b8aee10ba0d7c433035e099219fc33f11510a4602c856f0aee422a132c43304ca0a44839834b1ff2131c8fa8698869715dc891841b00364312148c265133e0994219857505210d1e1bf830c852300547ee84c723ea263a132c43304ca0a448118ea5002e40bc20d87d285230ccc2ba8017202a106c4724265886609941488eb9068e3a4c26391f502850d1e75c801b1d9a106c250429189fa15ec34184c723ea0fec24083a1098e093c14885af23ee287c1b483df068e10742a5848b091a10d40ec834b0e321ebc145878b03f90a4626391f505211a0e00b80151fea106c406457b802a3fa4263817923ea42d47cd801720c616bc8fc91f7143e184c1b483df068e42cc194841d086a1b2c34187ba89fb420400a8ffd098e47d427e4265886609942ba857b08360cf22bdceab067a47d4263801b1d110c462ba833c84cb10cc18882650af612041d084c723ea05e42ba8017121616bc8fb91f9143e0da41ef8613068e10742a5848b091a10d41a581d90f5e1c642b9878b051646ac85c457b802e15ec40f841b88d218648fa841b083e12e4516836b23d6015a40fc015101915ee14884690c3247d420f84ad0e120dac8f5830d06fe233a132c81f0866)) (q (ReplayFast.packedGroup 6 0x156c35d869703e1038e2ad85b123b502a605480e3076e01a406c40e381521e8c02280e30aa6044a054c16f0151031e2bb9102815302a406342c380323b2a13cc0171de502a6054816f880e0376199851f01ba3b120b6c01702d902a60b7806f089212741a580a907a207dc1fe91e307c619943e640a9817601bc2219201089215a407381a70fca1e4c3eb91e30e0e143428d874d0b62073427785550152199c18a41bb8aea375a0b7c37d02ca12742b481cb044e0d2c35d85d30281031e2b890eb003e451205ac2c300ca0b342d980c7016a038e2b483850695031e07181ba816b05b40b780c70ae214941f780b50495031e0b782e70ad216cc1be806f093a1094221807f0f9617f48f181c508b219fc13c86d3018d09e677b80131be505be0b787f11ddd05be2d983c104f205bc2b883ef1db23b247858e8109460a5c12783b50c790f0605d806f084a110c90082e70aea0f047628ecf0c8a01c428f820d01010f0600f8ef485cf15d478d42c387820b9c36641bb8eea046c0dd81e90b0909e62b48227028249b417d81e904f20a14192832d036e080c04082c28783019417383c1016a15d42b88469801a3942219c0131ca50e4e2ba85710026394205ac569039624d407387f310c6069c63685530a6611ac05a83930cf10f0600b88ee85cf01942d9834b00ca006417385b301c6005c2b4837d00de12741c284250782071433f807f0f9616048f184590802103c48c44018f7e1f642ba899922a101fe49a8863033a056c03f8684878315a41c2890485cf00641e040e38896059408d8069046e165c17380e2878315a440e838580de11241d7808908f50dee09e815b0edd0d2e05d856906fa01bc24e816508861e9a17cc54305f10bb6001883082c7000c176415582c605521a3c61b0d410cce00b83848267183c099429d803a1f6a110c6cd080106ee11b926e8177057405d411d823a1932032c06506650296298829c80cb000c1108065014a00860109022814b019405281bb0032406c2d790230c4a15cc38a88990ef906ee0528065204a006480d85af0376406421383db07be0d2c00a8fd70a920e3c30641bb80ca029400c901b0b5e011438a40a580ca005c80a4065814a01940dd85ad16360a6a0ddc02f08d1029603280a5092a06ec0109035095a0f0400c8481208906ee03280a5092a06ec00c84328377006403280a5092a1594034816506f6253c2d7835b01120fd41dc834700ae28c40dd4495803218544a785af0efa0a6a052c0650032029425684338aea411424a9034814b10cc05244ad8e2a05643e944338c2a1ecc11585750e2a1f4c822811301a10ac6074808104f648220d4c191078e03a401b81a90819019600c8065005e253a087c0e908460ac4219406580320192086c10f021911ee3c991e285bf16a416f40a7893a01bc35d87cb07fa06c2032c06508f615d482285750fa640d436180a6814b008405240d980520edc2f0849d0c0e036419787e280cb01942ba84ad208912be3b491c1069e0d3420783a106da1164293836a895b15d424ad03b090302547c5406580ca11ee2ba80a5802e40ba032c575208a15d42d783af00860a6c82a9051209e113c3ef8045009e1b4c6cb8065014a3cd47098f8b00aa026441e4475854a20da234c017003240b216fc561078e2a0c0d283610076179427b82df0ddd119e30d84c888c7186c5814461a40a188a0efc71d03bd0fce30a91f8869316bc38781df0c5247da19bc5af070d0c2e288811481b303641a483f285630f1c0c8830b01d2108c4eb80368327004c6f340dd801a38b205fc337032618bc1de85ed099616ac05f82bb05621bcc06e41bb8376060222ec5f109760982229ce851e020f94773443f85e61c843fa4231889605943fa823105e5094e266853d09da098204bc25308be025c0fc44338ede06cc338864888470cd42a0920888431aa48d543f987f214344f54385803e24f2149c5cf052500ae0c883c700560e142d180e91259107e0108f34883b00541f385d48837132c2f680cf0a36152a205c45f0125100e24b85c687e71a5430580d887d30084824430b878e0c2a1e0c02120750cfe1319140861b0cfc94142f98ab20c3214ac6d30cb9053e2a1868d023f0e140e140218006208c01083c102d615d408f814f1d31047e2ba83c100420ad408f9029052a406c36188e4852b0be454180131c21047e1e080211d32047c00c901a823f0ad4269835b008616bc50b8101023e28c2010c29507d200841f98781005e00541a88fd687e71e940178e9887d30fa400f80191d350fa60108781005e0fa21f6c55103850fa680a80171d310086001802087ab159408f40218c3a00842ba8fd685f340641ea84e720410086010829580320cca010c0210f021d6c41183c10b5e0a540b0853b03120d6c37885330b320fcc1f683e905f200b41c685752042409402c84d487e740fc81480951f1d0fa6380898c852b15d41a5402187821e0401085af009e1c52010c35b07da0a541f4836900421c5214ac34706f60a521f6c5730fa6409a1f4c3df03b622242a543d59e5e10a480c43c18782005c38b43c18aea40521dac4e524890ec631082b5047e0f5c4928723097a2b2a1cdc2b507ae284c26d42c18aca47e20eec3c103b906ee0dd82c0831316bc0d283bf1056062439543978e1e28c450b43878c2a) (q (ReplayFast.packedGroup 6 0x6432f44618eee0f947dd40f9880215d407c812c880315d400483b505ce00241da857501f21002225c019002637d2200c3b502160a7e00c80131be1042e724800d1de903e604a8e05001a3a12061c227045a042c0e785510412081c14f80f904f6030a0e7c227045a042c45e81cf01850ed60ce840d0d7a1dbc0f78521027a153c0be417b832a04f40f1817a86af1994346804d07ba151a116c863033a153c2a8855d027205f44f882068187030c07c41cf845a073c09f42a583360a9419540978a66142c43440098012025c3b885750aee10ec36d40978aea15dc477843b21f5002604b80090aea029c15bd0cf050f005c77340098aea0d5c00480951082002404a892a84f308dc08d87750ace183c1758286818b0cbc1968233056d0026004857104f2031400f913e818b01c40628237001215dc13c877501ba06b4175801f228509e647b8009818a037413c85710aee15d41da801f046e046c366860f0012120c906808084f3031406e85710aee15d41da80710eea06b411b82eb0aee007c13c43b58eea06b411b811b0ace01c41da90f10c1e0a1e17d8483050e20a21dac0710eea06b411b80a705d643f486f90d321ee128c1d185f3003a10943fa8ff68727007c87242f58aea0ed215bc1ab0c75031e11380e9010220d490440c5818e007c06380c50aba15c400b8ef0818f03142ae88ee818b0314063801f016215dc13cc0171df1031e062801f018e031400b8eee818f031400f8393018a031c06e8279056e07541068071084e1d3c1e88297003610048e24279818a0adc06282790587005c76a42798726109c06280c701ba0f44038829700361ddc1fd849711b21b4c13c40c7818a007c03880171df503161c980c50162031c4c480dd044e075443c84a30aee43dc18e90fe818f031c062c8f7018a0e4c06e844b058606b40ea820d0aea43e486284a3084e26d417a83a1081a3fd2161c4a30586006476742c3863a0b0a225c39301ba437486084270ae2435c05d8ec5002a1ddc07484af1f4248243c4824f168910063bb849707f5031603880c487f703a43e887f887a308cc92c439386d2029c86480171dc5031e0588071018d0ade00b8ef68187030c904407180060e4c03882b7236d01c603883d1072601c420c8698872701c41c986630aba1dc447743d18aba1dca1c9c57506af0fac86242cb8aba03f2125c05d14aa272c0ad83dd00cd02c6113809a80e301c447f80b100e226f43e240b180e2025e2ba90e5002e19ba038c09700e20d5c05881270b9a26f420c839302be15c412583e5094a1b9418e8fc68497006474841938032092a058c0b1014e1c32058c0a7137a02c40af85711dca00547fd40b1871202c40c94071812e0f441fd801f00e102ae00c82ca80e324341c480a70b9a01c400c80e91d9602941d185490ae2125c76489b5017602ac76743fb8a3e025a1e8c09706d3029c271429d8aea07e671f80a9801a3b9a04bc0a9012e07e404a852a83f3025c1e840a98efe025e053855d07f6157420089d10176110c054886d053a1ddc0749209041a08dc0fc8789095e109c7de809722ad02a62ae89d10176029c30b829d0eee03a405482b301a603349048705096e130c56582370cfa0da40b180868887029c28344018aba029c20083fb93be1c3404a83fa880303744de890e87fb036c09e43d1814e1d5a1bdc55d244502a605d855d01b60dea053c0a9014e18ac03242e79c6e02d60068edc814f02a405a82e707a2029c36643bb88864772053c5ad0ad21fcc35d849d0776029c2e9809087a30b9c1cbc90d0667005c0a142e781520b9c2b489de85cf02a42b48617016a0b9c19980e7034e14cc23587030df90cce05482e7016a15a4203814f0176185c03780e7034e112490087e50f261c0c3eb91e30cfa1434180846085cf02a42b484190a3e0ccc48240b58c2202d42258482816b15a42258165023608dc8df40a980060b9c05480b3016a0f4417340b581520b9c05982e7015215a405a807f00dd02d61cb82e7024e02d41fe800d00263bca1fece4707f300646f743e3832a179a1e8c127016a1e8a173c2e7072f02a42d78397008a0d2a1cbc5af07721f3c1ce82e107f10d2e2b8857508d20c6a18ac5af072d0b9e18a82e7089601bc39d431585ce112c03783f685cf0b9c03280a912320c542ba91511f76371c243910c862b15d477a91550ae215dc8a391530ab61274037837d0c3621fc212914d038a003400a867f1c921ddc20082b5158e1042173c2e70aea006478042e785ce01942ba831500323b7478b84871b090c5600c8e8485cf02a417380190ae215d47848f170aee007478c88610c360f5c43f820d1e2201bc212864485cf0064173410f9b86140c7db40a98152043c47740a98152010c1a5410f821e010c054410f862a043a1e0c01b0e790d2e18a834b0aea436c1dac0131c610d2e07180a88663005c780431581520ccc071c37d032102a60718127016a02a2166c2110c89038e07188ef01c61dc20f8c207135e08220b7c31b0227005439e410f803e005c1f740e38ab60df40b280e3075e0224022838523c61aec19889ac81c70df40b280e30226043c4308049003a1cc2089c06f08920df40b2849d0ab61f2c1e8858107fa478c1f186bb0cca16c458140e380de110c1be8165093a038c19a864f167a1aea071c0e306fa) (ReplayFast.packedGroup 6 0x4c00c8df282f3004c0bc85710aee03740c989bd089505e604d820502f210a406e8185042609c41fc817f833e16a40bf4271885200741d184e700ee383a0bcc00302f109763698390840b15d406e809b00120974168913901ba0974004809b0aea000c13882d1011e10ac1d3855d040a274489a82130c8a44f21d3c42b0ae20fac88242d1833a15a4915859d10e620dc11e42718aea44a406e808f001215a43e281c111fd09762ba825d227215c4001800907a610ca12ec0dd01660b4412e842b0aea15dc00180dd00120f24138838d079e0fac2ae83e3137a38fc6de80631dd6015489a83a710f90fae2b88db710ae3eba138c00301ba00242b4841907a609c21e4c2d104ba000c00483eb071a0f3c1e480131c790f26109842b01ba19141e48e411b7e15741f183a71dda018c02a887c87d7084c2158571000600241e983c90c8a004c72743c98ae2374442b8fcc85a3000c2ba809b220e026c00483d30ee5097600182d082ff05fc14584d703f61b443c48639117101de109842d069e26d43d784970e8e1e2c03b424b8aa615443f940dd84ba000c06e83c90aea439412590cf012a3e92125c0dd04ba000c197824a843b000c10e43c981361e4412ec0dd04ba12cc161832f0aea000c0b6828684bb097400183c901ba05b6420809502d9097612e85690595097600185750aee002412e84bb1eb607047bd425d81ba000c1e485750012097410e870d225244e489a89df0856084c401913c84bb000c2ba825d07d6004437043eb80120704143425d8136002412e80fc8793026c167c57507d50b0e2ba809b002238da102c55d0aea026c00486990382441a06ec0dd120a081406ec0090aea037400f8f6322a2002400182c30426371c7dd824f002e09ac77182cf1ddd0b0e04d82c2875b002425d40f581361dca06ec0dd0012007c00184070efe01bc24e8657078a03d21c1c33504e60bea156c213100109b6109842d10050976136827310b611a204dc09b04ba163c04d825d0b56187c8d982ad11dd09b62b4826c855b097404d861f0b5646cc3b8426da45649b417d832d2349097604d816b095a2414102c57502fb0064766411f84521c7c3f0859502fa1ba431a86b70e2609b41e4804b02b649b207ac55d01ea01344b2811e82fb187c156825d0409026e0be83830136002436686c302f615c4345800f0e790e0e04d85af0aba1fcc11189ab0aea15dc152c54d101905f604d817d0012026c0bd812c82fb00240bd86b3054a03ec0be83118a5e1c3a07dc5310a2203ec0ba417d8012154c0be430f87a6449a168c57500121f141e991288553128c36a42238b5e1acc50b870f061e17743608acb09820d220bec6b307ae08fc56585310a2224740ba417b833a1fac0bd854f09a61b5c0be822d0a26120a0bdc7eb033a1fcc43989350aa605ec1d681ef00960aa44bd8309041506d615a823f14261a020bac2b501a503d62a183830f09026e00081b50012000c18882d1071a05d407a84b30aea23bc4858f5121f243f48798dad0aba0574369809b01463e941118099096112ce4e5805d132a2952188c003036a05d407a8311049505d60da8174849715a400488ef12160706037849d029e27720dac001001212e40da80f50f06070421480090006131c1c680170636092c2ba80090636050c2548f111b0a3c6c742855d02ba026c3698099014612ca258c6ed11a9070607a8783039a002400181b5098e0e340e0857501fa36ec7d8913902ba026421584b0898f000c004821c897715d443a44b98aea005c73744b7a496080a0dac00101ea06d425b8003125112de00180090f7a00240018343071a15dc2ba87c522d645a46e5855d02ba041c21680a31f82459404c86d3013612ce46a82230dd912c605188b4843b15a48e583af07721e3c46e9262836b03d400181b501b21bfa0dac0030dfe002400183af043a01bc24e874d12ca277207ac4ad120a0004256800911f212cc25881b5095a002400180f505a212dc00c8ed2896f4a043df874109ce00647658d7903aa15fc73d44b3895a0bd20dac4ad036912c625680f509c64322256c01f094b15d400b8ef4890f00240ff4457894e1dda10ec0030f8905762ae821d02ba04fa07ac0010012129407a800307a6115a07ac003094a15a400480dd080e121c00c80f4894b000400f800900061dfc1e9c56906fa01bc24e87850cae0f4c8f5448786fa1ab43c244818ad2186c04d8487043a12043eb449597ae13321b0c88511120d82243c2230c4d120e10e804a82f7134c15a87eb10e608fc4bd817b0612012a240c25d0556082a1a0c3410ff511ee216863088d7007c886446998da26921dac37d0a2d0cbe2d383b700d903e67d1809521c50026001800881230cbc16e863a80e32cc459e8a2c8013002406180710aba029c07e80710aba03e43e24071812215d4004807108d206741da80572282007480044698122114e2ba84439e02003472640918aea029c07c9107012215d40538ffd002a114a048c0090aea029c1da8091088610060098e3e812300241da80b3117a15d403880a70b5e47e438680910c1e03f46dd8fb11c7e44f489a8ee72272065408b80bb049e015436980630096255c43840f98aea0024038840101f211a40ce80571ff20074886446981f211862ba82e681f310042ba800900e203e40ce805708c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1319088817f020c00181270b5e0a340df878d10120b3c098889508b641fc757908302e2421c05f8794859f049c0168003101201641c685af059e02fc0ec42cfa13a426422784d521410a3604185af0006049c0df878d028e277c05f81d90f2e049c05f8579017a3fac1f287d483b33acc00a8fe2828f0d6c2d78127051a0b3c83f90871d5e420c36981471fbe00340ec8e18859f16bc09380bd1d760034712801503b23faa146c5af0006049c850907b21323acc84e82110da6157c70e80151fc6076621f81610c1a14cc8f5838f0a9106fe0018127037e0d4448981d901c106fe0df828d01fa02f4392428d837e020c138828d0587003418d428d81fa235c2d7816103b3076439e42718c1e47e429984650b3217420ecc3e50dcd06fe001891282f32a0c0d2828b0d5e46ac36882fd0f1105c618388950ff9051e14c84a70841020e0418289121d020e4c885af0006020c85a909b028e42040b88f430baa1d2c7cd879f081636820a3c0830006426c05e90b3028e16bc1108eb9001a388c7cd83e51fd205841c082f88107020c2b98221021605f20b8c0450441020e00185af0ae6421484f81710ae6000c84f9085017a42e42d781bf1c4e3e7c1f281791fda0584074860d0a661114041854b071e0b620dfc00d1d7905e6001909f017a42e42d783e51fda3af400681790dc105f675e800d1c4d05e60b084450fe905c62be8f4682db38640068eae828f06243708147001a3ae20a3c00d06790486412804680530ebc06c828d024200a2098cf45017a3cea08ec00f1d120034703400f801e1b72049c2cf01ea05b40b88333002e15d42b8861b0022007c3ae81510c563c2478d8bc31d0a3bd40838f11030e2c6400d87610ece1d8c74987330e921db43b491c10ef204c40df814702163b9c0498e6f01d212bc21284271e2e16d40434093935211fc0038093093213fc1b78371023905c62ba80171b0905b62ba8003066104c60a48afd02e1042e1dc849c81eb002403240dd8852278c4d4409b8946115a03bc09902a21212004c077021605e407a80d701f2242c04d80090216000c0b64009801201dc2b3810b02f205f407a80d70e19026e04d810b00ee05e407a869901af000c06b83270966159c06e89df076a16d417581310d0a039434f84f723d6177a07ac10b00ee05e407a80f98b5e21ba07ac10b00ee159c0bc8009000605f42b880f50ee203e4866417d8772472c3c783af088e0d9409086bf08b905e60be80b302f105f608581790b4e01dc4dc839682d30ebc0b441798aea05e40be8577001a3c620bec6e302f305e403b85670216183c8fc857502fa0764138809500223e92138c003002243920ecc10b0aea000c1388e4c82fb01dc2b3810b0c1e47e42b8857502fa076400890ce83b315c403b85670216183c8fc83b50ee21ce20bece3f076a39420bcc09b0d32042c03b85670136183c8fc8575058643120b4cb0300de18cc3a6410b8216121c0bc81690216002400f85770aea3dec03b800902b63d420bcc10b075905a60858575002600246fd410b83b205a403b817d0216056c487410b8aea05a408540e78ace05e4037837d10c6039c32081c283b305a42ba90db02d212920bec77f02d305f4059817d02d2101c0ea820d0aea0b9416881d90852007c00c8205109235e2172c575013611ac8624205803239ea0ecc003072505f61fb800300ee159c2bb857503b205f44e8886302b60814386916b230e18148c0417d8aea007c0be42d1803e433a0ecc57507ee01dc2b3817902d248840ec84010852004c72e84e71cad07662ba801303b108be001912882d315d4009801f1c61056e2b3886313a2092c06b83270d12056c0b4897a840b039c03786410e9905e6001806f06fa127422087cb06ce11b42fe91e282d30c242e2415b8c1e05a417240dd8ace030409e40d7845e159c06d83fd0282056c06b40778136002406e82d10b5e081403b80090aea05e46fd42d1800601dc06e809b00120c3c04782d10aea15c47b58f5b0bde09742ae8f611ede19ec2738f74861f002403b830f1bf20034733430f8026002403b80191bb102462d787f30aba0674048871882f30034737407781ba026c00481790b5e01dc102c19d058a22440e88273067502461968643012101de06e817900ee02a62b1819f03c501de03b80a9016b003425440a98aea396203bc17901ba026c0048205069615741f18071032615d418780b50e6e15d405483ab001a003c03b40a98aea02a205ac575013602d2187c5751c6e38fc138c0951c0901de03b8e9283c7224438c830303a2078c09e42058006114a0c9c55d0006070435d417f8da6206c3fb417981ba026c00480030aea15c40bc817f228209c48a4842b013615c48858dc310ae3eda0bfc17902fe392c0068ef682ff05e406e8193040a0c3c04e83a7042610ac03b817f07560d0c21583a510ae3ee21d3c09b001a3b52187c09b085635bc71a88571c0508160bc85750012000c18785711c8a00341f74193800605e4721800d1ddd05e62b885750006037404d8009040a05e4047819322d217bc1388429074e45ca0c9c0dd02f2023c102809b0012064c2f78271085a15c436f83a789ce0064787419381ba05e404782050ae2000c04d80090bde064c138c55d04bb218c4398930832710b4889916322ba084c12e417982f2) (ReplayFast.packedGroup 6 0x398422c8850848f000c75984a90636041c75b861b084e0d0c8ed91b3010601946f080110cba3aac369858f1d7d03b60018eb306863ab412682f104ca1e243fd82510952109c18b83db0e8e0c6c1ee83df048e01948d9855d0c2e35dc75f826b1cc202ec1b2872f04e2083490480ed01d20d5c6f081c3002209b2138c4a91d5a000c75981fb0b260a5c75b826d81523aaa135c2130fce39e2132c2f1049a000c759807904a712a4128c78d063501e68e08769084e01e2126ceb9067a16bc755824d04a200446f0425180063acc2d385ab1d7e16bc75582511d5a0d0c02d806504f21cbc2548427095d094675682970f1200440fd831b1bc2083402d8065003602ec2fa8e88849b169c75b85af1d5616ac75f8ead1cc2172413680650952004418d80d71bc1091e0018eb3017a08443528eaa81a3041c2ac87b304562084068423d9bb6004c73f423987a20fea0ebc30324e1074e0048f8b2076025482440559d5e015470c41c5802e229482d416785f60e0c11e81670f6906ee26582f6831b10c424940b7a3821d144d48429016e0f9a03dc49700f5062e13a83b7080500be004802e82ef0e842c441478c5603d206fc5770012037c0ac841281bf051c1be80a701be03640c88f69002637f206fc37d028e03640c880df22b2004c72f40df81be06ea0a3c14702ed037e07a815101be121404c85751fa9037e001834301ea037c8b78dcd1f8a08540a888870ece1d141ac87e682ef029c2ad82ed029f1aec3a68609066a1ab434b414789fa0df42ad80a70006053a06fcf6d014e44b205fc0bf0f623e440a385af1f3615b406f8f98828f1eb47cb40bf9f0a07d400780be826307d400740df9cf200342ae87f31bfd03060d387230a221fe205fc7b11f21016e007805b017e037c06086ce81bf000c83181270ada071482f40c19d560b8406f40bf801e016c6cc8f9101823aac05f80df8032416a060d06320c2000c82e90590ada417c63f8c7b024e3ce411c820f04d61f9c123824d0e861d043b287ab0f7e04bc23f834f0822103c0c5818d06de0dc41d484ff0f4102fe007805b20c615b482f80bf024e03a40608183081a1af43b783b3104e264c06f84228183418c001905d20b215b482f80bf0262419407482d30b6a021c21284af0ece04ac0a580df0182209c35e41318422109c09784af0ecd02fe00180bf20b9016e02d80171d6d016e02d8017028e042c18d405b8262005c757831b00b6051e00f8eb080b7049c0a38ebb00b61a8c4ef8ebe828f0b4c0a38ebf0b9239820a3c0e90c1e156416986891d7e0c641069209105e074a098c01b002e3a2205fcfdb1f220f9482c408380b63aba007c00f0262003c041906b1d5a02fc08587728107003c041813185de41b2041c00f1d5a020c05fc00d1c2d020e00780831d5a16bc001906f024e062405f878d20ea109c1ed83dd07be00547ee835102c2166423283810d1a0fb433a40bf8ee6003e041800f12aa02fc19490b30262423c6d0814721020a8c16f80131c45051e4aa90b30262423c001909b0b52109c32d90a50aae040c0bc90b70552388a098c0032136010c05e9080817f020c007895500ea04c4041800f12aa02fc03a8003101216a40238177003211bc0a38eae82ef011c2d490790e76051e0a3855702f102fe03a8083001e255405f813185460b7c0a340bf80ea04c4041800f12aa16cc05f869d02061a6c0bb907921221314845417782ee084400c8eaf097e3ad20bbc56d052502fe03a800f017e051e45080f1900a3ac2023c0471d7502fe2d48a83034a1d6407886bd082901d600780830086062400181d702da255405e86ab1d75003e00780750506423a03ac00f215a000c84d8083024e16bc75c80751e8617543b491c11206420405f90b302e2005485b83511fd101d60078eb9024e01d41a8842e80eb003c75c8075001a005471182e11fd101d600780831d7216bc001909b2102051c138800d1f36388c1f281611fd1003e0418075001e05dc093800304a607161be81590ab6053e0a7878482ef003c03a808302ee16b430b8b0304a505de03a8127001e020c128837d02b2156c24e81c50cfe0b640378425026205dc00c8ebf059a3aea0bbd09521223ac4369821102ee003400a91d70516386c563877684a3003c129404780324242007c0750106000c09385af017e0944134826506a2011c007873c84d302fc001837d0ab61f7c3c242658e4a244c499856d215605c47a0425180ea16bc022846f001a15b470f82e1002a3f9205fc60f058101d60418127017e0a34132823905a2049c03a869d0b5a106458d805904d21ac41d1801d04a22a6a134c1270262322c647908d1e7a0b9420e805a80eb04c403a86b109ce09a203ac1270262000c8468d9d212a3ac479e800d041e005470d877708ea01d42a9827f071a00b484886ed09a909fe3448f970fce09ac3a082450f7e172a03ac78d02e24242002c20f0bc601d400280dc8473000c21288090fc208e4344855904fe0cd42cd426584ca0b46255907884cb0b442d6861716360b6409882fd05f2099217ec1311d620b940af86f685f3084418e801d084e0e4424b88610da2236a172d0911c36239c1088427112d0b66358908c85a30b4445081bf08e10b46758800d1c360b3e0df86f6851b02fc129c56d08fa422a0dfc00301d2029412985488263)) (q (ReplayFast.packedGroup 6 0x41e4071873b004641b402f901b00b6243a012c73b00be406c00780238046406c02f873a8047002c83c81270055002e39d805f203601fc035800b2122008c79e82151f2e36743f384730e861d141d087650ff604bc23d81830b760094368908d0cd2386a005c07f0e76017c80d800b1f2d01fe39d805f203604fc0d7406b8e76109c848855908523cf421287b3045617ec04f87e106021a4c133405f82823e5c487805f01da10244de806b20da01fc83c83e50eee02dc2ae8085001a386c0ad825c816f02140df880480ff1574037818b010a01fc402406b887605ec078405f827e16cc2ae905b0b2225543a891db212202dc836402b8056243a011c05f004603c403580ef8562081a011c0ef20f2109c10682272036008c035c0ef00d5040e00a8084816f01ac08180b71e79040e0768d9d0aa6026421585050e861d1407887650f12092c4f3901a80d741e4042801700d6416a05bc0b701db04fc82d40b781de03c4125800f203501ae078834300d6021400a8777013b057c0df80e910560694291406b81e2000c844824b203615442a98f3d00d6424404e906d0c36243a04ec2150852323c64581790baa22548468603016d01ae00190891e7a10a4078824b20361854307906d01da424c4bc8f968047367432d908b068601ac0aa80230cee239c54d406b810a071400a816b0cee06fc3bb40239c3605540c786772119002e40581f5027e416c011800b00d61ecc08182b5013a386a005c003211204cc6ce812706863cf4214800b21161364330836d07020d343f787af041a0a420d7c00f20b50506001908880bf017c04240ef921e072c001908900573e5c6ce901b0c3607d40158b030aaa009c84585612122126c078810301b500ae39d8085002a1ddc40281590a9e102401580ef031504fe00b808481b7071404240c781d2089c063813f0102050414280db055617dc101418b876a0702081d06d1e7a1cec0b580ef059e0212077c08504d61bda069c00d01090336069830b019903b6407906c810b021475780ef01da3afc04185a516360c6a076c0e71d5a021475780ed1d62091c03281311149039e0428eaf01ce094417840e781da3ac40738ebf010a3abc10c84a881cf03b4758824101da3ac426888a48107039c0418ead00063acc0428eaf1d6e03b475883a3114209040b58ebf037e0f3473040e781da229475840839d6e03b47588103114a020c073813100ca021475780ed1d620e8c0018eb3114a1dec4e88e61079a3afa041c0e7010a0c6c2ac855d0105040e0428eaf01df03b40818eb081cf03b44508eb0810b079c04280ed1d620df40c888a0810b039c04280ed1d62056414440e7810a03b475880e711490216254831b01da3ac40428271031503b61268eaf0636086c75e80ef1d6e041c07640ef849a3abc0018eb3035e12a421382291d7e03bc74484a70da627bc46c91c10532082475641af84363af412682651d5d03be10d8ebd0636093475780031d6603b40d784a90412109c3b480ef1bc20eac1a740ef84363af41268eaf01da1b0c755831b035e12a40018eb304523afc0778e6104ea10ec10680650b26061c39387fc81df093475780ed0636086c75e81af041247043b480031d6612a4213861b045226a4591834f092e11641d0839907be1c441ee82610d1a03bc026427581d21fd4040848d089a14c425a854a849b09d4114824d01b2000c042821b1d7a070418d424d8636086c75e89b1076908a617882290b56185c12680ed1d5d08a6178861f0b5608a4126cb03063508a634e8eaf04ca093208fc11f04520baa060c60f0e3e165431388070de10216178831b0ab6030404284a904e20e1475840c19d5a0c6c2ad837d00de059421280c11d620e1413642758ab60c6a136c3af06fa0c7c0a7418b9aee398475e855b0c4a000c75982ed04da3ac40a785a7065e062c032426d80063acc730826d1d5a39e4215845f239a21443df82450e822294120857f0d8109c61388e61003a3a2413588a084e309b4756862500d60074744861b11422294240839a84db000c7598625020635dc757831b0ab60d640608e61042609b473c87e7114a1d0420c87bf25023afa136c0031d663af44bc8e788183156c0018eb31cf2007474488a103ba09ac06085d91d7909ae1be92310892156c1ae83bb03ba1e4c8f185bf09dd040e14484a904323afc0018eb30636040c75b801d063a007c744849705ee3aaa132c0ed04a306bc0f3424d9d7e16ac10d8ebd0c2e093403291b30635093675f821b1d7a277c1a1812701063784076858f00223aaa123c8a1043212a40008ead048e39843bd824c848f000c75984a3085226a427387c91d6e1e2c04781d50a2a3aaa10cc0031d66128c18e80131d6e378410c8065011e229210cc0031d66004c6f084a3136a0e843128343024e020c10c8e61048210340d2824c8433128c4da83a10b8e16a445241af848e15640018133068618543be82511d62169c06889ab1d6e3aac00080650cc2061c1b68381035e0862128c0031d66094475f84e71d6e255445242518ab21064126c01f1d55091e0018eb3084a10a43f0822b1cc1082617880031d6612a418d84270ff6041c75b82470b5616bc75f8eab0da618b433f8593041a39e4369861b00063acc409820704120914145863d00221a9c2538de10dea3a2415886751aee) (q (ReplayFast.packedGroup 6 0x11dc0338335240100de14081a4806b00cc030805d064600d43fc82b307f500d6062820d01d2018400180330062060c03e8497006a1444391828b006e0e8402e80db00ca14c4191832703660f1c043850b0a1e14cc12a84250c6e190454d8675014a0272062c03500ba14cc1929201010100de01a8535006d029604991c5108d027685f91c5219500d601a853b09d6054a01ac07d006200cc02e8323064e06cc01a82b30b4a1c8c18981a9010e18444f04087864a0c8c018800300c208ec09b407d806200cc02e8323064e03b40d9405d8066018407480cd05ba0afc20d80e900c200cc06682dd057e051c06d403781d2098201ac0330006018426683fa806300cc001806101d201740188035006e06ac1fd807d09da14d41d984cc80fb03a40188037013a00d40d6803300c201740d583fb09da0f2c0748031006e00cc030805d006a06ac1fd84c1024a000c34391eb010d00c602e809d0066000c03080e9014a0ffc0188775018a13b409b823300fa0c9c03340a582f6019c29a85430195017604e80e9014a033c29d854304c2152c26583cb035a017436486bc819f0294065c09d000603a412a854b09d6113411b879d0235029604e800301d214c429984c3019e146c12a85ed089a266c052409d85c200cc00480da8067000c0748033013a032c22480eb0e46033c15d80e3099903be007806481d70274019800301d2057c0aa83d901c714d407191e11326219a071c065013a029c030800e8197027403082f30fea0a040658491034a08c439681a1087d032e019800301d21c8c06782bb06c6095204ec0330139028629d84f304a9012e39480e2806703a401987f9019e47dc182851b022900ce2d78033019606041ba81c880671c8c15785af042e12d4019800301d622440cb804b0c1a0b840b0868701420bcc222816281d71c8c0b981e481c741ec8e2906a818f1af41ff840c80fb0afc0664061800603a403082b502ea050439185110a5e0402030c061018e07d4074807d01c603ac106821f044a08ac077800b02b6024c3f6902d2192435486e804b1b52109c0bd81510bfd03be076807c81d701f407580ed8b4e0efc30640eb80c205e400540e3814e0fd4005407d81c601f4191832d044a0a8425b40e380c2031c0fa80e901c6002c0ad80930db21fb481690d921924354315817921c2083410f822b009643740bd8593084e05da071c0e30bf608ac15840e384ea07d4075809301c61fe439185111596082c30d890a81c7089410f81f501d6024c07182ab009605ec1d088f311ee26d435c40eb8572038c06380ed0e4603ac14582ab00ca021409180ef04ea011c106821f009605ec1d0815702fe41fc4da909882ff061c82e906920b218f443b859281df08ac07741378fea289c04040ed81da09d430a80ee81db04dc3b78137035e0bcc115840d077a03b42264137835e0bcc212822b008e089410682b9018e060c0d9817f02f607a40f684b50a220e8422683950916168409b8714835f031c112821f01d206940d9817f064e14a406641a581d21a1490080ed864e1be2071c0e9092e1fe4150807d01c6103407683bd024603bc10f822b034a0bcc1909200834b125c3fc80e9019e113429983d881db038c35e840d07fe125c3fc82a100fa0aac07480cf079614c408a40e3892e1fe4150807d1666018406381f5030606cc0bd83a101da002c0ad809301de436487090c921aa083411580e321b903b624b87f90542031c0d983350bea125c3fc82a100fa08ac076417f8ff20a8406381b302f60e840c1807d1666021409180ef041a08ac0238157802e4174834906101c64162091c615040209d203ec061018e03a4053800b077205fa030c0c702460e240ab814100c2201c0aa82a100fa06cc3b7407d8712055c03e81a902b5055e0918061010203a431087e90db21fb413d804a8247018419a85f480fb03bc030c38901d2087c112812300fa1fb4030804a80fb187c100815480c30c9c091838901d2018429981150a6614ec94485c280c3018403e815381d20952091c06100fa03a4310852c80c3089410f80e905e6054c31084350fda012c0bd806102ae095c25e80ce80c3089410f80e902a618843f6804b02f60e841798439087a0ec41378425024608ac023820d0712031c1e58061006a060c09b801f202904de54d907f026e421a0bfc03b02f606ca0a9c123010a0e240a081c482470e2406381f501d2024c053800302820da40ad86d90fda05e4106821f0456012c0bd83a102fe0bcc21284f3089a150c24584890796048c35e81ef03e601942d08153051d05fe1c4800301d205e403e814704aa14ec29984cd0a9505ee074803703d610320bcc0a701de056e30f861502aa080415587f50102123422685310a7a13ac08a824882ab03a43fc87230a22133429d84eb04a9050607484d1056a05d43918511099a13ac27682f30fea10341408225032e06d4025855306aa1c3a062c23907f61574062410383ea03c402d890a81e3034c70a40ed8a9203a4298853307be058c12a40e382fe164a05bc43f0b6e1fd204fc01f0015011e0428047002e419203fc00b00bf0064042404780be011a035c01d0015017e02f90250b5e034c712824b23661ea202fc00f09be16bc23381031fd500ae0bd8025844e08b2011c655030e0af2005c141004a416c12c873b0016) (ReplayFast.packedGroup 6 0x1ebc3708903009e1c32013c00f0012019400185af001e00bc27e86cd0ae215d43e287a3112a05c43e487af22ee240c01380fc8057018c00781ff001e15d403a865300e216bc033802b001e002420f8f7109d23d5c05e82691eb501d60078045110501c60078575001e220c2d780670056003c004841f0c56194c30d86c304ee0a2c0228f711efa13a4796810708c6129c7bb83771eb501b612d868f0cb1019e00187bd001d018e0228057803239ba022c575001d00ae2b8800e803726840c28ed4801f01fc001801b01a63874007803303b1003e00d83c30b5e006c007906f09b2006c02b907b01a63874007906f0056407479f8045213205ac02e804710120c3445486d303061fec3fb876910220d3c1d082c880af006c007906f01a6387402b816b0b5e0cdc2b2807480af006c0698e1d0772076c2d7899d001e41bc0b5909b00c6013616a82d6801f006c0698e1d001e0ee40458056801f006c0268f3f01a6387402290990b5e003c098901d01f2271403c804710120a2c156805c801f006c0fa80d31c3a16bc007404d83ea006c0698e1d0b5e00cc026800f8fe6003a026c01b009a003a031c01b0d86210a022c01b0006426c02285571225011600d800300c641bc84d85af0089018e00d80030166015e098901c801f003c80e40458ae6476c84f401b80ae018c15a80850226006c02b8063010a0ad440f81070d69006e00d805702d60174031804500ca0ad414585af00ce136402384270da60f6c32e88d907be125c253839d101a381c1de84f9024a186c346871080cf015c0318085056a044a031c0570e32060c0228065003616bc0b5827700ba154430a861b008e018c18b91cf025604bc0a5820d0406255c925827d101a13741b6859f0441018e13b861b00c61854023871903060114032834900f602142b98f43006600343704063803609dc30a8047084e186c0b5805d0e3204040f0804500ca018c0e8832512ae1b04121803302f9018e0d081a31c4e0a54858401b80ae006c031816b00520ebc033814f0441019e2b283f280c716bc2338463010a005439f405781de011609380630b5e015c1978045000205a40644045824e015c042808d0b5e01b48f885690fe60cbc0318067039e01140644067832600341534063881216bc031812700ce01c402b83af00de1d340228169031901c6059806280cf018c2d780670ad21fcc06982a680cf018c093805680c704c403240618e7a041c406405d80ce021403090b706a6018c042805d00e102062ad838480fb002414d4079882e013203ad1cb077210c4323406781a638a2031c06700c6421a038c0151fdd019e0338065010a15a400b9069049647e40304063810a000c850834300ce005c0314067810a003c250406380ae41a202ec6c320d2005c073405780aa019402b805d018601740cd819d032a047435980fb036a154c188405d833a02140cf80610b5e00940068e171c42388c1f28e07037638a42b98e271372011c21380790da615b41ed87fb0c5a387c1ee83650cfe15740e1405780ca021402e806100ae088c08e405780ae044402681e280af224438c81d7051616bc04280570ace26e4031813b08520834202899080af015c44887190606074419a81d7051616bc023813d084e15442ae80c900f20f6c3c4839f044214640fe40638eea00346fb405d80ca00ac02e807e80c30064005405d8b5e224438c80f90fe60b140eb804d03a204e4019827280ab006c03f4051827e4172025d109041e3d7a01dc335065a06dc43d4031847a003400c8e02804b02fc7c9401b87e2421400d813f20b21b0c3cb401b80363864012901920d601d4018401b804a406400d906b00ea012a00dc01b00661e5a00dcd9b0076421c15c858f00363f7a01dc0251e76000c1f890851f2a03f4083907f203200ec2ac89ab009704fc82c403b808e20243698215068218c2012c00307e2421407e855d13be366c843802520d602c40838f3b20fe3e5404c804b1c32057408f80a3008e20241c686d311aa1bb407286eb03560ef401d404b81fa0fc4842855d004a41ac4d5803180224162012c3f1210a03f42ae89df210e366c84080030096009409f90590b5e26e402a81e3008e02a440483e3022e41fc03880bb00c61b4c2dc888b0bd2223a012c04b07e2421407e855d13be000c06b880900623f7c012801b80364162025c3f1210a03f4001907b02da012c06b8046809710240fa8051210e019c82c829700ba12cc0ea820d00950176033905900a2421c83f8061086e129c02e406780a2421c204808f0496018439485af210246cc0704061a0fe1b4c46c88530532017679d80311fbd0146028905905962742028c09f210216ac2b9856d210a0dec83e404d801215740598113010500962d78091033a009417f403780a2021201ac2e305b60caa019c05d00c2019c01a8037081a020406384ed009a00cc28880870e4500de01a803100c211dc01b82f3088a01f201bc09d0e4600d401b8476813b019c01a847700660184043c85f064e1dba040c067006601843fc82db07f5019e01a80c700ce130c0188061010206c411880b6810300d4206803100ce132c06384ed0986013423b80610796042403ec5410edd019e01a80c7081a1af4018806101d201742a48067104e028429985410a7e04d411883ca80bb00d406386bd0102)))) (q (q (ReplayFast.packedGroup 6 0xc007813f20ba034c70a801f1fb600cc79c8429026616cc09390631b3215b400684d901821984106836d0fce276c23f401f8006007c02e8133001e04fc82e8127094e418c2b6800d01a2136479c866106da037200fc2d3003d00860018036803f00bc0078119005e008400f80c880430ae41e040178aee003a008c01b00890036007905e801700140048065000a002c0068263028a0014005800d0aea006c02b400d8aea006c006801101ea3d8c6e3820f0a063eea008c003068615d40e980950aea006c794801b008a02540178575041e004411a87650f0e07ec7ea82971f49004604a86c4801b000c2ba800900360034017804522da43941f48f6b052e19cc00b875e801b000c00481f5003641040258dc10a063ed2005c0050aea006c005800d0022011415b40118012006c7ac8db5206e083c018400d800a15c42ba801b001a00440178029008a01f427e8f7122e2172439c4011800a15c4004801b20863d84107810e801b0df42ad80050aea002400d80650022003400b80210f1e009c7184021801201942ba81f5003600840ac8fbb1b8e140c10882c6804315dc00d8f671f7e16f46e44011800a0024032801b0aea39bc107837d0ab600443c7831f004e3a146c2824f0045004600480651cfe140c6be400b800a03d42ba801b00163d6c6dd820f0a063ec2005c5710aea006c00582e91ee214041278fc88017000c14485750036156c1be818b03220a7a002c01100aa003c06d8003001e04fc0128d9900764174214800b0036169c259810508b6008424b8747239e0012005c00b00d1009600780f08017000c01d801f00ba003c0fa813f20ba366483084290c0a002c831890b0ada016c82f901501ae011c01282130682164a01dc00f003604fc79c401f803e01fa01bc00f00a1007e09f85ab001e006c831890b0ada185c82f91b3243a040c010401180fe00440fa801b003e00ec02c8021006e0884007805d01b2016c0788319126d004601b800f024203c400882a6806f003c08580368077007c01d822100be09b4005403b800615a400f800f03ea006c02f800b043a277c06c818b0076059a01cc3e123d5007e09f800f00be002c1d79063121615b419c905f0d121d3200dc01b002200fc01c801b003e00cc024401f803e37a201fc017003500e601f801b012615d401c801700063c0404a8e84803700fc2ba801b009e38c4019858b1fe9013e00d8845007f006c09f80d31c2a00cc367403980ce0154033801b0aea433c2ba8067050d006e00d800f0aea019c0fc800f0aea019c7738033002a3ff2018c5031f55006e00d8033001e00c443085750ea900c600d8033001e15dc2ba82a50b5e01c400d8033001e01ac2ba80310072247c05e80951fa21e3429540398a6e3fe2018c01b03120d6c2d7803300d6003c31585710aea186c3278277021a0d1c02781970eb200e449d8075200a364c018900b20261e340a8900f0da6254401f885c80eb006c30d8277068e065c2d7875900720e84038806b001e18ac2ba87c3094e26d400a825280e3000c00d8033001e15d480080150cdd006e00d800308a6003a00dc00f0aea0a7c035800f0ae215d400d80711c92243c8a3915112aa45346e383ab031e05441a280ff0a1101c600d800f0aee15d42d78071016a01d411084d9224602547e940758f1a0b0a038c5710aea3964728878d0dc1006e035800f0aea006c05e82e7110200c400686e10d863832018c00f0aea050c3618e928037109c007862b0ae215d4724890f228e455414a914d0aae16a48ed8dc700360844281803080d703d40074069801e00da033c0a700d201c40358067001e097c70a406b810201aa038c0a701a501ae1be816504d901a603380a7001e0a9c034905f014e04fa034c00f0ada0044831406780e2029c019873d00d6000c0388033077201a411083af0242098407986470a9e154c0448067034d01c6019807102162182038c0a7003a042c0054067812e2822031c06700c623e401982f480cf018c79c803301e1018e238890880472234281802280c301144308061003a4552030c00f0ae2011443080030056007439d91410df619dc04d863f229901362ba8003067d0116007800900ca009e0138045009a003c0c48460809b003c0138003005606242d7804d0aea15f4221404d801e00bc0148189053901160078027005a15d40c4888100c100b61ad8027031216bc50b82b50e1e06640e480d4804f003c004835b00ca009c2d7800f0012018c0228a170e1e00b418a4045809a00ac00180450b5e003c033900f20023ff46c98215062e05448e840678006011427a800f008a00ac01780150ca212a2026c045009a2204749800d1c19018e2d78027070e18543be816e809f07a4057402d805a065c4ab81d0809b000c2d7800f005e0f541dc87cf009a076a016c00f06b6009c2d78009142e1c3c18a86c1032e123a013c0270ee6009c00785af005a1e3434c402d801e15d40078009005a00bc2d7844f004e000c032802b223a44848929115042a1b4c2158a930d3209a41c640278006003c00480650b5e00bc01580270aea013c3c68269089e00b41c6806322fe44d405e916480c7003c2ba820f000600bc031822f22d216348b64063801e15d42d7802f112a1f243d78903227205c489e404f801e002403285af028623fc44a800d0f92) (ReplayFast.packedGroup 5 0x1428340078002001c0018013001e05ac29a80a7008a14f426683790a8602e4001836b08da186c00681df047d004e00185430a6a003c05380090ab60bb40ac81f708da478a003c001001e029c022800706fe004c1fb877f001d004e001855b0e9a062c037814f0c82185434981f0801b003c053804510c2007400780a7008a1dfa003c003001e029c022816b025a134c0068007092a00d41b08174800f0ad4006803501f60352002c001000a001c0078575002600646c240138022004c43080151af9004e00d802d1286003a006c00f00121b041eb81290aa6180423c870e800f0014000800f001623ea002c001001e002c2ba801b000a001c022910c800f003c00580ac800b003c0048065001e00140b58011000e16a42ba8577003600ac214800d0ae200240a88013228e3eec0368099090a4544330836d0e69004e0078005000e006c01584290aa6004400e886107ae08340e38234801b243c8c084e7230d001e008800f02d60014003800d003615dc03581511ce6149477c8f2109b2128c24f84a8801b003c004806502a2004400d801510c20ad4300870f030606f40f0812b0ec21db40a48245091e080a003c06b001e119c8ed861b02d6006c2ba8060800b0044026800e800300140328003000e0d0c00d800b0012415c000838d010a06e479c842920c607342b6800d1f2205746cc80a3013222d42f5804111a6209c41c4007800e4164002901501a600942038e14800f03d4002c0050aea001c71888450009001e0028575001643140018007000a029c00f855b03ba1274085806f078e0f1400984510cae00e200fc8ef0009001e002892b000a001c00d88f8800f001435c80050aea002c8628127000a15d44858021085218ac003861b11de36b4766810700da054404c8015090a3fd4479801f0ef9008600188f70009004e2b28615024e0df40ac8013075e1d3434981f10c820d7a009c12702b2004c0558004802700142bb90df024e00140ac88ee800f001c00990da803f053406040138aea0012003c20500c610a400280130aea007c1e69281074200641c587c10f7e1d9c39987411c6210a46bc800502a2026458c800700e6060c029803c803f00142ba862b21f90016007801f027e001200fc13f003601fc0698021003e003c8308e151e72010c0829059092e366406e83731216041c006401f827e003c078800f003e4164011807e804b000c00d800f20c6242c2b6800d0ab6062a011c00f0216046200fc07f027e003c485800f027e3e44007813f003e00160029056803f000c007813f20ba007c02384271b32006c79c82150fce11543a28fdb0ff60ae42c9805c803f)) (q (ReplayFast.packedGroup 2 0x400780a7008a001c008800d0ca6004c0018b030016176c6d78f5500ee3ea2001c003001e029c2ad85a90315004e000800f014e01140058001001e001c3dc401180d60002006c007001600340008ee100320044888400d802e0002003c001002200040078007000a00342ba80191dcd0036000800f000e) (q (ReplayFast.packedGroup 1 0xe000800f014e011402680070006002c3b94003800600040078009001a004431580df02b2002c2518001001e029c00380191cca12a407b8d7a8007) (ReplayFast.packedGroup 0 0xb0006024c0004003827e00060058003000e00140008819001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34549 : (runProg 6 (evenMask 217) (s34549,get4 s34549 0) p34549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h99 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s34549 := ⟨⟨⟨⟨⟨⟨Z158,Z3859,(R Z7470 u119 119),Z158⟩,⟨Z1287,Z5453,Z1287,Z1287⟩,⟨(R u112 Z2073 112),(R (R Z6244 u75 75) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R Z6920 u75 75),Z2865,Z2865⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4878,(R (R Z7593 u83 83) u119 119),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z5585,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6404 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3054,(R (R Z7062 u71 71) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z737,Z5076,Z7686,Z737⟩,⟨(R u96 Z1599 96),Z5801,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6546,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3236,(R (R Z7154 u71 71) u119 119),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5257,(R Z7844 u119 119),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u99 Z1852 99),Z6062,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u51 Z2636 51),(R (R Z6742 u68 68) u71 71),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3534,(R Z7295 u75 75),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z247,Z3878,(R Z7496 u83 83),Z247⟩,⟨Z1337,Z5492,Z1337,Z1337⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6286 u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),(R Z6966 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,Z4926,(R Z7617 u83 83),Z607⟩,⟨Z1498,Z5671,Z1498,Z1498⟩,⟨Z2310,(R Z6438 u83 83),Z2310,Z2310⟩,⟨Z3109,(R Z7089 u71 71),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R Z7727 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5833,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R Z6616 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3318,(R Z7172 u71 71),Z3318,Z3318⟩⟩,⟨⟨Z1129,Z5287,Z1129,Z1129⟩,⟨Z1924,(R Z6114 u71 71),Z1924,Z1924⟩,⟨(R Z2679 u115 115),(R (R (R Z6814 u68 68) u83 83) u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3619,(R Z7335 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4755,Z7539,(R u5 Z303 5)⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨Z2176,Z6330,Z2176,Z2176⟩,⟨Z2988,Z7000,Z2988,Z2988⟩⟩,⟨⟨(R u5 Z638 5),Z4986,Z7635,(R u5 Z638 5)⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨Z2336,Z6472,Z2336,Z2336⟩,⟨Z3150,(R Z7107 u71 71),Z3150,Z3150⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5184,(R Z7799 u119 119),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5887,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z6658 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3412,(R Z7221 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z1160,Z5333,Z1160,Z1160⟩,⟨Z1963,(R (R Z6154 u71 71) u119 119),Z1963,Z1963⟩,⟨Z2763,(R Z6856 u68 68),Z2763,Z2763⟩,⟨Z3699,(R (R Z7379 u75 75) u119 119),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z395,Z4821,(R Z7573 u83 83),Z395⟩,⟨(R Z1408 u83 83),Z5564,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u99 Z2217 99),Z6372,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3018,(R (R Z7040 u71 71) u83 83),Z3018,Z3018⟩⟩,⟨⟨Z680,Z5058,Z7666,Z680⟩,⟨(R u96 Z1549 96),Z5751,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z6508,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,(R Z7126 u71 71),Z3181,Z3181⟩⟩,⟨⟨(R Z1037 u83 83),Z5229,Z7820,(R Z1037 u83 83)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6012 u68 68),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),(R Z6698 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,Z7266,Z3489,Z3489⟩⟩,⟨⟨(R u96 Z1229 96),Z5376,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2027 u71 71) u119 119),Z6201,(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2783,(R (R Z6888 u71 71) u83 83),Z2783,Z2783⟩,⟨Z3813,(R Z7415 u83 83),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3863,Z7477,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5463,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2083,(R Z6254 u75 75),Z2083,Z2083⟩,⟨(R Z2890 u119 119),Z6934,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z511 u66 66),Z4897,(R Z7605 u83 83),(R Z511 u66 66)⟩,⟨(R u96 Z1458 96),Z5603,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z6412 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,(R (R Z7069 u71 71) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z741,Z5091,Z7705,Z741⟩,⟨(R u96 Z1603 96),Z5810,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6556 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,(R (R Z7159 u71 71) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨Z2647,(R Z6753 u68 68),Z2647,Z2647⟩,⟨Z3560,(R Z7314 u75 75),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z262,Z3882,(R Z7500 u83 83),Z262⟩,⟨Z1342,Z5503,Z1342,Z1342⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,⟨Z2959,(R Z6970 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4938,(R Z7621 u83 83),(R (R Z616 u68 68) u75 75)⟩,⟨Z1503,Z5684,Z1503,Z1503⟩,⟨Z2315,(R Z6446 u83 83),Z2315,Z2315⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7094 u71 71),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5141,(R Z7750 u119 119),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1646 96),Z5847,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),Z6628,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,(R (R Z7184 u75 75) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z1137,Z5299,Z1137,Z1137⟩,⟨Z1941,(R Z6124 u71 71),Z1941,Z1941⟩,⟨(R u113 Z2714 113),(R Z6821 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,(R Z7345 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z310,Z4771,(R Z7548 u119 119),Z310⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨Z2180,Z6338,Z2180,Z2180⟩,⟨Z2993,(R Z7012 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z654,Z4998,Z7644,Z654⟩,⟨(R u32 Z1520 32),Z5728,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,(R Z6480 u119 119),Z2340,Z2340⟩,⟨Z3154,(R Z7112 u71 71),Z3154,Z3154⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5197,Z7805,(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5954 u68 68),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2484 112),Z6666,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3424,Z7228,Z3424,Z3424⟩⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5340,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1970,(R Z6160 u71 71),Z1970,Z1970⟩,⟨Z2770,(R Z6861 u68 68),Z2770,Z2770⟩,⟨Z3706,(R (R Z7384 u75 75) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4841,(R Z7577 u83 83),(R Z405 u68 68)⟩,⟨(R (R Z1412 u75 75) u83 83),Z5569,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u99 Z2229 99),Z6380,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3031,(R Z7046 u71 71),Z3031,Z3031⟩⟩,⟨⟨Z702,Z5062,Z7671,Z702⟩,⟨(R u96 Z1559 96),Z5764,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6516,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,(R Z7134 u71 71),Z3191,Z3191⟩⟩,⟨⟨(R Z1041 u68 68),Z5235,(R Z7827 u119 119),(R Z1041 u68 68)⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z6020 u68 68),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2558 113),Z6710,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,Z7271,Z3496,Z3496⟩⟩,⟨⟨(R u96 Z1238 96),Z5393,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6210,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2792 51),(R Z6893 u71 71),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3827,(R (R Z7419 u83 83) u119 119),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3869,(R Z7484 u119 119),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1316,Z5476,Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6270 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z6946 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z531,Z4904,(R Z7609 u83 83),Z531⟩,⟨Z1480,Z5624,Z1480,Z1480⟩,⟨(R u112 Z2286 112),(R Z6420 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3092,(R Z7076 u71 71),Z3092,Z3092⟩⟩,⟨⟨(R Z773 u75 75),Z5114,Z7710,(R Z773 u75 75)⟩,⟨(R u96 Z1607 96),Z5814,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6566,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7163 u71 71) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1119,Z5265,Z1119,Z1119⟩,⟨Z1900,Z6090,Z1900,Z1900⟩,⟨Z2671,(R Z6781 u68 68),Z2671,Z2671⟩,⟨Z3572,(R (R Z7320 u75 75) u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z289,Z4734,Z7510,Z289⟩,⟨Z1349,Z5522,Z1349,Z1349⟩,⟨Z2162,Z6304,Z2162,Z2162⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6978 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4946,(R Z7625 u83 83),Z621⟩,⟨Z1507,Z5694,Z1507,Z1507⟩,⟨Z2328,Z6454,Z2328,Z2328⟩,⟨Z3137,(R (R Z7099 u71 71) u83 83),Z3137,Z3137⟩⟩,⟨⟨Z920,Z5145,(R Z7755 u119 119),Z920⟩,⟨(R u96 Z1650 96),Z5857,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z6638 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3339,Z7205,Z3339,Z3339⟩⟩,⟨⟨Z1142,Z5305,Z1142,Z1142⟩,⟨Z1953,(R Z6132 u71 71),Z1953,Z1953⟩,⟨(R Z2731 u119 119),(R (R Z6835 u68 68) u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3653,(R (R Z7358 u75 75) u119 119),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z320,Z4778,(R Z7561 u119 119),Z320⟩,⟨Z1375,Z5547,Z1375,Z1375⟩,⟨Z2185,Z6346,Z2185,Z2185⟩,⟨Z2998,(R Z7023 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z668 u69 69),Z5028,Z7649,(R Z668 u69 69)⟩,⟨(R u32 Z1531 32),Z5737,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2344,Z6488,Z2344,Z2344⟩,⟨Z3158,(R Z7116 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z992,Z5206,(R Z7812 u119 119),Z992⟩,⟨Z1749,(R Z5970 u68 68),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z6676 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7234 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5353,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1974,(R Z6168 u71 71),Z1974,Z1974⟩,⟨Z2775,(R Z6873 u68 68),Z2775,Z2775⟩,⟨Z3756,(R (R Z7392 u75 75) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z475,Z4847,(R Z7582 u83 83),Z475⟩,⟨(R u32 Z1430 32),Z5576,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R Z6388 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3041,(R Z7050 u71 71),Z3041,Z3041⟩⟩,⟨⟨Z714,Z5066,Z7676,Z714⟩,⟨(R u32 Z1574 32),Z5775,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6524,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R Z7146 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5241,(R Z7833 u119 119),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6726 u68 68),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3506,(R Z7279 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1245 96),Z5404,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6218 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,(R (R Z6897 u71 71) u119 119),Z2797,Z2797⟩,⟨Z3831,Z7423,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3874,(R Z7491 u83 83),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1330,Z5484,Z1330,Z1330⟩,⟨Z2115,(R (R Z6278 u75 75) u119 119),Z2115,Z2115⟩,⟨(R u113 Z2933 113),(R Z6961 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4916,(R Z7613 u83 83),Z567⟩,⟨Z1485,Z5661,Z1485,Z1485⟩,⟨Z2301,(R Z6428 u83 83),Z2301,Z2301⟩,⟨Z3103,(R (R Z7082 u71 71) u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5122,(R Z7719 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5825,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2435 112),Z6606,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7168 u71 71) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1125,Z5274,Z1125,Z1125⟩,⟨(R (R Z1919 u69 69) u97 97),Z6098,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2675 u115 115),(R (R Z6806 u68 68) u83 83),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3615,(R (R Z7326 u75 75) u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4744,Z7524,(R (R Z296 u66 66) u69 69)⟩,⟨Z1354,Z5527,Z1354,Z1354⟩,⟨Z2169,Z6318,Z2169,Z2169⟩,⟨Z2983,Z6991,Z2983,Z2983⟩⟩,⟨⟨Z628,Z4978,(R Z7630 u83 83),Z628⟩,⟨Z1511,Z5701,Z1511,Z1511⟩,⟨Z2332,Z6464,Z2332,Z2332⟩,⟨Z3141,(R (R (R Z7103 u71 71) u83 83) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5160,(R Z7763 u119 119),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5867,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6648,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R Z7215 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z1146,Z5312,Z1146,Z1146⟩,⟨Z1957,(R Z6142 u71 71),Z1957,Z1957⟩,⟨Z2750,(R Z6843 u68 68),Z2750,Z2750⟩,⟨Z3665,(R Z7372 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z374,Z4789,(R Z7568 u83 83),Z374⟩,⟨Z1383,Z5558,Z1383,Z1383⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z3006,(R Z7031 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z676,Z5046,Z7662,Z676⟩,⟨(R u32 Z1535 32),Z5745,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6496,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3175,(R Z7122 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z1015,Z5222,Z7816,Z1015⟩,⟨(R Z1759 u97 97),(R Z5986 u68 68),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2550 113),Z6688,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1216 32),Z5360,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,(R Z6182 u83 83),Z1993,Z1993⟩,⟨Z2779,(R Z6884 u71 71),Z2779,Z2779⟩,⟨Z3761,(R Z7407 u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z497,Z4863,(R Z7589 u83 83),Z497⟩,⟨(R u96 Z1444 96),Z5580,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6396,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z7055 u71 71) u75 75) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z721,Z5070,(R Z7682 u119 119),Z721⟩,⟨(R u32 Z1579 32),Z5788,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z6532,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3228,(R Z7150 u71 71),Z3228,Z3228⟩⟩,⟨⟨Z1083,Z5252,(R Z7838 u119 119),Z1083⟩,⟨(R u99 Z1845 99),Z6048,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2628,(R (R Z6736 u68 68) u71 71),Z2628,Z2628⟩,⟨Z3521,(R Z7287 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5416,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6226,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z6909,Z2840,Z2840⟩,⟨Z3847,(R Z7440 u119 119),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3860,Z7474,Z159⟩,⟨(R (R Z1301 u73 73) u81 81),Z5459,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R Z6246 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R Z6924 u75 75),Z2866,Z2866⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4882,(R Z7594 u83 83),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z5586,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6406 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,(R (R Z7063 u71 71) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z738,Z5077,Z7687,Z738⟩,⟨(R u96 Z1600 96),Z5806,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6548,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3249,(R Z7155 u71 71),Z3249,Z3249⟩⟩,⟨⟨Z1095,Z5258,(R Z7849 u119 119),Z1095⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨(R u51 Z2638 51),(R (R Z6743 u68 68) u71 71),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3553,(R (R Z7303 u75 75) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3879,(R (R Z7497 u83 83) u119 119),(R u5 Z249 5)⟩,⟨Z1338,Z5498,Z1338,Z1338⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6288 u75 75),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2942,(R (R Z6967 u83 83) u119 119),Z2942,Z2942⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4929,(R Z7618 u83 83),(R (R Z612 u68 68) u75 75)⟩,⟨Z1499,Z5679,Z1499,Z1499⟩,⟨Z2312,(R Z6440 u83 83),Z2312,Z2312⟩,⟨Z3115,(R Z7090 u71 71),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5137,(R Z7728 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5834,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),Z6620,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3320,(R Z7178 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z1130,Z5291,Z1130,Z1130⟩,⟨Z1930,(R (R Z6118 u71 71) u83 83),Z1930,Z1930⟩,⟨Z2680,(R (R Z6815 u68 68) u83 83),Z2680,Z2680⟩,⟨Z3620,(R Z7337 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4757,Z7540,(R u5 Z304 5)⟩,⟨Z1359,Z5534,Z1359,Z1359⟩,⟨Z2177,Z6332,Z2177,Z2177⟩,⟨Z2989,Z7009,Z2989,Z2989⟩⟩,⟨⟨(R Z641 u9 9),Z4989,Z7637,(R Z641 u9 9)⟩,⟨Z1516,Z5712,Z1516,Z1516⟩,⟨Z2337,Z6474,Z2337,Z2337⟩,⟨Z3151,(R Z7108 u71 71),Z3151,Z3151⟩⟩,⟨⟨(R u51 Z943 51),Z5185,Z7801,(R u51 Z943 51)⟩,⟨Z1712,(R Z5938 u119 119),Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R Z6660 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,(R (R Z7223 u83 83) u119 119),Z3417,Z3417⟩⟩,⟨⟨Z1161,Z5336,Z1161,Z1161⟩,⟨Z1966,(R (R Z6155 u71 71) u119 119),Z1966,Z1966⟩,⟨Z2764,(R Z6857 u68 68),Z2764,Z2764⟩,⟨Z3701,(R Z7380 u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z4822,(R (R Z7574 u83 83) u119 119),(R (R Z400 u68 68) u71 71)⟩,⟨(R Z1409 u75 75),Z5565,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2218,Z6374,Z2218,Z2218⟩,⟨Z3026,(R Z7041 u71 71),Z3026,Z3026⟩⟩,⟨⟨Z694,Z5059,Z7667,Z694⟩,⟨(R u96 Z1556 96),Z5757,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),Z6510,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,(R Z7129 u71 71),Z3182,Z3182⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5230,Z7822,(R (R Z1038 u68 68) u83 83)⟩,⟨(R u99 Z1796 99),(R (R Z6014 u68 68) u119 119),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2555 113),(R Z6700 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z7268 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6202,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,(R Z6889 u71 71),Z2784,Z2784⟩,⟨Z3816,(R Z7416 u83 83),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3864,(R Z7479 u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5464,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2084,(R Z6262 u75 75),Z2084,Z2084⟩,⟨(R Z2891 u119 119),Z6935,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z518,Z4899,(R Z7606 u83 83),Z518⟩,⟨Z1466,Z5606,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6417 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,(R Z7070 u71 71),Z3081,Z3081⟩⟩,⟨⟨Z743,Z5097,Z7706,Z743⟩,⟨(R u96 Z1604 96),Z5811,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6558,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3261 u119 119),(R Z7160 u71 71),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u5 Z1880 5),Z6084,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2648,(R Z6761 u68 68),Z2648,Z2648⟩,⟨Z3561,(R (R Z7316 u75 75) u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z263,Z3884,Z7501,Z263⟩,⟨Z1343,Z5504,Z1343,Z1343⟩,⟨Z2146,(R Z6298 u83 83),Z2146,Z2146⟩,⟨Z2962,Z6971,Z2962,Z2962⟩⟩,⟨⟨(R Z617 u68 68),Z4939,(R Z7622 u83 83),(R Z617 u68 68)⟩,⟨Z1504,Z5686,Z1504,Z1504⟩,⟨Z2319,(R Z6448 u83 83),Z2319,Z2319⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7095 u71 71) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5142,Z7752,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5848,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6632,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3333,(R Z7185 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z1138,Z5302,Z1138,Z1138⟩,⟨Z1943,(R Z6126 u71 71),Z1943,Z1943⟩,⟨(R u113 Z2724 113),(R Z6823 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3637,(R Z7354 u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4772,Z7549,(R u5 Z314 5)⟩,⟨Z1371,Z5541,Z1371,Z1371⟩,⟨Z2182,Z6340,Z2182,Z2182⟩,⟨Z2994,Z7013,Z2994,Z2994⟩⟩,⟨⟨Z660,Z4999,Z7645,Z660⟩,⟨(R u32 Z1521 32),Z5731,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,Z6482,Z2341,Z2341⟩,⟨Z3155,(R Z7113 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z989,Z5198,Z7806,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z5958 u68 68) u71 71),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6668,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3428,Z7230,Z3428,Z3428⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z5345,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1971,(R Z6162 u71 71),Z1971,Z1971⟩,⟨Z2771,(R (R Z6865 u68 68) u119 119),Z2771,Z2771⟩,⟨Z3708,(R Z7385 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z459,Z4842,(R Z7578 u83 83),Z459⟩,⟨(R u32 Z1419 32),Z5570,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2232 99),Z6382,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3032,(R Z7047 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z703,Z5063,Z7673,Z703⟩,⟨(R u96 Z1560 96),Z5765,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z6518 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3205,(R Z7135 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z1042,Z5236,(R Z7828 u119 119),Z1042⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6022 u68 68),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2574,Z6712,Z2574,Z2574⟩,⟨Z3498,(R Z7274 u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u96 Z1241 96),Z5394,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6212,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2794 51),(R Z6894 u71 71),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3828,(R Z7420 u83 83),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3871,(R Z7485 u119 119),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1317,Z5477,Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6272 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R Z6955 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4908,(R Z7610 u83 83),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z5636,Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R Z6422 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3093,(R (R Z7078 u71 71) u119 119),Z3093,Z3093⟩⟩,⟨⟨(R Z774 u71 71),Z5116,Z7712,(R Z774 u71 71)⟩,⟨(R u96 Z1608 96),Z5815,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6602,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7164 u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1121,Z5266,Z1121,Z1121⟩,⟨Z1905,Z6092,Z1905,Z1905⟩,⟨Z2672,(R (R Z6789 u68 68) u119 119),Z2672,Z2672⟩,⟨Z3589,(R (R Z7321 u75 75) u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z293,Z4737,Z7511,Z293⟩,⟨Z1350,Z5524,Z1350,Z1350⟩,⟨Z2164,Z6306,Z2164,Z2164⟩,⟨Z2975,Z6981,Z2975,Z2975⟩⟩,⟨⟨Z622,Z4971,(R (R Z7627 u83 83) u119 119),Z622⟩,⟨Z1508,Z5695,Z1508,Z1508⟩,⟨Z2329,Z6461,Z2329,Z2329⟩,⟨Z3138,(R (R Z7100 u71 71) u83 83),Z3138,Z3138⟩⟩,⟨⟨Z922,Z5146,Z7756,Z922⟩,⟨(R u96 Z1651 96),Z5859,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z6640 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3352,Z7208,Z3352,Z3352⟩⟩,⟨⟨Z1143,Z5306,Z1143,Z1143⟩,⟨Z1954,(R Z6137 u71 71),Z1954,Z1954⟩,⟨Z2734,(R Z6836 u68 68),Z2734,Z2734⟩,⟨Z3654,(R Z7359 u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z353,Z4779,(R Z7562 u119 119),Z353⟩,⟨Z1376,Z5548,Z1376,Z1376⟩,⟨Z2186,Z6348,Z2186,Z2186⟩,⟨Z2999,Z7024,Z2999,Z2999⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5038,Z7650,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5738,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2345,Z6490,Z2345,Z2345⟩,⟨Z3163,(R Z7117 u71 71),Z3163,Z3163⟩⟩,⟨⟨Z993,Z5208,(R Z7813 u119 119),Z993⟩,⟨Z1750,(R Z5974 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6680,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,Z7235,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z5355,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1975,(R Z6170 u75 75),Z1975,Z1975⟩,⟨Z2776,(R (R Z6878 u68 68) u119 119),Z2776,Z2776⟩,⟨Z3758,(R (R Z7393 u75 75) u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z4848,(R (R Z7584 u83 83) u119 119),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5577,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6390,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3044,(R Z7051 u71 71),Z3044,Z3044⟩⟩,⟨⟨Z715,Z5067,(R Z7678 u119 119),Z715⟩,⟨(R u32 Z1575 32),Z5776,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6526,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3210,(R Z7147 u71 71),Z3210,Z3210⟩⟩,⟨⟨Z1070,Z5242,Z7834,Z1070⟩,⟨Z1834,(R Z6038 u75 75),Z1834,Z1834⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3510,Z7280,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1247 96),Z5405,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6220 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2804 51),(R Z6898 u71 71),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3832,Z7427,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3875,(R Z7493 u83 83),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1333,Z5487,Z1333,Z1333⟩,⟨(R Z2130 u97 97),(R (R Z6280 u75 75) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2934 113),(R Z6963 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z588,Z4921,(R (R Z7614 u83 83) u119 119),Z588⟩,⟨Z1486,Z5662,Z1486,Z1486⟩,⟨Z2304,(R Z6432 u83 83),Z2304,Z2304⟩,⟨Z3104,(R Z7083 u71 71),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5123,Z7720,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5827,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),Z6607,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7169 u71 71) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1126,Z5280,Z1126,Z1126⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6106 u71 71) u75 75),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2676 u115 115),(R (R Z6808 u68 68) u83 83),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3616,(R (R (R Z7328 u75 75) u83 83) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4745,(R Z7527 u119 119),(R (R Z298 u66 66) u69 69)⟩,⟨Z1355,Z5528,Z1355,Z1355⟩,⟨Z2170,Z6322,Z2170,Z2170⟩,⟨Z2984,Z6993,Z2984,Z2984⟩⟩,⟨⟨(R u5 Z632 5),Z4979,(R Z7631 u83 83),(R u5 Z632 5)⟩,⟨Z1512,Z5702,Z1512,Z1512⟩,⟨Z2333,Z6466,Z2333,Z2333⟩,⟨Z3145,(R (R Z7104 u71 71) u83 83),Z3145,Z3145⟩⟩,⟨⟨(R Z931 u81 81),Z5164,(R Z7764 u119 119),(R Z931 u81 81)⟩,⟨(R u96 Z1655 96),Z5869,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6652,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7217 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z1147,Z5313,Z1147,Z1147⟩,⟨Z1958,(R Z6146 u71 71),Z1958,Z1958⟩,⟨Z2754,(R (R Z6844 u68 68) u119 119),Z2754,Z2754⟩,⟨Z3675,(R (R Z7373 u75 75) u119 119),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z377,Z4790,(R Z7570 u83 83),Z377⟩,⟨Z1390,Z5559,Z1390,Z1390⟩,⟨Z2193,Z6362,Z2193,Z2193⟩,⟨(R u51 Z3007 51),(R Z7032 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z677,Z5053,(R Z7663 u119 119),Z677⟩,⟨(R u96 Z1546 96),Z5746,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6502,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3176,(R Z7123 u71 71),Z3176,Z3176⟩⟩,⟨⟨Z1028,Z5223,Z7817,Z1028⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6000 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2551 113),(R Z6692 u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R Z7253 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1218 32),Z5362,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,(R Z6184 u83 83),Z1997,Z1997⟩,⟨Z2780,(R (R Z6885 u71 71) u75 75),Z2780,Z2780⟩,⟨Z3762,(R Z7411 u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z498,Z4865,(R Z7590 u83 83),Z498⟩,⟨(R u96 Z1445 96),Z5581,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R Z6401 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3050 u115 115),(R (R Z7056 u71 71) u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z723,Z5071,(R Z7683 u119 119),Z723⟩,⟨(R u32 Z1580 32),Z5792,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z6538,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3233,(R Z7151 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5253,(R Z7839 u119 119),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u99 Z1846 99),(R Z6050 u83 83),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u51 Z2633 51),(R (R Z6737 u68 68) u71 71),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3528,(R Z7288 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5423,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6230,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2841,(R Z6913 u119 119),Z2841,Z2841⟩,⟨Z3848,Z7447,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3861,(R Z7475 u119 119),Z161⟩,⟨(R Z1302 u81 81),Z5461,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),(R Z6250 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,(R (R Z6928 u75 75) u119 119),Z2878,Z2878⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4895,(R Z7595 u83 83),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z5592,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z6408 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,(R (R (R Z7064 u71 71) u75 75) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z739,Z5083,Z7691,Z739⟩,⟨(R u96 Z1601 96),Z5807,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6550,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3250,(R Z7156 u71 71),Z3250,Z3250⟩⟩,⟨⟨Z1101,Z5259,(R Z7850 u119 119),Z1101⟩,⟨Z1858,Z6074,Z1858,Z1858⟩,⟨Z2645,(R (R (R Z6744 u68 68) u71 71) u119 119),Z2645,Z2645⟩,⟨Z3555,(R (R Z7307 u75 75) u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3880,(R Z7498 u83 83),(R u5 Z257 5)⟩,⟨Z1339,Z5499,Z1339,Z1339⟩,⟨Z2136,(R Z6290 u75 75),Z2136,Z2136⟩,⟨Z2946,(R Z6968 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4932,(R (R Z7619 u83 83) u119 119),(R (R Z613 u68 68) u75 75)⟩,⟨Z1500,Z5681,Z1500,Z1500⟩,⟨Z2313,(R Z6442 u83 83),Z2313,Z2313⟩,⟨Z3121,(R (R Z7091 u71 71) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5138,(R Z7729 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5836,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z6622,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3326,(R Z7181 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z1131,Z5293,Z1131,Z1131⟩,⟨Z1931,(R (R Z6120 u71 71) u83 83),Z1931,Z1931⟩,⟨(R u113 Z2712 113),(R (R Z6816 u68 68) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3632,(R (R Z7339 u75 75) u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z308,Z4763,(R Z7542 u119 119),Z308⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨Z2178,(R Z6334 u119 119),Z2178,Z2178⟩,⟨Z2990,Z7010,Z2990,Z2990⟩⟩,⟨⟨Z647,Z4992,(R Z7639 u119 119),Z647⟩,⟨Z1517,Z5720,Z1517,Z1517⟩,⟨Z2338,Z6476,Z2338,Z2338⟩,⟨Z3152,(R Z7110 u71 71),Z3152,Z3152⟩⟩,⟨⟨(R u51 Z945 51),Z5186,Z7803,(R u51 Z945 51)⟩,⟨Z1723,Z5942,Z1723,Z1723⟩,⟨(R u112 Z2482 112),Z6662,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3418,(R Z7224 u83 83),Z3418,Z3418⟩⟩,⟨⟨Z1164,Z5337,Z1164,Z1164⟩,⟨Z1968,(R (R Z6156 u71 71) u119 119),Z1968,Z1968⟩,⟨Z2768,(R Z6858 u68 68),Z2768,Z2768⟩,⟨Z3703,(R Z7382 u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4825,(R Z7575 u83 83),(R Z403 u71 71)⟩,⟨(R (R Z1410 u75 75) u83 83),Z5567,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u99 Z2223 99),Z6376,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3028,(R Z7042 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z695,Z5060,(R Z7669 u119 119),Z695⟩,⟨(R u96 Z1557 96),Z5759,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),Z6512,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,(R Z7131 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5231,(R Z7823 u119 119),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R Z6016 u68 68) u119 119),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,Z7269,Z3493,Z3493⟩⟩,⟨⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6203,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,(R Z6890 u71 71),Z2785,Z2785⟩,⟨Z3823,(R Z7417 u83 83),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3866,Z7480,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1307,Z5469,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6266 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2892,(R Z6942 u119 119),Z2892,Z2892⟩⟩,⟨⟨Z519,Z4900,(R Z7607 u83 83),Z519⟩,⟨Z1474,Z5607,Z1474,Z1474⟩,⟨(R u112 Z2281 112),(R Z6418 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3086,(R Z7071 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5100,(R Z7708 u119 119),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1605 96),Z5812,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z6560,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3262 u119 119),(R Z7161 u71 71),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1113,Z5263,Z1113,Z1113⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6086 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2668,(R (R Z6767 u68 68) u75 75),Z2668,Z2668⟩,⟨Z3564,(R Z7317 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z287,Z3885,Z7504,Z287⟩,⟨Z1347,Z5506,Z1347,Z1347⟩,⟨Z2156,(R Z6300 u83 83),Z2156,Z2156⟩,⟨(R (R Z2967 u50 50) u57 57),Z6974,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4940,(R (R Z7623 u83 83) u119 119),Z618⟩,⟨Z1505,Z5689,Z1505,Z1505⟩,⟨Z2326,Z6450,Z2326,Z2326⟩,⟨Z3132,(R (R Z7096 u71 71) u83 83),Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5143,Z7753,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5850,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6634,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3335,(R Z7198 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z1140,Z5303,Z1140,Z1140⟩,⟨Z1948,(R Z6128 u71 71),Z1948,Z1948⟩,⟨(R u113 Z2725 113),(R (R Z6825 u68 68) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3639,(R Z7355 u75 75),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4773,(R Z7553 u119 119),(R u5 Z315 5)⟩,⟨Z1372,Z5543,Z1372,Z1372⟩,⟨Z2183,Z6342,Z2183,Z2183⟩,⟨Z2995,(R Z7018 u119 119),Z2995,Z2995⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5001,Z7646,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z5733,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3156,(R (R Z7114 u71 71) u119 119),Z3156,Z3156⟩⟩,⟨⟨Z990,Z5202,(R Z7808 u119 119),Z990⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z5960 u68 68) u71 71),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6670,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,Z7231,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z5348,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1972,(R Z6164 u71 71),Z1972,Z1972⟩,⟨Z2773,(R Z6868 u68 68),Z2773,Z2773⟩,⟨Z3715,(R Z7387 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z471,Z4843,(R Z7580 u83 83),Z471⟩,⟨(R u32 Z1425 32),Z5571,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z6384,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3035,(R Z7048 u71 71),Z3035,Z3035⟩⟩,⟨⟨Z704,Z5064,(R Z7674 u119 119),Z704⟩,⟨(R u96 Z1561 96),Z5767,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z6520 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3206,(R Z7136 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z1044,Z5239,(R Z7829 u119 119),Z1044⟩,⟨Z1818,(R Z6026 u68 68),Z1818,Z1818⟩,⟨(R u51 (R u49 Z2576 49) 51),(R (R Z6713 u68 68) u71 71),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3500,Z7277,Z3500,Z3500⟩⟩,⟨⟨(R u96 Z1242 96),Z5399,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6214,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,(R Z6895 u71 71),Z2795,Z2795⟩,⟨Z3829,(R Z7421 u83 83),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3872,(R Z7489 u83 83),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1327,Z5478,Z1327,Z1327⟩,⟨Z2110,(R Z6274 u75 75),Z2110,Z2110⟩,⟨(R u113 Z2928 113),(R Z6959 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4909,(R Z7611 u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨Z1483,Z5648,Z1483,Z1483⟩,⟨Z2292,(R Z6424 u83 83),Z2292,Z2292⟩,⟨Z3098,(R Z7080 u71 71),Z3098,Z3098⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5117,(R Z7714 u119 119),(R (R Z775 u71 71) u75 75)⟩,⟨Z1624,Z5816,Z1624,Z1624⟩,⟨(R u112 Z2433 112),Z6604,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7165 u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1122,Z5267,Z1122,Z1122⟩,⟨Z1911,Z6094,Z1911,Z1911⟩,⟨Z2673,(R (R Z6793 u68 68) u83 83),Z2673,Z2673⟩,⟨Z3613,(R (R Z7322 u75 75) u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4742,(R Z7518 u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨Z1351,Z5525,Z1351,Z1351⟩,⟨Z2166,Z6308,Z2166,Z2166⟩,⟨Z2978,Z6984,Z2978,Z2978⟩⟩,⟨⟨(R u5 Z626 5),Z4972,(R (R Z7628 u83 83) u119 119),(R u5 Z626 5)⟩,⟨Z1509,Z5697,Z1509,Z1509⟩,⟨Z2330,Z6462,Z2330,Z2330⟩,⟨Z3139,(R (R Z7101 u71 71) u83 83),Z3139,Z3139⟩⟩,⟨⟨Z924,Z5147,(R Z7759 u119 119),Z924⟩,⟨(R u96 Z1652 96),Z5863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6642,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3359,(R Z7211 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z1144,Z5308,Z1144,Z1144⟩,⟨Z1955,(R Z6138 u71 71),Z1955,Z1955⟩,⟨Z2748,(R Z6840 u68 68),Z2748,Z2748⟩,⟨Z3656,(R Z7370 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z354,Z4785,(R Z7563 u119 119),Z354⟩,⟨Z1378,Z5550,Z1378,Z1378⟩,⟨Z2187,(R Z6350 u83 83),Z2187,Z2187⟩,⟨(R u51 Z3004 51),Z7025,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5040,Z7660,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5743,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,Z6492,Z2346,Z2346⟩,⟨Z3165,(R Z7120 u71 71),Z3165,Z3165⟩⟩,⟨⟨Z999,Z5211,(R Z7814 u119 119),Z999⟩,⟨Z1752,(R (R Z5978 u68 68) u83 83),Z1752,Z1752⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6684,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3445,Z7240,Z3445,Z3445⟩⟩,⟨⟨(R u32 Z1210 32),Z5357,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,Z6178,Z1976,Z1976⟩,⟨Z2777,(R (R Z6879 u68 68) u119 119),Z2777,Z2777⟩,⟨Z3759,(R (R Z7394 u75 75) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4854,(R Z7585 u83 83),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5578,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6392,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3046 u115 115),(R (R Z7053 u71 71) u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z717,Z5068,Z7679,Z717⟩,⟨(R u32 Z1576 32),Z5785,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6528,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,(R (R Z7148 u71 71) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z1072,Z5247,Z7836,Z1072⟩,⟨(R Z1839 u35 35),Z6042,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6733 u68 68) u71 71),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3512,Z7282,Z3512,Z3512⟩⟩,⟨⟨Z1254,Z5412,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z6222,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z2805 51),(R Z6899 u71 71),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3842,(R Z7430 u119 119),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3876,(R Z7494 u83 83),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1335,Z5490,Z1335,Z1335⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6282 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z6964 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z590,Z4923,(R Z7615 u83 83),Z590⟩,⟨Z1490,Z5668,Z1490,Z1490⟩,⟨Z2307,(R (R Z6434 u83 83) u119 119),Z2307,Z2307⟩,⟨Z3105,(R Z7084 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5125,(R Z7723 u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5831,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),Z6608,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7170 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1127,Z5284,Z1127,Z1127⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6108 u71 71) u75 75),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2677 u115 115),(R (R Z6810 u68 68) u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3617,(R (R Z7329 u75 75) u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4749,Z7528,(R Z299 u66 66)⟩,⟨Z1356,Z5529,Z1356,Z1356⟩,⟨Z2171,Z6326,Z2171,Z2171⟩,⟨Z2985,Z6996,Z2985,Z2985⟩⟩,⟨⟨(R u5 Z633 5),Z4984,(R Z7632 u83 83),(R u5 Z633 5)⟩,⟨Z1513,Z5704,Z1513,Z1513⟩,⟨Z2334,Z6468,Z2334,Z2334⟩,⟨Z3146,(R (R Z7105 u71 71) u83 83),Z3146,Z3146⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5173,(R Z7765 u119 119),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6654,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,(R Z7219 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z1148,Z5325,Z1148,Z1148⟩,⟨Z1959,(R Z6148 u71 71),Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6846 u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3679,(R Z7374 u75 75),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z378,Z4797,(R Z7571 u83 83),Z378⟩,⟨Z1399,Z5561,Z1399,Z1399⟩,⟨Z2202,Z6364,Z2202,Z2202⟩,⟨(R u51 Z3008 51),(R Z7033 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z678,Z5056,Z7664,Z678⟩,⟨(R u96 Z1547 96),Z5748,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6504,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3179,(R (R Z7124 u71 71) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z1030,Z5224,Z7818,Z1030⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6006 u68 68),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2552 113),(R Z6694 u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7254,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1219 32),Z5368,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2004 99),Z6190,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2781,(R Z6886 u71 71),Z2781,Z2781⟩,⟨Z3763,(R Z7412 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z501,Z4869,(R Z7591 u83 83),Z501⟩,⟨(R u96 Z1446 96),Z5582,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6402 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3051 u115 115),(R (R Z7058 u71 71) u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z735,Z5072,(R Z7684 u119 119),Z735⟩,⟨(R u32 Z1581 32),Z5795,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6542,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,(R Z7152 u71 71),Z3234,Z3234⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5254,Z7841,(R (R Z1091 u69 69) u81 81)⟩,⟨(R u99 Z1847 99),Z6054,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u51 Z2634 51),(R (R Z6740 u68 68) u71 71),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3531,(R Z7289 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5427,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6238 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2862,Z6916,Z2862,Z2862⟩,⟨Z3849,(R Z7449 u119 119),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3862,Z7476,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5462,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2079,(R Z6252 u75 75),Z2079,Z2079⟩,⟨(R Z2888 u119 119),(R Z6933 u83 83),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4896,(R Z7596 u83 83),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),Z5597,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6410 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,(R (R Z7066 u71 71) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z740,Z5086,(R Z7693 u119 119),Z740⟩,⟨(R u96 Z1602 96),Z5809,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6552,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3256,(R Z7158 u71 71),Z3256,Z3256⟩⟩,⟨⟨Z1102,Z5260,(R Z7851 u119 119),Z1102⟩,⟨(R Z1870 u68 68),Z6076,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2646,(R (R Z6746 u68 68) u71 71),Z2646,Z2646⟩,⟨Z3559,(R Z7308 u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z261,Z3881,(R Z7499 u83 83),Z261⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2144,(R Z6292 u75 75),Z2144,Z2144⟩,⟨Z2958,(R Z6969 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u75 75),Z4933,(R Z7620 u83 83),(R Z614 u75 75)⟩,⟨Z1501,Z5683,Z1501,Z1501⟩,⟨Z2314,(R Z6444 u83 83),Z2314,Z2314⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7093 u71 71),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z5139,(R Z7744 u119 119),Z883⟩,⟨(R u96 Z1645 96),Z5837,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z6624,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3328,(R Z7182 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z1133,Z5298,Z1133,Z1133⟩,⟨Z1934,(R Z6122 u71 71),Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z6818 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,(R Z7340 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z309,Z4770,Z7544,Z309⟩,⟨Z1363,Z5538,Z1363,Z1363⟩,⟨Z2179,(R Z6336 u119 119),Z2179,Z2179⟩,⟨Z2991,Z7011,Z2991,Z2991⟩⟩,⟨⟨Z648,Z4996,Z7640,Z648⟩,⟨Z1518,Z5724,Z1518,Z1518⟩,⟨Z2339,(R Z6478 u119 119),Z2339,Z2339⟩,⟨Z3153,(R Z7111 u71 71),Z3153,Z3153⟩⟩,⟨⟨(R u51 Z954 51),Z5196,(R Z7804 u119 119),(R u51 Z954 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5951,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6664,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3420,(R Z7225 u83 83),Z3420,Z3420⟩⟩,⟨⟨Z1167,Z5339,Z1167,Z1167⟩,⟨Z1969,(R Z6158 u71 71),Z1969,Z1969⟩,⟨Z2769,(R (R Z6859 u68 68) u119 119),Z2769,Z2769⟩,⟨Z3704,(R Z7383 u75 75),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4839,(R Z7576 u83 83),(R (R Z404 u68 68) u71 71)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5568,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u99 Z2226 99),Z6378,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3029,(R Z7045 u71 71),Z3029,Z3029⟩⟩,⟨⟨Z697,Z5061,Z7670,Z697⟩,⟨(R u96 Z1558 96),Z5760,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),Z6514,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3189,(R (R Z7133 u71 71) u119 119),Z3189,Z3189⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5234,Z7824,(R (R Z1040 u68 68) u83 83)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z6018 u68 68),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2557 113),Z6708,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7270,Z3495,Z3495⟩⟩,⟨⟨(R u96 Z1236 96),Z5389,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6208,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2786,(R Z6891 u71 71),Z2786,Z2786⟩,⟨Z3826,(R Z7418 u83 83),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3868,(R Z7483 u119 119),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1315,Z5470,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6268 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),Z6945,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4903,(R (R Z7608 u83 83) u119 119),Z522⟩,⟨Z1479,Z5621,Z1479,Z1479⟩,⟨(R u112 Z2285 112),(R Z6419 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3087,(R Z7075 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5104,Z7709,(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1606 96),Z5813,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6564,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R Z7162 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z1114,Z5264,Z1114,Z1114⟩,⟨Z1899,(R Z6088 u119 119),Z1899,Z1899⟩,⟨Z2670,(R (R (R Z6775 u68 68) u75 75) u119 119),Z2670,Z2670⟩,⟨Z3566,(R Z7319 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z288,Z3886,(R Z7508 u119 119),Z288⟩,⟨Z1348,Z5520,Z1348,Z1348⟩,⟨Z2159,Z6302,Z2159,Z2159⟩,⟨(R (R Z2970 u50 50) u57 57),Z6975,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u5 Z620 5),Z4942,(R Z7624 u83 83),(R u5 Z620 5)⟩,⟨Z1506,Z5692,Z1506,Z1506⟩,⟨Z2327,Z6452,Z2327,Z2327⟩,⟨Z3133,(R (R Z7097 u71 71) u83 83),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5144,Z7754,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5855,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6636,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3337,(R Z7202 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z1141,Z5304,Z1141,Z1141⟩,⟨Z1951,(R Z6130 u71 71),Z1951,Z1951⟩,⟨(R u113 Z2726 113),(R Z6831 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3641,(R Z7356 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4776,(R Z7557 u119 119),(R u5 Z316 5)⟩,⟨Z1374,Z5544,Z1374,Z1374⟩,⟨Z2184,Z6344,Z2184,Z2184⟩,⟨Z2996,Z7022,Z2996,Z2996⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5007,(R Z7648 u119 119),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5736,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,Z6486,Z2343,Z2343⟩,⟨Z3157,(R Z7115 u71 71),Z3157,Z3157⟩⟩,⟨⟨Z991,Z5203,Z7809,Z991⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z5966 u68 68) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6672,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,Z7232,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1198 u71 71) u119 119),Z5349,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1973,(R Z6166 u71 71),Z1973,Z1973⟩,⟨Z2774,(R (R Z6870 u68 68) u119 119),Z2774,Z2774⟩,⟨Z3735,(R Z7389 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z472,Z4846,(R Z7581 u83 83),Z472⟩,⟨(R u32 Z1426 32),Z5574,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R Z6386 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,(R (R Z7049 u71 71) u119 119),Z3037,Z3037⟩⟩,⟨⟨Z706,Z5065,Z7675,Z706⟩,⟨(R u32 Z1573 32),Z5770,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6522,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R Z7145 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u5 Z1050 5),Z5240,Z7831,(R u5 Z1050 5)⟩,⟨Z1831,(R Z6030 u71 71),Z1831,Z1831⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6723 u68 68),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3505,Z7278,Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1244 96),Z5401,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6216,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,(R Z6896 u71 71),Z2796,Z2796⟩,⟨Z3830,(R Z7422 u83 83),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3873,(R Z7490 u83 83),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1329,Z5480,Z1329,Z1329⟩,⟨Z2112,(R Z6276 u75 75),Z2112,Z2112⟩,⟨(R u113 Z2930 113),(R Z6960 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z4910,(R Z7612 u83 83),Z565⟩,⟨Z1484,Z5658,Z1484,Z1484⟩,⟨Z2295,(R Z6426 u83 83),Z2295,Z2295⟩,⟨Z3101,(R Z7081 u71 71),Z3101,Z3101⟩⟩,⟨⟨Z777,Z5120,Z7718,Z777⟩,⟨(R u32 Z1627 32),Z5819,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2434 112),Z6605,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7167 u71 71) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1124,Z5272,Z1124,Z1124⟩,⟨(R Z1918 u97 97),Z6096,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2674,(R (R Z6802 u68 68) u119 119),Z2674,Z2674⟩,⟨Z3614,(R (R Z7324 u75 75) u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4743,Z7523,(R (R Z295 u66 66) u69 69)⟩,⟨Z1353,Z5526,Z1353,Z1353⟩,⟨Z2167,Z6310,Z2167,Z2167⟩,⟨Z2982,(R Z6988 u119 119),Z2982,Z2982⟩⟩,⟨⟨(R u5 Z627 5),Z4973,(R (R Z7629 u83 83) u119 119),(R u5 Z627 5)⟩,⟨Z1510,Z5700,Z1510,Z1510⟩,⟨Z2331,Z6463,Z2331,Z2331⟩,⟨Z3140,(R (R Z7102 u71 71) u83 83),Z3140,Z3140⟩⟩,⟨⟨Z927,Z5152,Z7760,Z927⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6644,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,Z7212,Z3393,Z3393⟩⟩,⟨⟨Z1145,Z5309,Z1145,Z1145⟩,⟨Z1956,(R Z6139 u71 71),Z1956,Z1956⟩,⟨Z2749,(R Z6842 u68 68),Z2749,Z2749⟩,⟨Z3660,(R Z7371 u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z366,Z4787,(R Z7567 u83 83),Z366⟩,⟨Z1380,Z5551,Z1380,Z1380⟩,⟨Z2188,(R Z6352 u83 83),Z2188,Z2188⟩,⟨Z3005,(R Z7027 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z671,Z5043,Z7661,Z671⟩,⟨(R u32 Z1534 32),Z5744,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨Z3167,(R Z7121 u71 71),Z3167,Z3167⟩⟩,⟨⟨Z1005,Z5217,Z7815,Z1005⟩,⟨Z1755,(R (R Z5980 u68 68) u83 83),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6686,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R Z7244 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1215 32),Z5359,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨Z2778,(R (R Z6880 u68 68) u119 119),Z2778,Z2778⟩,⟨Z3760,(R Z7398 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4859,(R Z7586 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5579,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6394,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3047 u115 115),(R (R Z7054 u71 71) u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z720,Z5069,Z7680,Z720⟩,⟨(R u32 Z1578 32),Z5787,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z6530,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3222,(R Z7149 u71 71),Z3222,Z3222⟩⟩,⟨⟨Z1077,Z5250,(R Z7837 u119 119),Z1077⟩,⟨Z1844,Z6046,Z1844,Z1844⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3515,(R Z7283 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z1255,Z5414,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z6224,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2807,(R Z6904 u83 83),Z2807,Z2807⟩,⟨Z3845,Z7432,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3877,(R Z7495 u83 83),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1336,Z5491,Z1336,Z1336⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6284 u75 75),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2937 113),(R Z6965 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z591,Z4924,(R Z7616 u83 83),Z591⟩,⟨Z1497,Z5669,Z1497,Z1497⟩,⟨Z2308,(R (R Z6436 u83 83) u119 119),Z2308,Z2308⟩,⟨Z3108,(R Z7087 u71 71),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,Z7724,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5832,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),Z6612,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7171 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1128,Z5286,Z1128,Z1128⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6110 u71 71),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2678 u115 115),(R (R Z6812 u68 68) u83 83),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3618,(R (R Z7330 u75 75) u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4751,Z7530,(R u5 Z302 5)⟩,⟨Z1357,Z5530,Z1357,Z1357⟩,⟨Z2172,Z6328,Z2172,Z2172⟩,⟨Z2987,(R Z6997 u119 119),Z2987,Z2987⟩⟩,⟨⟨Z634,Z4985,Z7633,Z634⟩,⟨Z1514,Z5706,Z1514,Z1514⟩,⟨Z2335,Z6470,Z2335,Z2335⟩,⟨Z3147,(R (R Z7106 u71 71) u83 83),Z3147,Z3147⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5183,Z7797,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5879,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6656,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7220 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z1149,Z5330,Z1149,Z1149⟩,⟨Z1960,(R Z6152 u71 71),Z1960,Z1960⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6847 u68 68),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3697,(R Z7375 u75 75),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z379,Z4814,(R Z7572 u83 83),Z379⟩,⟨(R (R Z1407 u75 75) u83 83),Z5563,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2205,Z6370,Z2205,Z2205⟩,⟨Z3009,Z7035,Z3009,Z3009⟩⟩,⟨⟨Z679,Z5057,Z7665,Z679⟩,⟨(R u96 Z1548 96),Z5750,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6506,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3180,(R Z7125 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5227,(R Z7819 u119 119),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6008 u68 68),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),(R Z6696 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7265,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1221 32),Z5374,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2014 99),Z6194,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2782,(R Z6887 u71 71),Z2782,Z2782⟩,⟨Z3764,(R Z7413 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z504,Z4875,(R Z7592 u83 83),Z504⟩,⟨(R u96 Z1450 96),Z5583,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6403 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3052,(R (R Z7060 u71 71) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z736,Z5075,Z7685,Z736⟩,⟨(R u32 Z1582 32),Z5798,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6544,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3235,(R Z7153 u71 71),Z3235,Z3235⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5255,(R Z7843 u119 119),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u99 Z1850 99),Z6058,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u51 Z2635 51),(R (R Z6741 u68 68) u71 71),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3533,(R (R Z7294 u75 75) u83 83),Z3533,Z3533⟩⟩,⟨⟨Z1281,Z5430,Z1281,Z1281⟩,⟨(R u112 Z2071 112),(R (R Z6242 u75 75) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R (R Z6919 u75 75) u83 83),Z2864,Z2864⟩,⟨Z3854,(R Z7464 u119 119),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34549 ok34549)
