import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s16324 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 675614719083724808) (lf 1171593) (lf 1171593)) (lf 103366442524820) (lf 121510733439131) (lf 3244331)) (node (node (lf 7674638256168252850316) (lf 82471559774230) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325111) (lf 15906676901) (lf 3375485)) (node (node (lf 8117288054694580748428) (lf 1071972167417741362) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8560262138234951729288) (lf 140203907735759) (lf 8043681221830785957916)) (node (lf 102266259734699) (lf 5436416017) (lf 68727732084845) (lf 88519813251080))) (node (node (node (lf 10268844169) (lf 74774978920456) (lf 10268844169) (lf 10268844169)) (lf 12416639145) (lf 16980353243) (lf 3195205)) (node (node (lf 47832447000599) (lf 1071941381091901466) (lf 47832447000599) (lf 47832447000599)) (lf 466993) (lf 128108608430249) (lf 8043492064049366286352)) (node (node (lf 8191210140627843104910) (lf 945863682075279428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100344827939109294114897932) (lf 111225898279994892218925104) (lf 6863008537417445982238)) (node (lf 130303739125901) (lf 14631469267) (lf 115457138711704186097745982) (lf 765700456868823054))) (node (node (node (lf 42334217707533) (lf 693632411296284686) (lf 42334217707533) (lf 42334217707533)) (lf 67623924883483) (lf 17114587355) (lf 3539287)) (node (node (lf 119307280490633) (lf 882796790993535014) (lf 119307280490633) (lf 119307280490633)) (lf 178126521466949) (lf 16040943787) (lf 6715326497336932417564)) (node (node (lf 125906229502117) (lf 129750560309356) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898132676) (lf 679987) (lf 8043744273325080887326)) (node (lf 131403384971431) (lf 990910679573102740) (lf 3547567) (lf 90170758414372))) (node (node (node (lf 11745239183) (lf 882783600478027790) (lf 11745239183) (lf 11745239183)) (lf 12685107381) (lf 1826977) (lf 3285391)) (node (node (lf 981886983952629915) (lf 882798993640816682) (lf 981886983952629915) (lf 981886983952629915)) (lf 40136939708425) (lf 139104127590573) (lf 6715398554930970476572)) (node (lf 89464347826477860678565896) (lf 122609439695047) (lf 1144050110474928310) (lf 8043699252721969889338)) (node (lf 16174686383) (lf 5973286937) (lf 3440925) (lf 115459526115378)))) (node (node (node (node (lf 1237135) (lf 8560027915313891016712) (lf 1237135) (lf 1237135)) (lf 65424633258023) (lf 120410684874907) (lf 3522861)) (node (node (lf 29139004497941) (lf 1107967979893473302) (lf 29139004497941) (lf 29139004497941)) (lf 12819292335) (lf 15638257863) (lf 3473789)) (node (node (lf 17044242358287) (lf 127551536955442) (lf 17044242358287) (lf 17044242358287)) (lf 5302231115) (lf 140203773485231) (lf 8855419025868775440412)) (node (lf 1417261) (lf 16174948559) (lf 68727732019261) (lf 88519813791752))) (node (node (node (lf 221197) (lf 693631311784656908) (lf 221197) (lf 221197)) (lf 12416622745) (lf 14832738461) (lf 3162439)) (node (node (lf 14429659287) (lf 909811794909413402) (lf 14429659287) (lf 14429659287)) (lf 1564849) (lf 136905372803241) (lf 6862891440528599253016)) (node (node (lf 270361) (lf 945864781184254022) (lf 270361) (lf 270361)) (lf 121509793849541) (lf 9445818464107210014896) (lf 7600896314765679738910)) (node (lf 130303739076749) (lf 46734814781461) (lf 1056895) (lf 88520752775190))) (node (node (node (lf 112160656195725) (lf 6272640660667535507470) (lf 112160656195725) (lf 112160656195725)) (lf 104466222637210) (lf 17114587343) (lf 3440993)) (node (node (lf 1269787) (lf 91267250143270) (lf 1269787) (lf 1269787)) (lf 125358017413317) (lf 68727060930605) (lf 7600770212876601507868)) (node (lf 125356406571173) (lf 1695823) (lf 68727329169461) (lf 9371927861033094037534)) (node (lf 7010555477762724118670) (lf 119311441748167) (lf 3457297) (lf 1071946882073083940))) (node (node (node (lf 13892837519) (lf 81371645493268) (lf 13892837519) (lf 13892837519)) (lf 12685058221) (lf 1777873) (lf 3506545)) (node (node (lf 33537051025429) (lf 909834881834975282) (lf 33537051025429) (lf 33537051025429)) (lf 114912455614661) (lf 8855504637150434525356) (lf 8043591149838238384156)) (node (lf 128105521160357) (lf 122609439694991) (lf 113643749955258445145505848) (lf 8855419042361449857082)) (node (lf 11879653521) (lf 16711885015) (lf 3195173) (lf 909835987185123398)))) (node (node (node (node (lf 1630359) (lf 945830694041829384) (lf 1630359) (lf 1630359)) (lf 855785096552431766) (lf 8389369947) (lf 3375425)) (node (node (lf 117110136316053) (lf 747682203894595610) (lf 117110136316053) (lf 117110136316053)) (lf 17114325167) (lf 16040911015) (lf 3383707)) (node (node (lf 52228882915343) (lf 1108016358136594482) (lf 52228882915343) (lf 52228882915343)) (lf 119860593524939) (lf 8855513644349823500462) (lf 6862945487022662680606)) (node (lf 97318390292645) (lf 14027432081) (lf 114852675792886373586534460) (lf 765700456734605324))) (node (node (node (lf 352271) (lf 765688910654554124) (lf 352271) (lf 352271)) (lf 16711622809) (lf 6376087583) (lf 3342663)) (node (node (lf 1253401) (lf 909817289648783396) (lf 1253401) (lf 1253401)) (lf 1548449) (lf 8855486620552901755048) (lf 8043492068447412797464)) (node (node (lf 1319065) (lf 1107996566927343690) (lf 1319065) (lf 1319065)) (lf 121509793849485) (lf 974965) (lf 8855274911780210950174)) (node (lf 8707709976289488437388) (lf 119311307530389) (lf 2105599) (lf 765700457674129434))) (node (node (node (lf 1171471) (lf 765690005334343694) (lf 1171471) (lf 1171471)) (lf 4094124077) (lf 778329) (lf 3539297)) (node (node (lf 3959676955) (lf 882796794617561126) (lf 3959676955) (lf 3959676955)) (lf 179225630408775) (lf 132507057873069) (lf 8855148809891132719132)) (node (lf 161631833538599) (lf 61028197523471) (lf 140204444672215) (lf 7600959373956556062766)) (node (lf 8781505959233624260750) (lf 135804653068499) (lf 3277079) (lf 891803996489564198))) (node (node (node (lf 82208726765350394861289480) (lf 1062930883705405460) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228341815) (lf 1892581) (lf 3408249)) (node (node (lf 85837127663781805736280076) (lf 945864778902454322) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 128107668906183) (lf 1957999) (lf 7527109337371195686940)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 9445854497302006923448) (lf 8855365006862502707272)) (node (lf 1378133375436881971) (lf 14564368537) (lf 3162407) (lf 115459526393938)))) (node (node (node (node (lf 22541666230281) (lf 909801899707416584) (lf 22541666230281) (lf 22541666230281)) (lf 3825541145) (lf 6241755165) (lf 3506497)) (node (node (lf 116560313385109) (lf 882790193923768346) (lf 116560313385109) (lf 116560313385109)) (lf 516145) (lf 1908841) (lf 5829873768000938803216)) (node (node (lf 105014032031887) (lf 135248118464562) (lf 105014032031887) (lf 105014032031887)) (lf 1679437) (lf 1974385) (lf 6862972508620426952734)) (node (lf 95119232770189) (lf 120410953392339) (lf 69827243663423) (lf 1157540562351046668))) (node (node (node (lf 614443) (lf 909804098730672140) (lf 614443) (lf 614443)) (lf 67624193450011) (lf 6375989279) (lf 3490125)) (node (node (lf 84628054252200188107194376) (lf 90168141709348) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9445588753034933305504) (lf 16040960235) (lf 6198817663272125448220)) (node (node (lf 160532187643941) (lf 1044950570056351826) (lf 160532187643941) (lf 160532187643941)) (lf 130306960629957) (lf 1007735) (lf 8043681222930297585694)) (node (lf 61026049777679) (lf 119311307415701) (lf 3350935) (lf 945844442769276954))) (node (node (node (lf 3154370575) (lf 1071934784022134798) (lf 3154370575) (lf 3154370575)) (lf 8389107765) (lf 106390194915959185433296928) (lf 3244397)) (node (node (lf 120409073885339) (lf 891806189405749290) (lf 120409073885339) (lf 120409073885339)) (lf 13893181639) (lf 132507057823917) (lf 8043537106642709839900)) (node (lf 57727112241189) (lf 131405666967755) (lf 1144050661371723990) (lf 8043618185729653817398)) (node (lf 7583703057) (lf 135804116164759) (lf 3473689) (lf 93469293838378))) (node (node (node (lf 79724190736521) (lf 747680009703178262) (lf 79724190736521) (lf 79724190736521)) (lf 4228309023) (lf 15906709733) (lf 3506553)) (node (node (lf 121506572230805) (lf 111058459639858) (lf 121506572230805) (lf 121506572230805)) (lf 128106595131529) (lf 69826438094895) (lf 8855274910680699322396)) (node (lf 1400875) (lf 8781650092566125265038) (lf 69827377979451) (lf 88520216551438)) (node (lf 64324987297813) (lf 52232909840411) (lf 3326247) (lf 129753177604204))))) (node (node (node (node (node (lf 1237129) (lf 693629112761401352) (lf 1237129) (lf 1237129)) (lf 846777897163456660) (lf 121510733373595) (lf 3391789)) (node (node (lf 7674638256168252850312) (lf 909809596288811030) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325103) (lf 15369543845) (lf 3391869)) (node (node (lf 8117414157133615939732) (lf 115456506216498) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8560262142083443769480) (lf 140203907735727) (lf 8043699236229295472668)) (node (lf 128654538801323) (lf 7583965201) (lf 68727732084829) (lf 882794046778015752))) (node (node (node (lf 11342585993) (lf 6272532573176966791180) (lf 11342585993) (lf 11342585993)) (lf 12416639129) (lf 14832853149) (lf 3227973)) (node (node (lf 47832447049751) (lf 84670180376602) (lf 47832447049751) (lf 47832447049751)) (lf 96718788214909369626001440) (lf 132506789388489) (lf 8043618164838932889616)) (node (node (lf 8191210140627843072142) (lf 1062957271984472132) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912724082885) (lf 132507192107241) (lf 8043600158137004769310)) (node (lf 97318390243469) (lf 14631485651) (lf 1153061708849987774) (lf 88520215904270))) (node (node (node (lf 112711552868493) (lf 693632415725469710) (lf 112711552868493) (lf 112711552868493)) (lf 103916399583387) (lf 14967070879) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 891803990382493734) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 117111747322053) (lf 15772246187) (lf 6862900449926877265948)) (node (node (lf 98967590600869) (lf 130850071937134) (lf 98967590600869) (lf 98967590600869)) (lf 8707800064226900869260) (lf 8389599349) (lf 8855419026968287068190)) (node (lf 105015105904783) (lf 1761367) (lf 3293449) (lf 882795697723179044))) (node (node (node (lf 13892722831) (lf 909805197839646734) (lf 13892722831) (lf 13892722831)) (lf 12685107373) (lf 1810649) (lf 3408241)) (node (node (lf 119859250954395) (lf 909820591002435626) (lf 119859250954395) (lf 119859250954395)) (lf 57729259986953) (lf 139104127393965) (lf 6862972507520915324956)) (node (lf 97318121808009) (lf 131405532717255) (lf 66528440393833) (lf 8043708259921224646714)) (node (lf 11879686313) (lf 8120901657) (lf 3473693) (lf 17247928370)))) (node (node (node (node (lf 1368207) (lf 747672308289945608) (lf 1368207) (lf 1368207)) (lf 65424633159703) (lf 999920078253801626) (lf 3195187)) (node (node (lf 46731190542357) (lf 738675004639838234) (lf 46731190542357) (lf 46731190542357)) (lf 12819292319) (lf 15638257831) (lf 3506557)) (node (node (lf 34636696870935) (lf 129750157590578) (lf 34636696870935) (lf 34636696870935)) (lf 1486237360290627659) (lf 140203773452495) (lf 9150566931048665137180)) (node (lf 59926403964965) (lf 14027448465) (lf 68727329366109) (lf 1107974028146950152))) (node (node (node (lf 352269) (lf 693631316616495116) (lf 352269) (lf 352269)) (lf 16711622837) (lf 6376087639) (lf 3211591)) (node (node (lf 12282224791) (lf 1062934182642941978) (lf 12282224791) (lf 12282224791)) (lf 1564833) (lf 132506789159081) (lf 8043483061248158040088)) (node (node (lf 270353) (lf 108859839381574) (lf 270353) (lf 270353)) (lf 130305886871749) (lf 9445818464107209818288) (lf 7822257243650597011486)) (node (lf 130304812884109) (lf 64327135158293) (lf 1056893) (lf 1062938032812687382))) (node (node (node (lf 112161729937549) (lf 747675606824828942) (lf 112161729937549) (lf 112161729937549)) (lf 103366643761306) (lf 14966972575) (lf 3473761)) (node (node (lf 32437673631771) (lf 1107976775717503014) (lf 32437673631771) (lf 32437673631771)) (lf 125358554284229) (lf 68726792233005) (lf 7822131141761518780444)) (node (lf 1368103) (lf 61028197556295) (lf 2023543) (lf 8043618178033072422952)) (node (lf 8781505959783715651750) (lf 135804250415315) (lf 3490065) (lf 90170759004196))) (node (node (node (lf 13892968591) (lf 81372048146452) (lf 13892968591) (lf 13892968591)) (lf 12685058205) (lf 1777825) (lf 3539313)) (node (node (lf 51129237069845) (lf 107759924707378) (lf 51129237069845) (lf 51129237069845)) (lf 119310502125765) (lf 9298240007368015970476) (lf 6863008536317934354460)) (node (lf 128104447385737) (lf 131405532717199) (lf 113643749955257345633878072) (lf 9150566947541339553850)) (node (lf 16174686377) (lf 14564384921) (lf 3227941) (lf 1044946175029739594)))) (node (node (node (node (lf 1630375) (lf 1044909887320375304) (lf 1630375) (lf 1630375)) (lf 3825655833) (lf 6241869853) (lf 3408193)) (node (node (lf 117110136348821) (lf 747682208726433818) (lf 117110136348821) (lf 117110136348821)) (lf 17114325151) (lf 16577781959) (lf 3441023)) (node (node (lf 52231030431771) (lf 130850071887922) (lf 52231030431771) (lf 52231030431771)) (lf 128656686547147) (lf 9372026984762365821102) (lf 8043537107742221467678)) (node (lf 97318390292621) (lf 14027399313) (lf 140754468700348) (lf 88520081686540))) (node (node (node (lf 614415) (lf 882782497342373900) (lf 614415) (lf 614415)) (lf 1531963) (lf 8523604055) (lf 3424585)) (node (node (lf 13745439023113) (lf 90167738515492) (lf 13745439023113) (lf 13745439023113)) (lf 1515697) (lf 9150634525732254580904) (lf 7379454317788934766616)) (node (node (lf 1319057) (lf 111058862637130) (lf 1319057) (lf 1319057)) (lf 130305886871693) (lf 1007733) (lf 9150422816960100646942)) (node (lf 1433647) (lf 121510330785989) (lf 2105597) (lf 88521021210650))) (node (node (node (lf 25840603766799) (lf 7453250295785603809294) (lf 25840603766799) (lf 25840603766799)) (lf 4094124061) (lf 778321) (lf 3309929)) (node (node (lf 6107160603) (lf 909818392381833254) (lf 6107160603) (lf 6107160603)) (lf 179226167279687) (lf 139104127639757) (lf 9297870667660967264284)) (node (lf 100617059377319) (lf 61029271330831) (lf 140204444672183) (lf 8855337970971087274030)) (node (lf 3288719377) (lf 122609976631447) (lf 3326231) (lf 91270270631974))) (node (node (node (lf 82209907429036952849072140) (lf 81372048687124) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228341807) (lf 1925349) (lf 3424633)) (node (node (lf 85837127663781805736230924) (lf 108859436351538) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 128107132035269) (lf 69826572574799) (lf 7600896313666168111132)) (node (lf 8560118005452542083208) (lf 8191291231262545068174) (lf 1153058409375531192) (lf 9371873840927309676616)) (node (lf 1482805) (lf 16711884953) (lf 3211559) (lf 115459526443090)))) (node (node (node (node (lf 40133852274697) (lf 8707809033486695284744) (lf 40133852274697) (lf 40133852274697)) (lf 8120639529) (lf 8389369885) (lf 3522881)) (node (node (lf 116560313417877) (lf 891797393312727066) (lf 116560313417877) (lf 116560313417877)) (lf 1056831) (lf 66528037642313) (lf 6862891436130552741904)) (node (node (lf 122606218076303) (lf 909834885056249924) (lf 122606218076303) (lf 122606218076303)) (lf 59928551710789) (lf 62129856946281) (lf 8043564129339985739806)) (node (lf 130303739125925) (lf 119861130461395) (lf 115457138711704186634747998) (lf 88520082227212))) (node (node (node (lf 1155085) (lf 1071933684913651724) (lf 1155085) (lf 1155085)) (lf 32439015923739) (lf 8523603999) (lf 3359055)) (node (node (lf 84122774184073) (lf 1107975676474867748) (lf 84122774184073) (lf 84122774184073)) (lf 1613893) (lf 15906726091) (lf 6346391615862070296604)) (node (node (lf 160532187676709) (lf 1062964968565866578) (lf 160532187676709) (lf 160532187676709)) (lf 121509793800333) (lf 974899) (lf 8043699237328807100446)) (node (lf 97318524510351) (lf 121510330671253) (lf 3449251) (lf 1062938033081122842))) (node (node (node (lf 5301854223) (lf 78073110609934) (lf 5301854223) (lf 5301854223)) (lf 4094009373) (lf 1827037) (lf 3309933)) (node (node (lf 120409073901723) (lf 909820588183666730) (lf 120409073901723) (lf 120409073901723)) (lf 1035945575865450695) (lf 139104396091597) (lf 6862963500321660567580)) (node (lf 57727112241161) (lf 114912858300559) (lf 1144050661371723958) (lf 7600959380553625829434)) (node (lf 11879702701) (lf 9076798002144061472918) (lf 3490073) (lf 93469293887530))) (node (node (node (lf 114908697059469) (lf 909809593067388950) (lf 114908697059469) (lf 114908697059469)) (lf 4228243487) (lf 15638241477) (lf 3539321)) (node (node (lf 121506572230797) (lf 1107996566926999602) (lf 121506572230797) (lf 121506572230797)) (lf 8560262142083443769540) (lf 1648379043718479918) (lf 9150422815860589019164)) (node (lf 1342104577880981547) (lf 8781650092016033906830) (lf 8389615675) (lf 10805583988)) (node (lf 101716973625493) (lf 67626341195803) (lf 3424553) (lf 130852689231982))))) (node (node (node (node (node (lf 1368201) (lf 693629117593239560) (lf 1368201) (lf 1368201)) (lf 1499191) (lf 122610245066955) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 945838392905187350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325087) (lf 16040927463) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 115456908869682) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8560262142083443753096) (lf 132507191861423) (lf 8043708243428550230044)) (node (lf 128655344107691) (lf 14027448525) (lf 68727732084797) (lf 891801246032773128))) (node (node (node (lf 900812294652559497) (lf 7453124193896525578252) (lf 900812294652559497) (lf 900812294652559497)) (lf 16711622839) (lf 14832804045) (lf 3293509)) (node (node (lf 1252047979033116695) (lf 1107970178647736346) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1564861) (lf 128108474212521) (lf 8043681215233716191248)) (node (node (lf 1318945) (lf 1062957272387125316) (lf 1318945) (lf 1318945)) (lf 130306155323595) (lf 132507057856689) (lf 7379535385880762466334)) (node (lf 130304007577741) (lf 1744981) (lf 1153061708313116862) (lf 945844441963970574))) (node (node (node (lf 112711552966797) (lf 693632416128122894) (lf 112711552966797) (lf 112711552966797)) (lf 105015911211163) (lf 14967038159) (lf 3375457)) (node (node (lf 7969714099905612644488) (lf 909818389160411174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1026937276964864197) (lf 1941613) (lf 7379409283991684235292)) (node (node (lf 125355869667493) (lf 1108016358405095534) (lf 125355869667493) (lf 125355869667493)) (lf 8707854107422429315212) (lf 68727597867093) (lf 9150566932148176764958)) (node (lf 131404458746027) (lf 47834326425623) (lf 3326217) (lf 891802896977936420))) (node (node (node (lf 113811198713999) (lf 78073513803790) (lf 113811198713999) (lf 113811198713999)) (lf 12685107357) (lf 1810641) (lf 3457393)) (node (node (lf 119859250970779) (lf 93466676592682) (lf 119859250970779) (lf 119859250970779)) (lf 57729259970569) (lf 9298240007368016167116) (lf 8043564128240474112028)) (node (lf 128104984289445) (lf 113813078204559) (lf 66528306077753) (lf 8043735281518988918842)) (node (lf 11879686289) (lf 14564384981) (lf 3490077) (lf 10805526578)))) (node (node (node (node (lf 1630351) (lf 747672312719130632) (lf 1630351) (lf 1630351)) (lf 93696104730989123407855638) (lf 6241869909) (lf 3359031)) (node (node (lf 1243039680132481045) (lf 738675009069023258) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 17114325175) (lf 16577847527) (lf 3539325)) (node (node (lf 52228882915351) (lf 129750560243762) (lf 52228882915351) (lf 52228882915351)) (lf 120410416455883) (lf 140203773255855) (lf 9298140883638609985564)) (node (lf 90673421238059478307651596) (lf 14027432137) (lf 114852675792889672658288700) (lf 88519813840904))) (node (node (node (lf 614413) (lf 765688905822715916) (lf 614413) (lf 614413)) (lf 12416524441) (lf 6376087631) (lf 3227975)) (node (node (lf 14429708439) (lf 1107970178648277018) (lf 14429708439) (lf 14429708439)) (lf 1548473) (lf 136904835670185) (lf 6198817661073102192664)) (node (node (lf 1319071) (lf 1044946172412493898) (lf 1319071) (lf 1319071)) (lf 112713566560397) (lf 9445818464106941382832) (lf 7896044219945569435678)) (node (lf 8707709976289488486564) (lf 64327135043605) (lf 1056889) (lf 88520753315862))) (node (node (node (lf 112161730035853) (lf 747675611254013966) (lf 112161730035853) (lf 112161730035853)) (lf 104466155389082) (lf 17114587295) (lf 3490145)) (node (node (lf 50029859676187) (lf 91267652796454) (lf 50029859676187) (lf 50029859676187)) (lf 125358554316997) (lf 1639371844329504812) (lf 7895918118056491204636)) (node (lf 161631296618535) (lf 52232104534031) (lf 8523817079) (lf 8043618180232095678508)) (node (lf 8781442908838841073806) (lf 119311441748119) (lf 3522833) (lf 91270270042150))) (node (node (node (lf 927837191354318991) (lf 8707745989688981749780) (lf 927837191354318991) (lf 927837191354318991)) (lf 12684992669) (lf 1712289) (lf 3252619)) (node (node (lf 33537051025421) (lf 1107993268392067122) (lf 33537051025421) (lf 33537051025421)) (lf 128106595147973) (lf 9298226494919463764140) (lf 8043600157037493141532)) (node (lf 6789194545579406164104) (lf 131406606491847) (lf 136905775456473) (lf 9298140900131284402234)) (node (lf 16174686353) (lf 14564368585) (lf 3309861) (lf 111061479882826)))) (node (node (node (node (lf 891803995751956616) (lf 74774575726600) (lf 891803995751956616) (lf 891803995751956616)) (lf 3825639449) (lf 6241820701) (lf 3440961)) (node (node (lf 98966516727957) (lf 765696606833295386) (lf 98966516727957) (lf 98966516727957)) (lf 516157) (lf 16577781927) (lf 3506559)) (node (node (lf 105014032031895) (lf 135247850012722) (lf 105014032031895) (lf 105014032031895)) (lf 128657491853515) (lf 9372026984762097385646) (lf 6862963501421172195358)) (node (lf 130304007577771) (lf 16174948497) (lf 1153060608667254972) (lf 909815644810723340))) (node (node (node (lf 352283) (lf 76973598982156) (lf 352283) (lf 352283)) (lf 67624059232283) (lf 6376054815) (lf 3293515)) (node (node (lf 84628054252200188107210772) (lf 90168141168676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515681) (lf 9150666052579047833768) (lf 7527028270378879615000)) (node (node (lf 1351717) (lf 1107996567195795530) (lf 1351717) (lf 1351717)) (lf 114912724033677) (lf 958547) (lf 9297996769550045495326)) (node (lf 25841409253391) (lf 121510330785941) (lf 2105593) (lf 882794047985975322))) (node (node (node (lf 43432789811215) (lf 765690010166181902) (lf 43432789811215) (lf 43432789811215)) (lf 8389107771) (lf 761937) (lf 3342697)) (node (node (lf 50031738740763) (lf 1071947978564812838) (lf 50031738740763) (lf 50031738740763)) (lf 179226167328839) (lf 139104127639725) (lf 9371657643955939688476)) (node (lf 1384489) (lf 100949364644900102929432590) (lf 136905775308983) (lf 9371846805035894243374)) (node (lf 3288702993) (lf 135804116164807) (lf 3408153) (lf 909820594022334506))) (node (node (node (lf 82209907429036952849072136) (lf 693636813771980822) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228341791) (lf 1925351) (lf 3449251)) (node (node (lf 86322065875085) (lf 108859839004722) (lf 86322065875085) (lf 86322065875085)) (lf 114912455598217) (lf 69826572574767) (lf 7896044218846057807900)) (node (lf 8560118009301034123400) (lf 8781587041621250719886) (lf 8523849851) (lf 9372026963314640552008)) (node (lf 29140480991253) (lf 1794139) (lf 3260711) (lf 127554154348648)))) (node (node (node (node (lf 40134926082057) (lf 945830696323792904) (lf 40134926082057) (lf 40134926082057)) (lf 8120639513) (lf 14832853205) (lf 3547567)) (node (node (lf 1237015) (lf 909811792090644506) (lf 1237015) (lf 1237015)) (lf 499769) (lf 66528037642281) (lf 8043483056850111528976)) (node (node (lf 7010483411371519295630) (lf 8707809066472044118084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 59928551661581) (lf 111225898279995991998988336) (lf 6862999530218191224862)) (node (lf 103915460059277) (lf 119861130461395) (lf 115457138711704186634747966) (lf 88520082276364))) (node (node (node (lf 24740957921293) (lf 76974002176012) (lf 24740957921293) (lf 24740957921293)) (lf 67623924949035) (lf 14967070935) (lf 3359063)) (node (node (lf 101715094462613) (lf 765703199473877030) (lf 101715094462613) (lf 101715094462613)) (lf 178125984563269) (lf 15906726059) (lf 6420178592157042720796)) (node (node (lf 99517413531813) (lf 115456909148242) (lf 99517413531813) (lf 99517413531813)) (lf 130305886822541) (lf 1007699) (lf 8043708244528061857822)) (node (lf 131403519221931) (lf 8117540287063797563540) (lf 3482023) (lf 88521021751322))) (node (node (node (lf 5301985295) (lf 1107963581577969678) (lf 5301985295) (lf 5301985295)) (lf 8389107757) (lf 1827033) (lf 3211631)) (node (node (lf 102265185861787) (lf 93466273398826) (lf 102265185861787) (lf 102265185861787)) (lf 1646665) (lf 139104396091565) (lf 8043555121041219354652)) (node (lf 57727112224777) (lf 131405666967751) (lf 1144050661371592886) (lf 8043681238323460374586)) (node (lf 11879702697) (lf 5973401625) (lf 3522841) (lf 108862456250418))) (node (node (node (lf 114908697043081) (lf 1071939182068645910) (lf 114908697043081) (lf 114908697043081)) (lf 8523341871) (lf 15638241445) (lf 3187075)) (node (node (lf 103914386137229) (lf 111058862293042) (lf 103914386137229) (lf 103914386137229)) (lf 7969930299079227113608) (lf 132507192090831) (lf 9297996768450533867548)) (node (lf 102816082665643) (lf 5436465169) (lf 68727731871803) (lf 725156514947497992)) (node (lf 103915996881045) (lf 67626072694811) (lf 3457321) (lf 17247977588))))) (node (node (node (node (node (lf 1630345) (lf 6125057697579801018376) (lf 1630345) (lf 1630345)) (lf 30239992635415) (lf 122610245066907) (lf 3506477)) (node (node (lf 1220629) (lf 82471560314902) (lf 1220629) (lf 1220629)) (lf 17114325179) (lf 16577798375) (lf 3441021)) (node (node (lf 8117414157133615890572) (lf 127551134302258) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1663051) (lf 140203773485263) (lf 8043744272225569259548)) (node (lf 128655344124075) (lf 14027448521) (lf 68727732019293) (lf 1071945231127920648))) (node (node (node (lf 122893) (lf 6272586616372495335436) (lf 122893) (lf 122893)) (lf 12416622761) (lf 14832803997) (lf 3342661)) (node (node (lf 10671562903) (lf 84670583029786) (lf 10671562903) (lf 10671562903)) (lf 1564857) (lf 136905372803273) (lf 5829873772398985314328)) (node (node (lf 270365) (lf 107760327753796) (lf 270365) (lf 270365)) (lf 114912724082829) (lf 9445818464107210014928) (lf 7527109338470707314718)) (node (lf 103915460010125) (lf 64327135158341) (lf 9445881518900173848766) (lf 88520216494094))) (node (node (node (lf 94568470151309) (lf 738668412401909774) (lf 94568470151309) (lf 94568470151309)) (lf 104466222637226) (lf 14967038111) (lf 3408225)) (node (node (lf 7969822190145161576584) (lf 1071947978161668134) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 116561924391109) (lf 68727060930637) (lf 7526983236581629083676)) (node (node (lf 125356406538405) (lf 135248118464628) (lf 125356406538405) (lf 125356406538405)) (lf 8707854109071898083468) (lf 68727597867061) (lf 9298140884738121613342)) (node (lf 131403384971407) (lf 103367511432038939215151126) (lf 3440913) (lf 1062939682818326564))) (node (node (node (lf 11745353871) (lf 693635714663006228) (lf 11745353871) (lf 11745353871)) (lf 16980091067) (lf 1810593) (lf 3482023)) (node (node (lf 15944730714125) (lf 1107978975009751082) (lf 15944730714125) (lf 15944730714125)) (lf 99135754527527676485861384) (lf 9298240007368016167084) (lf 6862999529118679597084)) (node (lf 101716168319113) (lf 131406606491851) (lf 113643749955258445950812216) (lf 8043744288718243676218)) (node (lf 16174686381) (lf 14564384969) (lf 3178789) (lf 17247977522)))) (node (node (node (node (lf 1368215) (lf 909801896485994504) (lf 1368215) (lf 1368215)) (lf 135802505322647) (lf 6241869901) (lf 3350935)) (node (node (lf 117108525703317) (lf 738675009471676442) (lf 117108525703317) (lf 117108525703317)) (lf 12819226783) (lf 16040911047) (lf 3359103)) (node (node (lf 34636696870927) (lf 130849669234738) (lf 34636696870927) (lf 34636696870927)) (lf 1053962173398221003) (lf 9372026984762366017742) (lf 9371927859933582409756)) (node (lf 90673421238059478307602444) (lf 16174948557) (lf 114852675792889672121417788) (lf 725164211797442572))) (node (node (node (lf 221199) (lf 7453250294686092181516) (lf 221199) (lf 221199)) (lf 16711622825) (lf 8523604059) (lf 3293511)) (node (node (lf 963870386419859607) (lf 84670583570458) (lf 963870386419859607) (lf 963870386419859607)) (lf 1548465) (lf 9150666052579048063176) (lf 6862900447727854010392)) (node (node (lf 1319069) (lf 1071967770176766026) (lf 1319069) (lf 1319069)) (lf 130306960629963) (lf 9445818463007429755056) (lf 8043618172535514284062)) (node (lf 8707709976289488486540) (lf 119311307530437) (lf 1056881) (lf 88520753365014))) (node (node (node (lf 918828892453732493) (lf 747675611656667150) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094124085) (lf 778333) (lf 3514795)) (node (node (lf 50031738724379) (lf 8707745999584586399782) (lf 50031738724379) (lf 50031738724379)) (lf 1630279) (lf 1639378441399271468) (lf 8043492070646436053020)) (node (lf 161631833489447) (lf 61028197556239) (lf 69827109511255) (lf 8043618181331607306286)) (node (lf 8781505959783715618958) (lf 122609976631495) (lf 3326229) (lf 882796797234806822))) (node (node (node (lf 44533509398537) (lf 8707809040083765051412) (lf 44533509398537) (lf 44533509398537)) (lf 16980091053) (lf 9445732885817342951584) (lf 3375481)) (node (node (lf 51129237069837) (lf 107760327360562) (lf 51129237069837) (lf 51129237069837)) (lf 128107132035271) (lf 9298240007367613317292) (lf 7379535384781250838556)) (node (lf 8560118009301034123428) (lf 122609439662223) (lf 1153058410315055288) (lf 9371927876426256826426)) (node (lf 3691421747) (lf 16711885013) (lf 3326245) (lf 111061479931978)))) (node (node (node (node (lf 1122313) (lf 74774978379784) (lf 1122313) (lf 1122313)) (lf 8120639541) (lf 8389369933) (lf 3473729)) (node (node (lf 116558702772373) (lf 765696607235948570) (lf 116558702772373) (lf 116558702772373)) (lf 516153) (lf 15503777959) (lf 3539327)) (node (node (lf 122606218076311) (lf 8188231730) (lf 122606218076311) (lf 122606218076311)) (lf 128657491869899) (lf 9372022478413690945710) (lf 8043555122140730982430)) (node (lf 103915460059301) (lf 8855378520966094717072) (lf 69827243729007) (lf 945844441829752844))) (node (node (node (lf 614427) (lf 76974001635340) (lf 614427) (lf 614427)) (lf 34638576050203) (lf 8523604047) (lf 3457357)) (node (node (lf 84628054252200188107210760) (lf 909817292467552292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1450145) (lf 9150666052578913616040) (lf 8043618169236979400728)) (node (node (lf 160531650773029) (lf 8707908153360427843666) (lf 160531650773029) (lf 160531650773029)) (lf 130306155323533) (lf 958515) (lf 9371783745845017919518)) (node (lf 61026049810471) (lf 117112149942421) (lf 2105585) (lf 891801247240732698))) (node (node (node (lf 43433863553039) (lf 909805195020877838) (lf 43433863553039) (lf 43433863553039)) (lf 4094074909) (lf 1056857) (lf 3195245)) (node (node (lf 6107389979) (lf 91267653337126) (lf 6107389979) (lf 6107389979)) (lf 118211393167559) (lf 130307900154029) (lf 6862945485923151052828)) (node (lf 22542605918217) (lf 114912858300615) (lf 140204310192311) (lf 8043618184630142189620)) (node (lf 3288670225) (lf 118211661586583) (lf 3424537) (lf 945849391041364010))) (node (node (node (lf 82209907429036952849055752) (lf 693636814174634006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8523341883) (lf 15705358564) (lf 3473785)) (node (node (lf 103914386186389) (lf 1044946171204288562) (lf 103914386186389) (lf 103914386186389)) (lf 128107668906181) (lf 62129856700463) (lf 8043618171436002656284)) (node (lf 8560118009301034107016) (lf 8781650092566125297806) (lf 69827377979483) (lf 88520082333708)) (node (lf 64324987412517) (lf 67626206978075) (lf 3309863) (lf 129753177555052)))) (node (node (node (node (lf 1188989886728962057) (lf 1044909888126124040) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12416639157) (lf 14832853197) (lf 3178821)) (node (node (lf 30238650343447) (lf 1044919782925025306) (lf 30238650343447) (lf 30238650343447)) (lf 499761) (lf 1621357445551554600) (lf 6862900443329807499280)) (node (node (lf 8191210140627843104918) (lf 945863681672626244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100344827939109294114947084) (lf 111225898279995991730552880) (lf 8043591150937750011934)) (node (lf 130304812884139) (lf 14363033811) (lf 115457138711704186634616894) (lf 725164211931660302))) (node (node (node (lf 42333143965709) (lf 675618017618608142) (lf 42333143965709) (lf 42333143965709)) (lf 67623924949019) (lf 14967070927) (lf 3424599)) (node (node (lf 101715094446217) (lf 7453250308979743342630) (lf 101715094446217) (lf 101715094446217)) (lf 178126521434181) (lf 16040943819) (lf 6641539521041959993372)) (node (node (lf 125905692598437) (lf 127551537053800) (lf 125905692598437) (lf 125905692598437)) (lf 130306960629901) (lf 1007667) (lf 8043735266125826129950)) (node (lf 96218744414351) (lf 990910679573217428) (lf 3514795) (lf 88521021800474))) (node (node (node (lf 10671497359) (lf 78073513263118) (lf 10671497359) (lf 10671497359)) (lf 8389107741) (lf 1827025) (lf 3244399)) (node (node (lf 119857371906203) (lf 93466676052010) (lf 119857371906203) (lf 119857371906203)) (lf 57729259987013) (lf 132507057627309) (lf 9297933718055750565916)) (node (lf 89464347826477860678582280) (lf 114912858267791) (lf 1117028512710705334) (lf 9371846811632964010042)) (node (lf 11879702673) (lf 5973385241) (lf 3391773) (lf 111061479538738))) (node (node (node (lf 6493974569610265067656) (lf 82471157121046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8523341855) (lf 15906676933) (lf 3219847)) (node (node (lf 121506572181645) (lf 1044950569250865202) (lf 121506572181645) (lf 121506572181645)) (lf 8560226109437932765320) (lf 132507192058031) (lf 9371783744745506291740)) (node (lf 129205167038635) (lf 5436448785) (lf 69827243499579) (lf 725164211529007112)) (node (lf 103366442524836) (lf 121510733439179) (lf 3506473) (lf 639585922064695304))))))
set_option maxRecDepth 524288 in
private def p16324 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1db4065870c93cf0efc16346358c6a17b24f2c5bb0c8d278e07a804c93c303d404d49df88120c523afc72d0e42028435747378aee1cda3adc75b09e61d7a4eec32d0625276e0cc814493b315342cf49d782b205324eac1f90271274e2dc865493a312f423b49cf82b2053a4e6c4bd0342060a4e5c6830c89272616889c78b8a18c24e2c4bb06660c4a4e1c2df057a270630f82d08b33120423b456589760c4a093c1d90706097c20d81270d1619a42c785910a3a14842b2859905450406080810504d602624dfc41d081526f613681ae93770fb41f282da93731a0c30949b7874a0e7a3ccc26903b60ae23cbc7990f2e0ae20f3c1e70a5525b64b6859c81030e4404049b5844a15ba4d9c3b5074126a62f389889327146c24f420b841605424c4c157026d261e1c282c8930b13dc266498388f625ac16483e5084a11ba4bec47b08ed25d617182d292e30e44041496583fa0522338c6710d0616324a8c33b05991ff614581228fcf06cc28c85108e1f098c0d7467589961a52336c0f501c5199e28e865989d61922301c1270c0517262d58982825304a42e446518b562612327c3df0c9d190e093895086030f7c180461d8b5626a2307c5ad130d16d609389928b4316d44be456b8b5a15aa2b4c5ad0ad103c609380f081e7049c079459f8b52167a2cec5a90b41166e2d4859a825716a42ce4071825601c22b3c5ad0acd01de095807680e704ac03945218b5e148205cc129017102d609480b4816f04a405b458d8b5616322c8c5ab0b21163e2d5858e8a3b16bc28e46098c3a18222e9c60f0ba5173e30785ce8b8b183c2e245c38c86170a31bc6670c6d181633386048c7f19d431f46338cea18ca325c66d0cb1116632884588c93192c22c46478c921162322c64708b1186632284588547186415146178c2e0a8a03ac12b00e9193621f8970810304cc040461b82561c3a2dbc5af131116ce1f689748b63089c4b240858266021203fc13300fd020e0998082820704bc0814101825e0402082c12f0209048e0968122823f04b408f452d8b6e14b2295c5b70a5514a62db85288a4f16dc29340c5826203122b9c5b50ae5169e2d885a68ae316d42b8456f8b6a15ba090c12d024116962d885a48b4716c42d145958b6616522c9c5b30b2507b609981ec8bf719d42fd461185461164326861a86f7184415143758546187430d41d186f6117c1ba41cd839a0aa40e847e38fc61f9c29b87fc8fc714fc29987e2936312f40d08184935f187c16949ad82b6053a32fc409062d18b6316866d0cbd1dce4a486208cff10241d1465d8cfe19722bac5750ed91dc616f82bc8ea3015402b871a872b1d443b984f50ee10c06093808b043202e2040c1e5010107b61ca81ed01050bfe17f8469060125c61c2897093570e3420f846e8a3f16bc28f4107825e041a4d4c25f0b1d0be623d82f8934f11fc16449a587ce11141c3846e934704ac01f841901e5267e093825b007a03ca2e4c21d07c611642e480b48bab175415f421b843605823b7c32d0091193e04584150cc9172e32785ca8e1f07641c180728bcb193c2f246ff898611da36ac76f0e1e1bfc06a86d48edf267c39b80cd0edd26861618346929b2534290499f819e032c3a4499d891e143a4c1c25f083616344c18566933711f44ccc48708ed265e24182cc932b04a420d8089132517f633385fc8ccb04a433245d78cea175a30ac61505451a4609480b900ee175c33a85c68c1b1a4430645db8c9e176a4c9c25f01e5261e2a38986932311642e4c5d70cea19222dec5bd0b911a1623f82cc8ccb02e427780f28c4b173415e42f985f20b222e6c625027117062e085cc8bbf0af42eac625026d13be2ef86850ba913ae2de8664896f13bc23984ea896b12dc23884b4931f0aec4c5498d85a60afc30fc61f0c51262e04383c0931307641c18520930f09642c8498584be106c2b58591130719c4341c6850d05260616086270bde04ea2fcc5f9029d18962f685dd8c86189228ac5c10bb9144e28a84750a2525fe0fc813a92fb12a42b946df92fa095412886de92fb1b6c12e86fc92eb0e344ba46038c0603ca4bdc4590b3e1a3c32249698b6a25a24bcc483028d25de23e814692eb0b0c17e4673870e10fc4b9867308de0c34252c3ed0599128625084a508ed14be2db852e92e7107420f82cc92e30c341b946138c260a8a27dc51b09f525be0d381488ce70e1c339846e92db25b4151467385d60dca326c5c10ca116ee2dd86728c0711642ef86850c8d16fe3428602899716fc3268458882f097420b42d985b2005220bc4170996063c19086070c73193c31c496d8c221a3e348868e92d711ec1654969895a15ca4b3c4830291259609e896384d207fa4b0c48109060d02061c13101850476096811c92bb02544ae809a92bf08b44aec3f1018f04c4063495184be25424adc4c112b3123423b4957890611da4aac4c3062d254e1db839e92a316ac20d82a301e6184c4a7c6850bbd253615186650cce185a4a5c3b7074119860cc80468c7b1a4431e463b8d2218ea2fac48d0abd17462fa86610ba118be321862e8cfb053409c85f98bce17c22dcc5b90bf117be2dc85ee8c170cb416645f38cfe17cc0a741f183e205444a4860a8bcf19f42f346358c8618d230fc67d0c3d18ae33f862a8c0319b430043d787ae0e8a4a4c67f0be5) (q (ReplayFast.packedGroup 6 0x169423382b10b2a04b409784990f2608fc11a82390b06083421ac70b01961d12106c6b10a9604cc092812f0b5a08741f185690cde19dc33d860d09d60dd42c387950f3e032c21c8435021a1a743828707041a074c28685570dc11e7e2788133025a1a8450a81d30e86140c38d458789e204cc096858701961a8450a837d0e86140439e458789e204cc097869d142a0df438485010e09160e23382b10b2a04b409787970e1a160c2c387f68f2f032c20d87468d6304b409781310d62032c35547958b5a08741f189e50ad11e4e2788133025a049409781310e5e1a8c3b686f70d6e1dac2d5841b043a0f8c2b486770cf213ac50a87690a021d8c21c837d09951e4623682b7095214ba2bac12d025e15d436a478f80ea16f430b457588ce0ac42ca87850f0615d23c2c12d025e15fc2bc897a8f0704b409785770dfb1bf439a478183b606c23bfc42304d91dbe26085108eb7130c18941e5845615ca042c1e5010918d619583148c4713040e381868c030c541c283168bbf11342d1457b865a0c421fac4bd090227ea1b8c38513de0e8c4fa83a0861b0ec41e6839c861712fc18b42fd8aca10fc18a416d93f205b20bdc46d08ce25f423b8479068d05b60bd816d005218d20b6c16d05fa18040b6417b861605b40bd87a5005e1802185c17b061a00bc185430d82da0bf620481bf8f7e14cc3de417b82da05ec50b8133025e19843b78a1b0d5a06cc0df81c7031205f43e08319061a000400683f505fa1f443c289490f890bf6235846d05fa06241b8878d0a661e221b8c79105c2118415585a506e21f1c3e487cb057a188c32584cd099e15ec3ad43f58f061f0c4a487ce86e3055c2ef417b82da04cc09783f506e21f6401a802b0f1e1dbc50d86ad0f0206cc0c481a900920c64000800d02f618063f887b882f700d420487bf0f6a1eec3bf82bd0c461804325817b0af6133a3c7c2b505620adc155879708121e3a3c0c133025e0ac415b86ad035a0ccc024477f8f6e0b843bf46ad826604bc02343f582da00bc01887b108121f5a1b8c16d0f4a1e8420480350f3d05b60b687ed00660c2e3d3853f0f4505b6099812f02da0c2c1b884c1038e060c02486ad005a0fd43ce46ad83061fbc1fac53f0f010dc60b6830b08c204cc096812f08da00341b8806d00921fb4096812f005a00dc3c786ad01b90c2e099812f00920fd418547918fa614fc3e6416d88c2119c0b6840a8d5b04cc097817d008e18d20b6c16d0c6a00b43f646358f3a14fc3c943f5807200ac3ca430b8f2200b43ea416d80160034097812d01ba000409980470fe60624004831907ea1f64330878102fa01b41a4816d0fd21f143e88785131218d4185416d856a0adc0b686ad0a7e1f4a356c53f0f5e1f2c356878c8fb31f6c29987d88fe700e43f6c7ef0a661fb23f8c4090fe614cc3f84a1b826604b4097806d061a012250cc5d70c2913be14a829709de03ca50bc133066612423bec25f0b190556099813102aa0064012877c8b9b022c04485cc942b07641c1851e83bb08840ee815302e9284e22681228347068c0d3824c942312fc1b583128b9f173c3134a0f871610fc1bc4a0d866606a40254a0b83320612090c293089a048232ec1991415195e32e86569417060c0c289f113ed282624684870a4d281e2618291050e061a502c4c305120a040c34a038906130c1138149028a061413089fc932f0c4c2418997062a0b241f6843f083a0e1c15c43e7887a0f9a4fbc19913b61f844fb8148940306cc0c149fb830a060c0a28149044e09844fd49f784c227da4ffc4c1030527f626187a9030627ee14189f783ba09324f9c429020d26a62138106844f052411381448fcb059c0a347e18332276c1138148868b07f44f94343868a11941a1455b832e1984135814887d3156c2b083e90ae5112622485a48fbf0b8415e47dd8166007a3d9c4450745145e0c3826303050f9e1f389a4844b08942b944918342012a225c4c1038212442258517050a003c0914517898227da225c44b089a145a3d4c4c303091e063c087a3025e00cc3ef802f0f6604b43ee4781826604b409787810f5219843c98029005a1ecc3ef87dd8fc2037a3c0c17d026604b409787810cc21f723f0c4090fca14f43f047dd8f2600a406e87b28f8304cc09780488f530624099812d00da0d243d4478183121f04099812d0fba0d24005806d0f9a06cc00087811293055c0a689a90be11f760c487a98f820ad415b8009001a000400587a90fba1e040b687cd0d5b055c35685e913111ab609681310c56252416a814f0142028c35649f98a8214f43f241e1871214140f0852c93ef07040c345d3814a0b542e9863093eb0f9408fc4450571036e142844301b6047a136c26d020525a61ec839e845f08bc4b440f188361a0c4a785bf0b1e03c4120818c842f085c2a385668acb0cac2b249f381fa0252277c4ef016912ce17b84b293e3060c141818493df107c21283a09357013402481e501051f8e1da809b012e08a406347998fc61e624c1c7e3130526963f189aa8ce71f8c4d2446f8fc619ca15cc7e308dd09363f182b88497092c152824c8a4f14b429381e1032a060a4f6c31906920c4a4bdc9e90e8d1bf606686fc8b9b173415f4717887609fc4bd4715887609fc30847038e061cec06587608d771aec38b80cf0e2927ae20d80f293d3) (ReplayFast.packedGroup 6 0x43c08585c10c36039c09441e78b12027c09886b7025e1bdc09986a3025a1cbc037846b056a0494158846703ce0864109874b0eb21e442a987690daa0e0c2ca856f045e27a42a5875d08360f8438b4589813e04b4397812f0562119c2d5858a83cf027c2dd85a903ce04c435b812f0dee04cc351812d0e5e01bc23582b5024a0ac423382b70546184c30a85cb08ae1a0c2fd875d0b121d2c00c85950ae627a424c84a7083618740b08769026a0e0c26480770e9a00ec0d84589813e16ec2d481e70b1116ee096872f025e09fc13c86d50aa61d622d4c12f013e1bdc096872f0562119c12f858b8b2a27a22c4c1310d6e04bc37b81330d4611ac09282a308ae08bc3ae44578bb6172c1f0827483cf04cc35181d703b21d2c3c88768813f01bc099812d024a04bc358809f0196094c35081e708a2115c1ee83e107c61d0439c874504360f1c36a85510b0a0dd40eb81d90e260dec3a1458588d604b410c822f0e25154623582b50d2e167c2a5856e878f11ac15a85510add086e096812f04e209dc391820d8aa61b520f3c12d013e032c09986a104a61ac403782b5024a04bc15881e70e2600640eb8219078e1b542c287430b5e0e0c09582710e46154c3a2849d041a1a4403b80870112171c38f85fb043604d4101420d8432075c00c812d025e0ac415b803b007a039c35d80b90362176409a85fd043504ae10c81d700320a8c09585cb04191616099812d0d42049423682b70a5614041fb873d00da1c6c1be875104e61de43c743c78d620864099812d01961a840eb801904a6049423682b70b5209dc09583750546039c34b85cb00ee114c1c1859d0e8613c429541e7825a027c06581330d421ac40378125025e0ac423381e7078e0a5c109821d0e461d143c887430706154c36a85750a9615543a084330b3e1a5426585950f2d15d623589b48aa711ac2a989b4878f027c065812d00de04bc1e3827104ee1c8c36a83fd0e8e15d423082ab0b4515d6096854b0aa61d142a185c8886f118415585a487fb0ac4233859487ef11b415b85030a550f1e04f80cb03ce04cc09686a100de049409782b108da119c15b83c703a6076438d87430a560dec27885050a061ce439e86d5070210dc2ca859d0f2e19d21e3c09f0196079c099812d0d42094c358846b024a185415185d70b9609d439c83c7045e1d121e3c09f019604b435881330d4204940f382530c2a175c15185cb04ea1ce41bd874306ea1a3415884670b2a027c12980cb00de04b409787970e8e18742c6854709921c7c2d886ba86f711b415b84ab0a5d09d600d8381042f02e4106c0e700ed079e09685af0b5a1d0c3c88744813f04bc1588467013e1654386412b8032075c50c80b88147005c181409f825a04bc36782750d62095404f870b043a0f8c2d5812f02661a7409686cf00de1184092846d056e0aac3fc80a30b461b5421d812b093214bc38481d90a3625b2095c12d025e1b3c21d85ab02661a74092812b0e1207641c183750c2219ec2c5856a825704b409786cf087616ac099869d024a11b415b852b09e2167434986950d2e16ec1ba856b03a6162c37284cb0a0a0df438240a38b5604bc099869d00de04b4092846d0a96028c24c85690cde19ec347837503aa074c0ec86dd0dca1c240f3850309e204ac36a40a38a9601bc3fc85ab025e04cc34e812508da0adc29787f50e12076424e84c906ea1b6436e867b042e16c4374409f8d6211ac15a857300de04bc099869d025a1b3c04f878d0036006438084ad0db1027e00080030f4e04243d7406f88c204b409782b108ce0aac09885950aea168c10685530aa202bc037837b0d62027c06589e90e0e028c376409f825a04c40578467056216543a387230e82028404f437b825a04c4057846705621654397876d0ece1d64051c0a3013f1eac2c087ac80df118415585a30a96169423382b10b2a04b4092813107ee0ff41fd8235053618342d5806f019a155c3af872d07ba191c31f83c680df16ac0968131015e04cc092812f0d861a6c37586f5013e084c13c83dd078e1eac320863d0b1214541bd861900de02da11ac12d025e1612106c57508ce0ac42ca812d025e083411a858581aa033c2be86d2846b118415585a30a961694099812f0cee08d42c28557019a1a6c1c1837d0df21404379458585360f8c10e84670562165430685ab07f60fdc0998125025e11b415b87950996126433c852f0ace16143088587019a1a6c0ec86f88b0f04cc096869f03b21cc211ac46705621654306829b08c20aac2d284f10b46152c2c382348cef04b40978733019a1bea306c12d025e1bf22c3c133025e155c066827b0d361b8c1c185030df1155e099812d0d3e0e0c1be87310a021ca214dc12d025e04c435480cd0d5d08d614c829705360fec1fb812d024a04bc23682b707c61e5426584990cf219a429785670b02147439880cd0df1083623082ab0aea169427885a30a96119c1588595026604b4092846d056e04c4106852f0b0e08d439786a30eda1adc3b587690b56097c10e83e303b20e0c2ab85c10a2a0dd4087810b0b07186c07380b4846b04cc0968125046a08e435880cb0e8a1d1c35085830e85161e0998125025e04c437b870d0e161a743558709046a08e42c1c5ab043a0f8c0ec838306ea155e33d866b0ace160428e420d88c20aac2ba85a30a96))) (q (q (ReplayFast.packedGroup 6 0x1d8401f80e902621adc15a82b10bc6268c4ca808704021d5a076c41b0b5603a409986a302621adc096872f01c201ac262846b056a049409781290706085c2b985bb093216dc334866b09d6172c1ba83fd04261d2c0df822f0aa61d7436a83e108761922044c0e902661a8c09886b700d6137427187690ec200fc20c80ed0bc603cc04381e501121d5a0f2c2b505620802076c1330d460e0c0ec806b098a118423685bd0c6e13ac30d831f0a3a01441a7830709e20ddc3b140e981c201ac14e829f04b603b412b80e904be1d343ab876d09ba1da421c81330d460e0c09886b700d6131423580770d22172c1f18669042e148424c81e488731d3403584d50eae04cc35181310d6e0ad415b80170032006c3a5875d027a12840bb443783b20e0c4a64435870619642db43f7825a04bc38480cb0e850076096812f01c2118415585a30daa11ac15a85710d6201ac09981310a4612a42538025086a0fdc00c801d0d4910d6096812f0db2032c38943fd8032086403b80ed06e90fde3c6878b0b2e1e1a10bc0e1042e1daa1bdc0e1025a04bc4bd4217825a04bc21a41bf81c204b409787590e42033437540e1825a04bc07081be83cf0f541d1416186d60c2a0afc46d056e0aac27f852d0916072a09fc1d90a39049e0ec83830ccd027e25d8333062901ae097812d01c201ac0df408b8a3613ec32b84cc80df01bc2be85790e9101be39b872e80d7027c06b809f00de04cc0968125025e0ac42368467056e0a6c0f386c30d3e057c0358677043a049c229838306fa1cc4394852b011614142ca84f10daa1c64306827d03a6097c4b64127813e0a6c035867707c608740af812d025e079c361841302661a7c037812508da0adc09f86d5085e132c22c86950b821454093852b09e2167414c8275042a1c9400c837b0e21049e04f829b00d619dc1f18125025a04bc0f386c30826057c09f86d5085e132c34586790d2a087403782b108ce058409384f10b3a166c2ca82950ac6163430641618a9a15a2093c12d0266079c34f809f053604bc361806b0cee0f8c0af8413024a04fc36a842f0e62132c03782b108ce1654096812f0daa1834093851b0ff504fe04f829b00d619dc1f1821d02be04b409781e70d86104c23081250562119c155813f099619e40b085a70a96159c2ca85430c1905860af809f053601ac33b83e3025a04bc0f386c30826049409f84590a2a17042658679043a04cc34f846d056e085c39481610a5e0fdc24c83fd0e3215ac30681d300ae151413a80730e5615243924161825a079c10b872909e2057c04f829b00d619dc1f1812f0d86104c092813f08b214542e086190c76132c334821d02661a7c23582b508da0adc398858702c2147c13a8215093a1c9400b871102ee0c141818483059e123c1aa80570e32142423b421789e2057c04f829b00d619dc1f1812d025e079c3618413024a04fc22c85150b82132c334821d02661a7c23582b508da0adc04585070a161cc42c381610a3e09d424e87250e22085400b817712ae0c1210ac5150b82085a09fc09f00d619dc096812f03ce01bc1588467056e10b4394808b0e62085421b85070a1a142c2ca87f90fea18342648187093a1aec23b8711027e06b21efc12d05ae0d8c392849b0fd508560f3812d013e10b4394808b08c20aac2d281618932079c2c3812d0e62027c14d806b0cee0f8c10e812f0d86104c099869f00de13c424283fd142a1834334866304be172c2f286830b1618742a28547098e1324395871d0e4e058435d408b88da0adc280852a80d7057c09681e7013e04bc28c806b011610ac217872d078e1b520afc12d03ce0ac423385ab087101ae09681e7025e027c14d846b056a0f7c1ee83e10e561cb439283c70daa15242b982150b0e04b4398851902661a7c15b82ab093212b43888019043201dc2e385cb0bf619a40af851f029613c427a84f30e321ca403581ce8a9304b4099869f025e1b0c2368467007600fc4d08726842b11b415b82148a3304b4099869f08da0adc1c183810e621c9410ac4a70a5d022e04f812d025e079c361841302661a7c14d812508da0adc265864508b21a2c2ff894f0b82145404587310a5e1e4425387110e4a075c10c82748117027c096812f03ce1b0c20981330d3e0a6c037846b056a0ac423684670a3207642c185950ae615bc3068499090e187426384c90e4e1aec045872b02c21c7410a899504ea00ec4d0872482c304b409786c304be04cc34f82b50562058401d89eb00ee021c00c8203027a1c420b0c2b108da119c15b81b1068e11f409e82c30961022e09681330d3e04bc36182b1056e022c2a485b50e3a00ec0d88135027a1c4400c821902c1160e096812f0d860ac4233877d0873165439a41e781a6027e096812f013e1cbc2c1876903ce09fc13d86d507ee1d3a0f3c12f013e1bdc096872f08da0adc2c187690a560ff44f4825f083613c409886b703ce1dac1f1821d0b1204cc351806f024a10e436a843b0b3a1a5434b84cb06ea0df40e987630a0a1d3a21cc46d056e14ac09986a3025a1cbc09283f70a021d3c3b181d308720df4308458b8ce215aa2c1c131013e1adc0f3876b0b1204bc37b81330d4604b439781250562119c2c5812983b20f8c10e825f0252044c088810d0546172c2ed85828253097c20d838303b20f8c10e861108b2) (ReplayFast.packedGroup 6 0x115c10a80a30e49022623682b70a0214b2038c12d08a6131423082ab093201c4290873100e7148c2d24071825a0fec09786c30826131415884670cc61a0c037c61d007f164c306403b803a038403584c508d60ad4099812d024a04bc098806f019a104c067869f0d5e1ccc01d822f0ae61684392849900e21cc42c383e10b5e16dc33484570996084c217820d037d00ee00e80e100de033409680cf0e22038400e806f019e04c409680cd0d5e04cc34f801903ae1ccc03584c508d60ad4097856f0ae6121c038807300ee00ec01e803f0d761c9c26b817a80e704b4099869f056a11ac2b98071093204c4357801903ae086423385c70b96175c3198669060214843958731094e1c941f082e7131e02e2038c38307021cc4253872480df038400e806f025a04bc06986c280df007406b80e080a704240888991016d0146181817502ee125c2cc401d825e007437b80e1025a0344367404f8daa14042d2401d81c201ac2628133025a014c35880cb0d4201bc027801d052e08e410d821707c601441bd87970c3a1a1c34485d70b7a01cc05c80e7005e01c2039c0e100a6032c09681330d421ac4037804f003a0a5c03584c5047201443cb837b0c3a1a2c22b87390d1213ac139871b04e21c8c00b80190e26077424c84ab0b6e0fda028c0e100a61ac4065806f009e007410d821707c604b409782770daa09cc38d82710e4608dc09986a104a601ac2628461024a11b404483f7070603ac35d84e30e7600fc20c80ef0cd2172c31c84cb00e60c7c1a68051060e1cf4286837681df04cc09686a10706118415580e9027d03ae1c1803d031a181c2df85cb0cc601dc2908017003212640ee8712811311841558054809f04cc09680e100a6032c350806b025e16bc2d583f70e8e136c26e873b009e00fc3bb406f826604b4070805301961a8423082ab03a6076438d83f700aa04cc09680e100a6032c35081d907ee01ac09781d50d76137c39d803f09ba0dec26c84d103a61c6c037879d1362057c23b401d825a038402980cb04a61ac4092812f0562119c00e845107ba0f8c1f08741042e1ce41e385850daa0dd42a885930f09007609680e100a6032c358806b098a04bc0448213043a1c8c10b85530daa02d41bd87970f0a187434586810d1e007421987410aaa15d200ec133025a038402980cb0d42049426583830b3e0fdc2a5801c816b0ac42338592811304cc09680e100a6032c35082530d6201ac262846b024a04bc236861706ea184c15186050c6e13ac346894f0bb6115c39c80b50256022407786110f2e106407584150e0602e439f84db002e0b0c1fb8305093210da077c0e100a6032c09687130e7204cc350825300d6131423682b7089e03bc28e83f7095614b4078837b0b1e01bc28085030ea21cf2078c133025a038402980cb0d42094c358806b098a04bc26e84db0d761cec01e818f133e173419040ef80a204b4070805301961184097846d055613c41a9873d06f20b5c3a0843301db169436a4089824a014c1298613016a0dd4346861709d616f4099812d01c2032c350806b098a118409782ab011201cc227803d007e1aec38184e309be0dec1fb858f027e01bc074c4f10b4902d6099812d01c2014c06586a104a601ac262812f06fe0e0c38183f709b6137c1bd86bb007a03c2044c6170c2216f4077807280a704c435b80f3042e16b409986a3025a1cbc07081250562119c0298769025202d2029c12d0e5e0384230812f0556014c13f827b0daa1d3c02ac5030b49014e09886b701e6085c1f185ad01da015407481330d4601ac2628125025e11b415b810d093214b4044837500a61a343a6803d0f36013c26d837b08361642044c1310d6e03cc10b83e30b5a015407481330d4604b439780e100d61314092812f03aa074c3a6874f0112137c281837b0ec21b5420d859106fe10ec4e5410d8b5a1314328856b0eda19ec26e837503aa1d32079c0ed00aa03a409986a302621adc070806b098a11ac15a81250b761dec2b98499086e1da42d084a70e96009400c878881db04c435b821d042e08643a582a108d60ad415884670b421da42c980ed06f50156158846700aa02d62c9876c80ab04cc35180550e9a00f40ea81310d6e04b439780e1083603cc10b83e3043a02d40438643021613ba05ac0f3042e15143b285470eae04c435b821d016a04cc35180550e9a00f40ea80e901c201ac262846b056a0ac42338203078204d4161818f0eba115c30340f382661a8c02a874d03aa03b43b485ab01d204c435b80e108d60ad409285730b761684253874b0eba086422b82a2816b04cc35180550e9a07540768769007a04c435b846b056a04bc3b0804f016a085c2b985a1094e05543a540b582661a8c1bf80550e9a00f40ea80e902621adc096872f01c211ac15a82b108ce151c2a283e3043a1d5c3b280b5010e080c1e081350576105a05ac41b0b56190c089860280ab03a409986a302621adc096872f01c201ac23582b5056202241bd85ab0836014c15081d703b21d2c3b485a109be085c3b0854707c60dfc01f8757027a080c04380f30c06178408685d70169014e044837b083604cc351812d0e5e01ac262846108da03b43b484df0ec20dfc01f81e50b7a18dc039831f00a2014c02a83070e9e1d8c282837683cb04cc351806b01120dec076876909be)) (q (ReplayFast.packedGroup 6 0x131423081250556006432484eb007e1b1c02086bb09ba028c36840418082063201fc019098a04b409784db09a6138c01f86d080a304b409782b108ce10442c986d2807f04bc099812d0d320adc15580730a3a1ae42788153030a072a01ec12d025e038400d86d50076007400b80cf0262035435383e302661a642d6806b098a1184155803d0cd600fc35d825103aa013c22a8411081e1b4c36384db0da203a428e404f8d1a13140968125025e11642c780190da500fe0978133025a1a64092803f08b20dfc1c186c709be1b4201fc12d025e013a01ec03b01c2007400b80cf025a04c409780d50d4e087409986990b5a01ac092803f0d7600f4027c411081e1b4c27186c6807b0384097812d003a005c06a8125007616b406781330d3204c4353821d007e1aec00d86d507c601ac2628461056a0adc155803d0da6006432484eb09aa137427086d103b2049c21a80730c2213c424c86b9049e169c35f813d08ee12540b7403f84a207541ba403d8076038400e8017019e04b4098812f01aa1a9c10e83e302661a642d6806b098a049412a858f06ea1a2c0ec81d509961b4435d837f09be1b1a00dc03b01c2007400b80cf025a04c409780d50d4e08741f181330d3216b403584c5024a15fc217827700361b4c20882550b1e1a2c34684cb06ea0dfc1c181d50d8e1b4426f86ba8037005c13b801d085e15fc01d80e1019e04b4098812f01aa1a9c10e81330d3216b403584c508d60494236801b081e103436386cb09b6138c36886bb03b2094421b83750932126c34b86c50b3a167c16184f30a9e0bec36482d70d99006e03580e1003a005c06780d5003209dc217857f007604b4098812f0d4e0f8c2d681250c321a3c4ec4019825e04cc096869906fe0e0c36384db0da1005e01d80e1003a0a6c10e83e30b5a01ac0998125025e00f421880cd0d36013c37c81d9070600fc36d801700a61044207860d09c61bc200bc12f003a038401e80cd007e1b6c099869b009e1be4218803b05360f8c2d6806b098a11ac15a812508da0adc00b801900361b5c377806f0c1a135427186f1081e10d424c805080df0074070803d019a04bc14d81330d36006436b8017007e1b6c02786f907060764218803b043a0f8c2d6806b098a0ad409282b7082210d422c807109320dd40bb8259027a1b9a01fc0e1003a00fc20880b50c1900fe099812f003a038401e80cd0d36013c37c838303b210c401d829b07c616b403584c5024a0ac4233812709e201bc01f40718076038400e829b07c604cc097803d019a1a6c02786f9070616b4218812508b2170403584c5086a126410e80710dae0764087827b04f201d437181bf002e0772037c03b07c604942d6821d01c21184096812f0556097438a80ec809f04cc097801d01c200f4066869b086200ec14d821d07c616b403584c508c204b409282ab0196013c36b806f08b2192426585c10a2a18dc34580870db6075403b86f109b6022430686df0aee184436a827b0b4a140c3714087819604cc097869b053608741f184c5056a0ac415b84dd0c1a183c373813d0406021c05c8017003605dc25586ee80ef04cc097869b08d611b40ea804100ee0c8400b801b05761bbc25583048113032c262812f09be136c36f858f0c1901be00e80e1007a0334097804f0dae04cc34d803b053608742d6806b025a0dfc1be83810de21bcc37784df09561b6c04481d50daa09fc069806e809f01ac070801d019a032c099812f0d3610c401d829b043a0f8c2d68461025a0494155807106fe0df437886f309b6183405b8577009d02de066812f02661a6c092829b0862032c038837f0de2136c30684df0dbe00640eb84c500de163c08586870bae02da065c12f0822103c30684db0de101c600c81d700a7014c22c85c100e901be099812f0d361314092845506fe1bc426f84db0dbe18341ba868d0b1d00f601d80e1003a0a6c10e83e300d611ac099812d025e119c34f86c3082601c4388801900de1b5406b80d306fe0e0c393873109be1aec12d803d0f3a193c332833d13161caa037c12d00e21c4401d801d01c201ac23082ab00de155c2d2406f853604b4099869f0032075c09786c3082608741f185ad098a04941588467042a1a3422c83fb00dd01ce24e85b680e304b4099869f01c201ac097846d056e01c42c381d503a61aec38c84df0e4e0dfc06b80730a0614b2038c01d025a04bc361841302661a7c01d80e1053608741f185ad00d6131409280710daa10bc065872501a2034c06b837f07060df439387310e52137c26d81e10d76183438c825b0b1e09f44dc40d781c20074096812f0daa034c21786c3082600ec14d83e30b5a01ac26281250562119c265868b00dd034e15884670b261e0a068c12d02661a7c092849909560342065c01b0702085422c4071803a04b409786c3082604cc34f803b01c20a6c10e83e30b5a01ac262812500e2032c24c807301a310d4398407388c20aac03940cb825a04bc36181330d3e11ac092846d056e032c398852d011213c42ab85030e52186422c87190c76170428a821500ae0d5413a8017059e0c0c39240cb898a118409282ab014703a40934071825a038400e829b007601ac26284610556114c1fc842d08561ca4396807101121cc42d2812d025e1b0c099869f043a0f8c235846d09e20f7c09f86690cd6) (ReplayFast.packedGroup 6 0x43c04b43df88e6102415b83a083970b7c4d781ca86e710fc32682c7070e0dcc1cf83ff069d0f76110824c815702ac3fe4377887e0dda1e6c24904960a0c0c142918522168a11ec827047a20aa1e3c3b30741013e001804e846308c41f980c6878b0a1409143bd884a0e3415c4085872202121ddc3d107450ee6130828304990d362b2847f00de0d3409743ad83220dd40a14181855e0a940c281810982073a1d3c8d503ee231a1cdc80b101a07dc403438382b2204a0b9c173029d0d761ae82b883a721b40e9886e848321ac0fb8872847708f441b823b105508f6120823d10510e0615782b304010dfe1db8016842f10fc20e83af042e0ae41a6898686fb037c1328246814b05442e880a48527113414984c10b490dee40f880903ee204a1aac2f3059104961cf812507450a7e23d82c9066a0d5200bc39f002e0a7a0dec01703790c7e00b831e856f005c15b40d7802e035a044c01701110b4e00b82d2856b005c15a4127802e049a139c01704e5096600b8258842f005c10b4087802e021a065c0170195068e00b81a280ab005c02a4375802e27f21b8c01713f501de00b807686df005c501435f802e265a1acc0170f310d5600b898286a7005c4d2434f802e19ca1a6c01708dd0ae600b82b8849b005c126433f86460c4a042c04301090cf61e9840707450cde24985588663073c0204321865612ec27240258b6200920e0c1c113fd0ac623c89d081e3160407841f1840e07c2155c3a5058105b61cc80ae825f0cac4d3412d85da25aa00bc16d025a04bc06f801705620aac124431f87720eec15c417583c605d218bc3eb07e20e7a180c5a50bea168a17ec47108ea139217dc19903010bc60c8816302890b9e0f189bc820f09ac08340b18b86177400f82bf01620e9404c42d3883a110415c41c582ae19f20dec1c503790ade06682b68597130c0c1408988ea022418a42b787ca035a15ac41d07ca10f415c429f853e0b2a151c285048d0a86123828501bd0a7e16683e70741053619682c88147055c4c480a30299097e07a804c8473097c11c4075897601d205bc4bf016d0a7607a80dc853708a40ff41bd837a093214cc773007d0a5e0ac8136852b084411084b4851300d442a417189f618b4168416f85be05bc31785dd02e109fe1f2855e84f314f42a0827884fb12fc4ac416f8bda17dc0b7427b8b7205ba13cc535122d09de1c581e9010509ce25d827284eb00ac41241778a8205da139c35706c20ae41978403062904de2fc813682df05640b7420d841a1562138c19712c909b601c80331091099e0cc814884bf14ec29f894484bb229c29988a284b7217c299885a84b3130432e42578cba06643564255819a0e6a129c2530a6214e448b4253923214cc48a4251919a14e4465424f8a72229a11cc9110a72244a11bc53111f108d647e822f8a6623e2109c21311e1086e2a0821a83ab0754445422584c208020eec1dd1161087629b884c84330864462421b8a6e24a2093c337024d086629f88d2842f0dbc1af82b8842b0aa40d6408d81660232109c53511e5072614481c8841b157c14684488407056c0a641f98ac208942ac41e588ba048a0eec537116d076e29b88e283b314dc45441d7805600d441441d58a6e22320afc15f02b205ce2f885e702e5074e1d483a710e1072e18e8770837f14cc435419b82ea050a0c7c2df0a36056c24f89d3029906360bb890302f714cc48241778a6e14fc49e417383ea04e20a9c2e102a505c616889ed0ee105be09b80a313ad057e10389ce82bb059c0fd814282ab14d42a0881482a727043ef413f8a6622d209ec53f104104ee2998816826b14fc4234133875a24ea098c2e3139204c2046c1f9075a02342e782c082170574098810b13a904c6171815d0fb904ae1d482df057e187c1e282d282530f941de4127867e0ae2092c43f137d047e07a8096809b011c4b8804c822709a40d6411183fe09ac04b410f84520fac06340eb84d609a407582af04d609a40418046821b0f941e0410b8b8617b207ec26904c21ea2079c391068103c609d84cf0c9617aa077c0fd033a011a076c341135503ae0268391008d021e193808681d30b8416940e784da012a070c2670b25035e18b8601023d03461cf80d107450356147812281a7077c04140d1883a0f02067c45f0815033620e84250629032e239847105e2128c15c84410a1d02e616f82d2816f0d641938312816b0f341cf40a383122802044c371062d021e19882b880ef0a0c4fb403d870a00f203ac32b05f901ce23a8a0880e311ec259406f897618d2035c173056605c202ac19b07e9014e26183148033120400c40518526177a027c293142501062618186807f0b9415f403d88ca11a41c389e680770aa41598210803b10842c9401b83b6072200cc1a90289005e230812d025e0aac03584c501c2007400b80cf01aa006c36a803b0032113c229842d0d9202d436982550b1e1a2427585a5025e04cc096869909e2140409f86d080770ac4233859304690066096812f01c2006c36a803b003a005c067813101aa1a9c1f181330d3216b403584c508c20494155803d052a09cc35e805100321b4c2c7868b09960e0c02a86d0803301ac01d85ad01c2007400b80cf01aa04b4098812f0d4e0f8c01e829500361b5413886c104e61af4028804f0c1208dc14c81330d32)))) (q (q (q (ReplayFast.packedGroup 6 0x10ec177823d067e1584253803b0392144a065c3d5000e079c1cf841d01960b641ae856d04fe0cdc14685010529032e0f383d5073e10740654415805a00cc01c8822824b1054092445587e6094a229c90d0a66242a228c8cd0a66232220bc53f08a108962418224844f074c11340f988c603e2137c32b04dd0eb61538416825f11fc097431589760c52164c2af075904a620e8128835310dc0d4426b86460b220b0c26b02c1087610e884a88a314dc46b444f8a7e14dc443444d8a7e14dc43242418a7622ea0fac1f5048103e607c87e2884f0ae4200839d084e0fe2076c45f01d903ee22d80fb08020fe21bbc6530385076e0ed88da81d30e7c1e180e882ab055440840cb819610ea068c3d503ce03441cf846906ee26ea162c47f0589112e29b886280b7000402d44419136074c45042b1890e0ac202dc00900b510fe17083e2887b11e44cc410380c60ef2041c9ab0206020a219c03510a110c6000881488570b841f180a2884b077c0c1412f863e04ba1dfc3bf10850eae1db894b12d20e7c08783d1075510561ea81e7073e0ebc4df844103f1102e43b853310e90fee402853f1005097612e83eb8a7e14dc45742ab82ae0b843ee412587aa079c092839f137e001c15543d7912e14cc44a43bf8a6e2102127c24f07f62292127c53b049d0ee6156895c87670e944c643ab8846102a14cc29913590ea601f8773040507660ec889c871707ec3f24171837205c21c2c385071504a61cc812886fb0df40724387811e03721b4c53310d10d9613c8904856f0e8415b83a2818b0c5c062433f8926156411e83a285930ba4164833e83c313b40f084b686c70abc0e74359882a10141d0434f871215920f0c47903c10c864a983b7069e0b1a137c47f09760c84037826f09d10bae1ad836884df09bc00e42d585d60b52182c40906220f5c18242ab88be0aaa187c3ff078d0bae1d782eb058d0b561ac833f061e08fc1b082d486b30b5c1cf82c905d20d5c1d142c988e60b22069c39101a50d5e1d7823e835f0e0413481ae844f124c1c3820c844b259c113822486770f9421242d787920f3c13982d7061e11cc19d42d7879e0f24139835705ae10ac163433b879e0f24139833b05d20b2219dc3cf079209cc11f8310861f0cfc11f830e83c7078c387432f869e0532185c2b9019a1052182c36508650c0e15c8305061611ec181430b87660cea182c3b312a109ce194843081af035c25d82730625035e25d832f064a10fc06b42d5878e0ae2166c40901110afe2fb820283a709e40e9425988fa09620e9c1d30319070e10187e703850aae22e843d060a0b6a0e9c1d306c6123c4dd830b080a0e6415f41d386c6123c25f82ab08be0b3421d81d306250b361b184bf071a0c4a155c2ab074108fe202823e855710141ff82aa85230cbc14842ab85720f241cf4291864a0ae20e9c38f052104ce0e98133123a0eac4914133875204ca0e1c15b093d01462468050825f0cac097806f059a25cc1df41bb8bba0aac1d0419d8376070c1ac83b90309058e0c8816282c3024c4d44151906a030e2998836814b14fc41e40a38bda17dc051408587d610fa040c22d00122574061405d833a0602021c0430101016e0b08a1106d6188c0e380db13fe0214036405980b2029402e85d280b30164318805b05a901662dc805902a10c563008315065e0ae21b4c36905710cee19d82c6884314dc495427b8bde09ea104c20902710fb650385a485a70f340c2410f821e026a11fc3ff057104e60ab8138847b0fb4169423b847608f4416823f1061107e18e898502a5105e1548416857f0d8c15f43ad85660eb212ac36304a90fce29d83f2864311fc1904217883e085a070c42101c11126005844a81970bbc06543fd85c6056c1fe8974888f130c4ee41df839a077c4f881ce82070abc081443f883e10f415c443b89260f5416d4439880e0ae2087c10f073d04be195847f094a04ba18fc47f0656159403a831e84ab124c26183d5041a0e1c1ff8254870f0d841ab82b907de105218fc2cd05920e1c18f44378032008c506416382c6050a03bc481136201dc4e640c3845a030a21ac0f5008d10ce204831106c20d5c1d083a307f20f9421382b888630c8c15c442f87be0dfa216c40508be116c32f831109760d1a19fc357067d025607a809488570f3c212c3b305710ef6024877f00950afe25f848f05b60ef418940b985be0afc05c436d86b60c4a1aec36d06b90e2e21282b880cb0e2c032441b92c2051220cc2810516037220bc3b9051e03720b8c35102e106a625c8481138a0ccc0d48a0d06d607b427442ed85da249c29e891e85db14cc29a892081a30f540684217887e0e1415c412d85da122423d83d505b604b410b83a284ff0fbc13f441587420e7c1ff83cb057102d61d880b488231024196832306520edc1d782b90822104e223867e8823039406f826513e5019603280d2807b027c4e2843f066604bc23f803d0d0a0fb44b982b8881f07a403f440d844e06f44ff43fd938e007a1fdc53b0a6e22b209cc5f902710446088809887f3037c1e280e285231444148899c87ef14fc1fac53712650fce29f8537128d0afe1e189b7057d07fe15782b303fd0fc617081570c490f9e0ac813887c718bc2ee82d113da0af21efc40907be0e8a1f0c53f0a6e249a080c4011365025e0808096821f) (ReplayFast.packedGroup 6 0x3dc06c81850f02061a139c0cb01af08bc1db839f07a20f2c4a589690516035c000810f08460ae4174827306d9035e117800701ae0ba61fb823485b706440b2814485af0d9c1c2419d833a060a05fc245012a02fc12641e3884223d204cc0bd013105de20a817710a505260a48979052a078c07142d5837a13042068187059f0644166c24504990a360498294802f001c00b425b889a096a127c031049d05a60b4828c8533002c02240ed88b603b206bc42f01ad09ae2dc80b88247110c09140b98c4e18c405c425380fa0ef2022c04504b600cc02280e7045e094c0b98234827704ec40a4253806207220bbc027105d01162268033008a0fda00bc47b002d0116073825302ee11340188537059e09ac0228298853f009c41e42758a7e2502068c0d1056d04b6195812c81cf0974017827504b5020e04180e713550a6e29b82998a7e2392145c47306fd0a2629f887284eb08fc226426b804e029209ec5370279095608f829b13c1094e0c6824104a323d429988f28483063411c41ff81be104c1fc41e188120f7c33f83c7065e15ea089c1ad02260ee20e0c2b303fe2572022c4c303c2277c20484490382011406f42398a6e08e20c6c007031a14f4120800706c9093e01c8274849711ec37f4241800e05da11fc02f04b906ee20481ba8477091c13083b8847314fc495423786720b12117c2790319089e11387530eaa13cc1ca422783660e5427c84f70ee9082e003820a841b0fbc2ac420b89860782104c06108690586193836c802f005c1d781610746101c18181f9866a0d520b0c3d102c20a7a0f3c409056d035e1db830f12960dcc202844701ad047625e811c824312f40378075065604841ff803f075e0bdc16241e18812197c30087b306f1077e26181a1066627340ef849083630c6c0a940418f0206c402082a90491077624384b083b709bc1a7837883b3130c15282af039e145a0e6c40907420e8c1f283db088a10b20e2c2e103770e8c1d083c3076505d620480f501be02b433f416185e60cea09fc3d9074504d621a805f053900f618f803c824b049409f412d876e1a12092c53f0a6e22e208ec11d13610486137834f0a4d04764e28333139a027c0d0810981c2078206bc75b012e0c5c13940d1847e015e1d883588077104401d403f89760bac148831280770bac1884007801a001a008c199084a1982003c011000e00fc22a820b00760efc22a803f0412001c219800708aa00fc104853f051100ee01d80d0800f00fc09a8011005e00fc0038209049e00ee01f84c30076102418283df0cbe180412b836107f210a402a83468027130c16587a905060d8c1e64007800e00bc00880d10815001e04e80d1000e00c41eb4007813a034422a849307aa035c01f81d300260734125803b0212079c1cf83ff080a001c113843b13760d4c11f831305de0e4c2398057005208ec1de8049012607e40ba82a70b49015e38c872900ae1a7a06bc121023a0a2c2b040d1807e19fc01f83df060a102401d83c9079e035c04383f90742058414a403f807e032c106403f807e032c068822f0a7e0346065803b024a11f4003812d11fa0774017819913b607640b2853b04be034449a412d819600c40ed412581960494008812c824b032c11a80cb037611541ea839f074a049400382070a7e0712092c2e911d100ee01d8125026b082c22a4125807600fe0658125007e04d2105c2d705aa0ca4135822708760b0c1ac41bb8196004c10c403f819600fa09ac9350a6624c201fc5390a6224ca01dc011019604d40e981bb10ae004c46288b111d2123c10588fb07aa0e7c003803b074a203c47b83a9007e06d431388db098209ea105c1bb026a074c0658236838b206414c892c837704d429f81d301960fd20b9c3df059a1bfa09ac1c5026a05cc42c82cf005e08e42204173826a07140b9885f0a7221740f382090812214401a884082e704d400981c502e606ec29c820b0a7206e401782410812079c1294241914a124c1ea81e7073e001c1ff83a51006089c1d4843b1376227c177823e841723b401781e7081222620ddc02f112210240f3825082e723344778173002222020b9c1b9005e229c18283190812079c48c820b037617da09ac1c502e604d429f802f111e10240f38240847310240f3823882e7004c0b9853f109e0044003883f0ffe081c09c81f710c9082624983d503ce09541cf84050eb60b6c4dd835282e714fc00981c502e60cdc20481e70022001c4448879100208240fb8886866f0044017887682e705cc20482cd07be079c018833682e7001c018833f0986009c0178893105620141038157026e05cc0c488670f52109407783cc867f00bc44b43378dfe14ec47341dd804e20e20e2c0cb03ba07140658234838b032c2258013000e14fc06588d3125e20640dc81c503ee24ca174c53f123508362258856825b220c29f887a81a3004c0928493002200ec0684125892604b4092849307aa04b400881e7073e100420383af084e07e4174843b06ba169410682a70ae50b9e241837e82eb051c0ba814885b323bc29988ea852b051c1738148851b07ec4bb427f921e14cc489423d921214cc48341c991ba14cc46f413f827e22ca065c0cb0066096a065c033089900ee065847707aa001c0f3839f083a00ec16c835d09fa15b4257403b83ce0f541cf80cb12b6)) (q (ReplayFast.packedGroup 6 0x20c00c807700c2022c06788eb1216243c18d834b0066054c42d80010275033e00c808300c201dc045801f0066114c13f853306360d2c0678153102d022e0cc89ff038e032a030c019010601760cc80110296120c4b382250fc20bec100855b00c20172041c2e9005a054200cc09b020a020c00c808a811f079c12e40838106041411783df034d020e04782410106023c082822f0062096c01a825d03760004170813c810708bc047808301ef001c11c4083845e023c04580830209024e04f860a8107004429b853b0a7e0f840498941065a182c187814d03c2250c04f82dd0106096c0b8893e811f08bc0038251020a026404782bb0022115401a825d081206ec1d183a1027e0b84086813b000203ea047c22f011e007c08281e1034d020e0fc82f90105027e1d781e1061e0cb4175857b06ae01ec1de408f813e0414008808f03ad03be0118046816f02dc072c537051103460038250819f000442f40b786d221aa00cc4370031018e50283dc8033018c5068019138a003413b40b589fe149a058c129041a0f02049c27d128d023e0478092813f00ac4194093861e10240a481af020e0894071408f89760cac1af408b816a026c29b853f005620f202ac18d04a1012e09e813a804f0abc131819a8023025c008801f87c20b62008c01f045e001c008804b090211f4229823d04a2115423982df004e0544000825b006605c4174809f04fd009e000802704b5012e00f822f012e0154000804b04d50156008822f000e094400f8011011e00040a580b108aa054412d895b04fe0d440dc809304fe115402a84c30026114c4cd8189063a022c11e40b1845e023c138801f00020e2c0588272812700b41744011803e08bc04b814b011e000405b819902ba012c239801101de0b4a008c18101ea065c008404b8332057403b817704e2276c133837500460a2c330804b01fe024c1a080cf074102de00f80010a6e14fc14f825a81630b5410540a1805a20f204fc0b701a1023e00f800104d501fe018825a803f023c04b82d9029608bc03f80e50012023c02a8007013e11cc23e8141033a094423984710276114c11e815105c206a405c815b01620c744e181cb0b8a16e400f8653069202844c981c310f9027e117808f000e0944072808f00aa115409d845312b609fc07b809f05d103de047822f08aa256c13f813b05c2015422984c307c60dc412b899b0cb606240a8841f04050396047809705b208bc003808f00fe039423e825108e611c404d813b047a080c05c81b70b7209fc0b582e1087e0dac1bb40e5820a08bc072821b0412102412740e5811e02d604d809980560542047c22f00fe002404b808f08fa0262047c22f00fe002404b808f013302bc1f0408f811e01541178007012e0f841f985370a7e039411c895b104225044a184c3013e0fda047c09707c2023c23e822f013202ba047c09707c20264117808f015f001c11c822f0a6e14fc227893f03622082047c08f04110266004807e811f08bc03f808f0436093c2038169001203d44ae80e501ea002407c8475021e0ec415c807b086a01242d8838d071e12c2047c0e5045e01fc00480f9012e023c04d803907ed023e0048169000e12ec20481cd07760e8c1d083cb05d60ae4188838f071a07740b280f703fa024c126811901bd01fe12d809900fe11f4239814b011e06740138150811f026403f847d045e001c04b808f05b10266073807f045e0f7c12d803307ed023e047803111b1023e0da809a80ff096c11f814b045e001c0478015048a025c02a81e905fe02d415981fb017a026403f814707620ed41108145068602bc15c81910982256422a41918a5207441cb40af87a6045c05741458986197c4ef82d7041502d60a5822f000e023c00a81e900aa091404b82ff04e20b54105834303a202d4126820f08a902d60f48191028a103c0f58397020202d419e82b8848b096c22a8169011e09c411782db049a052c11f820f800e091400a83d912d2083c08a8387015d06d60da8203847a080c09d426b84b60926018809a811f023c104c09b034f00d412e408f845e023c10d824f081204120b5c03905d1023e117814b011e05aa072c99b07e5023e0038409002a0c340478315034d023e20483d308260e741be80e501be0a0404741a788120e8c1d080ad051a037a0cec1991416069c0c183cd041207a204cc1fb013103be1a2802101dd0506239814103f606720f4c19913c610d412f81e901a605142398182848709241984197837a09aa0c0c19704860602145c24501ea0eb417d426b830e0b3c0c141a7855e0ab40fe81a70335093e07a82a10cd9086e0fe896e83e307c4442420384d6080a0d8c2070351027e1a581b080c7027c4e28063141906a613589ac8163056c17280b082ef09c4178838b0499027e0d489c5141a283c04f416b849e05da07bc16b02d211f44af895d012a0a5206bc21b0425023e04780ae812f08bc173822f01ee025c06b810585d2036601c809b8536072204bc28b076e0c3c004842f0002036404b832d0642277204bc2ad012e0414114809a81ef03dc139c25b022300cc17440f7845e052c07b8455076e001c4b4801481ef08bc1db80f706b2115207bc2f506460b1a06bc0d708a903661db8111062e031a06bc22f05160edc1bf896908fe252c06b830704e6000408783ab01ea) (ReplayFast.packedGroup 6 0xf2024c049098614dc117803d02a20adc0b9802f065a111c081825a8093012413a890a8093026400681250986003c0ac827b0c62195401e802f04b6000402582e305a2264c1a484471075003e1838179001e241c023c53f127d010e0218052808b130c0c281830112010c0708325016a139a021c75b0986060c084818480170ffc238846900ae002a01ec08f045d00ee02e80ae804b001c03c4021812600f200dc15707050056261842a801f026c22a807f05d1002e0588358800b08bc07a8005081201840ba866d01be0004142823b00d22552002c0f5000a0ed41d8800f00160004004803b008e012400a811b024e008400d800d0432038c29b80391179008607a8005076a0ec4007803b0092005408d82b9071e049c08c806700d2001c00085b30632011c0c4800b076e0e940cc80250b4a0084071812501e20e6c1d381f7044e230c17088c0804b144c028876e8043003c00a80f5000a0ed41d8803b008e008433683b70092046c0cc817f05720e3c00380010b660c640c48009074a007c0928981058207cc31385dd012a020413d80a3046212d41bd402181ea00141da83b1001e00ec02480150236049c08c8067008e002c00480e700020e6406d8021030e11d414980768043039c07a801b034607ec04a809f046211c4026401b8382044a00ac0f5000a0ed41d8800f00760124023800900020a7406f821700da05f4141823a801f00141d883b501ea0054007804900fa0212007c005002a000c00783b10042010c012801b008a098c151404581ea19b406e8407054a0aa409381ac803700540028021001e010c012804f076e0ed402280030036039c07a81a10682117c1fc83c50732061c23a8076804b0ec407a829d01be098c2038353024e017c0c980bf0122009200dc01b053a098c141817d048d006e06a828f08be006c0d08340801f00141d883b5001e021615c840707761152010c015000a0ed407a802113c6003c077841a8043011400682190332036200ac045000a0ec41da83b7000e03d400a802101da0ae40078085001a06640754085800a0edc07a8045004203b401083b1076a0ae40078007002a021404a8963045603d410f80a1015a0a9c180855d08a902860b680de810b02f4053829d04c6017c0c982cc80bf098c10a82468043001c00a83b1076a03d401081a10356093c2c984070732049c02481ed05fa017c08a8419053a0a1c03bc56108a9017e0d281ab0342091c126829d017a02ac04a822b009b157c22a4021886a278c12f80d3024e0aa44e68407022e0df2007c4350722278a002c00501f202ea002c00513c203d40cc866103fa01dc4f180c3020203ca002c9e1023e08a407a8005086a278c026839101be02141cf400581ea00140078009021d003e00280f50042003c0874021800a047c003801501520e7a002c9e104d2093c203811f01ea0014000800300420304024812700be0aa40d6800d0141017e12380dc809b029c07a843501d2017c02680c705520792078c981119e03c446840f993c2047c114825512c6098409a40eb801205d4050c0a1043903a601084348177095407a89e1023e0a9413080eb01760372073c0f508320844111821f0129038e20b88c8812704b423f809306990376071812301b9035e0ab831b05c20af41f8862103de17ca067c5c30555030e24187e104ce0dfc10040af912e00bc42a40a1806209b445f409f845208b40a340998532020e20b845080ff121c12540798aca01d409081da80cb273419989c50922077c03c806480470634011825080f7055c17089890baa17a41d2862b01d1018607a8175081207fa011c16b004601fc0d3822f03760004170813a80bb00c401a88448077017c03d843901bd008e018825b004608ba013c03f07fe0c52011c45502d6007c04b80990126027c239816106b10066187840907420ebc01d4011824a003600c800d002203944344019801a004429b81be801b0064008814b00ba130c030819913e20b2c01181d3001a073c1c082c88047006402e84c300c2095c23e819906de02bc013800300461504479890711d604ac43f402380c200640cc802700ba008c165814b0022130c4f8825701ae06f40b3814303e6282c0618003015e06cc11981f11205009e057806100ba0064261825703320b2c0d9847d06de009c2a088f3014223aa013c01900ba01840cc84c304ae282c0a5847d004e030c05782cb03660dbc04140af8a6a006402e80610332130c12b8a0b029611f400889f1059602bc06b8027018606cc1b7811d019e04cc48e89370752206a06bc001039e0e040b140cf80320174261806104ae11f40578199059606cc505836f0296009c06185371202055406b82ed031e23fa013c2ad01fa009a061c4c307be0f32011c4c31416066407e82650286008c33040af8032017403081990596071c2618257045e0f7c07340a5805e096a030c27900c1020e4948939123e020c40e40a1920e2054041c43f057d0186030822f00ba006426180a10032130c04180a48143020c41a408b8052228a030c0610a6e006402e80c30986020e014808e80c314dc0bd405d845e01741fb806080bb020c04580610142017400c40a1803201dc003853f003e08e44a0831b006611340048001015e04f412c81530696250a045c061010614fc05040838a6e018611a800704a2))) (q (q (ReplayFast.packedGroup 5 0x105c227800b0a7e081c00681250a6e008425d800f02ae053c2fb843f124d003e0008820801714fc29b883d000a00ac472400787ee001429f853700722392002c00b0066096c0048007000a113a003c007000a002443f40078a6e00140058533110200240654005801e0264008800b000e007c22a80050a6e08e429f8029127e0ac4012894101ae04f2002c00f003e005400580170026114c18d801b04fe1304002401b800e23cc005834b02a610c2002c011000e005c479800f003e00540058037005a09740a88431000a00744344013800e005c479801108aa003c00f84bd0562004c11e401780221154007801f000e14cc47a8017121a12f415880131211005e299800f0022007c005831b006e00b412e8837004a001440b808d10d50056065800a801f02640088097002a14dc29f820701ca07d409c88210002003c12d40158132004422a8007004e14cc4798015012e0274005800d029600cc01b802d04b609740a880010862005c062801b016601ac11e813107fa0b8c18483c30d661ad4161839e804f0054008800b000e23d448b8455006600dc016825b04ba20dc0008017102e042c48440158132025c0df8099012e21a2008c0110131002e04c800d024a0ba42618099004e00f4017800b012e007c00a804b00020292017c2e9098600f402d80a48053026405c85ef0b720f9c0f789ce804f03dc068402580060262007c15f0a6e003c0884003845e001c0f180250006113c4404025804e0ba401280290062237c0b9802f114d00a6103805907860e8c204823e804f000406540258002096a00ec099019e028a009c09904f602e2005c099001a049422a801d016e00a4009818d0132052c03284c300160094037856500ea0cac1a4835b07da09bc02180730a4e14940c4819f004e00fc20180cd046e0b7410982d10c52179c4bf808b1069009e195806f05ee15b41628071056a018c2ae400b803a00a400984c3087a08bc04c84c3056e10141f6802708d20f2c005835913a20fbc022855d0312081414b823c803b00a422a801d0082009400f40418052115400e812f05d900760c684c301320ac429b853f047205bc49f401388aa08bc04c814b03b200a4261820b056e10141588013003a0fb40ca8041054e28141f4804708d20f2c1ac83ef0ab9011e26182b7080a0a44185875b07120bf2020c0990296076412140298052063411c8055005300a404c800d024a011c02480290132003409284c30296007c22a822f002a0adc243899900960ffc20283ed0162002c1ac800103b2004c020808704a5011e04c84c3003e05bc11e8537008d012606484c3007900a602484c30052) (ReplayFast.packedGroup 2 0x113c001800d024a14fc1038005124a23840c58031026e21840ab80008007105c0038005001e026c01884090a7e071400080030ffd0006000804a801f002c20b800d001e004401a800103aa14fc1fd88ab031601ea008c0050535003e00280108017001c00284bb00160ccc4ef800f002314fc01d400f800e)) (q (ReplayFast.packedGroup 1 0xe04d8023010500060008009089a00141244001853203dc20b8007089e081c00080030cfe0f0c02c801904b5000e002829b006a0faa000c00b082e) (ReplayFast.packedGroup 0 0x45e00140018001000d000e14c8417000a000a003c0230391)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16324 : (runProg 6 (evenMask 217) (s16324,get4 s16324 0) p16324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h67 h89 h122 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s16324 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z6778 u125 125),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1356 u89 89) u122 122),Z2328,Z3521⟩,⟨⟨Z403,(R (R Z7352 u89 89) u125 125),Z403,Z403⟩,(R u96 Z1599 96),(R u113 Z2555 113),Z3873⟩,⟨⟨Z719,(R Z7714 u89 89),Z719,Z719⟩,Z1868,Z2821,Z5152⟩,⟨(R (R Z1089 u69 69) u81 81),(R u48 Z2048 48),Z3163,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z6882 u122 122) u125 125),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u96 Z1444 96),(R u112 Z2377 112),Z3633⟩,⟨⟨Z522,(R Z7440 u89 89),Z522,Z522⟩,(R u32 Z1636 32),Z2664,Z4779⟩,⟨⟨Z774,(R Z7753 u125 125),Z774,Z774⟩,Z1950,Z2866,Z5247⟩,⟨Z1131,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3235,Z6122⟩⟩,⟨⟨⟨Z263,(R Z7071 u89 89),Z263,Z263⟩,Z1486,(R u112 Z2430 112),Z3724⟩,⟨⟨Z606,(R Z7578 u89 89),Z606,Z606⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 Z2720 113),Z5061⟩,⟨⟨Z927,(R (R Z7847 u122 122) u125 125),Z927,Z927⟩,Z1971,(R u57 (R u49 Z2913 49) 57),Z5298⟩,⟨Z1187,(R Z2188 u122 122),Z3339,(R Z6358 u89 89)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z7136 u125 125),(R u67 Z332 67),(R u67 Z332 67)⟩,(R u96 Z1546 96),(R u112 Z2476 112),Z3823⟩,⟨⟨(R Z668 u69 69),(R Z7651 u125 125),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1822,Z2778,Z5103⟩,⟨Z1015,Z2014,(R Z3051 u121 121),Z5720⟩,⟨(R u96 Z1236 96),(R u48 Z2260 48),Z3454,(R Z6506 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z6800,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1375,Z2339,Z3534⟩,⟨⟨Z471,(R Z7397 u125 125),Z471,Z471⟩,(R u96 Z1603 96),(R u113 Z2604 113),Z3877⟩,⟨⟨Z735,(R (R Z7722 u89 89) u125 125),Z735,Z735⟩,(R u5 Z1875 5),Z2828,Z5183⟩,⟨Z1095,(R u112 Z2064 112),Z3167,(R Z6018 u122 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z6935 u89 89),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,(R u96 Z1451 96),(R u112 Z2389 112),Z3642⟩,⟨⟨(R u67 Z547 67),(R Z7465 u122 122),(R u67 Z547 67),(R u67 Z547 67)⟩,(R u96 Z1645 96),Z2672,Z4910⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7779 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1955,Z2888,Z5260⟩,⟨Z1140,Z2145,(R u48 (R u32 Z3274 32) 48),(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7095,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1515 u89 89) u125 125),(R u112 Z2435 112),Z3760⟩,⟨⟨Z618,(R (R Z7585 u89 89) u122 122),Z618,Z618⟩,(R (R Z1761 u66 66) u97 97),Z2749,Z5065⟩,⟨(R (R Z934 u66 66) u81 81),Z1977,Z2965,Z5306⟩,⟨Z1195,Z2217,Z3395,Z6386⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z7245 u89 89) u122 122),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1556 96),(R u112 Z2481 112),Z3831⟩,⟨⟨Z677,(R Z7689 u89 89),Z677,Z677⟩,Z1845,Z2783,Z5122⟩,⟨Z1030,Z2018,Z3077,Z5743⟩,⟨(R u96 Z1244 96),(R u112 Z2274 112),Z3489,Z6570⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z6832 u89 89),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1407 u89 89),(R u48 Z2351 48),Z3614⟩,⟨⟨Z501,(R Z7412 u89 89),Z501,Z501⟩,(R u96 Z1607 96),(R u113 Z2614 113),Z3881⟩,⟨⟨Z739,(R Z7728 u89 89),Z739,Z739⟩,(R (R Z1919 u69 69) u97 97),Z2836,Z5197⟩,⟨Z1122,(R u112 Z2071 112),Z3184,Z6054⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z6981 u125 125),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,(R u96 Z1458 96),(R u48 Z2405 48),Z3651⟩,⟨⟨Z565,(R Z7514 u89 89),Z565,Z565⟩,(R u96 Z1650 96),Z2677,Z4932⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7815 u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1959,(R u57 (R u49 Z2895 49) 57),Z5264⟩,⟨Z1147,Z2166,(R u112 (R u96 Z3300 96) 112),Z6302⟩⟩,⟨⟨⟨Z300,(R Z7107 u89 89),Z300,Z300⟩,(R u32 Z1521 32),(R u48 Z2457 48),Z3764⟩,⟨⟨(R u5 Z632 5),(R Z7596 u125 125),(R u5 Z632 5),(R u5 Z632 5)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2764,Z5069⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z1996,Z3031,Z5543⟩,⟨Z1200,Z2227,Z3427,Z6414⟩⟩,⟨⟨⟨Z374,(R Z7284 u122 122),Z374,Z374⟩,(R u32 Z1573 32),(R u113 Z2506 113),Z3859⟩,⟨⟨Z695,(R Z7698 u89 89),Z695,Z695⟩,Z1852,Z2787,Z5139⟩,⟨Z1038,Z2024,Z3103,Z5764⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2281 112),Z3498,(R Z6642 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6862 u125 125),Z158,Z158⟩,(R u32 Z1430 32),(R u48 Z2363 48),Z3618⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7434 u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1629 32),Z2628,Z4751⟩,⟨⟨Z764,(R (R Z7732 u89 89) u125 125),Z764,Z764⟩,Z1924,Z2840,Z5224⟩,⟨Z1127,Z2110,Z3226,Z6076⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z7015 u125 125),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,Z1482,(R u48 Z2410 48),Z3677⟩,⟨⟨Z591,(R (R Z7565 u122 122) u125 125),Z591,Z591⟩,(R u96 Z1658 96),(R u113 Z2708 113),Z5057⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7820 u122 122),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1967,(R u57 (R u49 Z2904 49) 57),Z5272⟩,⟨Z1167,Z2177,Z3328,Z6322⟩⟩,⟨⟨⟨(R u5 Z314 5),(R Z7124 u89 89),(R u5 Z314 5),(R u5 Z314 5)⟩,(R u32 Z1532 32),(R u48 Z2471 48),Z3813⟩,⟨⟨Z654,(R Z7634 u89 89),Z654,Z654⟩,(R u67 Z1798 67),Z2773,Z5083⟩,⟨Z993,Z2006,(R Z3046 u121 121),Z5658⟩,⟨(R u32 Z1221 32),Z2231,Z3436,(R Z6482 u122 122)⟩⟩,⟨⟨⟨Z380,(R Z7331 u125 125),Z380,Z380⟩,(R u32 Z1578 32),(R u113 Z2549 113),Z3863⟩,⟨⟨Z704,(R (R Z7709 u89 89) u122 122),Z704,Z704⟩,Z1860,Z2807,Z5144⟩,⟨Z1042,Z2028,Z3109,Z5883⟩,⟨Z1327,Z2310,Z3506,(R Z6686 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z6782 u89 89),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R Z1359 u122 122),Z2330,Z3528⟩,⟨⟨Z404,(R Z7376 u125 125),Z404,Z404⟩,(R u96 Z1600 96),(R u113 Z2558 113),Z3874⟩,⟨⟨Z720,(R (R Z7715 u89 89) u122 122),Z720,Z720⟩,Z1869,Z2822,Z5160⟩,⟨(R (R Z1091 u69 69) u81 81),(R u48 Z2050 48),Z3164,Z5990⟩⟩,⟨⟨⟨(R u67 Z173 67),Z6889,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u96 Z1445 96),(R u112 Z2378 112),Z3635⟩,⟨⟨Z531,(R (R Z7441 u89 89) u122 122),Z531,Z531⟩,(R u32 Z1642 32),Z2666,Z4854⟩,⟨⟨Z775,(R Z7760 u122 122),Z775,Z775⟩,Z1951,Z2867,Z5253⟩,⟨Z1133,(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z3260 u125 125),(R Z6126 u89 89)⟩⟩,⟨⟨⟨Z289,(R Z7079 u122 122),Z289,Z289⟩,Z1500,(R u112 Z2431 112),Z3756⟩,⟨⟨Z612,(R Z7579 u89 89),Z612,Z612⟩,Z1749,(R u113 Z2726 113),Z5062⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7850 u122 122) u125 125),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1973,(R u57 Z2947 57),Z5303⟩,⟨Z1188,Z2189,Z3357,Z6362⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z7149 u122 122),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1547 96),(R u112 Z2477 112),Z3827⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7664 u122 122),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1828,Z2780,Z5104⟩,⟨Z1027,Z2015,Z3054,Z5727⟩,⟨(R u96 Z1238 96),(R u48 Z2261 48),Z3455,(R (R Z6524 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z6807 u89 89),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1380,(R Z2345 u125 125),Z3555⟩,⟨⟨Z472,(R Z7400 u89 89),Z472,Z472⟩,(R u96 Z1604 96),(R u113 Z2605 113),Z3878⟩,⟨⟨Z736,(R (R Z7724 u89 89) u122 122),Z736,Z736⟩,(R (R Z1892 u33 33) u53 53),Z2830,Z5184⟩,⟨Z1102,(R u112 Z2065 112),Z3175,Z6022⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z6945 u125 125),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,(R u96 Z1452 96),(R u48 Z2402 48),Z3644⟩,⟨⟨(R u67 Z555 67),(R Z7482 u125 125),(R u67 Z555 67),(R u67 Z555 67)⟩,(R u96 Z1646 96),Z2673,Z4916⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7795 u122 122) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1956,Z2890,Z5261⟩,⟨Z1141,Z2146,(R u48 (R u32 Z3280 32) 48),Z6274⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7096 u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1517 u89 89) u125 125),(R u112 Z2436 112),Z3761⟩,⟨⟨Z621,(R Z7586 u89 89),Z621,Z621⟩,(R (R Z1762 u66 66) u97 97),Z2754,Z5066⟩,⟨Z936,Z1989,Z2999,Z5368⟩,⟨Z1196,Z2218,Z3397,(R Z6398 u125 125)⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R Z7247 u89 89) u125 125),(R u67 Z345 67),(R u67 Z345 67)⟩,(R u96 Z1557 96),(R u112 Z2483 112),Z3832⟩,⟨⟨Z678,(R (R Z7694 u89 89) u122 122),Z678,Z678⟩,Z1846,Z2784,Z5127⟩,⟨Z1031,Z2019,Z3078,Z5744⟩,⟨(R u96 Z1245 96),(R u112 Z2275 112),Z3491,Z6606⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z6833 u89 89),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u32 Z1419 32),(R u48 Z2352 48),Z3615⟩,⟨⟨Z504,(R Z7422 u125 125),Z504,Z504⟩,(R u96 Z1608 96),(R u113 Z2615 113),Z3883⟩,⟨⟨Z740,(R (R Z7729 u89 89) u125 125),Z740,Z740⟩,(R (R Z1920 u69 69) u97 97),Z2837,Z5203⟩,⟨Z1124,(R u112 Z2074 112),(R (R Z3207 u122 122) u125 125),(R Z6058 u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6982 u89 89),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,Z1466,(R u48 Z2407 48),Z3654⟩,⟨⟨Z567,(R (R Z7519 u89 89) u122 122),Z567,Z567⟩,(R u96 Z1652 96),Z2678,Z4942⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7816 u122 122) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1960,(R u57 (R u49 Z2898 49) 57),Z5265⟩,⟨Z1148,Z2167,(R u112 (R u96 Z3306 96) 112),(R Z6306 u89 89)⟩⟩,⟨⟨⟨Z308,Z7110,Z308,Z308⟩,(R u32 Z1522 32),(R u48 Z2458 48),Z3799⟩,⟨⟨(R u5 Z633 5),(R Z7611 u125 125),(R u5 Z633 5),(R u5 Z633 5)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2768,Z5071⟩,⟨Z967,Z1997,Z3032,Z5547⟩,⟨(R u32 Z1209 32),Z2228,Z3430,(R Z6446 u125 125)⟩⟩,⟨⟨⟨Z377,(R (R Z7291 u122 122) u125 125),Z377,Z377⟩,(R u32 Z1574 32),(R u113 Z2507 113),Z3860⟩,⟨⟨Z697,(R (R Z7702 u89 89) u122 122),Z697,Z697⟩,Z1856,Z2795,Z5140⟩,⟨Z1039,Z2025,(R Z3104 u122 122),Z5767⟩,⟨Z1307,(R u112 Z2287 112),Z3500,(R Z6650 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6864,Z159,Z159⟩,(R u32 Z1431 32),(R u48 Z2364 48),Z3619⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7435 u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1631 32),Z2645,Z4757⟩,⟨⟨Z765,(R Z7747 u125 125),Z765,Z765⟩,Z1930,Z2841,Z5230⟩,⟨Z1128,(R (R Z2130 u97 97) u121 121),Z3232,(R Z6090 u122 122)⟩⟩,⟨⟨⟨Z247,(R Z7031 u122 122),Z247,Z247⟩,Z1483,(R u48 Z2411 48),Z3680⟩,⟨⟨Z593,(R Z7566 u125 125),Z593,Z593⟩,Z1712,(R u113 Z2713 113),Z5058⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7824 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1968,(R u57 (R u49 Z2908 49) 57),Z5280⟩,⟨Z1177,Z2180,Z3333,Z6330⟩⟩,⟨⟨⟨(R u5 Z315 5),(R (R Z7125 u89 89) u122 122),(R u5 Z315 5),(R u5 Z315 5)⟩,(R u32 Z1533 32),(R u112 Z2472 112),Z3816⟩,⟨⟨Z660,(R Z7635 u89 89),Z660,Z660⟩,(R Z1812 u97 97),Z2774,Z5091⟩,⟨Z999,Z2007,(R Z3047 u121 121),Z5709⟩,⟨(R u96 Z1229 96),Z2240,Z3437,(R Z6490 u125 125)⟩⟩,⟨⟨⟨Z383,(R Z7345 u89 89),Z383,Z383⟩,(R u32 Z1580 32),(R u113 Z2551 113),Z3864⟩,⟨⟨Z706,(R Z7710 u89 89),Z706,Z706⟩,Z1865,(R (R Z2810 u51 51) u53 53),Z5145⟩,⟨(R (R Z1064 u17 17) u53 53),Z2029,(R u57 Z3112 57),(R Z5943 u122 122)⟩,⟨Z1347,Z2311,Z3510,(R Z6698 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z6792 u125 125),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1360,Z2332,Z3531⟩,⟨⟨Z405,(R Z7380 u122 122),Z405,Z405⟩,(R u96 Z1601 96),(R u113 Z2602 113),Z3875⟩,⟨⟨Z721,(R (R Z7717 u89 89) u125 125),Z721,Z721⟩,Z1870,Z2823,Z5167⟩,⟨(R (R Z1093 u69 69) u81 81),(R u112 Z2058 112),Z3165,Z5994⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6893,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1446 96),(R u112 Z2385 112),Z3639⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7442 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1643 96),Z2670,Z4863⟩,⟨⟨Z777,(R Z7762 u125 125),Z777,Z777⟩,Z1953,Z2879,Z5258⟩,⟨Z1137,Z2136,(R Z3261 u125 125),Z6142⟩⟩,⟨⟨⟨Z293,(R Z7081 u125 125),Z293,Z293⟩,Z1506,(R u112 Z2432 112),Z3758⟩,⟨⟨Z613,(R Z7580 u89 89),Z613,Z613⟩,(R Z1759 u97 97),Z2734,Z5063⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7851 u125 125),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1975,Z2958,Z5304⟩,⟨Z1189,Z2204,Z3359,Z6366⟩⟩,⟨⟨⟨Z336,(R (R Z7171 u122 122) u125 125),Z336,Z336⟩,(R u96 Z1548 96),(R u112 Z2478 112),Z3829⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7686 u122 122) u125 125),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1834,Z2781,Z5110⟩,⟨Z1028,Z2016,Z3067,Z5733⟩,⟨(R u96 Z1241 96),(R u112 Z2269 112),Z3456,(R (R Z6530 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z6815 u122 122),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1383,(R u48 Z2349 48),Z3572⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7408 u122 122),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1605 96),(R u113 Z2612 113),Z3879⟩,⟨⟨Z737,(R (R Z7726 u89 89) u125 125),Z737,Z737⟩,Z1899,Z2833,Z5185⟩,⟨Z1119,(R u112 Z2067 112),Z3181,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z6971 u89 89),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,(R u96 Z1456 96),(R u48 Z2403 48),Z3645⟩,⟨⟨(R u67 Z556 67),(R Z7486 u122 122),(R u67 Z556 67),(R u67 Z556 67)⟩,(R u96 Z1648 96),Z2674,Z4921⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7807 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1957,Z2891,Z5262⟩,⟨Z1143,Z2156,(R u48 (R u32 Z3283 32) 48),(R Z6282 u122 122)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7104 u122 122),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1518 u89 89) u125 125),(R u112 Z2437 112),Z3762⟩,⟨⟨Z622,(R (R Z7587 u89 89) u125 125),Z622,Z622⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2757 u50 50) u53 53),Z5067⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z1992,(R u57 Z3000 57),Z5459⟩,⟨Z1197,Z2219,Z3399,(R Z6406 u89 89)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z7252,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1559 96),(R u112 Z2485 112),Z3854⟩,⟨⟨Z679,(R Z7695 u89 89),Z679,Z679⟩,Z1847,Z2785,Z5133⟩,⟨Z1036,Z2020,Z3086,Z5745⟩,⟨(R u96 Z1247 96),(R u112 Z2279 112),Z3495,(R Z6618 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R (R Z6836 u89 89) u122 122),(R u67 Z139 67),(R u67 Z139 67)⟩,(R u32 Z1425 32),(R u48 Z2361 48),Z3616⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z7431 u122 122),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u32 Z1627 32),(R u113 Z2616 113),Z3885⟩,⟨⟨Z762,(R (R Z7730 u89 89) u122 122),Z762,Z762⟩,(R (R Z1922 u69 69) u97 97),Z2838,Z5211⟩,⟨Z1125,(R u112 Z2076 112),(R Z3208 u125 125),Z6070⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R (R Z6989 u89 89) u122 122),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,Z1476,(R u48 Z2408 48),Z3668⟩,⟨⟨Z588,(R (R Z7521 u89 89) u125 125),Z588,Z588⟩,(R u96 Z1653 96),Z2679,Z4943⟩,⟨⟨Z883,(R Z7817 u125 125),Z883,Z883⟩,Z1963,(R u57 (R u49 Z2901 49) 57),Z5266⟩,⟨Z1160,Z2169,(R u112 (R u96 Z3309 96) 112),Z6310⟩⟩,⟨⟨⟨Z309,(R Z7117 u125 125),Z309,Z309⟩,(R u32 Z1523 32),(R u48 Z2462 48),Z3800⟩,⟨⟨Z634,(R Z7627 u122 122),Z634,Z634⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2769,Z5072⟩,⟨Z989,Z2002,Z3035,Z5550⟩,⟨(R u32 Z1215 32),Z2229,Z3433,Z6462⟩⟩,⟨⟨⟨Z378,(R Z7304 u122 122),Z378,Z378⟩,(R u32 Z1575 32),(R u113 Z2511 113),Z3861⟩,⟨⟨Z702,(R (R Z7704 u89 89) u125 125),Z702,Z702⟩,Z1857,Z2796,Z5142⟩,⟨Z1040,Z2026,(R u57 Z3106 57),Z5785⟩,⟨Z1315,Z2295,Z3503,(R Z6670 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6866 u122 122),Z161,Z161⟩,(R u32 Z1432 32),(R u112 Z2375 112),Z3620⟩,⟨⟨Z512,(R Z7436 u89 89),Z512,Z512⟩,(R u32 Z1632 32),Z2646,Z4763⟩,⟨⟨Z771,Z7749,Z771,Z771⟩,Z1943,Z2864,Z5236⟩,⟨Z1129,(R (R Z2131 u73 73) u97 97),Z3233,(R Z6098 u125 125)⟩⟩,⟨⟨⟨Z261,(R (R Z7035 u122 122) u125 125),Z261,Z261⟩,Z1484,(R u112 Z2428 112),Z3716⟩,⟨⟨Z594,(R Z7567 u89 89),Z594,Z594⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u113 Z2714 113),Z5059⟩,⟨⟨Z920,(R (R Z7831 u122 122) u125 125),Z920,Z920⟩,Z1969,(R u57 (R u49 Z2910 49) 57),Z5287⟩,⟨Z1178,Z2184,Z3335,(R Z6338 u122 122)⟩⟩,⟨⟨⟨(R u5 Z316 5),(R Z7126 u89 89),(R u5 Z316 5),(R u5 Z316 5)⟩,(R u32 Z1534 32),(R u112 Z2473 112),Z3820⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7640 u89 89) u122 122),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1818,Z2775,Z5097⟩,⟨Z1005,Z2009,(R Z3048 u121 121),Z5712⟩,⟨(R u96 Z1232 96),(R u48 Z2249 48),Z3439,(R Z6498 u89 89)⟩⟩,⟨⟨⟨Z392,(R Z7349 u89 89),Z392,Z392⟩,(R u32 Z1581 32),(R u113 Z2552 113),Z3866⟩,⟨⟨Z714,(R (R Z7711 u89 89) u125 125),Z714,Z714⟩,Z1866,Z2816,Z5146⟩,⟨Z1070,(R u48 Z2039 48),Z3115,Z5954⟩,⟨Z1350,Z2314,Z3512,(R (R Z6708 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z6793,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1374,Z2334,Z3533⟩,⟨⟨Z459,(R (R Z7396 u122 122) u125 125),Z459,Z459⟩,(R u96 Z1602 96),(R u113 Z2603 113),Z3876⟩,⟨⟨Z723,(R (R Z7720 u89 89) u122 122),Z723,Z723⟩,Z1871,Z2827,Z5178⟩,⟨(R (R Z1094 u69 69) u81 81),(R u112 Z2061 112),Z3166,Z6014⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z6934,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,(R u96 Z1450 96),(R u112 Z2387 112),Z3641⟩,⟨⟨(R u67 Z543 67),(R (R Z7443 u89 89) u125 125),(R u67 Z543 67),(R u67 Z543 67)⟩,(R u96 Z1644 96),Z2671,Z4904⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7767 u122 122) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1954,Z2887,Z5259⟩,⟨Z1138,Z2144,Z3262,(R Z6166 u125 125)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7094 u125 125),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1514 u89 89) u125 125),(R u112 Z2434 112),Z3759⟩,⟨⟨Z616,(R Z7584 u89 89),Z616,Z616⟩,(R (R Z1760 u66 66) u97 97),Z2748,Z5064⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7852 u122 122) u125 125),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1976,Z2959,Z5305⟩,⟨Z1190,Z2212,Z3394,Z6382⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z7201 u125 125),(R u67 Z343 67),(R u67 Z343 67)⟩,(R u96 Z1549 96),(R u112 Z2480 112),Z3830⟩,⟨⟨Z676,(R Z7687 u125 125),Z676,Z676⟩,Z1844,Z2782,Z5116⟩,⟨Z1029,Z2017,Z3075,Z5738⟩,⟨(R u96 Z1242 96),(R u112 Z2273 112),Z3488,(R (R Z6532 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z6831 u89 89),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1405,(R u48 Z2350 48),Z3613⟩,⟨⟨Z498,(R Z7410 u125 125),Z498,Z498⟩,(R u96 Z1606 96),(R u113 Z2613 113),Z3880⟩,⟨⟨Z738,(R (R Z7727 u89 89) u122 122),Z738,Z738⟩,(R Z1918 u97 97),Z2834,Z5186⟩,⟨Z1121,(R u112 Z2070 112),Z3182,Z6042⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z6974,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,(R u96 Z1457 96),(R u48 Z2404 48),Z3649⟩,⟨⟨(R Z561 u73 73),(R (R Z7487 u122 122) u125 125),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1649 96),Z2675,Z4926⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7814 u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1958,Z2892,Z5263⟩,⟨Z1145,Z2164,(R u48 (R u32 Z3284 32) 48),(R Z6290 u125 125)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7106 u125 125),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1520 32),(R u48 Z2456 48),Z3763⟩,⟨⟨Z628,Z7592,Z628,Z628⟩,Z1765,(R (R Z2759 u50 50) u53 53),Z5068⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z1993,Z3005,Z5537⟩,⟨Z1199,Z2226,Z3420,Z6410⟩⟩,⟨⟨⟨Z372,Z7273,Z372,Z372⟩,(R u96 Z1560 96),(R u112 Z2487 112),Z3858⟩,⟨⟨Z680,(R (R Z7696 u89 89) u125 125),Z680,Z680⟩,Z1850,Z2786,Z5138⟩,⟨Z1037,Z2021,(R Z3101 u122 122),Z5746⟩,⟨(R u57 Z1258 57),(R u112 Z2280 112),Z3496,(R Z6626 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6838 u89 89) u125 125),Z141,Z141⟩,(R u32 Z1426 32),(R u48 Z2362 48),Z3617⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7433 u125 125),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u32 Z1628 32),(R u113 Z2617 113),Z3886⟩,⟨⟨Z763,(R (R (R Z7731 u89 89) u122 122) u125 125),Z763,Z763⟩,(R (R Z1923 u69 69) u97 97),Z2839,Z5217⟩,⟨Z1126,Z2079,Z3222,Z6074⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R (R Z6991 u89 89) u125 125),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,Z1480,(R u48 Z2409 48),Z3675⟩,⟨⟨Z590,(R Z7543 u122 122),Z590,Z590⟩,(R u96 Z1655 96),Z2680,Z5007⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7818,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1966,(R u57 (R u49 Z2902 49) 57),Z5267⟩,⟨Z1161,Z2171,(R u112 (R u96 Z3310 96) 112),Z6314⟩⟩,⟨⟨⟨Z310,(R Z7120 u89 89),Z310,Z310⟩,(R u32 Z1531 32),(R u48 Z2466 48),Z3811⟩,⟨⟨(R u5 Z638 5),(R (R Z7631 u122 122) u125 125),(R u5 Z638 5),(R u5 Z638 5)⟩,Z1796,Z2770,Z5077⟩,⟨Z992,Z2004,Z3044,Z5603⟩,⟨(R u32 Z1218 32),Z2230,Z3434,Z6466⟩⟩,⟨⟨⟨Z379,(R Z7306 u125 125),Z379,Z379⟩,(R u32 Z1576 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3862⟩,⟨⟨Z703,(R Z7706 u89 89),Z703,Z703⟩,Z1858,Z2797,Z5143⟩,⟨Z1041,Z2027,Z3108,Z5879⟩,⟨Z1316,Z2305,Z3505,(R Z6678 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6871 u122 122),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1440 96),(R u112 Z2376 112),Z3632⟩,⟨⟨Z518,(R Z7438 u89 89),Z518,Z518⟩,(R u32 Z1633 32),(R (R Z2651 u50 50) u51 51),Z4773⟩,⟨⟨Z773,(R Z7751 u122 122),Z773,Z773⟩,Z1948,Z2865,Z5242⟩,⟨Z1130,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3234,Z6110⟩⟩,⟨⟨⟨Z262,(R Z7067 u125 125),Z262,Z262⟩,Z1485,(R u112 Z2429 112),Z3719⟩,⟨⟨Z605,Z7570,Z605,Z605⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2719 113),Z5060⟩,⟨⟨Z922,(R (R Z7841 u122 122) u125 125),Z922,Z922⟩,Z1970,(R u57 (R u49 Z2911 49) 57),Z5293⟩,⟨Z1186,(R Z2185 u122 122),Z3337,(R Z6346 u125 125)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R Z7127 u89 89) u125 125),(R u67 Z331 67),(R u67 Z331 67)⟩,(R u32 Z1535 32),(R u112 Z2474 112),Z3821⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7642 u89 89) u125 125),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1821,Z2776,Z5100⟩,⟨Z1014,Z2010,(R Z3049 u121 121),Z5716⟩,⟨(R u96 Z1235 96),(R u48 Z2255 48),Z3452,(R Z6502 u89 89)⟩⟩,⟨⟨⟨Z400,(R (R Z7350 u89 89) u122 122),Z400,Z400⟩,(R u32 Z1582 32),(R u113 Z2554 113),Z3868⟩,⟨⟨Z715,(R Z7712 u89 89),Z715,Z715⟩,Z1867,Z2820,Z5147⟩,⟨Z1077,(R u48 Z2045 48),Z3121,Z5970⟩,⟨(R (R Z1355 u89 89) u122 122),Z2326,Z3514,(R Z6747 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16324 ok16324)
