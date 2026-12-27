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
private def s30362 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3219847) (lf 9076707919149887209540) (lf 1171593)) (node (lf 90673421238059478307651596) (lf 9371909855430677545006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1157560355171254308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 891790796242960398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671497359) (lf 9371765728147973521432) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412501) (lf 9298239987019668127816) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 1157560357318737988) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 9076707892761608142868) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 7379481342685233922078) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 1157536164036034568) (lf 16980091061) (lf 16980091061)) (node (lf 14967070875) (lf 7748326140072920563720) (lf 14967070875) (lf 14967070875)) (node (lf 2105585) (lf 7305793443383040573466) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 7896107275837910876200) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 1044923634168954900) (lf 127008023060679) (lf 127008023060679)) (node (lf 1712289) (lf 765688905822715916) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 945849385739501610) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989886728896521) (lf 6198808649475800924176) (lf 8560235117180634153034) (lf 1188989886728896521)) (node (lf 8707709976289488486540) (lf 9371900851529957670964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967755) (lf 141298385190950) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007367613317292) (lf 909805197839646734) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 82209907356971112272592904) (lf 6715326497336932417564) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 9372062994310682837068) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1044946175029739594) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 7305676347593705472022) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120409073901723) (lf 7822257243650597011486) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 1157515273583230988) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 945830694041829384) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 9076743924857162055706) (lf 3440913) (lf 3440913))) (node (node (lf 161631296618535) (lf 9298239969427482083368) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125765) (lf 909815645481811990) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 882782500563746828) (lf 15638257831) (lf 15638257831)) (node (lf 3408201) (lf 7748542331546732412970) (lf 3408201) (lf 3408201)))) (node (node (node (lf 614413) (lf 7822320286348798918672) (lf 614413) (lf 614413)) (node (lf 105015105904783) (lf 8855364996966898057270) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 1157560355573907498) (lf 5436465229) (lf 5436465229)) (node (lf 8855513644349823500462) (lf 693635709831168020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 6862972507520915324956) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 1157555961688080488) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114833115) (lf 7748542320551616135190) (lf 17114833115) (lf 17114833115))) (node (node (lf 86322065875085) (lf 9371873817837565493278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548473) (lf 141296640360460) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 945830696323792904) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 1044925280483164196) (lf 3473693) (lf 3473693))) (node (node (lf 89464347826477860678582280) (lf 9298077842039919706156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 765700457674129434) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 5682263785514463297550) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539291) (lf 1044942872669356082) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112711552868493) (lf 6198817661073102192664) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 8855419042361449857082) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 141303216980018) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 891794094777843732) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100615985504407) (lf 9371864809538799108124) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 1157502079175065608) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 7748263089678137262088) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002892771967038) (lf 7305676349792728727578) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52231030431767) (lf 8855220874082240544808) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521466949) (lf 909815644944941070) (lf 178126521466949) (lf 178126521466949)) (node (lf 729169) (lf 7453160222693544607756) (lf 729169) (lf 729169)) (node (lf 3326247) (lf 1062940778772709414) (lf 3326247) (lf 3326247))) (node (node (lf 8560118009301034123400) (lf 8043618181331607306286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 1157560354500165658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 8559982882616152113166) (lf 1958123) (lf 1958123)) (node (lf 3375473) (lf 1107996566926999602) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1237135) (lf 3441021) (lf 945863681672626244) (lf 1237135)) (node (lf 130304007577771) (lf 9372080992216517935150) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 141298384650278) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 1062927584633176078) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892837519) (lf 9371846792941266337816) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593222676) (lf 8855365009061525962828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 1157540566243360838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 1044916485195890708) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080612379) (lf 7822230222052832739358) (lf 2080612379) (lf 2080612379)) (node (lf 4228341815) (lf 1157552656710696968) (lf 4228341815) (lf 4228341815)) (node (lf 14698504347) (lf 9076491713382424199176) (lf 14698504347) (lf 14698504347)) (node (lf 3350935) (lf 8781532969282489057306) (lf 3350935) (lf 3350935))) (node (node (lf 160531650773029) (lf 9371846801737359360040) (lf 160531650773029) (lf 160531650773029)) (node (lf 15503843527) (lf 141297177231380) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 765688910251900940) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 93466273398826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 7379409277394614468624) (lf 9076743951245441122378) (lf 13490069641)) (node (lf 61026184060967) (lf 9372026952319524274228) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439695047) (lf 93467145814058) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 945833994858676238) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 7600770212876601507868) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 9150666037728258162766) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 111061479882826) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028512710705334) (lf 8781415873493153955862) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119859250954395) (lf 9150422816960100646942) (lf 119859250954395) (lf 119859250954395)) (node (lf 516157) (lf 1157518572118163468) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 74774575726600) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 9076843004048964386842) (lf 3178773) (lf 3178773))) (node (node (lf 11745435815) (lf 7600842279266732589100) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035269) (lf 1157552657650221078) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 891789699818504204) (lf 16577781959) (lf 16577781959)) (node (lf 3539273) (lf 8560235099588448108586) (lf 3539273) (lf 3539273)))) (node (node (node (lf 352283) (lf 9371864802941729341456) (lf 352283) (lf 352283)) (node (lf 7010555477762724118670) (lf 9371900852629469298742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 141300398063666) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 7748371182666264117268) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772373) (lf 9371765730346996776988) (lf 116558702772373) (lf 116558702772373)) (node (lf 16711622839) (lf 9372026973210245202010) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1157555961956515948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 15772377275) (lf 945838392905187350) (lf 15772377275) (lf 15772377275))) (node (node (lf 8117414157133615939732) (lf 8855419026968287068190) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515697) (lf 1157507577135939598) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 5534662810227242549260) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 9076707901557701165092) (lf 3408159) (lf 3408159))) (node (node (lf 92919941079177) (lf 9371873825534146887724) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 1157532866709061658) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 8707529813608332689422) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440993) (lf 1107993268392067122) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112161729937549) (lf 7822131139562495524888) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686383) (lf 9372026955618059157562) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 141303753916466) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 81371645493268) (lf 958515) (lf 958515))) (node (node (lf 118209782161559) (lf 9298140883638609985564) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 725162012505718792) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 7453124191697502322696) (lf 14564368537) (lf 14564368537)) (node (lf 17114718431) (lf 8781415875692177211418) (lf 17114718431) (lf 17114718431))) (node (node (lf 86441664369572614550798350) (lf 7379508369780556333096) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125358017413317) (lf 1157552657113350158) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827037) (lf 7748326142271943819276) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 882796794214907942) (lf 3162411) (lf 3162411))) (node (node (lf 1342104577880981547) (lf 9371846805035894243374) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724082829) (lf 882795697723179044) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925291) (lf 747675606824828942) (lf 1925291) (lf 1925291)) (node (lf 3482023) (lf 115456506216498) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1630359) (lf 3359103) (lf 9076861041537218084932) (lf 1630359)) (node (lf 103915460059277) (lf 8855256909476329340980) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 909818394999078950) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 7453367389375915655182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 9371900836136794882072) (lf 1187857) (lf 1187857)) (node (lf 103366442524836) (lf 8855392030659290234956) (lf 103366442524836) (lf 103366442524836)) (node (lf 121510330785941) (lf 1157555959406379078) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 8559982887014198624278) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 7600878300367170224158) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 141296371925000) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 7453250292487068925960) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 8707755000186771390490) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 7896134297435675148328) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 747686058896179222) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 909804095509250060) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 7748515309948968140842) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001391241) (lf 7379454313390888255504) (lf 1071967769774112842) (lf 92919001391241)) (node (lf 61026049777679) (lf 7600959378354602573878) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 909820594022334506) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 1062927585170522126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 9372081009808703979598) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 1157552661676752978) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 891795194289471510) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025429) (lf 7896107270340352737310) (lf 33537051025429) (lf 33537051025429)) (node (lf 499761) (lf 1157533965281181708) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 882780301540491272) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 1071941381495046170) (lf 3408153) (lf 3408153))) (node (node (lf 12282355879) (lf 8043618180232095678508) (lf 12282355879) (lf 12282355879)) (node (lf 128106595131529) (lf 1157555956185153558) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8560235083095773691916) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 9076743933653255077930) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1946296333) (lf 9372026932528314974224) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959783715618958) (lf 9150666024534118629430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 111061479538738) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 7305676346494193844244) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 7822257242551085383708) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157560360137310318) (lf 5973385289) (lf 5973385289)) (node (lf 138554170359994) (lf 738675009069023258) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 17044242358287) (lf 9372026940224896368670) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 1157516373229092878) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 7453124193896525578252) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 765703199473877030) (lf 3227941) (lf 3227941))) (node (node (lf 128104984289445) (lf 9372062976718496792620) (lf 128104984289445) (lf 128104984289445)) (node (lf 128657491869899) (lf 945844442769276954) (lf 128657491869899) (lf 128657491869899)) (node (lf 9150666052579048063144) (lf 7748308128972945932302) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539297) (lf 1062958370958917682) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2080514063) (lf 6715371531134182948888) (lf 2080514063) (lf 2080514063)) (node (lf 11879653521) (lf 8855365006862502707272) (lf 11879653521) (lf 11879653521)) (node (lf 14363033811) (lf 945863684692525124) (lf 14363033811) (lf 14363033811)) (node (lf 8389599349) (lf 8707745989688981749780) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 6715371534432717832222) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1157516372826439688) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 6272559592575707807752) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105473) (lf 891797393312727066) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104910) (lf 7896026211044618059816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 141296774578190) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 9076491715581447454732) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 8781596026274342125606) (lf 3506477) (lf 3506477))) (node (node (lf 128655344107691) (lf 7822347324439237607470) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306960629963) (lf 909817295487451172) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 9076545759876487626766) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375481) (lf 127551134302258) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 22541666230281) (lf 6715299469142098378768) (lf 9076707920249398837318) (lf 22541666230281)) (node (lf 130303739076749) (lf 7822320306140008218676) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 1044926383820439590) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 7453376396575170412558) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854089) (lf 6198817663272125448220) (lf 26939175854089) (lf 26939175854089)) (node (lf 846777897163456660) (lf 9150666036628746534988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990910679573217476) (lf 945866977925742625) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775440055) (lf 9076491721079005593622) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 6107389979) (lf 9371765731446508404766) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 725162012774154252) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9076563770976462258184) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 909811794909413402) (lf 3211529) (lf 3211529))) (node (node (lf 125355869667493) (lf 8855401018067335692328) (lf 125355869667493) (lf 125355869667493)) (node (lf 99135754527527676485877828) (lf 141297310908438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1062977070777794724) (lf 76973598982156) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 7748524317148222898218) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652559497) (lf 7896026197850478526480) (lf 1062964968565866578) (lf 900812294652559497)) (node (lf 131403519221927) (lf 9371846809433940754486) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 1157554858015686698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143362735) (lf 6272568606372032331796) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46731190542357) (lf 6862945485923151052828) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 9372026969911710318676) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 141301337981010) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 82471157121046) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85835946946058649289785356) (lf 8043699237328807100446) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564857) (lf 1157552656979132428) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 8560199052099731406856) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 765702099962249252) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 9150485875051465343020) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 1157560354231730198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 9076743917160580661260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 1107978974741299242) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217707533) (lf 6198808653873847435288) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 141301337702450) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107217) (lf 8781415872393642328084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 9371783744745506291740) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107371) (lf 141302814277665) (lf 12685107371) (lf 12685107371)) (node (lf 5973286937) (lf 6272523563778688778248) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498287898684) (lf 747682208323780634) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52228882915343) (lf 7379472340983537303592) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 882794047180668942) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 6051198665889813790732) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 891803990382493734) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 7822239238048180518958) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 1157554856941944858) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 6272586617472006963214) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 1044946171204288562) (lf 3342697) (lf 3342697)))) (node (node (node (lf 3154370575) (lf 7896017195049270280216) (lf 3154370575) (lf 3154370575)) (node (lf 1378133375436881971) (lf 8855401035659521736776) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158341) (lf 1157554859760517188) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 891794097865015316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 8043537107742221467678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1157532865501102088) (lf 12685107357) (lf 12685107357)) (node (lf 14832853195) (lf 675614714251886600) (lf 14832853195) (lf 14832853195)) (node (lf 1056881) (lf 1062934181702942746) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 8043618178033072422952) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 725164212334313492) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 747674507313201164) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 1107976775718043686) (lf 3391797) (lf 3391797))) (node (node (lf 59926403964965) (lf 9371873826633658515502) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 1157552658589745188) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 7453250295785603809294) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473785) (lf 135247850012722) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 1237129) (lf 3375485) (lf 8560235113882099269700) (lf 1237129)) (node (lf 90673421238059478307602444) (lf 9150666020136072118318) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 765703206922960934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 909805195020877838) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 8043618169236979400728) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 9372026963314640552008) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 909835987185123398) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523817079) (lf 8707809040083765051412) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576584) (lf 7600842271570151194654) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 945844441561317384) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 8559982879317617229832) (lf 14698569931) (lf 14698569931)) (node (lf 3187075) (lf 7748515301152875118618) (lf 3187075) (lf 3187075))) (node (node (lf 1319065) (lf 8855337967672552390696) (lf 1319065) (lf 1319065)) (node (lf 14430052551) (lf 1157552657516003348) (lf 14430052551) (lf 14430052551)) (node (lf 9445732885817342951584) (lf 7231889365801174908940) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473729) (lf 1044928579018047530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188989886728962057) (lf 6862891436130552741904) (lf 8707809069770579001418) (lf 1188989886728962057)) (node (lf 8707709974640019669132) (lf 9371909858729212428340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 1107976778603741222) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 9076707889463073259534) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 6862900449926877265948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 9372081008709192351820) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 1157552661139882058) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371723990) (lf 7453250300183650320406) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 102265185861787) (lf 7896044219945569435678) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 747686058225090572) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1044909887320375304) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 8707908122574102265882) (lf 3457297) (lf 3457297))) (node (node (lf 161631833489447) (lf 9372026945722454507560) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147973) (lf 1157536164975558678) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9076680866765797359628) (lf 16577847527) (lf 16577847527)) (node (lf 3424585) (lf 8560199070791429079082) (lf 3424585) (lf 3424585)))) (node (node (node (lf 221199) (lf 7896107262643771342864) (lf 221199) (lf 221199)) (node (lf 131404458746027) (lf 9150512902146787754038) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965263) (lf 107756703334433) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762365821102) (lf 7748326146669990330388) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 6862999529118679597084) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 9372062999808240975958) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 127554154299496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980336827) (lf 8560199059796312801302) (lf 16980336827) (lf 16980336827))) (node (node (lf 121506572230797) (lf 8043735266125826129950) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 1157560353560641548) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1044909888126124040) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 1062939679261081636) (lf 3490077) (lf 3490077))) (node (node (lf 89464347826477860678565896) (lf 9371864818334892130348) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302231115) (lf 1157518573057687578) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 666610813532012558) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 1062957271447273522) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552966797) (lf 6641539518842936737816) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9150566947541339553850) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 10805477426) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 909808493555761172) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118208171548823) (lf 9371900838335818137628) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 725157614459142152) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 630578722407284744) (lf 14564384921) (lf 14564384921)) (node (lf 17114783983) (lf 7748398207562563272730) (lf 17114783983) (lf 17114783983))) (node (node (lf 86440483642843358226989070) (lf 9150368779262130241576) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111747322053) (lf 1157536164438687758) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 675616917704327180) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 1071947978161668134) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034107016) (lf 7600959373956556062766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 747687708901818404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 8781343811501069385742) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 1044950569250865202) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1368207) (lf 3473789) (lf 9076743947946906239044) (lf 1368207)) (node (lf 103915460059301) (lf 7527091336166825705524) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806795) (lf 1157532867514368038) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091565) (lf 1071934784022134798) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892968591) (lf 9371864807339775852568) (lf 13892968591) (lf 13892968591)) (node (lf 101716973625493) (lf 9150512914241415659596) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1044943976006484038) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 1062930883705405460) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 7896017198347805163550) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1157554855733985288) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 747672308289945608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 882790197145141274) (lf 3416479) (lf 3416479))) (node (node (lf 160532187643941) (lf 8855355982071061905448) (lf 160532187643941) (lf 160532187643941)) (node (lf 15503909063) (lf 725164212468531222) (lf 15503909063) (lf 15503909063)) (node (lf 15705358564) (lf 9076563773175485513740) (lf 15705358564) (lf 15705358564)) (node (lf 3178821) (lf 1107978974740758570) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342651529) (lf 7895918111459421437968) (lf 1044946172009840714) (lf 11342651529)) (node (lf 25841409253391) (lf 9372062981116543303732) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 141298653085738) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 9076743918260092289038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059469) (lf 7822131141761518780444) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 9298239990318203011150) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 141300801110090) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 765694407810039830) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119859250970779) (lf 9297996769550045495326) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 88520081686540) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 1107960283043086344) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 8781713113267584204826) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 8855220876281263800364) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455598217) (lf 1062938032812687382) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 7748542315054057996300) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 8707809052178392956970) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614427) (lf 9371873810140984098832) (lf 614427) (lf 614427)) (node (lf 8781505959783715651750) (lf 8855401025763917086774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965257) (lf 108862456250418) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 9076536755975767752724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313385109) (lf 7379535384781250838556) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622761) (lf 9372063002007264231514) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 141303082811500) (lf 5973401685) (lf 5973401685)) (node (lf 139654890078426) (lf 1062931983217033238) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 8117414157133615939724) (lf 9150566932148176764958) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 725164211931660302) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 5682236762817187397644) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 945846089486581796) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 9150666019036560490540) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398221003) (lf 891801247240732698) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789159081) (lf 666610817961197582) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473761) (lf 909835981346619442) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112161730035853) (lf 7895918115857467949080) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686313) (lf 9372062984415078187066) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 891820489163980868) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 974931) (lf 1107966880112853012) (lf 974931) (lf 974931))) (node (node (lf 14429708439) (lf 9371927859933582409756) (lf 14429708439) (lf 14429708439)) (node (lf 4094074909) (lf 1157507576733286408) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 7748272096877392019464) (lf 16711885001) (lf 16711885001)) (node (lf 17114718399) (lf 765696606833295386) (lf 17114718399) (lf 17114718399))) (node (node (lf 86441664369572614550765582) (lf 7822230227550390878248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125358554284229) (lf 1157554856136638478) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827033) (lf 8559982881516640485388) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 891803993469665318) (lf 3244331) (lf 3244331))) (node (node (lf 102816082665643) (lf 7600977388355065577518) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1157532867380150308) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 7453232281387094294542) (lf 15772246187) (lf 15772246187)) (node (lf 3506545) (lf 1108000964973576242) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1630375) (lf 3383707) (lf 7748542346939895201862) (lf 1630375)) (node (lf 130303739125901) (lf 9297978767246163886132) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232104534031) (lf 1157536166049300518) (lf 52232104534031) (lf 52232104534031)) (node (lf 130307497500845) (lf 7748515294555805351950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 9372026936926361485336) (lf 9346855575561) (lf 9346855575561)) (node (lf 103366442524820) (lf 9371900864724097204300) (lf 103366442524820) (lf 103366442524820)) (node (lf 117112149942421) (lf 108862456627270) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 8707556839604143472662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3959676955) (lf 7896026205547059920926) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 1157560353292206088) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 7748398197666958622728) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 8781541976481743814682) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 8855364989270316662824) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1157516373765963798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 945832893065084940) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 8560172049193664806954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187435657) (lf 7895963147455695224848) (lf 1107996566927343690) (lf 110511187435657)) (node (lf 97318524510375) (lf 7896107283534492270646) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717199) (lf 1157536166317735978) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 9076861011850404134926) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252833928) (lf 9297870667660967264284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287310998) (lf 9371909876321398472788) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 1157554860700041298) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 909809593067388950) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237069845) (lf 8043681222930297585694) (lf 51129237069845) (lf 51129237069845)) (node (lf 466993) (lf 909815644810723340) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 7453376393276635529224) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 1107970178648277018) (lf 3424537) (lf 3424537))) (node (node (lf 15503581351) (lf 7527172396562072010796) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769540) (lf 88520753315862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 8707809035685718540300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539277) (lf 1044928579823796266) (lf 3539277) (lf 3539277)))) (node (node (node (lf 5167751181) (lf 9372062961325334003728) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 9372026953419035902006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 111059332055090) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 7453250299084138692628) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650343447) (lf 8043618171436002656284) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 135250735710324) (lf 8120901717) (lf 8120901717)) (node (lf 139653681987770) (lf 6272640667264605274138) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 34636696870935) (lf 9372062969021915398174) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 1157518572252381198) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 7748272099076415275020) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 7748398214159633039398) (lf 3309861) (lf 3309861))) (node (node (lf 101716168319113) (lf 9372080991117006307372) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1157540563290570778) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8707538820807587446798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178857) (lf 1071965570347876402) (lf 3178857) (lf 3178857)))) (node (node (node (lf 25840603766799) (lf 7379454317788934766616) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 9150512912042392404040) (lf 16174686353) (lf 16174686353)) (node (lf 14631469267) (lf 1157540566109143108) (lf 14631469267) (lf 14631469267)) (node (lf 8121131061) (lf 882786898610257940) (lf 8121131061) (lf 8121131061))) (node (node (lf 13745439023113) (lf 6862945487022662680606) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 1157518571849728008) (lf 8389107741) (lf 8389107741)) (node (lf 104575551798932480008470554) (lf 666607514997129224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056895) (lf 909811792090644506) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843072142) (lf 8855256902879259574312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468220762757857351) (lf 1157560353694859278) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 6125057699778824273932) (lf 1810641) (lf 1810641)) (node (lf 3522861) (lf 945847188998209574) (lf 3522861) (lf 3522861))) (node (node (lf 128655344124075) (lf 8855364992568851546158) (lf 128655344124075) (lf 128655344124075)) (node (lf 121509793849485) (lf 1157536165915082788) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 765690005334343694) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408249) (lf 1108013059601662002) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 40133852274697) (lf 7822104113566684741648) (lf 945864781184254022) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 9371846808334429126708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271330831) (lf 1157552658723962918) (lf 61029271330831) (lf 61029271330831)) (node (lf 8855504637150434525356) (lf 891790799330131982) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 6346391615862070296604) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 9298239989218691383372) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 945866983227408458) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775308983) (lf 7453223278585886048278) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 7379535385880762466334) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1157507577001721868) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 882780298319118344) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 8560235090792355086362) (lf 3293449) (lf 3293449))) (node (node (lf 125356406538405) (lf 9150548923247225389096) (lf 125356406538405) (lf 125356406538405)) (node (lf 99135754527527676485877768) (lf 882794047717539862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1107962482066341900) (lf 16040927463) (lf 16040927463)) (node (lf 3260743) (lf 8707755008982864412714) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122893) (lf 9150404794865009737744) (lf 1071972167820623954) (lf 122893)) (node (lf 105015105904807) (lf 9371864823832450269238) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 1157555957527330858) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 675621311321653268) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 7379454319987958022172) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 9372062998708729348180) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 1108000967859552338) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 7453367393773962166294) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280084) (lf 9371864810638310735902) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1157554856002420748) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 909801899304763400) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 765702104391434276) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 9371846803936382615596) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 738678859909857306) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 1044912087149379596) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424597) (lf 891820483057057842) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217805837) (lf 6862891440528599253016) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 8043699252721969889338) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 127554154201138) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 765693308298412052) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1252047979033067543) (lf 7822320292945868685340) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325099) (lf 141303082745889) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 630578717978099720) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 9076545766473557393434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431771) (lf 9297933724652820332584) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 1157532865903755278) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 7453151215494289850380) (lf 778321) (lf 778321)) (node (lf 3227943) (lf 909818389160411174) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 7896026214343152943150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928820162629) (lf 1071945232335880218) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941739) (lf 693632411296284686) (lf 1941739) (lf 1941739)) (node (lf 3244397) (lf 1062960569982206002) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5301854223) (lf 7379517368183718068248) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1157555959272161348) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 7748542319452104507412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84122774184073) (lf 6862963501421172195358) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 891801246032773128) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 7453160220494521352200) (lf 14967070931) (lf 14967070931)) (node (lf 2105599) (lf 1071941381091901466) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 7527172394363048755240) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1157516373631746068) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 7231871351402665394188) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 882798990016790570) (lf 3424565) (lf 3424565))) (node (node (lf 59926403964941) (lf 8855392014166615818286) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 1157554857613033508) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 7748398200965493506062) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506553) (lf 7748542345840383574084) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1368201) (lf 3391869) (lf 8707809066472044118084) (lf 1368201)) (node (lf 97318390292645) (lf 9372026949020989390894) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1157518573862993958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 945833992576712718) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892722831) (lf 7822320290746845429784) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337380) (lf 9372062992111659581512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1157536168196784198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147479) (lf 945837293393559572) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161560200) (lf 8043564129339985739806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 1157540562082611208) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 8707556831907562078216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 8560172040397571784730) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 9150485872852442087464) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1157554856539291668) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 7453250294686092181516) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 1062942977795964970) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10268844169) (lf 6198817656675055681552) (lf 8781596046065551425610) (lf 10268844169)) (node (lf 8707709976289488437388) (lf 9150666023434607001652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 1157560355305472038) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 8560235084195285319694) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 7379409283991684235292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 9150548944137946316878) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 1157554860163170378) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371723958) (lf 7748398205363540017174) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 119857371906203) (lf 8043618172535514284062) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 1157516373094875148) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1062924286098292744) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 8781695098869074690074) (lf 3490065) (lf 3490065))) (node (node (lf 161631833538599) (lf 9372062974519473537064) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 945844442500841494) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 7453376395475658784780) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 909820591002435626) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352271) (lf 9150485859658302554128) (lf 352271) (lf 352271)) (node (lf 131403384971407) (lf 9371873831031705026614) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465169) (lf 107762944606258) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762097385646) (lf 8707556838504631844884) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136348821) (lf 6863008536317934354460) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9372081014206750490710) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 141302814376040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114685659) (lf 909809595886157846) (lf 17114685659) (lf 17114685659))) (node (node (lf 121506572181645) (lf 9371900839435329765406) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548449) (lf 725160913396727822) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1062924286635638792) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 90167738515492) (lf 3522845) (lf 3522845))) (node (node (lf 97318121824421) (lf 8855364991469339918380) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107553867) (lf 88521021210650) (lf 6107553867) (lf 6107553867)) (node (lf 128108474212521) (lf 7453151216593801478158) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375457) (lf 1071964470836232242) (lf 3375457) (lf 3375457)))) (node (node (node (lf 94568470151309) (lf 6862900447727854010392) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702697) (lf 9298140900131284402234) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 17247928370) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 945837291111596052) (lf 974965) (lf 974965))) (node (node (lf 12282175639) (lf 8855419025868775440412) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 1157503178686709768) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 5682236760618164142088) (lf 14564368585) (lf 14564368585)) (node (lf 17114783967) (lf 8560054946807259938842) (lf 17114783967) (lf 17114783967))) (node (node (lf 86441664234464075638292494) (lf 9371729708147047514152) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 125907840344261) (lf 945844441963970574) (lf 125907840344261) (lf 125907840344261)) (node (lf 663585) (lf 6272586616372495335436) (lf 663585) (lf 663585)) (node (lf 3457321) (lf 91267250143270) (lf 3457321) (lf 3457321))) (node (node (lf 1400875) (lf 8855337970971087274030) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1157516374705487908) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 693632415725469710) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 1062964968028782642) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1630351) (lf 3506557) (lf 1044942873474957380) (lf 1630351)) (node (lf 95119232770189) (lf 7600878312461798129716) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104534087) (lf 891803996489564198) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057627309) (lf 78073110609934) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198828687) (lf 7822347312344609701912) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 9298086866831360507980) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 1157552660871446598) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440148023) (lf 6272586621870053474326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 6863008537417445982238) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 1157555955245629448) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 765686706799460360) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 9076680874462378754074) (lf 3449251) (lf 3449251))) (node (node (lf 160532187676709) (lf 9298077839840896450600) (lf 160532187676709) (lf 160532187676709)) (node (lf 1035945575865450695) (lf 738678859641421846) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906709733) (lf 882782497342373900) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490135177) (lf 8043492064049366286352) (lf 9076843030437243453514) (lf 13490135177)) (node (lf 61026049810471) (lf 9372080995515052818484) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1157532867782803498) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043718479918) (lf 1044913186661007374) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674566190327676371080) (lf 7895918118056491204636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322663) (lf 9372026966613175435342) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1157560357721391178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 9076563778673043652630) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 9371783745845017919518) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 882794047046451212) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 7453367386077380771848) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 1062934182240288794) (lf 3293463) (lf 3293463))) (node (node (lf 12282306727) (lf 9371729710346070769708) (lf 12282306727) (lf 12282306727)) (node (lf 128107668906181) (lf 1157554856673509398) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 909804098328018956) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 8781596028473365381162) (lf 3391821) (lf 3391821)))) (node (node (node (lf 614443) (lf 9371900831738748370960) (lf 614443) (lf 614443)) (node (lf 8781442908838841073806) (lf 9150548930943806783542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 141300532297778) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991999184976) (lf 765693303869227028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 116560313417877) (lf 7527109337371195686940) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416622745) (lf 9298276037806919712880) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 1157560360003092588) (lf 8120901719) (lf 8120901719)) (node (lf 139654890078394) (lf 1107967979625021462) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 8117414157133615890572) (lf 9298140884738121613342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105529) (lf 738678859104550926) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 6272532573176966791180) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 1044925281288912932) (lf 3178789) (lf 3178789))) (node (node (lf 128104447402121) (lf 9298239971626505338924) (lf 128104447402121) (lf 128104447402121)) (node (lf 128656686547147) (lf 909815645750247450) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835670185) (lf 5682272792713718054926) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490145) (lf 945864778902454322) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918828892453732493) (lf 8043492068447412797464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 1157533969039278148) (lf 120410953392339) (lf 120410953392339)) (node (lf 974899) (lf 7453367392674450538516) (lf 974899) (lf 974899))) (node (node (lf 14429905047) (lf 9372026939125384740892) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 725164211529007112) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 639585921662042120) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 9076563780872066908186) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191075032088930599054) (lf 7379517376979811090472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125358554316997) (lf 1157555955648282638) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105567) (lf 8707556834106585333772) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 909818391979180070) (lf 3391789) (lf 3391789))) (node (node (lf 102266259734699) (lf 8855355985369596788782) (lf 102266259734699) (lf 102266259734699)) (node (lf 130305886871749) (lf 891802896977936420) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7748380186566983991310) (lf 1941613) (lf 1941613)) (node (lf 3539313) (lf 1062977062656868402) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 891803995751956616) (lf 3539327) (lf 8560199086184591867974) (lf 891803995751956616)) (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 945847192018108454) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 882783600075374606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854093) (lf 9372062965723380514840) (lf 26939175854093) (lf 26939175854093)) (node (lf 101167217803412) (lf 9371909871923351961676) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307415701) (lf 141300532674630) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672215) (lf 8781343815899115896854) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6107160603) (lf 8043600158137004769310) (lf 6107160603) (lf 6107160603)) (node (lf 4228243487) (lf 725157614727577612) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 8560054936911655288840) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 891797396399898650) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 9150512894450206359592) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1157518572789252118) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1044912086343630860) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 882798993238163498) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110512261177481) (lf 7822230214356251344912) (lf 8707908153360427843666) (lf 110512261177481)) (node (lf 97318524510351) (lf 8855337975369133785142) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 945849391041364010) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452495) (lf 1071934784425279502) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 9371657643955939688476) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9371927890719907987540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1157555960211685458) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 945838390623223830) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025421) (lf 9150485867354883948574) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 945844441829752844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7748524298456525225992) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 747687701452734500) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531660455) (lf 7822320301741961707564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7969930299079227113608) (lf 141297311449110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 8781596011980690964492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 1062942978333311018) (lf 3359055) (lf 3359055)))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 141300800766002) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 7748398204264028389396) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836387863) (lf 8855274910680699322396) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 88520082333708) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 141303753916532) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 747682203894595610) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882915351) (lf 9372080983420424912926) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 88520215904270) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 639588120685297676) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 765703203903062054) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160357) (lf 9371756733043346669614) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 1044923634571608090) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 9076473702282449567758) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211625) (lf 108859436351538) (lf 3211625) (lf 3211625)))) (node (node (node (lf 43432789811215) (lf 7895963151853741735960) (lf 43432789811215) (lf 43432789811215)) (node (lf 3691421747) (lf 9371873840927309676616) (lf 3691421747) (lf 3691421747)) (node (lf 14631485651) (lf 1044942876494856260) (lf 14631485651) (lf 14631485651)) (node (lf 8389566549) (lf 9076680871163843870740) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107210772) (lf 7379454321087469649950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 88519813251080) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955624935450) (lf 7453151213295266594824) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1056893) (lf 945840589646479386) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 9150404808059149271080) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 725162013311025172) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 738667308058443788) (lf 2105565) (lf 2105565)) (node (lf 3162419) (lf 1044926380800540710) (lf 3162419) (lf 3162419))) (node (node (lf 1417261) (lf 9150512897748741242926) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 945846092506480676) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 7231889366900686536718) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424633) (lf 129750157590578) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 40134926016521) (lf 7895891089861657165840) (lf 1044943972986585158) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 9371864822732938641460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 1157554857747251238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368015970476) (lf 7748542316153569624078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44533509398537) (lf 6420178592157042720796) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772698647) (lf 9372026965513663807564) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573217428) (lf 945866981079924810) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204310323415) (lf 765694403380854806) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 120407194837147) (lf 7527109338470707314718) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 725164211797442572) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 891787497708077064) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8707809043382299934746) (lf 3326217) (lf 3326217))) (node (node (lf 125356406571173) (lf 9371909852132142661672) (lf 125356406571173) (lf 125356406571173)) (node (lf 99135754527527676485861384) (lf 891801246972297238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 7453367388276404027404) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 891806192492920874) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221197) (lf 9371765723749927010320) (lf 1108000964973854802) (lf 221197)) (node (lf 96218744414351) (lf 7822347328837284118582) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 93466273333281) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 7453160227091591118868) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1243039678521868309) (lf 6862963500321660567580) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1157560358258262098) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 7748515298953851863062) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280076) (lf 8043708244528061857822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 1157555955514064908) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 9076707886164538376200) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 909817289648783396) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 7600977387255553949740) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 747686059164614682) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 1062926485658894348) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424599) (lf 909834881834975282) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 7895909108658213191704) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 8043708259921224646714) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 141302814277682) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 9076563777573532024852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1252047979033116695) (lf 9371846795140289593372) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12550758555) (lf 17247928353) (lf 12550758555) (lf 12550758555)) (node (lf 14564384981) (lf 7231754255613330292744) (lf 14564384981) (lf 14564384981)) (node (lf 1153060608667254972) (lf 765696602404110362) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 34636696838159) (lf 7379481348182792060968) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 891801246435426318) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 666609718449569804) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 945847186716246054) (lf 3260711) (lf 3260711))) (node (node (lf 8560081976655523119240) (lf 9150404811357684154414) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 88521021751322) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7305604285601620901902) (lf 15906726091) (lf 15906726091)) (node (lf 3244399) (lf 1071967769371164722) (lf 3244399) (lf 3244399)))) (node (node (node (lf 5301985295) (lf 7600878297068635340824) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 9371909869724328706120) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 107762944999492) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 8560199058696801173524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007061) (lf 8043555122140730982430) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 1157533965012746248) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 693629112761401352) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 84670180376602) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 7600959370658021179432) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 88520618557460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 8707610877302113878028) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 891806189405749290) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 9371900848231422787630) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1157555957124677668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 765690009763528718) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539321) (lf 8560199085085080240196) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 1630345) (lf 3416479) (lf 8781596042767016542276) (lf 1630345)) (node (lf 97318390292621) (lf 9372062977818008420398) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 91270270042150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 1044913185855258638) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 7896107267041817853976) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 9372081006510169096264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 945864784204152902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 9076743921558627172372) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 6715425577628246376478) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 1044923633363648520) (lf 16980091037) (lf 16980091037)) (node (lf 14698569883) (lf 693629117190586376) (lf 14698569883) (lf 14698569883)) (node (lf 3285391) (lf 8707745992987516633114) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 1157555956050935828) (lf 14430101703) (lf 14430101703)) (node (lf 1925349) (lf 7748398199865981878284) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 1071950177184923690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342585993) (lf 6862900443329807499280) (lf 945866980207509578) (lf 11342585993)) (node (lf 1433647) (lf 9298239976024551850036) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 93469293297706) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 8707809036785230168078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 7526983236581629083676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 9371909873022863589454) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 1157555959674814538) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 8560054944608236683286) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 981886983952629915) (lf 8855274911780210950174) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 765700456734605324) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1071931485487251464) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 1044919783730774042) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 9372080988917983051816) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 1044923634303172630) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7748524300655548481548) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 9076707904856236048426) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614415) (lf 9371846788543219826704) (lf 614415) (lf 614415)) (node (lf 131403384938639) (lf 8855392018564662329398) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 107760797122610) (lf 7583965261) (lf 7583965261)) (node (lf 9372022478413690945710) (lf 693635714260353044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 98966516727957) (lf 7527091322972686172188) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639145) (lf 9150666044325327929434) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1157560359734657128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114554555) (lf 9076707893861119770646) (lf 17114554555) (lf 17114554555))) (node (node (lf 8117288054694580748428) (lf 8043744273325080887326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105533) (lf 1157506477624295438) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 5460875833932270125068) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 909817292467552292) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 9298086849239174463532) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486237360290627659) (lf 141297579343898) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803273) (lf 7748299121773691174926) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408225) (lf 107759924707378) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112160656195725) (lf 7379409281792660979736) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702673) (lf 9371927876426256826426) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 135250735710258) (lf 50033618231379) (lf 50033618231379)) (node (lf 958547) (lf 1044916484390141972) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 9150566931048665137180) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 1157506477221642248) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 639585917232857096) (lf 16711885013) (lf 16711885013)) (node (lf 17114783935) (lf 8707628899397204787226) (lf 17114783935) (lf 17114783935))) (node (node (lf 86441664369572614550798358) (lf 6862999535715749363752) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 1157540562485264398) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 693631311784656908) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 1107976775717503014) (lf 3522857) (lf 3522857))) (node (node (lf 3154485291) (lf 9150485876150976970798) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 1157518573728776228) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925323) (lf 9076491716680959082510) (lf 1925323) (lf 1925323)) (node (lf 3457393) (lf 1071972167417741362) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1368215) (lf 3539325) (lf 1062957271984472132) (lf 1368215)) (node (lf 130303739125925) (lf 7896026217641687826484) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 1157533967026012198) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 1107963581577969678) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354318991) (lf 9371873814539030609944) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 846777897163456660) (lf 9371873843126332932172) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785989) (lf 1157554859894734918) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 7748326147769501958166) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107144219) (lf 7379517371482252951582) (lf 6107144219) (lf 6107144219)) (node (lf 8523341883) (lf 88519813791752) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 7305676339897124077576) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8560181047596826542106) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 9371864816135868874792) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1157515274254319638) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 891789696731332620) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 7453367404769078444074) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490266249) (lf 8855148803294062952464) (lf 1062960570519355466) (lf 13490266249)) (node (lf 61026049810447) (lf 8043618185729653817398) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491851) (lf 1157533967294447658) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 9076842997451894620174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096552431766) (lf 9372062995410194464846) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 1044950573076250706) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 882787994900512790) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944730714125) (lf 7600959365160463040542) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 1157532865769537548) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 7748515291257270468616) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 9076861018447473901594) (lf 3326231) (lf 3326231))) (node (node (lf 15503532199) (lf 9371765739143089799212) (lf 15503532199) (lf 15503532199)) (node (lf 119310502109321) (lf 1071945232067444758) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 9076707888363561631756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 945849388021465130) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 9371909838938003128336) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 9371909859828724056118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 111055640870945) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 7231889370199221420052) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 954862087519273109) (lf 7600896313666168111132) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 141303217029230) (lf 5973401625) (lf 5973401625)) (node (lf 1144052859522465978) (lf 738675004639838234) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 1302559) (lf 9371927861033094037534) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 1157515273717448718) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 639588116256112652) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 1062939679798427684) (lf 3195173) (lf 3195173))) (node (node (lf 97318121808009) (lf 9372026947921477763116) (lf 97318121808009) (lf 97318121808009)) (node (lf 128657491853515) (lf 1157536165243994138) (lf 128657491853515) (lf 128657491853515)) (node (lf 9150666052579048063176) (lf 7453160223793056235534) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3514795) (lf 1044943972181000242) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171471) (lf 6641584554839210524696) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9371864833728054919240) (lf 16174686381) (lf 16174686381)) (node (lf 119861130461395) (lf 1157536168062566468) (lf 119861130461395) (lf 119861130461395)) (node (lf 679987) (lf 7748515297854340235284) (lf 679987) (lf 679987))) (node (node (lf 963870386419859607) (lf 9372062967922403770396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 747686057956655112) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 9076437670186895654920) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 882790193923768346) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843104918) (lf 7600878305864728363048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 88520216444942) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 693631316213841932) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 9076707902657212792870) (lf 3457325) (lf 3457325))) (node (node (lf 128654538801323) (lf 9371864819434403758126) (lf 128654538801323) (lf 128654538801323)) (node (lf 112713566560397) (lf 1157533966891794468) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 747675611254013966) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 1071984262045827122) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1122313) (lf 5829855753602429288464) (lf 909835984165224518) (lf 1122313)) (node (lf 103915460010125) (lf 8043618184630142189620) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330887) (lf 1157540564095877158) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368016167116) (lf 9076680867865308987406) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898509) (lf 9372080980121890029592) (lf 44531361898509) (lf 44531361898509)) (node (lf 103366241058964) (lf 9371927886321861476428) (lf 103366241058964) (lf 103366241058964)) (node (lf 121510330671253) (lf 1157560357452955718) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 693636813771980822) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 9150404802561591132190) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1157506477490077708) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 765686711228645384) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 8560199061995336056858) (lf 3178761) (lf 3178761))) (node (node (lf 98967590600869) (lf 9371873823335123632168) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259970569) (lf 88520752775190) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1062926485121548300) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 7453376411968333201450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261243017) (lf 7379517363785671557136) (lf 1044950570056351826) (lf 110512261243017)) (node (lf 131403519221931) (lf 9150485880549023481910) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491791) (lf 1157552658992398378) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452463) (lf 1107963581578510350) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 6641584557038233780252) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 9298239993616737894484) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 115459526393938) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 1044917583901769750) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 9371846796239801221150) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 1157540562351046668) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 891787500795248648) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 8707610890496253411364) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 7896107278036934131756) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 1107974029086474262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 945832895347048460) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162451) (lf 1071950177588068394) (lf 3162451) (lf 3162451)))) (node (node (node (lf 42333143965709) (lf 5829873772398985314328) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 115459526115378) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 8560054943508725055508) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 9297996768450533867548) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 88520753422358) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 5682227753418909384712) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 7748380193164053757978) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 34636696870927) (lf 6641602578033813061672) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 141296774037518) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 5682263784414951669772) (lf 778333) (lf 778333)) (node (lf 3162407) (lf 882796790993535014) (lf 3162407) (lf 3162407))) (node (node (lf 128104447385737) (lf 7600878309163263246382) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1157552657918656538) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 6125012664882062114830) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309929) (lf 945866977925742642) (lf 3309929) (lf 3309929)))) (node (node (node (lf 43433863553039) (lf 6715425574329711493144) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959873587) (lf 9371900862525073948744) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1157552660737228868) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 7453376399873705295892) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210760) (lf 7895963155152276619294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 882794046778015752) (lf 12685107373) (lf 12685107373)) (node (lf 14832853203) (lf 6272568599774962565128) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 1044919782925025306) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 9371765736944066543656) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 1157507577538592788) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 738667312487628812) (lf 1810593) (lf 1810593)) (node (lf 3195187) (lf 1062940779310055462) (lf 3195187) (lf 3195187))) (node (node (lf 24741897609229) (lf 9298086850338686091310) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1044925284308811812) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329504812) (lf 7305676343195658960910) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3449251) (lf 130849669234738) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926082057) (lf 5829873768000938803216) (lf 1062958371496099910) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 9371873829932193398836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 1157555957258895398) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298226494919463764140) (lf 8560199055398266290190) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82208726765350394861289480) (lf 6641539521041959993372) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 9298276018015710412876) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 1157540566511796298) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140204310323383) (lf 7231889371298733047830) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 120409073885339) (lf 7600896314765679738910) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 1157509776025010188) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 909801896485994504) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 945840591928442906) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 8855419032465845207080) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1157533965952270358) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 7748515293456293724172) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 9076689890457726533674) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352269) (lf 8043618164838932889616) (lf 1062977063193772136) (lf 352269)) (node (lf 131403384971431) (lf 7896134305132256542774) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 141298653626410) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 6272586620770541846548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 9297933718055750565916) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 9150666042126304673878) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 1157554862176436328) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058409375531192) (lf 7453376400973216923670) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85837127663781805736230924) (lf 8855364983772758523934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 88520082227212) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 8707809033486695284744) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 945846087204618276) (lf 3440925) (lf 3440925))) (node (node (lf 57727112224777) (lf 9150503889449974857772) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1157516374034399258) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1107962482066882572) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 945863679390810162) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112710479126669) (lf 8043483061248158040088) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 8043735281518988918842) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 141303082745906) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 882786895388885012) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671562903) (lf 8043699236229295472668) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 10805583988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384969) (lf 7453115184498247565320) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 7231889373497756303386) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882882575) (lf 7600842277067709333544) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 1157533965415399438) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 5682272791614206427148) (lf 761937) (lf 761937)) (node (lf 3309863) (lf 1044926379994791974) (lf 3309863) (lf 3309863))) (node (node (lf 8560118005452542083208) (lf 9371765740242601426990) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 141297579884570) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7748326143371455447054) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 111058459639858) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43433863667727) (lf 7896026202248525037592) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 8855419050058031251528) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 141300398456900) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 909808496374530068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969714099905612644488) (lf 6862972508620426952734) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058205) (lf 909815644542287880) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 7305604282303086018568) (lf 14967070923) (lf 14967070923)) (node (lf 2105593) (lf 1107970178647736346) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 7822320299542938452008) (lf 1319071) (lf 1319071)) (node (lf 13893181639) (lf 1157533965818052628) (lf 13893181639) (lf 13893181639)) (node (lf 2105553) (lf 747674511742386188) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 909820588183666730) (lf 3408193) (lf 3408193))) (node (node (lf 90671650296583557193433100) (lf 9150548926545760272430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 141298250973220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 882783596854001678) (lf 139104127639725) (lf 139104127639725)) (node (lf 3187075) (lf 909834884653596740) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p30362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c0f945cd8b9a1afa844d0890edd42ce13582fd031e086a858c183213615ec1aa50af86c61262856c13f05121cfc3fb877aa15717a42c550a7831e429a854c5a10b15429e17e8290a14b16542cb83fca1470d8c1de50a18bb6162a615c41106e9300e3a183350e221e123cdcc2b184e0d52395cc03180a0d52383c72b0e0e1e6c1bb509f8da21bf429786dca13b060c2768102a137060c08150998b5616a400a50978bc2424284ac5a50b15424e2f2858aa10f0bcc84350918b46162a252c5eb07a1128e25284a30acd423e37185a30d5542362498470a11717842c550898fd21d02843c6f50a3e0cd409f877f210b201c39e507f866a1f9c3f48782a0f7124c2395073900e1f8a3efc20d00c91ed640987b48ebb1d743ef872aa08b1c0437e86fb1562189c5554cbd845a08c45a94c898afe0d4c1a88061015d2f8652883748f3b1f0c3ce4bc38342062c51ec74d0ead1d662bd856d092611c406480fb09911c2638086ff14790e26384879284f31d6413c85e10dfa1bec365819f0e021bfc2ba856d0712168c1c5863d0c7e1a8c352850b0812089c250829b085606945a18c4c87130e243acc347067e09e42f086fd0df61b3416f87010cda1d64122863f0c86168c2198be1009632b23acc66d0cde09e42f086fd0df61b2c380857f0ada1d6431f86430b46169465e850308751d66113866f17861d625e7c7090ec12f0e13c85e10dfa1bec365819f0e021bfc2ba856d0b460e2c31e86a30d4a142c20484a1053610ac0d28c8916871d841bc8b1f8e121e7a55fc7010dfe173c2e8838f036e0dd40d08a518f3a1f0c3af4a478e021bfc2db85b914a128f62db85b9157d09e637e86fb178609e43654a0b941632d2509c7090ea928463338cca8eef1c0437e8776941b0fbc1b64a0b8cce333a4ecc59d0b3e33542538c9484f309e4823478b8e021bf43c547298ffe1ca2463c62b0c4e29023cbc00303c11e2e10786188eef0fb430b45af8cda19bc65e4279833e09e41c587590b5d1dd6668840f192d1d6633490768e0b0e441ba45af833e0e241c5c6ff0df60d3419f86a30d4a12fc15742798a0609e462a804b178d0e26634866518c909e6382827904f62f0c28186fd0df61b3482c8575068e0d4c0cf9063163e17b45e79073029616142bf857b0ada0d441a6833f07120ac41c580c70336067401581e103d6040c2cf8009087241ea1c5c5ed0aea15fc201834706a6052c3348bdf19562d045c483d9025e231a1c4c27904f62f0c28186fd0df61b3482c9063163e17b42ba857f033e2f3c8398403068e0d4c0a585850dfe15b42d4843907121a9c1c584a108da033413d8701033606740db81eb034616bc3ae87070e56036c33480bb17110e262ce858506a20d34350847120fe066c063802b03c109e65e185030dfa1bec366905920c62c7c2f685750afe067c5e7907308060d1c1a9814b069a0cfc1c4827905261c143ac82b10d4211c23acc7010dfa282c50885ef14251c1614d82a305420e2c381c66919a90e2e37f86fb0d4e12fc38142798b0a0b542bd856d06a60d34064847109420e2c07384c902061674000827905421c0a13cc27920fa1ddc118870516c62d7c3cb90448e0719a45da45af947a27643148a46871341648318b1f0bda15d42bf819f179e41cc201846d20fe124c0cf85ed0aea15fc201907f08ee0d1c1a9814b0b0a0b5437f86fb0ada0d441a6833f141a1d64061819903d60e2421c85af0002000c05782af00721a9c1c78b43054609e483e877504621c0c3c58b5a8b5f42042d743898b5200341c48b43054641f411890838cca2dc22d7c19f0dfe1bec1a6833f0b5e1a9c14d82af04f241f4004877504622da43818b5b15ca0e5c3c5c78b06bd42062c287010dfe15fc2bd859f076a175a506c58505aa067c380857f0af615b41a98351069a066c0ce80c703d600ac08181e100220024072859d08722d0c151907d142218a4506507f8b0a15ec2ba8351069a127c83f83690b8200bc0f0507f869a0d1c149819aa0fb09e40d2904f0eed1d6613d81b7031e1d640f7507b8cda2d0e2f685750afe100c6568b731686105411883d913d51d6616a819f0dfe1bec1a8834d067e089c128800903420abc3ac86a70e0a1ddc13c866d20f30a845dc50738b0a15fc2ba8351069a0d1c19f9073041a0ff40ce819903de094414985850afe15ec249836b005e00342e083ba979f19a45e790778cda33525e7ccab033e1c042bf856d06a20d342d4859d087232540ed8bcf198a103c3258992963f2c7c83ac66919551d363ff874c963f161458f507386a20cfc106806903de2f660418250963f1c0437e804b00822f6458f82130c31418e8318c60a0e300a4058506f8d26281a836c68d155d41ae3388aaaa0cf19c454c4bcf97fe06ec6624bc38bce17a45e7906700962f0a834c7ff0f15419e0268bcea0cb1bfc37d84bb0d45418e3348ccea0c319941548bb4979f2f3c0248c32a0bf32b43328caaa0bb19946655055a0aa325282dc3d506c141661a3833f05bd415e40087968ed71fbc3b550558cca325a829cc951956103c6675051993e199c655504f90021d62826c40f06f1412e5d8822d1729412638086fb047e18fa823d0470cde199c6325047997219a462c504586f20ddc207838f19820dac1c88c7aa08730dc1168cc0a08315fc2bd837b0765) (q (ReplayFast.packedGroup 6 0x2a421f512184be09844bb803510794446068868104521bec2bd856d197e0e9c64784c90956293a884c2290df61c0452986fd14ae0d8c51d85ef16160ec465f50b78af615d4857c0b5093d0e6622780a684531bec37f8a550dfa295c1a68347216e08a42ca858d22123312114c5db0df61bfc52a87010dfa15ec2ba861704520e6426984d7149242bc51c4bd984c219521ccc2290e021bf42ed8617216e17b437d86ff14aa295c378857b0aea2f6405a91110cf219ec5248a150932030c062835706c622044648a390a3e0bcc1cc87a18e16201436c43998df61c04529844b0dfe2954161817b0de215ec2b687310f421fcc07a83990d6e03442558681098e293a888cbd9016a42dc2f686fb0dfe29543808a530dfa295c378857f06a60d4488888c902f2147c17987650db60ccc16082c3100a20344bb88810e161c443f187430caa04fc225844f009e28e441e8037016544465ec80b50e021bf42ed86170c3242dc2f686fb0dfe295452986f122221ae43f987f50ff61c2c3868711100a1f9439b9121110205ec07c8017210220f4891c261089e1952890c6fd0df6295c37880c1017e292450a8517223f0bb436d511185860af444080bf14292f6611487010dfa176c30b86190df615d41a9834717b2444488ec8c900c60532888d0b70bda1bec37f8a550e02294c37e8a570de215ec1a9834d0a3e0bcc36d8765100a0ccc16082c30e1625dc44087e3020a195401b844b14712f6637d86ff14aa1bf452b857b0aea19e424e8a488ecb0bcc28f86b90db615963f98381900e2012114c7010dfa176c30b8619216e17b437d86ff14aa294c52b86f10aea0d4c1a3822912ee0b0412f8381016a15943b286b90fe61fd4385870d100a1f9432a855f089e1b6c41e82f300c244423b2c381016a1c0437e85db0c2e1bec37f8a550af615d426984d7149242fc51c45658dfa1bec37f8a550ce2295a1c0c6fb0dfe295411489770582119438086fd0bb6185c30c90b714ae1bc42bd8353069a430c5248bd9223e0e0435c867b142a15943b29081107a006444080c3020942062bf835306a244723b2c7010dfe2b9c5848493210217422b2c6fb0e02294c12f86ff14aa0b0485b85ed0de2005c0e187630eca1c3438787e50e6a19542b2844b089e03e451c883d006622021c0c6f10dfa1bec52b86ff14aa42dc232822912ee0b048618bd914921c04529825f0bb6185c2f6857f0af6158426684d70caa293c51c87e506c61c342c587630702070c00b83b4a23f1bec3808a5304be1bfc52a82c10dfa176c30b8619216e17b4378857f06a60d443fa87f90e1a1c3c3f287650caa070c2278017107a447603080b2a18719e426985170d72121c86187f297b308a438086fd0bb6185c1e9861903ea42dc37d86ff14aa295c5248bd91706124c6628c770cf6446688c836097b31bec52486ff14aa0f4c37e8a570e0217442d085d7071e0d8c88e867b17b1447688d8b1f1815446e1ad91198f26284c0c65117947a068a3c8c7530eab1f0c3c842298df6445c38086fd0bb618641a6822922290e263aa838906c12f6658f8c2084531bec37f8a551472135c3808a5308961bf485b85ed14ae1bc41a8833f0cf60af466286b90b9e16842cd87f51842333c38687e50caa08a413089df17b220f288bc5db222e17042c551178df6176c38086fd0c3242dc37f8a5514ae0d34662867b222b429c50a50b78df61c0452986ff14aa16cc51c85b512ee16c42ed857f0af60d441a69115222e078485b83baa22f1bec37f8a550e02294c2da89770b6600bc51c51158df61c0452986ff14aa16cc51c85b512ee16c42bf857b0b2600bc1de51138fee202239cc7130e7144460a688c8a21f0d1c1a68292a21b0d341a38290a217147c09f51098cf60a4450a464598722cec0fb8bfa8c8719142c48642a20f15ec1a9834d0202000c08251058e021bf42ec8616a207168c31e5101804243fe3ab87178ffe1c5a58fc6fd0df61b2c28382788ec31d8458f8376a1fb0d4419f8013001a092282ed05d199943ee1a8833f001e002412450f98506063287bc7010dfa177c30b50f58df6154c2c145c98b921afa15bc311056e0cd2879c26b031e076245fd0f305ce0b8c45f50f3917a0bc446b50f18dee133429a8566a1c3116487049b9937204fa865c56d0df6432a877c33f0ada05c2307c60f0b1543b62c7836ca1d7031414950e98ef20a222e6c6ff0b99431e19090c6a1cf165c0cd50e58b22066a871c363019943861b183b4a1bf063c147492f88a6152486b892f0b060f2486ec4e506d92cbe0d481d8965b2cb45978354a1b70d8c29483fea1b317042e2858a8cc71c0433150d78a42148c1b650d58efe0cd2869c64b0c594336721866f1c8124be22990cd0b052406497807700ea2402497c92f00e6278a868c18f03c5426684c86a4a19f11cc26250cd874210ea865c43b087e178c31f50c98e261f42863c1a7055d300e38687f49373159c39e88070f8d119e28684668273300c09c49b7900e1db2251c9b713721bdc25144678a6a119a862c1810a62018c0a544678996119c2b384850f8e430e40387b88f9b1c443e68566a18315ac21d50bf86c6127a85ec51b0bea080c1f187710f631f3c3d848119026204285dc8070ef12fae0f0801307752fa65f58be906a942e62c7836aa16f16b42c550b58bd2) (ReplayFast.packedGroup 6 0x19ec50a82f112322204161817b0c9e135c1a683470406061c14c80b5018a03d40b088c883871bec48c88810c9e1c0452986ff14aa0e9c51c85b304521bf452b857f06a60d441a68347148a19ec50a81c3147617bc65f876705320894062864d00ce005c00f80b112ee002c87947678e021bfc0ca818f0bad193611486fb0e02294c37e8a570bde2c2c37f8a55074e28e42d98cbf0a36246444082c30c9e135c22586f106a20cfc02787670caa193412b825f04c2188c4ef8977107a073405482508ecf05ec2bd85750fc61f94385870d0f5a1ccc1f180f907330d5c85741c38df61bfc52a891911020b0c0bd83a71472135c3808a53089629240e1804f00c60184464883d04c20e6438f87210e461c2c386870f0e7a1ccc3c187cb02c203da0e1ca490df61bfc52a86fd14ae291433d8a1512322204161870114a60e9c51c85b309ae112c114857f0aea0d441a38407044a0d5c0c3818f073a25dc3d4825f03861c4c3b34a458df61bfc52a891911020b0c3808a53074e28e42d984d7089608a437e8a570de215fc2ba8ccb0d7217bc3fc8a3b0e1e1e94524839d148a0d5c2034a498df6246444083a71472005c00d90811079246632786fb0e02294c37f8a55074e28e42d984d704521bf452b86f106a20d1c5248a4f220e02d406180c1142a232417682bd0d7224643f982250e16061c8744a4f8c9e1bec37f8a550dfa295c1a683470cf6285406182929493193c37d870114a61bfc52a83a7147216cc11486fd14ae15ec2ba8353069a0d1c4d785f1197e332c33d8a150186127c14c81050b1e075c0cc4a45809e1bec3808a530dfe29541d38a390b66135c22586f105861ae43fa870d123205ec39088c900ba20f413080a69233013c37d870114a61bfc52a83a7147216cc26b86fd14ae1bc43b291090bde20f40308a3a8c9f1bec3808a530dfe29541d38a390b661bf452b8a490cf2193c85c8cc48c9f1bf437d8a570dfe295452486790e02294c1d38a390b6608a42bf8575069a193c51d8407009e332c2f889af00c2018c41e88c922220b0415e911512ed193e2f7835918f10e9e11486fb0dfe29543808a530dfa295c3278a3b0bde0e9c524867919950e9e37d870114a6193c51d84470dfa295c2f7851b074e005c11486ff14aa1bc42bf857b0aea0d4c1a38a4f06ae24641dd85b1148a20f413086550fc61c2c3d683e3009e015c464814d018a285433d8cca948b1bec3808a530dfa295c3278a3b0bde0e9c00b82290afe0d4c1a880b1010602144ef8a450c8618a46644a4f874e005c2bf857b076a246637d870114a61bf452b864f147617bc1d38017045215b41a98351069a0d1c19f800d00220e0c0b990b1175a293c48c80d51101193e1d380170df615fc2bd835306a20d341a3833f0c9e25dc85b90e1001a004405890b1107a006444050b78df61c0452986ff14aa193c4bb85b505820e9c00b86fd14ae1bc42bf857b06a60d34524867909a6145c35c87f30e161ee485b85f1135e420441e80191102041484d80b509120d5c00883b4a16f1bf437d8a570dfe295452486790452332a327c2290c9e332c1d3801704521bec37f8a550dfa295c2bf857b0aea0d4c1a8834d0cf219ec5248a1506c6438424f80c5080e003400980b121e60192327c3a7002e08a437d86ff14aa1c0452986fd14ae15fc2bd8575069a17c432789af210220f485b8407077a0ed402780630b62232488e91090cf6285400990f2a23b1bec37f8a55099a0e0c52751098dfa1bec52b82f30a3e1c04529844f04c205f437f8a550de20d4c88451118dfa1bec52b82f30a3e1c04529844f04c205f437f8a550de20d4c33c84d322131ae43f987f50e161c3439e87210f9204f40518567020e056403790ef123142de37d870114a61bf452b85f1135e193c1d380170dfe2954378857b0aea0d4c1a6834706ae0d8c524867909a6145c85b85b10d721fcc38587b9091202d408288810172447285bc3a7002e15fc2bd8351069a2faa1d8c01303c10e9e11486fb0dfe29543808a530dfa295c1a8834d074e16c42da897707622c2c0f185f1135e063c50a867b16210ec637d870114a61bfc52a83a70b6a00bc4bb416181a21bf437d8a570de215b41a9833f0a3e0bcc2b3813d066a0584083816f12310e9e11486fb0e02294c37e8a570afe15d41d385f10bde26bc51d864f07624424203804f00c2018c41e88c902fa098428f82f307321c7c385873d15b742dc09f464f8df61c0452986fd14ae17c44d786ff14aa15ec1a682c105860af4888897711022854879800f21350ec637d86ff14aa292437e8a570cf22c4437d86ff14aa292426986fd14ae19e437886b90fea1c34390870114a60e9c2f78a3b0be226bc114857f0aea44841cc8407076233121ccc04f00c220f40be8398874f08a437d86ff14aa1c0452986fd14ae1bc45858cbf074e0ec4890864f0fca1c343fa911115b6292433c84d30d712b6e37d86ff14aa08a45859111197e0e9c1d88c79191e0e3c23b8adb099a44a61bb912786be44968348794a2230b041618977006e220256dc229161632fc1d383b10df61c0452991210c9e1f9438687f50e662b6c37f8a550dfa295c378857b0aea1ae435b867b2222127c50a80f701862202327c2290df61c0452986f10afe15d42b686550c9e111c221844f0c4628ec522883d080e))) (q (q (ReplayFast.packedGroup 6 0xa144c785b50baa270c0cc85f10b2232fa445cc250cda30222eac6ff0df62a8437e8aa30ce2222c0ca85d5041a1bfc37d8aa10e022a74142898f0b6a33140e585d10b362462445c6ff0df62a843808a9d050a263c2da86fd154628740cd867b0b223312142c5d5009e061c37d86ff15421bf45518701153a1bc44458a6f09ae112c2d989af1386063c0c88a1d0cf60bb415e86b90fe61c2c3bc8285198a28542e749af84b617c417882030caa41cc3b6488b8baa013c0c386fb0dfa2a8c3808a9d13de005c01a884902fa098422780a70e3e1c2c3b6888b143a063c4e185f105e2080a445c6fb13de00dc445803510921bfc55086fd154619ec4d749ef8baa1bec37f8aa10dfa2a8c1a6834713de19ec33c8a1d1526063c875806a93df175402781870dfe1bec55086fd154615ec1a9834d13de212451c88e100d6147c179818f143a0af451d80b5016e291251dc179215928e62ea86210df61bf45518701153a017451d49ef8c421bec37e8aa30e022a744f7818f147527be38086fb153a113c130817d0baa013c0c386ff15421bf455186f10af60d4c1a68a1d05da0af44d7888b020a02d414487790ef61c2c386871f0efe1cfc051833513de442c47049ef80de1bec1a9814121de24ec0ab8bde935f1bfc37d8aa1057a1bf455182ed0e022a74130817d01221754378857506a60d1c26d89af016a02dc470814900d20834524870b100a27bc19a87810e1a1fd451c49ef8df61bf455186f113de24ec08e8a970a221b5a4f7c6fb069a0cfc18a831313de05840d490fb055d292637f86fb15420af437887f314731ae42d88a4e935f1bfc37d8aa109b60af437e8aa305da1c0454e844f04c205f42ea804f030e1bc42b68353067e0a243bc870b0e3e1cc43bf80a301ea0cd403780d102ba05cc49d45d5830e188437f86fb15421bf45518701153a15fc2bd857506a60d441a68347135e16c42d985b514de263c51c88490baa05f45248221031e28741768a55029a238454783bb03c204142d6888b14a602dc5c3864b17092a3e15e8017006e222c26d80b701f20a2485d873094ab1bfc37d8aa1057a1bf455182ed0e022a742da898f0b6629bc31080b505121de4385873114aa005c01b888b09b603e252ac5b10afe15ec1a8834d077607842d68ccb0c96333c529c5e52091293e2bf857b06a20d340178bea9493175437d8701153a188437e8aa31477270c2f88cca8bab1bec37f8aa10e022a744d785b314de16d44c78a391092188437e8aa30aea0d4c1a3867b0cf22874549818f1386175447080c5029928e62bf835306a200d405949af8c421bfc37d8aa10dfa2a8c3808a9d0aea0d4c1a38a39143a26bc0c78a3b138623842f8814d1996031433c8a92935f1bec37f8aa10dfa2a8c33889af0e02164437f85d1142a3192522c105111528ee37d8a39143a26bc31086fd15461c0454e857f06a60d440c781d7138602cc2ea88488397164438086ff0b42072c2e84a398df61bf455186ff15420af4176867b030e1bc451c82850ef21dec385870d0fe6202435c855d0dad28e64d786ff0df62a8437e8aa30cf61c042c88a150ba2072c823866d0716335250ac34d067e16842ce8c2119aa0ac4151816093bf19ec50e49af8df61bf455186ff154223263388cc48c4326bc13d86210dfa1c042eb81f50df61bfc5508aa3153a15fc2bd857506a20d1c46486791526277c10d90f70b0a16342c98499142a1abc2d98a6f07664194640911b180128565fc911918ed277e37e89af0e02175c0ca87a8919326bc31086fd0e02175c37d86ff15422a74464818f032a263c30b85b50b12174466249af8c421bf438085d70df61bfc5508aa3153a15fc1a98351143a19ec5a088c9041e1654882819b123207240598b11109225de049800b16e124666678c3f0df60d4419f824b184208b44f748c98dfa1c042eb81f506a20d1c10d8bff21ee16342c98cc518fe16cc2da888186ba20f63c881888c431bf438085d70df61bfc5508a9d009e08643108017110220f466285b30b6a29bc017898e91031bfc37d8aa10dfa2a8c1a683470cf619e450e8a93053202d406280c311c2222c0bc851f05e604fc26d82c301f2193639e88070e61188637f86fb15421bf45518701153a220433d8a1d0c4219342da898e91031bf438085d704321bfc37d8aa1153a0d441a6883d03c6263c2da8cc4907b1bf4380858d0f53176c30b464f8e1e1f9a326c6fd0e02175c10c804f0bda1bec37f8aa115462a74378857f06a60d441a683470cf20a6454980b5018a030c470888b02f2147c179813f09b60b0c39e870b0e621f8c07c8621131e097c00c86551092110c0588085151d188637d86fd15461bfc550867915260d3438085d704320d1c14c80c50afe0d4c1a890f300ce187600580b08baf18842c3861c8bab04b40fa85f100aa01b459d43a78bae16142ea422995fa2be41c88b0883870d441a6800103c1058638086ff0dfa1bec378857b0aea295c5298a55074e28e422584d70b66193c48c888102f60b0c0e189af04b617c432a87e50e1a1ccc3d1816101f20e641ce416182c2013c37d891911020e9c51c857f06a60d4400b801b016620f20b0c6fb0e02294c1d38a3908961bfc52a85b30dfa295c0e189af0be21bc412d86550fce1c3c3e587830fca1c3439987e30e161db439e82291996) (ReplayFast.packedGroup 6 0xf241fa812509e5037e2bd856d06a60d3419f80df213600040b946758afe15d41ff86ff0df6053c3ac812507922aba279c57f0aea0ffc1df86ff0df619d44a98759155e0f24565810d0a762f2409d84790e8a13cc38987c08eb31bfc37d857f0af60d4c1a8834d068e0cfc33f83b5016642c4542885301ce002403a8ac306e22d7a33fc6fb0dfe1c045678025000200b40158853150a26941d380750b6e2da233ac56d06a60cfc06f816e8997059c26545618dfe1bec05f8a2b0cfe132e64a8c7f0afe15ec265802d0769132e38086ff0df62a141c983911622331401583a688cf1bfc37d817902f623bc44a80bf15ba19fc5154167839a11dc37f86fb0afe0d4c1a8859307f60dac33a816702f605f444a8853006602ca0b3c6ff0df619d423b859306d607341fd857b069a119c2ac85610996135456188950eb2041c0b3802d21351e863a3816882cf1bec37f8701159e1bc42bf857b06a60d4406880fb01d2038c05983bb02c2254c42985b10626059a3acc6fb0cea1bfc23384cb1586135444a85610ab21c0456784770b260dac0e683fb07da145c378857f0af615d42b6835306a20d1c0a588ef05e61e8428585db04f21b642c588050e161f8c3f0875901660eec42985b117b11f8637f86fb0afe15b42d185ab0872307c6078c13081e2aba3d0c6ff0df615ec2b68acb219e1bec37f8701159e1bc42bf857b06a60d4406880fb01d2038c05983bb02c2254c42985b1062604340b3c2610caa059c3f0848590261d1a233c675039a0fb41ab8517016a1bc455087a108ce2a5c2b34467816a07341ab83ed0cea2a8423b859306d60fec2ba8353068e156c242814b08cd121637f86fb0e0215fc2bd856d090a2b2c55189530a862abc21c843b0bb2022c000863f0b360eea551c57b069a0474064802d01be426a242c6ff0df615fc2b685370a762abc4a980890875119e28b80b50dfe1bec37885750ada119c565850b08ca121436c91130f75119e23b80b50dfe1bec378856d06a60cfc233853b1586254c0b780e301911e8628b86f10f421f1a550c6ff0df6145c378857b0ada0d1c19482f305ce0bc44778a6b13a24314083811f02362b2c4a9853b152e159c23387c50f8e2b0c38a870b0e8e1ee40b3848501a211942624a978df61bfc3808acf0afe15b4221844f155e214c042843a8ceb07341fd83ed0cf232ac0208b40839b11dc54e8aa102721bec2bf857b06a20d340e685950b1a0ecc33a867918fe33141ac85b5135e262233aca970cea31fa0e6c6fd0e02175c09c86ff0df615fc2b68617220a43dc2c485dd0872073433c867f155e28ac5518a9718da31ec2078c6e95471c0437f834d214e17420e6c57f0ada10e437d857b192a31fc6678c3f19560d642078a7507660ed40e68c21045a2afa550c13908ee1c0437f86fb0afe15ec1a8833f159e19e454e8c7f06b22a0c1d983b50b1a073488290f71842333c61f824b045a281254ec59306d92a5e37f86fb0afe15ec1ab835907662a124e9c0f90c9a04fa260c6ff0df6130435149c384520e5c4e145ef8e021bf437d85ef13a62b4254ac5b913452a4e64083d519592a3e2da898894df15fc2bd83bd0e021bfc37d8893112a277c4444a55803a2c2251cc6ff0dfa1bec569868d1589274e2f989d28bdf1c0437d85ee943b0d441a68347067e001400790b093bf16cc1148c7713870e4c646498f8e021bfc2bd857f076a0e9c37d8a85112a269400f822892771c0437f83a70df62b3c44989a3150616e400f8b088d0b31a483c8c248bdf17bc2fa89ce8c3b1c0437f857f0af60d441a681d9076a16842e743618afe0d4c1a8834d004e18740ec42878cf60bb414382858d721de440387f282731c0437d8a9d0dfa2a8c49d85f1027216c414286ff15421bc41a683470522287433d82bd17fe319413e8b890d0a06dc823846521862a4c2498c7f107a0d82342c6ff0df62a8437e8aa3050a0d341a38291143a19ec6328139142a1c041d385d10b1e1a144c790468d0b1bec142834d068e0a4450e86ff15421bf4551867b0272319450a86a3152a1a1466a498f8afe15ec2b68383076a0014001838b099124ee14286210dfe1bec55086fd15460d341a3829113be332a48cc79106b921261b087918f22062a0e6c7010dfe16840e685d08e4f0a1431086fb0dfa2a8c3808a9d06a20d1c11289c30be2246414286210e021bec54e86fd15460d1c1a88225138617c4393884916762fec1a68b0b01262dac00581d9183a06e44c7491998be0d3419f8005000630741578bad11c30a840b0472786a215fc1a980b30bab0004057429f8e261c9a09cc919050a18842ea86fb068e0d4411280b50dfe2a843808a9d1472263c2da8ad917f2097c160804f0dfa2a8c378857f06a624ec083814111c2019c1798139053e001430e429f98ba0d3419f8c1b03720a7c58481611493000c157493b8dfe1bec5508701153a28e44c785b5127609e460d493b8dfe1bec5508701153a28e44c785b517ae15b41a9833f001e002c5d4816f16d2054449d4a4580322c2248cc6ff0df62a843808a9d1472263c2da8c5d050a2fe41a6834717060a3c48c4a39850a27be1a8834d135f078c00281da923309f450e45d58c421bec37f8aa10dfa2a8c3808a9d138617c465f85b30b6a29bc527898e850b188437d86ff15421bf45518701153a)) (q (ReplayFast.packedGroup 6 0x2b3c2bf857b07762a141a980b310a610344d281e116122ce4049800b16d110362db8a548357164c2bf857b017e0eec1b5849306d20fec1f6856d06a20d340d5843b0872176412381e10cea0d341a8824703c215fc1a980b30af60eec38086fb1612331433d840d1506211c4c48a1b061a030c44442478e021bec2d382470c7d103638086fb081a168c045863e881b32c464686fb0af615b42618cc7094e10320d5c57f06a20d4c2c9857b017e0eec1b483fb01660dac24987010df615b41a681ab0bb218f42d185a70986078433a8c8d161232c466384a714fa1036427801d133906ae05f857f0af60eec2c9836b06a20d4c1b483fb016618841f687010dfe1bec1a6848503c219fc3898a83108e05f4130840d0c5227a40d581a70d62103c64a86af0d4a325a358c6ff0df632ac35786a51959103637d87011506110c3788ccf1922329c328867b0d6210343f38a1b0e1e03143e588dd0a3e159a389c7010df616cc4288713072a1acc58647138e021bec64a8afd0cf6006c51480c311251ace1ca840f160119fe6468ca3081e3302310c7010df629d4556884b0b662c24662801b0cf6223c0618a1e890b15fc2bd83bb0df619d46468b09194633042078a75132e007442540bf8b261c0437f86fb0afe15ec2b68351069a0cfc05f83692172173c1d3816907da124c2c4859b0b42167421c81d921e6130c3c5824b090a184c310867f0d6618a4541837115811ace37d8aa7143e19ec4ec8cb88cff1bec6678cb519a219ec2538a228c4327a44fc83711401184e19f835104961bec64a8c91181e30bc33d822d13a9121638086ff0df62b3c5428aaf1586281c1b88629192102fe2c980a10e021bfc37e86fb0af602fc2428aba823f002c12540bf8b62028438086fb0de215fc2bd835306a20d3408f86130c420fec87080b315722acc426817d089e098432a87e30fca1f9c385870d0e1e201439987f50f0619fc51087130d6602fc16182bb11220584074909a817f02d437d86f10af615b435b86810992034407a80bf11211ace37d86f10af60d3426d86b31122426c05fc0bf01c603a4471894502c20bcc18983348e271bec378867f14421d1436d832f05e61ae447184db0e251d1637d86f10aba147c35c88e305861c4e05f88908cff19ec15e84a30aba1ae2309c5930e021bf41e987a889970bcc09f411f814216c42c987010dfa15ec08f8485a1c21ea2220c7010df6111c2208aac823f128405a87010dfa1bec378857f0aea15b41a9835115722a741f683fb016621340be844f04c219543f187e70e161c3c39e87cb090a2ad4238850b0bb61b34083811f11c6147c179813a894719ec88f44858a2243c2114c9c3045231b41ca8c76823b31743378cb08143047433c80a1039b00140018167869a0cfc5da8c2118ca0abc47040a18142047433c81670e021bec2bf857b0ada0d4c1a8834d067e0ed405881cd02d22c446628b7118fe0e5c33a884703c206bc0d4800f219605cc48041cd8afe0d441a980a10162059c2bd83b5023a134c33c81cd08ee02d437d86f1069a184c2428a1d2136039c07281610576128c0f084cb017e19d46468c7716121d941c988dc8ceb1c0437d86750b662a5233ac7010df62a3c54144cb869a0d440f0857b0afe0ed437d819b1622331463f8c9518422ffc0dc83911311128e26986790e021bfc37d86f1069a16c42e783a7218628544ec90f3050e288a242c57b0afe0ed438086ff019612141d387670c3912162bd857f076a1bec53784671276277c423830d1311119e1a8834d21a10c362da8a448143047433c8167039a11dc05a87010dfe1bec2bf857b0aea0d4c1a8834d068e0cfc03780090002002c1da90b10192032c05083ff0166177418690f312760e9c4ef8847131216d4584801914dd0c362bd857f076a1c0437e86fb06a20d340b4861903c2165449d8b1118422ffc4ef81b9131102861a8833f068e0d34858857b0afe0ed437d804f00c6017c0b48a6f03c224ec4ef8847089e02820b4c7010dfe1bf42c685cf0b121862050c17d09a619e438086fb058605a405080a300360984541416982fa145c37f86f10af615b438f87210e461c2c386870f0f72201439987cb090e1b6c07c80f508ca0bc400d84c5094504760b381cd0a2e11dc38086ff0df615fc2bd8acf08ce132c44a84d50192032c33f811d009e0fd4031805f02822744429825b02d200040058713076a263c0e185870b12173a0b4c6ff0df61bc42bf856d06a643bc21d8953155e150c03a8567014613cc3e5411d8cfe1bfc37d86f10afe15d41a98351068e0ffc0a585dd020e1c4c33a80af07a22abc429811d023e254c535854300ea0c342b38169090a1f1233ac6fb0dfe1c0456786f10afe15b41a9833f07922b2c33a885304c210fc31186510fce1c3c3e585670a6a14ec561895301d605ca389c7010dfa0d34000800b131e070c879858d0c3119d62bf835306a219d233fc6fb0dfe1c04567857f06a60d44221844f152e2abc42983f50ceb021405745618ace134639987f70f91132e23386ff0df6059c0e68517016a158447782f309a2132a279c70f0e45134637f86fb11de1c0456786f10afe15ec1a8834d068e0cfc06f89530cfe0ed48588a8501ce13442258ac30a7e26e4027867509e519fe37d86ff01be254c477857f0ada000433f8aaf0876) (ReplayFast.packedGroup 6 0x1bec2b68353067e002c00781a9168e05cc502807312a1017e37e86fb0e022b442ba8353069a0d1c17982ed05ce23b45148a69029243cc08d800b035225445a380731409017637d86ff0e022b3c04e88930586136c02786fd15a20d341a380b500be0cc417982ed05e223b451489cf02820314862805d0272214422483df002e006c00c8a831346293c879818f21da1714009861c80bf02d437d86ff0e022b3c04e88930586136c02786fd15a21bc41a980a10abe147c28b851b11da2ae409c8141018a018c02f8a29139e214433d825901da43bc4a8815d0d7216c41ef801b00322a0c52789a287bf05ec07c80a7048f1ccc3fb872082bb05ec3fa87fb0e1a1c4439087810e6e028c19a815d01e903b637e86fb0e022b4437f8acf018a28a433d88930af6003400090e11506006c58840a18df61bfc3808acf013a224c16184db0de203b4050800d0002002c12385b107be1adc34080bf0c710f7e05a86fb0dfe1c04567809d11260b0c26d817b009e1bf4568856d06a60d3419f87f30ff61c2c388873d0e6e132c07a88ed028205bc4a883c181a60abc0b0430d9572031451442478afe15ec1a8834d03c20eec49d40bf8e021bec2bd856d069a0cfc26482b51582035c0b040a181da02d437d86ff0e022b3c04e889309b605ec02786f10afe15ec2ba856d06a60cfc0b98951061a0f7c31c80d515821ac421d84c509922ab434080a1017e11b42498ac907fa04e41e08441194a2d8c4dc85ef00ea23b402e8850817f027437e86fb0e022b4437f8acf1572032433c814117be05445b840a1816a1bec37f8701159e027444982c309b605ec02786fd15a21bc42f680bf0142005c1238ab887bf1bec380856d01da0cfc1a9817312a2027444983df1582035431c43df8ada15ec37d8701013a224c19f835302e6254435884c90d02131405a86ff159e0b0c26d817b009e1bf456886f10afe18e4069816107be1a8423986b3219606c400a8017048f03e412387310cf61882359c5e707a11ac638086fb0afe0d4c1a88387000e0e0c55680b11506214400d807515c918e605a86fb0dfe1c04567809d11260b0c26d817b009e1bf45688bb501ea19e433d873115721886514870b018a1cf426588ec87bf1bec380856d067e0d4c0b989510dfa2b4437f8acf0af613142368505157219e45ef8b7102a22ed2186c6fb0e0215b419f835302e6254437e8ad10dfe2b3c2bf857b0a76150c29f8ac9155a2b041c384c5087611b42828ab90cf22f7c0ac8b7081db02d437d86ff0e022b3c04e88930586136c0bd804f0dfa2b44378857f0af615b41a98351069a034400780030012004407a80b10e621ccc428870b0e1a1cf43d687810f92132c476814121de254406085670a76150c29f8ac9155a2b0421d843f079203b41df813902c20f7c1898357066a0ed412a8a831276281411481d90c7216442e740c18df61c042bf835106a602c4428857b0ada11142268449155a2a0c09c843b07de0ed204ec04f0dfa1bec3808ad10dfe2b3c378857f06a60d44186910701be000c07280e70012030405a895102c21a9c56080b111da05dc15d8313099a14fc34688510a3e0bcc84389b9013a2c4a309c6fd0df61c0456886ff159e19e433d8ab9018628a2261c22f183d121633d82931451030637e86fb0e022b4437f8acf220e030455c867909090c361a8834d068e0cfc18690b0890b1bec37f8701159e039407381610d4e2b043468cd4861b013c38086fb0dfa2b4437f8acf0af60d4c1a68101016a00ac01680df004a00044d183a70cea254442882c115b22ea45b4825d02ba05448438bd7028223b215bcc95176a1c0437d857b0ada32e4262828789522b02123c2c30d6a03e43fd81ab8f9e1cda0b4c30d02d20e448218c1a82d3303c617822d192102fe05a87010dfe1bf437d86f10afe15ec1a8834d067e02fc1da81ab0b6216342e783a702d216242cd85a10b3a1874107861721e6092c8408247050e2b3c4298a2b140e112c0be826105da19543f3870f0f060adc1588160850f15ec2bf83b50b361684123833f06a2092c37d861309ae0a1c4ea830d07262bc4586822d15e50c366168c7b045a302a143c5b10de219ec15e8a15050d091e19f835104961bfc37d8a85143627a433d8c3f184208b466741ab8af615fc05f83b5014202d438086ff0df60d4c1a8822915062a1453b81ab15b2331433d8a1b018a030c46e8a6f0586091c4c4825f061a211c05980b1009e421c0408083126e0c544f44247817e08a42bd857f076a1bec37f8a850356331433d8a1b0e021bf41a8834d03c6119c2ca82470c3106ae05f857b0df615fc1da82290dfe2a1438086fd06a20d3433a81e303c216540d582470c2e186484084670432211c50d867b12ee2d02123c6fb014215ec2bf80bf076a29dc37f8a850ada17642ee843914ea091c50d867b20a5091e0c386fb0e022a0c05a86fd0afe15d4062818f11ba175c4dd81790a3e0bcc1ff825b009e080c84484ca8357165437f86fb150a19d438086fd162219ec50d818f0bb6186205fc7010dfe1bec2bf857b0ada0d4c1a8834d0b2602fc1dd836907da0fec05981ab159e2a14429840d134a078424284c315fa188458685d90b4e091c21d863c8c431bfc37d857f0ada188c3598439155d130e37f86fb0036287444a4485869a0d4437f86fb0e02)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc40768893057a1dfc3a486fd15a20bcc0bc805d0de22c6c07180e912a20584189833502d6097404c89a3006e2b820b1c6fb0e021bfc56786fd15a219ec02e8163168105a601880330ce9058e1a9834d0df61c0437f8acf0e6203b4449857b02d202d408082bd0dfa2b4433d86f10fe61ad43bf874905e605e402e857f06a204bc0b28ac101c603a44a881610626058c19a806f012a07fa0b2c7c70e921bf437d870115a2147c0bc805d0dfe2b3c378857f06a60d44346816101c2254429f856702ca01bc04b81ff815e21420b4c6fb0dfe1c0456782bd0dfa2b4433d86f10fe61ae439880ed11262e240b486fd0df61c0456886ff159e19ec5da85b10df61bfc3808acf04f604b402e857f06a60d441a680fb0166214402b872703fe19d400781e083ff15fc2bd90e3077905a62d886fb0dfe1c0456782bd0dfa2b4433d82f30a3e01741a8834d162e2c6c51d80fb030e2b840f181bf134503b615e817909b602dc07a40c182f6147c05b84ca814305ec4e9409d8dfe1bec35240818fee1cca030c7810669017e2c785ce80bb1bec380809d1126017402f800d0012002c0418085140a2ab43218081173e2e4c5d8904b081e2e8c2f581ef00c20f32040c6fb0e02017404e889300be02044a8800b00120d3419f83c080bf1bec37f8701159e15fc2b6835306a20d3419f80b100060014014802702e619d41d3895107822ea202ec05d0df61c0404e88930dfe15ec2ba8351069a0d1c19f885100be03b406080170002000c0038005005e2a0c22681690b62075c0ff8a0504a2166c2e7858f014107fe37d87010ada0cfc1a9817312a21bfc567809d11260b0c26d817b009e1bc412a8073014e2d2439080bf0e1a1a043fa86b682d31bec380885101da03040178a83089a15b4000833f06a6000c0b98951000a001c00b809d11260d441a681db03fe0924502807302d22d445a48cbd017e168c5b641698e021bec060800506a20cfc0008851002e03b40178a83089a0d340ed81ff04922814003857f21960c44176816883ff061c37d8701013a224c0bd804f0dfa2b440f2820d139e0bc412c81ff014e1db4403871e86231c0437d857f2196190a060c0ed0df61c04428809d112615fc1a8834d02ba0304541801b089a0c4420b844103c208a40d481af21960bb2220c7010dfe1bec1a8834d0b36173c2c38591165e18fa20bcae515fa1c0437d857f0ada10fc586841915590c4638086ff06a20d34004800b03862bac0ec80bf0b2216742e740c181da017c37d870110a2017437f8acf013a224c16184db02f61bf456886f10aea0d4c1a68347149e16c4060806f0012002c2208aad088a0c44502808712a2150c20b832d04b2273c8798a290cf602dc35c88ed0fe2052438a81070f41105e37d86ff0e022b3c04e88930586136c0bd804f0de20d3419f80a30e42105c38683130c390c4637d86ff0e022b3c04e88930586136c0bd804f0de20d3419f825501461c8420b870d062218763fa81610d6e1a0415a44418182002c03780ed149e16c437d8701013a224c428815d00be1bfc56782c309b605ec02786fd15a21bc42bd808901162544502831504aa105c051809f0ab61124079813902d643843a38ab90e2a19e43f886b8882f1bec37f8701159e0b0c26d817b0dfa2b44378834d0e421c8c386870f0fea1e0c35c83350cf60bc451490f3139d030637d8701013a224c42880ed02ba15ec2bf83b5149e17042b68351069a0cfc06082ed0876432c1f781a9049201a410681d885db03b437d870110a21bfc567809d1126136c0bd804f0dfa2b443788aad050a2814321807704aa2db45af80a3082e103c3918b630e1e0fbc3e581390a36159a142c7010df60d4419f81a9049209440e0c5e50c79057638086fb0dfe15b41a98351069a0cfc008800d002605cc0f081d912a2167c2c886b10b9e2b041bf80d5155a01d45a440ed8df61c04428809d112605ec02789a300320974076893b02ba1c3439080a7013e11140378aad06fe03020aec25d00321bec37f8701159e0b0c26d817b0de215fc2bd87330ec61fd407b80d102360eec2d881c10d6e067c34080be82371c0437d856d06a60cfc1bf800d155a2b940b9807512a103b637d870110a2268c12e809d1126006402f805d0dfe2b3c16184db02f6013c2b68353069a0cfc0008003000e001401c817312a203b405387210e1a1ccc1e080f681db1bec380809d11261bfc2bf857b0aea15b41a683470892111409c8aad087610fc1f783b30b3617442c880a18532127c51480bb1571017e37d870110a2017437f8acf013a224c16184db02f61bc42bf857b0ada017c0508449088a113409c8aad15060dfc08d89a3003203e457387370002000c002871108762ddc3fd83ef017e03b41d9411b8e021bec1bf805d0dfa2b4437f8acf0af600bc8708ab90cf22e2202fc05d0df61bfc3808acf013a224c16184db02f61bc41a8834d067e095412e8259140a268c4e781a900be03e457387370002000c003871104922ddc3fd820d017e076c076c6810b621ada050c6fb0e02214402e86ff159e027444982c309b6013c37e8ad10af615d41ef801b1506017c0348b890cf242fc55c405f802e0d341a886fb0e0200644d180a103b2061c00d8a83149e16c437f8acf0586136c37e8ad10de2017c8798a290cf60a1414440a18e02) (ReplayFast.packedGroup 6 0x1c0b984c512a22b0406a88930202184c15b40958e021bec0198107012a02fc55c40958df61bfc3808acf06a20cfc1a3834d0062034485888930586136c2bf835300ba02cc42886fd15a20bcc28f81790de215ec33c80b9012a04ec385873f0e621fcc38680f90d721eec00d85b109122a0c1ab83bc817f1bec3808351067e0d1c1a6803101a242c4449857f06a6017405988510066022456485050af615b406f80e90032268c527815d0b82131405f8ac101aa2542074c6fb0e0215fc1a8835300ba02cc428803101a215ec570811b00ae438439340df8df61c041a8833f068e0d3406890b1112615fc1a9805d016621442bd856d150624ec00d815d160a13141438afc81131c0437d80e9006203442b68537155a0cfc1a9853b0112254205fc56d01a20cfc1a981730e021bfc37d857b01be00340058893098a1a8c05f4089811205ca076c34d067e0abc2d582b281d300cc08383bf0dfa1bec3808ad105e6147c0bc86ff159e1bc41a6834709ea1efc38a873b100604ec36b80b50909039e080889280671bf437d80330bce1b2a019c03101a21bec380857b06a60d3401980e7112604043098bde81cf1bec38086ff159e00cc37e8ad10bce026455c867917bd026637d8701067e15b401880d106a605bc4a886fd15a21bfc56786f10af615d426d82c301aa034c560816108da131c34086a10b16026433d84991452165c886409985e6147c36b85650d69025e2c8805b8b3a162a019c6fb0e020cfc2b6803101a20d4c0b7810912a100c637e86fb0e022b4428f80310e1600cc37886ff159e2014073805b00621c2c39e805d0e021bec2bf8575080e026458d8003012a025c55c83631505026604c86fb0e0201741a38351006608944e7857f06a601540fe8851171e000c05940998df61c0401980310e16201437e8ad10a3e1bfc56786f10131016e019805d0e021bec1a88347027203a411289cf0bde016c59d40e9806600c438588050dfa1bec3808ad10a3e1bfc56786f101cf17b404cc4a3221a28a2019c0310e16201437e86fb0e022b44179851f0de200cc2f686d88067026401980310e161ee437e86fb0e022b4428f805d0dfe2b3c2bf857b0aea0d4c1a680e7080e0d5c1b18ab90cf2134c24480b50172224c001810081cf0264019813901ce00cc02e80031635039e38086fb00ae00a442840e58b2e0db204cc0310e16201437e86fb0e022b44179851f00ba1bfc56786f10afe15d45418099157219e436d85ed01c6101c09c835918fd038e2cb836a81c3100c2f7813881331bec3808099016a038451480b7220e224a070c099015f02d488740998066061c018870b0ef21cf437e86fb0e022b44179851f02f2017437f8acf0afe0d4c1a884cb013628a404c85d510a1026638086fb0122015404c89ce813719ec15e82888133063c01c80c3220d00ce018870b0e7a1bf437d870115a2147c0bc805d0dfe2b3c2bf835306a202cc42880951572038433d8a290136132c02a89cf031e00cc541893b01860262019c05d0df61c042bf835106a602cc42886fd15a2147c0bc80310e161cf407086ff159e19ec514809b0996015c3938095157215ec01990a281371c0437d8095157215fc1a8835300ba02cc42887ad0e7a1bf4568851f0af615d41a680b50136041424f889306ae0d8c09c8057089202bc1f140e18e021bec018870b100a1bf456882f30a3e1bc436b40af8bde2b840c780191345026e37d870106a60d342bd80b5020a224c05b8a290afe0d4402e80b310a22a0c49d8097031e01544e740998df61c042bf835106a6017405988510af60d340828ae70036224a04ac6fb0e0215fc1a8835300ba02cc42888050f721cf437e8ad105e6147c0bc86ff159e1bc42ba867909a61b6c2f680950996122402b8357080e1c9a04ac7010df615ec1a9834d016a02e404a40978df61c042bf835106a6017405988510dfa2b44179851f02f215ec1a6813f15c202d400d8095820a224a019c1cb0df61c042bf835106a60174059885100621c2c39e86fd15a20bcc28f817900660d8c09c8057027a2c9408382788067164437d87010afe0d441a9805d01662144018870b100a1cf437e8ad105e6147c37f8acf0de215ec2ba83b50b3e1744019805500ae273c393818f080e28a42f684a2806705e456d40318dfa1bec3808ad105e605e402e86ff159e15fc2bd857506a60d443988095145200c444984db058603dc07a8017016a02e40598ab910a2006400d89a3150600cc0c3818f139e015424f825906ae0d8c09c8449217900ce1a68347053100c62bd8353069a00c40808613176900c63f9805d0df61bfc3808acf0de215fc1a9835101ce2b04266809710a202cc0b480fb006200cc4d183a705822ce45c186b7025e059204bc6fb0dfe1c0456780e7158213343e387490dfa2b4428f817900ba1bc404c832b0576058488380e101f6254429f856702d6026c04b8ae081331fcc37d8701012a28a437f8acf01ce2b0426686f1221e184c35a868d01ca058204ac77f0e921cc437e86fb0e022b44179817900ba1bfc56786f10afe0d4c1a8867b057a03b444981630ab2133426b8ac115062ed407180e912a20584189833502d601bc057885101321c0437d857b069a0cb412e8095134605ac01b895101c6426a04cc6fb0e021bfc567816309ae2a0c2668ac10ab2)) (q (ReplayFast.packedGroup 6 0x3a609e8163191a009437e86fb0af615b42498cb100122ea426280e882c704f437e86fb0dfe2b4c018857f0af616cc2da8a87134e00bc1dd415f847a07ca09ec00d004904ee38086ff0b3e017e1d1805e823720f41af41058bbe16543c540c38b52419204cc2931459024e1f78066805b00c437e86fb04be09844d3803510a9009637e86fb0dfe2b4c01886f106a615fc2bd856d067e00b4543844b0b66135c0498017000e000c0b98955018633145b48c8d1752057c0828897004a00ac42a89a704c201d41608ab1087e188c32987e70fd21fe404c86b6820b05dc37e86fb0dfe2b4c26b80310b66112c378857b0aea15b416180d5158a132434086b70fea1fe43fd87f70fd21f3c3e487a50e6e159c1ce80f909020d5c05a849f1579030e37e86fb0ada0cfc1a98093000605cc4aa8177000a001c00b80310dfe2b4c0168a870b66112c38086f10afe0d4401483a710aa00ac1308897020a194c311843f04a2030a082c6fd0df61bfc56982c309ae00c42d9844b0de215ec2b687e70fd61fa43e787f90e6a1e9c35b80f70736026634084ab0209024e01886fd0df61bfc569802d150e16cc1a9857f0af615b41a8834d067e02c442a8093002600440818173112e255400d8ae5161201cc04c82511411024e01886fd0df61bfc569802d150e16cc2bf856d02362da46468093194610ec2088ab082371bec37e857f06a20d4c0588855005a1c0437f856d067e0e9c04c843f018606a412840c38dfa1bec5588031141218a40b340938df61bf42bf835106a602c442a80310dfe2b4c0168a870b662da458480c30452024c2cb836907de2ce204cc7010dfe11041d3402d8e021bf437d857f0af615b409e8855013210241bf843b027600b41dd859b02c6432a016c0990276188c1bf80310df61bf409e8855089e09840be86ff15a61bc41a9857b0ada0cfc00b8003005e00b40b989a7112e25542da82c109b6194c3f387e90ff21cd435b80f70d02046a0b1c227027a1c0437f857f0af60d441a6833f07760ed42c785d103520764124816302ca05a455f8af101262c920b4cafd01262cc20b2c20d07de01a20b1cb5f157e2d4204cc6fb0dfa04f442a87010afe15ec1a8833f156202640b181650022003c1dd816704a243ec2cd81c082cf1bf437d8ab10e022824321807716d9059637e86fb1562058c04c813d10aa1c041a9857b0ada0d3419f810302e6225c4aa807515ca2db400c8643134e293c2e0828482c7026401884430df61bf409e885504c205f437f8ad30de20d4c2b6833f002e000c0178173134e25542da80750ca602943f5815d8f9e1c9209ec3530afe0d4483840998dfa1bec01886ff0af615b41a8833f0c4618a45048251143a06c400780050026225c52b9099013104ee2bf856d06fe10fa014c7010dfe0d4c2bf8351016200a401383a6825b098422780a282370354082c4c91589040637f86fb0b3a1a8a070c6fd0df60d3419f80e08133132404c40e185660382074c4a91589039e353809881c3026452b40df8e021bfc2bf856d087a10ec2cd837f0b9d030e01886fd0df615fc2bd8351069a078c1dd89a7081a2a1a05fc1f917f1026637e86fb1472026456240af8f9e1d0a04dc7010dfe167c2e8409981ae2ee204ac5eb0b15017602e88eb11b2045c45a405d80ba24b40868a66811341fc32a405d8222042c4a740338b4a18f2018c03300620732019c03100ba2d0437d87010afe0d441a9805d016621440188b1101262dc4018800b0012059a018c34700ba15d41a986fb0e0200c4476814d0dfa2b4437f8acf0cf219ec186403180ba1bf437d870115a21bfc567857f06a60d441a68347067e00c40688095016642c44288893006604e402b8ae10036006454189a3168219ec51480890bae17bc59d408986a20d1c233818f2166171487b822480671bec37f8701159e0d4419f8347069a00c406880952162224c16184db0afe0d4c02e80b310a200cc37e8ad105e6147c04d86790cf62ae4514809921b62a0c49d801b15c2022402a80b521be273a04dc57f00ba00cc2ba84030bda1bec37f8701159e0d4419f8347069a00c406880952162224c16184db06a602cc428812d0dfa2b443788b110eca2d04079801b003216c402a8b891506268c4e790db08ce033a04ac6fb0e02005c04a8ab90136224c37e8ad10a3e0bcc04c86ff159e136c1618089016e02bc514408982f2022204dc099006600c406886fd0df61c0456882f30a3e05e402e86ff159e1bc42bf857b0aea0d4c1a8834d068e040430980c3016a28a409d873f0e861c34388877b101a026c36d81870bda08940704099806600c4068805d0e021bec2bf857b0aea15b41a9834d067e041c0b78951021604345348ac90a161b2404c88930202184c2498b4118fe32ac1ff83d702710256019803101a21bf437d870115a20bcc28f86ff159e1bc42bd85750ada0d4c1a6833f0cf2134c04a810702de25440868ac90a16119436b88090e1a1eec24380b50172039a04ac6fb0dfe1c0456784d30dfa2b4433c803300620344179851f02f20174378857f0af615d41a9834d012a224c08080b502761cfc3a1870d0e221eec40684890db60d5c1ff813907ba2d0204ac4d302f20b0c05c808981f2193409d4033812a00cc38086fb01122b24282803101a21c0437d857b0ada0d4c1a6833f0002) (ReplayFast.packedGroup 6 0xb7426586ce86b700ac2c5435380561bec38085e50c7e09145298279036317bc5a841af87221e54834835a81db135c178402b86a20d340d8802b0b3e16b400381e0805706c40d784f50b1203b4037833f06a200ac12881f305ba09e42f8402f922601d441c402b8b36168c31c802f0056175482380ed0b122c7c6078411182500be0d880ed00de0d4c2b6833f088205ca015c35103620d340f0833f05621c0437f83530af615b4220840d099200ac0178a431482244443e8a3f146203542d98ba88c7303b4037857f0ada175421d45b7985e30dc1c88c2c8b431bfc37d85a120da05822d0c6890d26290a0d8c1b109eb411c2c486fd0df60d1c19f86cd0d96141c16f44c3995a013462041b381d604aa0d8c4f5036613d42db858903e60b742d085ad0ada15fc076806f0b4e10fc2618cc106a643bc5eb81b102a2003c5d445b789ea06cc27a863906a603b40378589208e13d42d6856d0afe169c21f830d0382184c87783cd0e0207bc1438c8900ee01fc41788290b6e209231cc5ad0b4215fc2bd8005077518ae48b80751075188649a807510890c36380830d0c4216e42da8a708c431c0437f8aa90b6e29ca26bc4d7057913d627a8c210cd2302230ec1bd0345184e28283d08be303b42f7c043177d175682385890b831bf437d85658a061b2a2a1c50308e913d68238589163d135e34983c089a31c0437f895f13ea16d44f944cd8cd23182265c50904f1130e64684191981110e2218aa6850f1bfc143430d8e021bfc186439b8e021bfc1cd44898a121b2a243cc170cde3022220c351069a1e5a0e0c48703823242143c2870882258c2d9895c890312041158231187512062618c04857b1bfc15e8480890f105420c8c8486b320e40398912857b1bfc1ac8709057907062088ca681db03b42d581c1001603b2242c70318d112061ac8a7b0b6a2602076c0ed0b121bf437d86cd0d960b7413c8c09177e12142818480890b012c60944818cde305a233c4170f3105a638086fb02d1112e5f081a4882f1fbc3ee43b9a09e1e321dbc7010dfe29fc56385b9133d0a1e38086ff082d047655789f50c4e2aa2076c0ed16a6002c00686fb0b121bf43658351067e0d341a3872b04f21424619857f0ada30bc08e85a304960ee461d411d8df6162437e8351067e0d341a3872b04f21b2c284811d076d03b619f82870b521bec2c486fd0d9a1b2c37f857b0ada0d1c16f85090a0e112c00480ed098a1a9a225c04d16c5110e51f868b15490d663808442850f0a1c37d85890dfa1b2c3668347067e0b7c283800b08950a1e233800d0b121bec37e86cd0d9604741438351067e092c380857f0ada0d341a382b105be142421c8009081a0584463835913ae1dd46564287983e2c7c505411d8b4a166c37d85890dfa1b2c366834d068e0cfc15882df0a0e0a1c0e1811d07820024206c40d17261a141528c0888cf16245a88b1f08972d9c3378b5685131c0437f86fd0511110e4cc870914f10bc637f86fb006219d417885b7150911062da85b713cd105e50189610b7227921e0c7010dfe0f045238a350b6a28da206d0610d090f0638086ff12e625d42d9896c877310e42078009172a1c041a8834d068e0cfc3cd80ed0542058446389d6876f31041a8833f069a0d1c3958c3b186615fc2bd856d185e10e42078009172a132415a82a9095628fa1cdca4b12e216d452643598af615b41a6833f0012132415a8102861b264c4ca85b312f90bc637f86fb0cea2692081c6ff0df6040a176c7010dfe27d44f985b313c5040e08182ed0d161a244ed42ed8df61bfc08181610d1a280215ec5b313350ade250837885132b344d085b915010a1e2bf857b00020eea12fccc9081e323a12bc58506d107fe4d58625135107361c8835c839718ac31480308383420c5b941b18e021bec4a0893f0c4e240a09cc1390e021bf45448625137a17c4546416993c629d43138a7082cf05e405c82bf01f1059600d825900aa0f7a081c9dd20de27fa015c02b0205058e2318273016105361db8579077104f622c85230b05040612b865081d306040a640e785e61b62070c59306d100de0be80570a3a04fa01ac17905de015409f402d8586136c2b384d101e900960128001005a009437e86fb0e021bfc1a9857f0af615b41a8834d001a002c00483b502062a1c44b8229074e07642c885cf0b3a1324070402d806a1bec37e8353069a0094004857b0002040c44b800b005a04ec2c787010dfe0cfc01b829b056a16742e885cf020206dc1c784a101ce03a404c8b9301e62bc2074cb9f01e62bf2073cb7b16fe02663b081a2806b02d401a40378df61bf41a9834d004a00242bd80010206225c016813b0dfe295c07386ff0df615ec2b684c90b3a1a9201ac6fb0dfa0d4c1a68025001215ec0008103112e002c016813b0b621bfc569856d067e0abc52b803501ae2b1426284c90b3a0e2a01ac4db058605ec37880f517322e4c39b82a30f9e1fec35b402d804a01bc37e86fb0dfe2b4c018857f0af60d341a3813d01d22af426981630b6616d454389a7077600d401b8017005a215444b817d089e029416187230fd21cd407c80b5017602620b1c13d004a1bf437d83530afe15ec1a8834d0002002c0048b09077607840818a87134e007c44b40e9804a1bf437d816301d22e0c0008009220e2c245d480f3112d))) (q (q (ReplayFast.packedGroup 6 0xacc0e084810b6d1afe117822d16a1146e38e879e83ff1c0437d81fe89ab164c850416982d20bb62c9802b2141086e026865283af072c38086ff0df6280c3128a0682d315fc38a856d03ae10e42bd83b3043605a41768ca3190a0e4463742ed843615ec2bf83b30e2a15b40eb843902d208a437f86fd0a36103c176800109aa27dc46489f485db15ec2bf83b30e2a15b40eb8439043605a411482ed0002135228dc57b0afe0ecc38a856d03ae10e410d81690452323435f851b05d913562bd857f07661c542b681d70872086c0b484d50aea08bc35f87b907222da228dc4150a351afe2bd857f07661c542b681d70872086c0b484d5045208bc28dc00116bd086e38a906283af0acc38a87010dfa0d441a386bf03ae146c3e785950c32086c2eb83d30fa633045fe87d10fab06ec0df8c1f000a2c323e9c34705660d4410d857b0afe0ecc38086fb02d213543e987d503ee07fe31381ff13591f561a8834d068e0cfc5fc8be907222fba3e9c351069a0d1c19f8b3916620e44596462783961c0437d89c50c4e27223e8c2b3187631ec6488cc117fa2cf40fb8391110118662ee83f50799185e14381cb061905a638086fb02d2072c4f2862513d1075e35f85dd056600ac38086ff0dfa15fc2bd8351068e16342e786190c2e17441da83f503ae086a28dc6bf0a361f3c2ca89ee8f9f17741ad41c38016070a35fc5930d7d1f1e1c8835d0e3f44941ba451b8af615fc1d9851b0ada1c5421f85dd056600ac005800104521c7c3e387cb8b2a162a3e4cb0d198206f460f471f8e2a1c0437d8351068e061c38f897b12ba26244c183f50c4e086c59e8c3b03ee256228dc56d0afe1c5421f85dd05661c0437e857b07a6185c2ca85930766146c4f7800b00021c7c3e3cbe517f22ff45f3822d050d1c7e38f8b0903762bc238fc1b9037e306a38ac02b0e021bec2ec863e8a3715ec2bf83b305661c0437e83d30bae17b437f86fb06a20d1c1df84330bba185c2ca821b13de146c0548229221a25744c48985130e260c4b486270cf6333a28dc04f0af615fc1d9806f0a360004114451b8e021bf44c189871062111c28d812d07c21c5438f47c58bb218f23e1c5dd0799026e2c6809a8f8318ec35347bf828e052c17f80ca8f7b0be40a5417182de00240b847bb89ca13741c647b996b22d6c2c147af8a0e11ca3d6cba9174e0d523d4c47708e11e9e2cd858a8f4b12843d1c50708e91e8620486468f330bf4131835486031b4c366852506011e5e59b8b3506a91e2e5e98bd106a91e2622d86628f0f0f641ea8d7a8f0b37fc1c98ce68c9319242dd4749872e1d223c1c013001a37b23c0c47308e212bc3bb477f8da61b2c17d86bc86030c0435e477d85921a823bdc58f07460da23bcc2d30d411dde27b84fb0b051dd636886bd066e1a9a3b9c74d0ed91dbe32585ba828704940c081430b051db60dc81888ecf11441b447318e620cd23b2c58f21720da426e85290b051d8e2c7858a8ec30e541bb475988ba02c2146c28d03391d2e1fc836c8e930f541ae474783f21d160df81888e870c1435e473d81f6032239dc14102511cde32887358c9e1c2a0bcc179137105962268164805b05ec01646f38dea1d92370c2c7218d18e631186388b6f00ac55f44d5856616da0b3c4d502cd040637c810081cf1bd407344a38dee128a142c02b0509172637f85c88d731bdc35c46b78dee1ada09fc179027d1b7e37986de82fb1bcc370409f82fa027a35ac6f70d69029e0be80a6814705f405146558df2195207cc17b01f103d60bd80f481ef05ec07b46db8dea1b6a36cc6f50db1194637c86508e671e243b947318f9e1d2a397c77d0e5d1c763be871c8e5b1f0c396471b8f861c6a393c7e90f5d1c963f4876e8e471fdc3de47198fee1e8a38ac8070f591c4e3f787da8e2320043ea470f90021c62386c7ff0fa5159e3e885668e171f2c2b347098f92159a381c7c70acd1bbe3e28566866b1e1419a46dd8f060cd20bbc70100561bec31e40a582fa02920b5c17702d5135e2f484d68daf179c244412d82fa04b2367c6f922450c460158310898300ac26046c983964112059c185016502b60c280ac816306140584149830205220a3c181028d052e0c0814a82e705fc0b9416f82fe05ba330c7010cc1197e380865e8cbb1c0432e40ff830603fa35fc5dd0eed1af637e86dc8d631bfc35f46a78df61bba350c6ff0d7905b60bf816c82e305fc0b84163830a058a04ec02b01391a4e18190c48ca70acc617438b8b4e294a1a9c3350ace43243c34253866a1e243c3424d849a0cec12942b3a08e1bec15985e90dfa1b2c281802b0ca60e2a159d0550bd2411c58f888b001e411c2f48b1f0df61bf43658503111615fc1a9856d087215ec1a6833f09920acc00586930c72110c24246938ada15fc21f8cd116da0704221468d8886072c081468598d219ac62c4675a0ae1d3a329c00b0ca619a45b880471955194e5ab804718a9168601586ff0df61a8a221c5a10dfe1bec221464d8bbe084c0f846398382103c5b145f1a24a0dda2f7c6710cee28922eac2dd03e513d6893837489af09e4265c2dd08831bf437d86cc86a700ac529844106a6121e015838a86a70d4c24344898dfa1bec24444878056294c24344418056294c445835386a615fc37d802b0e02179431e856d0c7e091421d86fd0df6) (ReplayFast.packedGroup 6 0x19a4332904718d2030c0d641c383ae103482f4025804a10340e180be83af10343fb41c38386075c12fc6fb0dfa161c365840d099641dc63241c38b0e1bf437d86cb03861f6c37d86fd0b0e416436641cb8e021bfc2f741c38df61bf42c386cb081a132c33284d0827305a430b40bf995600c63338665193e030c6564025838600c404d840d20c6161c37e86fb06a20d1c159821d0d9a0b5405f81cb0272097c0fc802503d21da43a68289031a19dc6554289881a013412fc2b31866103c329413997e6103c5f740bf80620d1c1a8809b05660874206857f0ada10e40e190630e021bf42ba8139138e2aac32585f3151a0ff42c780be827300c41a3835101360acc10e840d0afe15b421c81c320c615d412f85f502720ff41b2858f061a02fe05f8c3684bf00c41a3835101360acc10e840d0afe15b421c90630dae07fa012c7010dfa009431289cc8387026c2068ca5032b0ac415981c28063026c20685970b2200c4665835b013632fc652857f0af615b421c83b304be0c32018c57f081a15d485285910b2e418c38086ff006232ac651864b05820a242fa86710cee272c0ca8a248513328c6558c6f0e021bfc37e857f0af615d456682890d5e0ecc65680c3193e126423c8ab685831c0437f90670c8900c62c8859720c600c410dccc518ee0f543ec857f081a15d48528591198a1bfc37e856d087219fc5468671151500c601881ad07aa165c63f840d05da199454940318c9600c42bf840d0aea42942c8859700561c0437f86fb0de215ec3228a9913160b042dc8a6d07661a1456e821b1522134c28b868319aa1ad435187fb20822a242a0840b0f99086e2bd85750932030c10d46858e021bfc83346458e021bfc37e8a9b131a16d454f4639828201aa2e0c351069a001c3e740bf813602fc65f45af84f613060a080cc89131c4c2fb440d891210342d7868489131bfc01586fb0d4a103424484c1067e0d441a68347055e002c2e0866f16ce010c3c545c1978e010c5ab44c18b0e130415985648913161c24444cd83720262261c505079d10362c385c087630fbc1e641ad8c460efc0d6435b8136199433387ee84530d6c08f82b3009a19a41d841ad8afe15b421c835b023e06b41148669189908a626687010dfe192c207822915510d6e08f82b303af013461f41ad8136332c04d866918bd047e83a8c54823b04742f0835a823b075c2b682b306a20cfc0d6857f0872103408f811c881b075c15987d4876f08340cc41d783ae411a1d8c351069a0d1c19f879a83af030c0eb84d1018633520ebc02b215606b41c785b106a20d341db840d03ae12041d882f10d1e0e1c15e44818b621fc418641d78e021bec20481d70c860034009848116d910362d887f1050d0ede01590ab21f90ac604d82b101864172158c09b0fe506b61db81ad0b6616e401586ff0df60d3419f82b10d7e1a92158c5b10e020d3419f82b1002210343f88972890f00ac85543c58d061b7a1dbc0130359093e322824f17ce07ec590424f83f207f4594421b8d0633520e1c04d187106b60d6821b190906b62bf856d0df61bf40d684ef0d96178421c82b30b7216cc2d8870106a20cfc1ca81c31866329c580800116c6093c31c822f13e5070e380804d008e0f145a981c3132508a638086fd20d506b62d980310d061f4415984c300561bec37f86a30d4a1f442d9838f0b62411c2438005035a08a41db846d06d51fde06190508fa316cc0188683071e1f4466a85b10ce21fc414447f586a2079419f824b0e0231fc6108ccf07aa08b44f647f3942232ca3f8c351069a0ec600383b08fdf32cc0618ccc8fd306ec0d0408b811610ea3f3c28303151f8666287d98cca199c66380c31961121610983fe8137121404d87d10565132e15980c30aea15b4265850a8137026c3ec86fd0df61b2c1a3833f05be1f6e28390468fb3110404dc09b06a20cfc2ec811e8fa72f3c3ec4485890a19943368c648f730b7432646d786a20cfc08fc11f049d15961a3833f08821b5c16f416986a20cfc006801304a1026e0b4809b0bba1ee43e88cd50dfa1bec335856519711f4606190468f73026c2ee86fd0df619a433386cb0a06316238ac1bb03450bb60618c730cde3122082c2310341026e0b4871500561c0437e857f0aea026c2ef81050b1616342c986c907fe175c0fa82ed167a329c63d8bfd19820f5c3dc81890ea61d541ae8397000e2c32176c16900260bb2364c5df042607ba176c2ed013605a42ef87150afe15b4006843d023a1b242ea82790ce2308235fc4c1055d0bb60b4809b0bbe00ac2c5858d020a1c5400682ec89a319a463442ed86a20d340ed857f0ada10f41768bf3169e2fe420a84d085db0bb408e86fd0d7e134446489f68d7f1afc0dd8c13082a2d4235fcca3082a2da2176c7010df625944b0862512bd026e0b487150afe15ec2ba856d06a20d3417687db0fc21f9c3f487ef03b2026c1de84990fe210f435f86170fa21f4c63b47f1801a05a23f7c00702d11fa63f385db02d2030c58f888a8fcf004c0b447e180561f762ca90a08fb71c543eacca7009a30ea3dcc1690e2a06dc3ea87b88e070e04381411d83ae1c0437f86fb02391f4e658847919891f4638086fb13fa27ec31289f08d7f0d441a68347067e32f435f872a8f9f004c0ec47b9813633020b4c02b02d216de2c690a08383)) (q (ReplayFast.packedGroup 6 0x4a226bc5eb05e207bc268c31b0997099409d44918a6203a2243c19d05960662240c1d30335110e1cb835c888308341db82cb033910e6004847508e61374264440d9f9e0e4c7e0440588a210f2200c4050ae61002205c20b0fbe0bfc0ce43c18d4a1aac27086b087371c743c9438b87260d721c0c5530f810dfe079802286c30a542de435b8a9a11d21acc23304de07ba1aac5e50b4e191a1a8c4df02790d3616e86d2868f0b24358433f85b207c2188c3eb07420582135c1f304d607ba186c55102e50bc62f581f084d709ac17b813a85db06140c0806685a706e40d087730ead0b060bf818320ae413c1bc81a301ae036443042bd82fe06043378bc5184e0ace16e81228563115431982690cc10a5e1c885bb06ea0a563ce87d6851303741bc872f0f3d0a1e26e82858a9a05820b7c5a30dc61a8a090c31d0a9604840b7427986060522139c5e7079d09b6164877d0d621a642db425f8d361df2127c4bf08e108a616985cc8437147c1c086d884130fb43e140b384e602ca0ffc1bd0b7a1f4c0d141e990de25ac05c88b683af140c1e741cb87f60da20e4c1ef063607c20e1c5730ae215a40058013098a07040d885270a5a11ca0e0c5230a5211ca0d8c06b00ce09b405841458ae2051424880cd01920b3484d4025804a1e620d6c0250ec9050e0128142835300943c04195804a1dda09ec025027905de012892e82c300942c1413b804a0d5209cc29706820a52014c6610cba09a410481ee804b009401485e70ac9047e2508372823b0f4c20483cc806300c44a64103821a235a076c79106bd037e45680d310b9027646f89390216296a04dc50702490096012848680ff226c47e811111f500be236850a805717a416e81f08053047c1a8834d068e0cfc0ca802900560acc395800b008e2d4a015c029032a009401587010dfe0d441a68347067e004c395802f0b420e1c1c185cf1836047409c807e805f00a4009800d16a215fc1a88007016215b419f801102e6009401587010dfe0d3415a8c25005e0e1c1c185cf0fe2306c08e848105e20f043458620805f00a40098c25069a0cfc00882b5001a2d440ca834706a21cac08f802500561c0437f802f0ba206a41bf8443082a04e460f402f8052004c612834d067e004415a800d16a2001c08f80250e021bec1a881e101be110c14284150c86307a014c195023e009404d802b0e021bfc37d857f0aea00bc2e885cf013a0044006813b06fe0e0c014828507fa168432180ed16e633346688a93046210544f540ed869a0cfc0cf85a1056a1c0437d86430ada05cc22181030d1a2ec45b682a902c20d6204ec0250e0200ac37f802f0b9e0e3c2e881b7032a0acc32980ed00122e540b48c410b420274250829b013105a625582a9013103b60ca865305661bfc380802b004a00bc2e8819f0afe15b421d828516a60c440e0402f8452067c0ca811f0afe15ec2b68351069a0cfc0088007001a426c0b980b103c203b41bf83830b420ad4017816916922b945b981bd055223c44b880d510e105a61a6833f033e168415a8169073605dc0de8b1305522baa0bbc8f7132201d44194169869a0cfc0cf82b50af6426c0b481770d222ee20bbc2a901b2035c58981bd10c105a638086ff02c229044b785b5148505860b086ff082a18ac3448c4119a204e62f28176805f0d3419f819f0b420ad42b681730dfe0d441a38b690f5a331c22182a902c200bc344862a81db065407684d7186d03b60cf80ed0b420e1c1a8800d004a00ac38086fb067e04742c5807f0c861794124407f89020d441a6800703c200342b6833f002205cc0b48139050e1f245b6807f11e903b61a8834d033e001c0f0857f001a02c40088195023e0094015833f056a03b41c387e1023a120417883c10b1606b46208b730bca105466841ad8ada0cfc0b986ff05521a2c3108b4881db0d441a6819f000e0784006856d067e00440b98195004a00ac2bf838d087a03b48498c3681db0d3419f819f056a009408e82bd01da0f045dc8b1301b206f447a41a9983603b46124195809a047a0c9c4930525022e2f485d48063299408588e8804b00942c38440804b009416e8030804b161c38086fb0056009431f863d081a15fc2b690fd0115030e24e836680631bec37e85870d9a0d1c19f82df0df6161c13c87010056009431f838b048a06c2012c0250062171452740bf83f20f544404031804a103404d8351068e030c0188191043a02fc159403180620acc06181c28063103404d80c3194a329c01280310b22064c6558ca30c960722018c40d018630cc04d840d018632945f981f9004a06dc65581890ea21dac018840d194e161c37e86fb0afe15b421c862703d20b5436640c3804a06dc206809b0afe15d42b68351068e0cfc061858f0b220ff40ca81cb043a06b41b085c100d210e412781ff0352092a0d6c34706a2026c10e86ff0dfa333c5fe8c7b18760f540fc89c1035a26fa0e5c0c30b2200942e082b2832b026c0ca41ad8cf619e442440c3813606b42cb80c3043632fa061c025035a064c2bf840d0aea42942cb85870136418c06181cb1996192c3fa825f187d072e04d86670392192c6598b1f1839072638086ff0dfa072c51386731599030e831857f081a15d40d690a5004a165c0e480c301361c046658c7f1622192c1ea839714d906b64f780248187) (ReplayFast.packedGroup 6 0x1a5c52c805d09b2151438541358262061441f818311061f44305861514c2296c02b851d026a1d0409f80b5059e02dc50b42cf86960d141494135830a20fc22782610fa217b42b7858109e61c9c327812d07c219440378415077e188c21e8a5c82631f6c3e8832f06620bbc09a82eb02620bcc4d88a1714ca182c53087ff030a20fc227818311061f442f6857d014e0f7c0ae84db0fd61da432a85b1059d1ffe4d887d10bfe285c0c2883f0306220c1a5834f002e006400d897914b2063c86c81e28113098422780888e6b113c39a86ce8ff705fc0c088e5021625223fbc019057e029c09a82528feb176484847698fb61da453140318fb605fc0c080308ed305fc0c087688fe71f6c0bf8181145e243408688c48c1f176c30745d18bb617423edc17f0302049c3ed47f1897611d235fc4330d7d1fbe13086508e6f098422787368fc317741fa83ce8fa31f840bf8181024e19c42f387d08fc315dc1a286bd0f551f6e5ee866917891f6632589828f331ce414f87988fab05fc1bd842b123616cc65047d1868a15dc3b5c6bd0da1056e0ad844f04c20d4c19a8133026e05740d5812d02a203d20adc26102b500b613084db05860bcc016815b82b605640aa833502ba06ac3b5402d85e6147c227826109b60b0c1a9856702ae054c14f812d025e00b23e7c17f124a060418b831300ba1a5c51747c98356057426c879a8f8715f40bf82bf045223e23e0c57d0696205436f86810d411a562be834b0d2a1a823c8c17f03020c2418789150efb1a5c02e4061857e097400c833500c205743c846978afa1a5c3be47ab8bd21b423cdc01b089a1e6607c8791825e029a391c5e70b15018600c825d00c203e2384c017077512b6384872309591e060c2817f104e0984493410382fe06040814777830a05fc413844f088a249c317891e8ee705fc0c0818310b60434432476b825a04bc07a476991ce042c4a547658216147c4a6476382fe06040c1886d0216217a398c4f30db905ae06982b90e6205aa081c10312550c96192863704a216ac353422584c6089213cc52704f11cbe2a384c48e57149c0a5471d8bd60f32167c2cf0d611c1627484988e030fb41e746ff8bca09140f946fd8bb61b4a1b9d12706e51bee1e7845107a1137e29180e308b2137a378c241046a04ea36bc2130d920fec04180688bbf177c2ca84d08743179c3bf428787420daa0e0c451038211d414384728d7f178c1e8469b841215241e746998b3a1d8a2bac5eb05b615d436945d38b3e0e8c2c785d28d231a4401d804316391a4658a803d16951a3e37191028d1b199c59f468b8cce2dba253c4a709522eda0f5c1eb0cde1a163338c628ce72cac01d8b54847b16042bb87630b16163420341eb847a07ac1a58345069e0cf4339803d0a061e5a339c67303d519765818395195d19160c2817f048a10cc047423d8c8a07ac11e8b6500861972322c50303d508f60f586450a0608f2315ca3d031108f60c2818100ce06140c0809318e21f7c5fa862b047a30541e381f507a600040068b03190e1a0e1c9867f83722202322c1eb0c8a0124339c5030cbb14245e8464583d6140c61a43c7830a060403241eb83d605fc0c0864519362d8402183c68c8b05fc0c0804b008e2d2c04d8b6483d707ac32e818502fe060403386730c8a326a339c17f0302010402582b3163919760c2818100ce19cc32e4679897611c2329cae903722e32322cb33007a0f1e04d8bcc83d70f4c0c2818109de002c000800d0012194c33881eb0bd207c40f981f5044e09141e38bcd18222bfc01e8b330fbe0b4c5f843c7869606140c0834f0082012c5c58b1d177a2bb45e58bdb0fbe103c0ec8bbb078e06e416087aa83d719c41a5818502fe06041a786450082012c5c58b1d177a2bb45e580650fbe07ac0ec8bbb011e06e420482c10f560f1a322c671030a05fc0c08bcd007a2ccc03287df03ea07ac04784090c8919c63388c3100922f32338c04b009a2f02322c34b069e07646088aff19062e845f886710c8919ce026803f1665197659380411861194e0c0817f0246194c16e865c8ce306e4160874e8cbb05fc0c0809b1869194e0bf8181009a026c64d464598222bfc3b68bf08c5706140bf8181011e0f24033462786960d3c4d7406181020182067c291019d02ee834874d06be02ec0c540b9817202dc076462182fe060c47a80d310e5185e0c2818312da21ec00c88368beb0e5c1c88afa8bdf08640ce45d5872605a2017c5210a8e00ba111c82b01a6207210fc21f0686088a2e8c58d0f4d0b1e20c8704848f0b0c26d80f7048e029212bc2c704ca069c0f0421787de095a10ac215042e04ea2e6c5ab0b15118623080b08b8b115c2a4843e8b830fd410c80688b7308340f845a18b4216e420a84191f9516e67ee84111fa508ee0f881f30416081411d813a8b43382c700840f1c0515fe106857e85930b2409d45838b221674855457f83de07c40e483b68af7083410784068aeb17ac2b8c325063e07ca1c0c3250701121e2cb85eb090e06740cc81f105ea135a2b6c5eb0997132c1e645658c7a09a632382690cc5137e2a3816109be137407144cb8b2e03941e7836909ca1524290845302c10d462a38350876f08341db8441099606722a0c22703dd13460f881ef0332067424382f509a1132e17a84ca8a2f17940f7450b85ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b42b7833d0ab613c429b8535123e248c04e80a1124e028c353869d0bb61f2c31340a382fe06044518185104e0b0c26d857d0b02188c3ea87ef0fd61fb43e487990e12246a050c581069e18bc330409d82fe156c2f685b1013a1954493809f8b7e16da04ec5b10ee60b0c26d856f067a1f9460186b70d0217443534057805a1f6c3e885ed0afa0d2c0c2817f02ea06040c1809d021a144c088882710ca24a402b82290d62172448d85b1013e249c3c084d90df21b3c3f587c90f9a0ae429c877d0fe5015e01687db013a04340bf811111e61f6c016809d0222060c0bf810d10ca0614413801904ba24a43e885ed0afa0d2c0c086a10d62167404f80a1014e013c02a805700fe2474300823c814305fc0c28827069615f4358809f0b62060c432801904ba0afc2bb872102ba020438c87eb02ce195449089270b8e246c26c839d073203e204fc44f089a249c2e3891a813b1f6c016809d02fe060408a88a2813b00b408c87da80c305440ac856101ed00d62b78581069e18ec192843d0c1e176c1e74031877607840f185ad0f9500b60c0802d11a61f6c0bf8113115d00b63ed87d10bda06140bf802d0ec6042c4168061013a00d419587910ed2136c05080310eca039c404880b010213cc05180f9025e010c04f40a38fb600b4085817f030a20b43b18061013a00d419587d10bda02843b2803101ce20343e489331016193c18589050612245400b801911f2095c2d885cb0d9e1fea050c7db005a1d8c0858061013a00d43c8876909b605fc0c0830f00ba0c2c4828309122a0b5c0c2882d05ca1f442f6856f02ea160405087fb089e02bc03f86150c2224e402b851d01ea1fac0ae87b10f9a028c1f0841300de0efc49e863b087903d60c2817f105a113c2b7834f067a19543f785b50c4623e405cc6a7034e1a7c855824a815f113c02a82010ee226dc0ae87e3014e195400b80190b62095c47c40a182fe0614416856f030216041a7833d0c12180c318860b127201b433086a700ae16748558b26813b06140bf87db005a042c41687d103021be437a87fb129a1824305893900da015c56a4061830a05fc3ed802d021620b43e8818104b2098403f87fb0bf6182c368403582fe1f6c016810b05ca1d8c0ba8181006a156426784db09b2251c3b489330d2a1f0c02e82530f8100d60bf87db005a042c3b1803505720b0c48a80a10ed100e637e87d0806b06140bf87db005a042c41682e50ec61f442f6857d02ea06042c086dd04a6435419a87250e4e193c407908503561f2449980af00c200e401a83530eca14740998519013a03e44a18609002e0d8c3fd83bd0b62022201ac7db005a042c0bf893305ca1f442f68557026219443fd80f5030a05fc3ed802d021620b417287630fa217b40c0860b0c1201fc49c8055040600d405c83e28263155c037817f0fb600b40858185105a1f442f6856f0b02188c20d893d087a10fc1df85dd06fa1b44307893900ae0f8201cc175005a0b9486a80af04a6203c36e84f3030a05fc3ed810b105a1f442f681810072028c2ab805500ae01fc04e861501eb1b6401840af830a05fc3ed802d021620b417287d10bda0604224844f013a1fec304821b006100e636e835309e604dc051402d8306220c01c876909b61bdc0578131030a20fc0bf89250fb61f440ba802d14c20984227815b02ae054c18a8313048e27843f985db002e006400d897914b2436412b402d82fe24943ed87d10ade06042c0834f067a00b418b831500ba2784318866101831a9c01bc59d0b6d00b60c1888300721da426d86f7015e00dc0988185107e1f442f68175030216041a780c10b62198407a8253005a203c4d88055167e01b430480310a3e1b6a07ac183110600e43b484db0dee00dc0988185107e05fc49287db0fa217b40ba818104b209544d889e1026a1834318803114b6017428f86db0892151438140c18dee17b437986b914ca1ff4305825304b226c201cc0af006e04c40c2883f0306220c3ed87d10bda15f41a581750f9e2b7c35885b1011229842e485c712f200e400c8b0e815f060c44182c30ed20ae43f980a18fa215f413640378306220c3e8857d006e0ae416187f304da1da201bc3450306220c1a58037016a02dc1674037830a20fc01b89b104b204c40c188830fb605d405085630aba136c01a8769015e1f3c19a40a18fa2176c0c2883f006e26c402a82590306220c3ed857d02fe06042c0816514b202842af851d0a320f7c04e8a5f002e00641b1897921b20ef2050c185107e060c44180371362059452c805504b204c40bf89250fb615f40ba803501421cfc0578019010225e407a822902a61da437b8334806f04c40c2883f0306220c0bf89250fb61f442be834b068a04d401886f50a3e00b4199825d04c225e453085c90c1a1da452d867b09b6112402b8a17031e0a6405a813f02f21cfc0aa808101e900b609a80310a3e061441f817f124a1f442f6856f0b0200b4530860d14b6112402b803709e61c9c05183e100de01cc03a83bf13c22974319843c806f061441f87d1026a00c40168a610c1a296c02b81310306220c1a583450e8200dc06080b5059f0a4c50b402d8a3e1bd40988185107e060c441817f124a1f6c3e885ed0afa0d2c0ba8181005a113c3b486b10f9e16c436787eb0fda193c0ae82530fee0ae44bc87f30452) (ReplayFast.packedGroup 6 0xfb434d40b5801e070a059c5dd0e0102be0ef834903b9029e2f0868e814b083c2ef40a38bce075a050c23f06a9027e2f583ce80af165402b409d8b2a17ba044c4e104bd020623180b280ff164c0e540778b2e0da2039c39706bd01b62f4833e80c315cc2bc84530185017620b875a80b3098c12440578432066201cc2650642069c12440358b1216141f2836908a60f32018c5b70d7900b63e8802d0bb61b42016c17f03021f6c01c805d005a00c408b81110fa200d429b88a90a6a22b403084f10ab6155c02b818310ae0b0c0c2881f0dee17b40ba85db0c1e162c453861100fe01b402c8b3307c20bc43d98b2705ae01ca030c56f067a18d434e86a6806b05fc0c087db0072017402b802d006204440c1811710ae136c0c2881f0dee1f442f6817500c20ca4184830b11422274044803511661b6440687cd0892113c45388b10bf21b4201ac7d100ae1bdc3ed802d0062044408b817f0306060442b84db00c20ca401c805d06122284185889d0112020439982d7065a061440f85ed0ade05d41a7833d006a1c2c3278077114e027c03f860b0c2222c439b809d0c4602e444c409f80b2080203bc0350bda05fc0c086090bfa185403b88b0811305fc0c085110a1e22cc45380890c6e183a044c56f067a1a9c34f860e80ef06040c2817f103e0d3c19e809d0ca2226431181a703e2092a030c17f03021f6c01c805d00ae00b401881110306045c42b82c309b6061440f86f70fa217b42be856f02ea160419e80610fda01dc03f82e304b202042af85110a1e143445988a71156182445880890ca216c42d98623114a1a9c1b1860f0b520eca040c80f0bda05fc0ba81810ace1b6401a88b280ef06040c2817f103e05d403b85670892113c453860d116101de0bf818100ed018602b87db005a00c4088817f0306060408b88570586061440f86f70fa205d4039807f00c201de288850f1166185445340618fb606040bf802d0062045c0ba80570dee04440c2881f0306215c161807300fe00e402e84db0fa217b42b7834b069e0cf403088b3006a1c2c32785ff0c16184445882610e6e1cd404e83530c4616c444c82e10d4e227c0c7858b0b56076a039c2e304b2094a030c0570fb600b4018811102fe060c0c0811710ae0b0c26d8185103e1bdc3e885ed02ea0b9c36c8253101a098412c87cd116201fc224860d114d00e602b87db005a00c4088817f0306060408b88570586136c0c2881f0dee1f442f681750a720c3c01c88b30a220b9c36c880d101e1f341298449089e096445388b10c1a01fa01cc031061e00b429c80570fb604440bf81830302045c42b82c3030a207c37b87d10bda15f40ba85810072143c28688a71156182430a88b100fe0984171808904a616c42d98815114a05f436f83630c4a1a241d988a906f622b201cc7d10fb600b40188111022e00d4187853900ae05fc0c1818110ae136c37b81750dde20441e24035830206140bf881f0892113c4538609116100c60c28181005a1f6c01c810d10461dcc3e880310a22143c2868103119a23442fe80350032018445c40358fa21f6c01680310a22040c01c810d0302143c46685fd0a1a23440c2882300ee235402b87730bda0204037807300ea230446780350da501860c088cd030a208c00d806121b2232a040c1850302208c22782610586136c2be8577014a1c840ae80810fd603e436780b50b66127c1b188ca80c306140c088230afa160400b801b2146232a018c185030200b43ed8039021a208c03b88d5089e098429d80570ee60b0c26d86f70fa217b42be834b02ea16041a7809f0e6a159c45c85b10b660a7c46585db00c2005c018406180c2029203bc181005a1f6c01c810d0a76015c3b984db0dee1f442f68175014602bc45c80770ace1c2c3e6829f0e721c9c40680c1117a029c05088cc8183028c0c2818110461dcc16184db0bda0d2c1a2834f0c16040c25188c3031e0a6405a80f9002e006c0f185cb1195029e0c28181104615f42c0825900b2029c1f1801700360d5c46585cb0779028605185ed0302183430488bf0db2040a03bc02d0fb600e40868181015e22e40c2882300ae1dcc16186f70fa205fc2248445089a233446788cb0c1a172c45e80a104b2017418b8076815f1f443ed802d00ae1dcc16184db0dee04340c08185104605d43b9853b0146027c22488cd0c12040c30688bf003209742f680770db2054c404808101ed028e0c085110a1e040c30488cc813f006412e80610ace0a7c0524077830a060441185ed02ea157c22488cd0c1a182445f810304a6203c36c4039807205fc03b88f3030a209c02b802d0fb61f4404f8449089e247449385f90c121b4204fc77302fe0614413801904ba060445185130586136c37b85ed0ade05d419e87990fda159c29b891f013a249c050862f018102762da86ce80ef05fc0c288270fa216041a780770f02095447f8039013e18c43304077807200b40bf81811146144c0c2882700ae1f6c3b982c309b61bdc3e885ed02ea027403b85b1013e1cd4493407782fe06044518185104e15f40ba8581069e028c49386610142188c3bb8631123e1bbc2b388ff0f6a0a7c39c879900ee10743cd801706de0eec48d40a38bda15bc1a58175069e0cf422787370ace188c3cc86a7002e176c0f081e30b561f2a04ec17f0fb600b43b980570fa2)) (q (ReplayFast.packedGroup 6 0x5562f18154874b04ac1918250820713b4081413d874a04f2091c141024508de11b813a8f030ee4039477d83761d02233d0d308ce0dd23bbc5e90afd0ef61c883990f3a1d541de43818bce0e021f0c5e707c11dce2d590aa8d53137435443998ea61d7c1cc4771979e0e621a6c34d01151da60238765807636423b1c6670cd63cca3adc6671d9902f608480bc84e3115c13880b0864f0c9c353475981e6036a1ebc3d71af9126601f8d50819f15f42bb8499019d1d4678c80471bc91d0688b81888e7f19bc36d4435886a3d6a39cc6691ef1080e10181888e6f07d411384f0873306ec1cc428d84160a3239ac6670e6719bc7b2439b8cce35521bfc397037a01cc1cd837e8e4f08340ce47218bd207ca38fc5b51fad1c763368e808e330c7c353452f8a5e101a2bfc57f041a0f1a125c5e704951c4e38486d98cd21b6235dc6bb1c991c2e6dc86651b6d1c267f586651fd11c0e74386651d091c068148665204d1bf67f086f98cca3f7a37bc5a921551bd620483d30e391bce3348ef08ddf18447e646df8cd2405a36ec66f0cf51b6e33586671ff11b66336903c8abb19a42ae46cf9f3a19a47be45578aae3b3a35dc6691cb51ae633486b78cca3d9a358c6651c1d1aae3368f328d47172479e46a18cd237ba34fcf6b0cd23d6234dcf5b0d2f19a47b6468f8cd23e72344ce790cd23982340c6811f5d01c641a807112111a063348f808cf719a480d465589063952328c04b00923dfa31ec39706fd18de7da858d1f6518d602580491f4918ce718858d1c5910d63368f6e884b10d421281608c6314243f043818a120f3a067c183068a06041a580ce869b0e04284834c862b199c18a462f8cde1502316c03d1aa118ae3338f888c4f00fc6c84253860a1b32125c24b09fe13e412944db837608b426d46258cce3bf2308c6671fa9092e1e8824b079d183e0de81a08c1b199c7fa46099e16164c79645ff9e7e199c7a245fd8cce3f7a2fdc6ab068e1a8a2fcc64b00b917de2c386d30d960b6435e43b38766163c2c9903e8bdf19bc7fd45dfa056163c7ff45bf8b7e16542c68f4c8a7b3b442c88f26895b14f425645d19eee16347ba45cb8cd23aaa2dfc5bf1e9d17263348f468b8f19a47d245bf8b2240fa2dac669204d16ce3348e7e8b5b3a2c2c68e888acf40ac2c6902e8ac719bc21e45618cd23c622afc66f1b6d157633790268ab719bc78f4559807e01246b345578cd23b422a5c6691aed15167a58591206d15067fa858d1fe114ee2c68dba856f102415b4539871606ec29bc7570e9a0f7a29ad0090b1e40da28fcf270b1a3cb228ed0370b1a40e228cc6e30da5144e6ba85971b191446337850f8cce3f1a286cf430b2e3f0a279ced10b2e3c2a278c1bb09b718ac3f444d98cde133e3338d98896716542c3850900560b741e7820b213d111623d8444894711ec23c8e8a84df09bc331448988c6164c3348da088c719a46de444f84fa3572226c3dd0399112613f827d1cb5111623c8e5a887b19a47d744398cd23e52214c6691ed110863349008883f0e4420ec64b037a16ec3e981a0883719a477a44178cd23a12209cf7307c719a47ae43e18a120f421efc27d03150f161c9832e877b0dd408e81cc876f1b1c32343b3a01e1634806439d8376161c3a9875f0733062409b87e887170a8438a437d8542068a054c0a900c90dee0e9828b032d0d5633783538cce3fc219fc6671d710cd633786671cd10cce333866f1df90cc6333866f1a510cbe38f838a865b3d040de8f34865706ec3f343298cd234c2192c6691fc50c8669083198cd2350214ac375052a1dba101c2030bed0c5e80d86691f990c563378fd4862311ec13e8848861f3cfc185c6691e950c26333866f1e890c0e17582f285fb386c3348e0085e73814177c6691c510bae333866f1c190b9e80e858d203d0b9627180fe85c70e4c1ba42e1890640e216bc6671a750b3e16182290fcd0b26244878e80bb18b402e87e884d3161c2c286e304d2029a161c395037e0dfa15fc4a906f1046608c8646857311ec1c8829f86be4494136428587221d34834870d031207342f985ba84db12a41bb425f9c2a199c709425d80ca01a42988148840f081c0f84255809a012c6ec42538226058420f83cc849710a4089406b80ca1d640354247859a138c84d423d89ba127a114c71b0ea5086e17e82f505e1080e389875083c719d41ba41678b0a059a0efc3190275044e1f4811283bb0e4c1bb41db85f205220ebc3d10df60a120e5c6e30d95070e2c385850c7a180c36541ab941e241c06a887682db152c0b641a7834e242c0698878834f036406b886282fb019c1818068816b001405a417b864605ca0bcc1830302031a0b5c16b1b9609f4706417583ea01a20b5c27f0506370a0b3c6e30d4905960ac8498821b1b8c086415d845a37ea0adc26304a105662908529079d055e1c8837682ab10841f483cc82a703c4011413f896611c209bc1f50a8104d628180a303820f42099c6ad02dd04c6847806d059205ba097c04b1bb5046611387e8822f380c1ea8e08822b1aec351410d8fc2161c08683ce81db0e4c0dc80ec80db0844036411387e60582088c26700c904361f983a08217426c84e810389c60e3207cc0491bc903de103823703dd03d60bd816a81cf003421c40c386360eda060c39f0621018622880608173) (ReplayFast.packedGroup 6 0x6c2f48699072631f433480de803717cc2bd80d3072a01440bf800b005a15f42b7834b03020d3c0f08601090a007406a801f17ee006c262809b17aa07ac084810f11f1006e1ca801b09520dc432e82c10e9e330c3f3908d1701006e0c281830035007e24285e9023e06140c085810aee060c3ef80e300ee439c2cb81992156083c201801f01b21974254801b9066006c43a40d986960d140c9401f805a15f42b7857704450076242834b069e07842f4811f005a15f42b78185030216042bb801d003e0f243ef80e300ee165c0cc90ab041e100c06c8223898a11b434e83a081b306140bf8183102e00b41a5833d103a0364157881881a717a4028811f0be6002c016834b067a088c15282af01a500660c281831086221c00c8980854b17a408f802d0afa15bc1a5817f03020cf4262809b055e0d2c1a781e1030a060430b862107921f7c15282a1037a316a152cbbd007a2c8a147c5e90b020d3c12286e30a2e425c2d1863f0c0e198a111c5e900a2047c2ce818f01a642ac0d382450dc6059c2e1863e834f0d2c02885830bd20d3c00581d90b3a42ac2db811f0b0215dc32f83a70d2a07ac2fb418f801600b41a5833d055d047e2be858107761a641da40df872a0e4c62d8699188901462f9857b001600b42be856f099201443af80df023e127c60382a51845047e06f800b06960cf401682b5023e319c3348cd2823f06140c184ab0cda20e443f8c070032068a06fc02d034d014600585f30f3a047c1478377031e0d2c0c2817f03020d3c0c1822301be006c00e886b10ea07643ef81eb00a204243388b1c851f063c25583891845063e0168bb717220a8c5cb411f8f3a002c1a5833d005a0ad408f8185030620e443f801b06ed047e2b7811f03d6039a08fc02d094e14cc5d240d5830a06040c188210036216205bd101034500b63428181030a03540168c4501260024339402d81aa000c57a801118961a140168393016e063c23b835f0f1a415c0f584a508ea102408f418f8bea02de0088581000615f41ab83b501aa312c57a839306e62df4016834b030a06041a285770306315c24d847b11b6210444280b7003228644bf828f031e1f7c4da805516550dce06a867d03d603540088c4b00062bd43278c4507261a1401684a50812150c250847308ee0dca342c0d518a200240238b548cff166c84543c98cfe0f2460c4601981a1804577467f837206f45fb402d83d600b233ec68518ad185e2be834b0b020d3c1dd81e10c2d19c60bf81810249193e0c0818309260322070c3ed01c118061ca8c1881af0e8c85c40d58cd219b4669866901aa12fc2a187a31952012c5ee40d58cd219bc65b40d382fe060c069887b10ce036444340d381a628cc06a890e81a7035c06989308a6712a42558cba890b12142998c6a8623169c188457b989619a4649449f85420aa463341ff8d5e07fa242c53318ea0e5457b43898542319a1c3c17f030207ac0928670805b05fc0c0812500590c462ec87ca85671a2c5b2429982fe06040f58124834f2ecc3328bb682d708ac2784143988a19a463e40cf82fe0604159407182860d5c2c085770af607d41e9817f0302033c0f58125000201c45a68043177501c61ab857d069606140bf83450aee05ac24f8299034e010c5bc8bdd0506120c03841a7968a2dbc0bcd0f909060e220b5c181030605e4064827b08ee4462067c16b03d6033a0b5c14306ae16042bb848507f9033e0bf8181028604941ab85810aee15ec0fa83d30c02033c571804315d9033e1e9817f0302049430084a50c9e004c1c38543019e301c3378c14819f004400983d306960cf41578357019e069c0b58bc50cde2f420d3cb8d0ca62e5c5ba8311174905ae1ab80cf06960d14148817f0306069c021816b1699193e20483c51796010c5ae4601894a1024006800b001217cc30083c5181918063008b8d0d062e72300c601078a2fb2300c67f03720e4c3a082a1189517ce587866915e90f260df81bd17c500b60168345067a0b7a0a1c1430aee16041ab83ff068a0d3c110860102fe060419e85f3079200b409282de8beb07ac23945f383d60f420a1c1eb028514ce2fa8b070726322a0a1c57d0ade05fc1a28581067a00b40a182de892f125424b81608a5b03f406541db8a5a076a274c3912251134e2738470888f138c27484708577001452442978a661af212dc20d03d9080610281cf033104063338c3c80a706ec1c887c7052e17cc1ba84f5088e1e543cf874d0e1a2f3c0c585bd0346068417482bb09a619f402981010ff21a1c35a410184b61c943278201045a04022f9c7c70be60a5a162c1bd072a05a20efc2c503bd1f0611681a08f6b1c6c3aa802306be03c43d9c477019518f630e81bd21fe18f20d5c0c7019614b40a541a7834e06aa121c1b9178508de12182368f6317ac11d479b82b21e6a119c5eb03dd07160e282050466161c0cc4233840a08cc0f740bb8e2e06e405d80228363019c22b808503611e6e26e81d6839717840e547998a4213742a3816086a30d441b547918df643d41e8435186da0d44239422f845608bc7b8465588f219521d2c26307491e3e11582311f0d04de0dc876d026e06821a6c34d07c1137e37d8531080d13362c88fb286270e4c26640f5862603d21a6c5e9069904d62f3813481cb137c0724255808e095205cc5dd0171))) (q (q (ReplayFast.packedGroup 6 0x1c2191c5a909760e32123c24708e10c3629387bc8413179c28183ca81c30fb42c990dd01c102e62c983ed041202e41744281889e0a0413f8d5885d30db41b4845303290a9e02b80270b810a7602a8161039f073c0cb40c38b2a193406186c884db0b6c02a425987221dba096c2a10c79035e2cf83a30b1e173c27380d680471c5c3a69069004603c41c34021837a0e54254826d01321e54153829d0e2e1d3438680210e8a062c2dd8259025a0ba4398412b85ba022c095808706460c322bece870af719bc735457784fa0a0c75c42998cce3f9a147c299051e3eba23cce651cd211e472f444f9aee113c6cc45738bce0f2a2b8c66d1a31134e1f28070871306ec25e408982de1fd4044908e868f166c1c440898b1a02242698346818f0504063456f896e15b6247807084f3019c13c80688aa319a468b45498722129c0ab453f88460f320b9c55102e50ab637682ad078114de2d587dc836b16ac0e382ab036914ce20c8466829308342f4814903dd14862ec8520829300ac036825d0106099c03580b1816215cc0a445218b2a18641fa82190b8210cc0b1861a8a37199c7ce45198af243020c0c2f5030111462a4845100e10cee102857100a9043e1328349067617a4087417f8746167c2c784bb071a035c0bf84748a171644854449189ce1aa2246c337068609221e4c5a3079104fe246813e824b04ac09282f9092101863f086190a920fd4070859300c22a7427290d700e1135e37185e1014e159432d878883c70e540f18744845308a401044d180561cdc04544cb86d20dac22881948993146c01144c58cda19a479944bda22e062a253c4a10f520d7a148c34306920a42251c3930372246224fc3e1070210241e987c6893706ec0c5411d8f3a1d541ba811d06b9125e284850a88c30e44230448780063502242c40907c111861cb8d34832714140c98474815702ac033445f892619e2226c4930f5d11162228ec7097a4062222c4bb097e3afa212c7bf0191091e12380c88327161c282819308e510361c885f1089906c60a081b087ff140c23943fd84ce11821e4c6e30bc218fa159c5e705650f1e13e82811da10ed60dc82a305790bde334901c84430bdc02a82db04410c761d690b882e70c740b9422f9bda08bc7a943a785ea0c6c02a41fd83fa0f6432582028713195c3e2438783160d7c13d87b282130814084819686e717ac28482dd0da10dc61f780d486c70aa425580da83db0d0c19b81f103da1794128435188a601c21a7c6b71ec90d2e7628e9b04fe3aca196c32d037206fc7af4345881a0e541cb8fba867b383c176c6691c6d0b060ca836a857b14dc0d142b58cde3d2a159c4f9079d0a963338e64853f0a0c7c442998caa3e4423e8e4e851f11147ca42739c8e09f477e426b9ce2128c74142618cce3d72125c66f1a1908ee79681f91dd507de11d81fd03ee3b9a11dcd6d03f2359211bc34306920a4a111c493003105fe2a48521091605fc03880770ecd08560d2875d01b907ae69d86691a3d077e2f0851883b30ea41b440d38b1e0da41fb80d283570d0416581aa83af0e4c14f4019803211c20e0cb43034106b6229845f014d06a60aa84f900e1006600c8350834f006411b41958032125a0c9c0190f35063e00c8790830b00640eb418380321ec20c0c01903bd04f600c813c82ff006421241778032092a09ac0190269044e00c8112826300640984161803208520a1c0190475029600c80a48277006437840e58032039208fc0190381043e00c826a8213006426b40f580321342061c0190185037e00c848681b300642b640c18032030206ac0190995009600c802481a700640d640cf803206a2049c019032901de00c817680e300640b04055803204ea028c01900a20f341e883630f320e32028c3e5079900c637185a30c8d006614c8018803b12ec3d14019803a06040c28019012600c200cc01900a201540258b6080ab010c028cbcd008e2d2a00cc019070d00c60288054803f164c35e401d806200740bf81810a12049200ec01f003a015658e8691007e00645e0401f803e050c03883c700a3012401e869100322c9a00ec01d028500c600f81430aee160400e83fe803f050c0288031003e0e0402a803f1781015601e803080a3007c1c0809f0032140c1598043067a0d141a5834f0f16079415e4031803e00741a58345069e0cf4139850300a9007e00f803100a2007458e40558d1a1e5a028c0cf070d00c600f81eb008219c45e6401f807a007400f8b2a805b176484a401f8cd22cfa00ec2ed00e20f1a00cc0010031006e150907c803300342f98185001617a4016834b03020d142c0834f067a15ec028811f00362e4400c81e10f5a0a3c1ca81bd175e198441888bb1306192c5d5801d171a1f7c1078b1900aa256200ec5f30af60d3c19e834b005a0d1400d80190f5a0e540c285e900a2047c0bf800b03c22e440de88310b020a3c330898304c2060c43988f5175e2b5c03783990f3a0abc1bb83750c2e14fc31480f504860ba42784019805a06140bf800b00362e4456b85e900a2047c2bd85f300de0d2c1a285810aee0d3c0c186990b3a063c2c18b9b0b6e194c0ec8bb300620e4c5d5883110e623d44b689870daa007432281a70cbe00644c1853f04c203d200ec02d17562e6c2c0857717420ff41ea897a803701442bd85f301a6) (ReplayFast.packedGroup 6 0x3c6c7818241855218f205ec24106b202f417080431be20b9c717837f1c2d0b8676d82e11e520dfc78643599baa010c74c410b8856178c1e686b309f213fc0088135031601c42f681150066169408184ef07c200340b68051000e042c120875b00f70f8403d80bd9a12010c677407b81e601ec6f382e7017a21a2173c47d1c6d02f623587b70e5202f203dc0f300860b84434807b11190b8623e8f32822b169419d86e3096a0452166ce8f008637420b1c0130f06010c76b410b8cd604d421583e1001a042a019c5ed08561acc27f85e3079a03242d2803302c60e3409e80c106760b320b1c42b0d6613e427f8011026a178c1e6818b00e2032425a8162859b39d43328e7282c7058c381426b8076010c6ab41638cd615ea019c5ed08561acc27c84ff002204d42f183cd031601c406483e10b4a00340198163071a12d42be90cd0cd6098e0218dc682c7061c1ab85a5027a16642c5403386ae10ac35984f90bc60f342f68011026a13fc0c5840700e2001c00980c907c216940068033070604f4275816f04c60ff40b1864084c7159437582630c8209ac0a48059091a0972019c42b07c203242f183cd002204d435984ff031617b41ab84f9080e16941c68033000e17dc1318071096a09ac2c8852c84c71e24137834304b900ce21586b309f213fc00881350bc60f340c58071096a004c06483e10b4a003432080330dd61b1c13585b9091a098c124426b9c9619ac724418b8b4a15e422d8459014e131c1c641778e1619ac2e1414b84d6052c802847d201d052e23d82e0819310ac064814a819b0d646cc40c98856062c30c80c9031605dc25a842b07c2003409a80cd0216090671580431e41042e3368ef501f3010c70240cd8cde19ac3338e3700863bfa064c42b07c2169406680070022042c0c5805101921a4c35981770ad604d40aa85e3071a04f42b286c705e210ac1f0800d01f209046fd80431dc5090602280491bbd03e63338235008a03e211ac66f1f11062e2d2842b019a001c008810b07c2014435984f90849042e166810a82cb06e40c540cd88561694066834100a2032c0818011000e426a0a5c5e3079901462d2842b0f76178c02840cd885616942f180cd0f76014609a805102c9033621583e10bc6032c066810302ee052c3958531079500b62c6802c81c30fb407080b306da435c24e4025846a090401283a703e1073e02580471a9506c610281ce831b06c46cc818d076606c41bb82e70fe10ece0d883879b3619946cc402380461d5a1bcc4d70cea1d820c6c1b11b3206340d883778cce364a13ac79d0eaa129c1bb418d84ea06c41bc818d1b1e0e441af878d20ae055c250847505cf141c28182e686f311dc0d887af07fe0b9e6c882818096359a13ac1b104ea164c6c642759b2e06c624481b105ce19a414082751afe004c0058da91aaa011c0218dad093e35ba13ac2a11ac600446d483910b0e09d43ce8755023a0dd40e683c31b5909d60dd875304ea062a140c66905ce06c42c383791afe0a046d483910e2a1df43af81f5070e04746d6428188c606c433483791afe0b9c0dd85850b0e1f2c1c481a305021d5c0038ce3072e008a1c3c04b009a35bc0158d8886f319a418281351b5a011c0058d5486b319b46df43058cd2157a173c4630b0a161c3e5854a8513014c0f1422584ea068a0e1c0890dc6029c25881c30cb2024a0d8c66902b106366cb858d1b2905660ac8567031a011c319418d836200040c641b18362003417341b182b2159c0d8804d044a18da0d8c3b307261e7c3c981dd06be128423b846908e2147209bc7530ebe04da0acc1b10c6e05643c9879f07660c1428f80430c66003400082e7031a0e4c1ae86f505c506c60ac87930766161c01f8049008a0a2428f863303260034000851d05ce06341c9835d06be0f4c23d83cd036216b20acc5bf0b0e284c5e783590ba205640c6876d037204dc0d081e70c6d05660ac80010c650c160c9830486b305640058632860b18bc28e418d9a8616346a2415982b2010c28f41598b7e0ecc509830503ea063413d83570b0e064c2a0827d0b5a00ec14484c1018e05643824305808a18dc021802b0a3d0a2629d8dbc844b2f3c50985bf0b0e002c09b85d0842b0fdc1b3421189c60e1a0f6c21103d906961828615044902b622e80ac80fb0d64331407980f2085403e828880f301e43cf807b06f101e65e780790349196e2c3877e89cb05642728657886201c232ac04d0ca70114701464f9c1a199c70246458d62383220bc5fd1fad0d4e1a98fe2854b0a9473443f987f20d9a183c66f082d0a5e18382968c7f19ac80846298cd23ffa12fc46504bd18863338ffe8c37284c3b846178a1e3efa303c2a304cd18063378420848f091c06645f7801a058a133c1b90979098e131826704b9155606d875d0349135e0df818a8257141c095433b8b46135a105c20b067504261a48108826303dc098452d8bce42520d4c4ff0351148e145852c88a3148c22843278aaa0c9a07bc5e501ed13261ca81bd09921d822fac049009a3c5a126c24d04ce072412845f388aa191a2f8c6e3078117663348dfc85330a647fb45cf88f211f42418fbe8b87199c6df45bb88660f822bbc5771c75166e33a81888b03011c2a3c0451efd149e33786d888a7024c23a444f8636123416f43a38a9e1c621c3c5230a8e)) (q (ReplayFast.packedGroup 6 0x80c79841f789aa155c12784bf0926122c0b784750bf61b1c1d181bb075607c40f9c13901fe0f1c15e827712cd07c677d8cfd04063be2085c10b0735056e3348f1e8217155c02e836b09aa070c00884bb000e0ebc0dd80af0fe2117c23884fb09ee04e4245816f00e217ec006839f0dce1b1436086c70646101422b8279021607cc0ad81f08217042c10f81f712b619dc4ab4203872a103c14a41c3838601720c4c1891a0d070e2c783b3056103fe72386691c8103ce07980ff10e506260008750823306ec08c415983763b8477481198722103c1ba80530b35029e14d844a80bb0ccc02e839a80e70e440e687c70f1a10243888649014d01760ac82b10aae01cc02e81190b3217b419540898dc602240e184a1096210240e083f1044e0f2208cc2b106d605642ab807300ba0ddc0c486e30232080c1128397008e0e741c187550e9108961cb8f1084071b8c2c38047008237846b5824501ee191c1e484270cc504662c383cb0376080c1ea8225050a1f1c3ab8409023108960268ee0840706ec788839104ea3be43a9875f044a126a0c4c58707720dfc0c48203072f0e4413a839c84070f540dd8f130c96080c02381f5070607bc1138286831306ec79581891e210dfe7928f231e1e0f5420783c51a06011c1cb4377856201741bf86e3011212c40e183f10792089c1d183770fd10fc62c3860308aa024c365437f85620e8c1f88f311e263bec1c8837e87e306ec1d581898722103c13a80530ea606221bbc75f0eae1e743aa874d0a920dda02ed0ab2116162c2ed83b91e0e3c047828f0900ba3b7a1dcc3b907aa0f2c0dd83f103f2220410183910c963c4a1f8cee11dd20f9e20787c68797013477243b99e463cac7888ee70477103c116805309e101ce158836b02b2155c11d83b90bda01cc195c32b0c110ee62cc823a80e712ec2388477001a001c00882b104aa0ebc1ce875500e6011c67243af9dee3c9c7488d0304fe0a8413343a39dee19a4793439b88363c7a0acc5b106d60ac42db83a3076605641d7839b0562161c1ea83ab07721b8c02383cb0cd2376c1b682450f420f121e5c2b107aa1d4412280010c8e341c20483c487730ac41ea8047077219a477d836d081e0f121dcc2b11e621d442078001078a341a1d7c3af05610ece85583af809a0e9a1d5c6f31e290e9e77586691db90e8e00682b1008e1d441c6c6691bb505661c68158847742ac11d439b9e160cae3348eee8477003412a41538e1e054a06bcef71dfa0cac720405f8ba6017c06b877882173c9c11d8eeb09b63cc202ec64b081e08b402e40cf8216033a1cbc0011bc106fe1cb84d7037e09ec3da438d8cd23be21c1cddd000233fa1bfc27504fe1d4c24d43779e1e3c54778827f09350db667e80011bb50dae1af8365898a3bfa1b1ced50cd23b621afc66d0cca3bf21acc6651dd50d4625482e6868f0e4c1af42e988ee44a2173c0f3099105960ee867502c90b860798362859b1e0430e42c980e60ee430742b18ac23bca154c28b09010a1e1cb841c84d71b8c1a34263846214ca074c3af01d105be2d186e302de139c2fd425f881e08b41044241879e1bec297418f880e100c24585e7031e0e82117c2a11686068a104c39517c2183a07fc44701fd063630f85d70b1a0ac20c5c4230cad0576311822f046205720b6c56f08a5058e26e856c82a33b1469d80f31cfd04f6038813d02a2163c1dd4151891e0fe20a2c493028a0854038413d891e1d2a08ac5e90f560e8c365410b873e0daa081c77f07461dd2074c3ab00e103260748126818302f4247820906a20da2056c02d015902f61f584d2815b12ec1d1406187da164c30c82e900c101ee3af860e80eb0f74164835c80a30ee4221403387e20f9c038402d8856178c00683e1026a0f34019807b005a02f430c83ed1b3e00ec709402d80f610ac09a801107c20034166807b006610ac09a8007001a00b46758d3f00761864670402d800e032403d80330b4a10ac35984f909fe004409a85e3079a062c038810307c200340b68051017a186401680ad018201d43918605014d03061318e4280eb03cc0b18075048238aa03ac075090600ec6db40bd9e3a010c713407b8066169421586b309f213fc00881350bc60f340c5807102060f84006816d00a2001c05e80c100f6042c08a813d0cd638ca09ec47b027a03cc0218d04827b21a40a8866b1e5d042e060807b08f6001c05e842b07c204d400885a50d6613e427f85e3079a062c0388103001a05b402880130c3200b4056810b00ea03cc021803b19ad01d6434888d00ea206a085c47b02163784672837f1bad042e01e839a80f710ac01985e3079a003403d861907da097c01d866b031a425c6d1407b806610ac35984f909fe004409a85e3079a062c03881150c7e10ac2f183cd0d6613e427f8011026a062c0388115018202f42d2810309de0f84006816d00a2001c1438365071a1284335807a818310ac1f080c9006600340608dc91b82186401e8d468183032421583e10066010c722861904d502f621583e1002200cc00680bd1ba6373430c803d1a9102f621583e1002200cc0218e930c3200ec6af40338b4a10ac35984f909fe004409a85e3079a062c03883e1001a001c00985ed0066045408584a1071a04f406080bd0cd60b3415480431c2637b4675824184823892154ced71a02) (ReplayFast.packedGroup 6 0xf841c08509023e018c7c081071f7e0fbc0d241078a120f841c0811f085a3f341e98409078a0892031c50907020f8403180f8805304d40c2802900e2070c1778071005206140cf815b070206841f78107008a3e42083c071005206140ad81c3008a0e041f483f307a60f84204819f0342142431885e702ba3e643e383c51f52344c0018ea5054201e42558fb100b60434083415d833e00b40038fad1a260574121827f1f5d056e0ad81c39c0a01140cf8ef503423e020b5c071005205ac093418580e206141f083810a1203e408f86810386011417741c3870214241f0811f0d02069601f8d92830b00a403881351ad200ec6ef4127805201c4093416b826a056a093c1351de9041e21f8553074101c6184810700e20e041f7816b030a0694288406385ba022c015808d00c6049a0d2c38107a60f8420483c5043d06160cf81a1034a04720b5c10700e206141f0842d0b7618c4000817d0a3619bc7e88d1d1fa607e40b54185830a069602282ea834314241f085e705ba022c2ba82070da618ec128418580e2041c08e817d8702125c031802a82eb079c0d0416b83721db451e87c082cf19ac7c5411d8cce08d2038c0710665041e26c866f020e03e401f862a820f01c431240f98702022c01581a506e501c6232866f00e103de2f39097211e059c27081a9079e0fcc0c240778b521c8a038c0290bfd01861c9811c805304d40ba81f301f209542bc816b00ee067c2f3810700c2051c0fb81c300e203dc0148001015e0c640dc817d07de0ec424a840906ce0e3c126417d86de40148019007029a0e543ec407180120954038817d1d7a06e415084bd04fe40220fbc5e7048e070c139866d201607dc801853900123af20fbc5e70b6207f20e1c5e70386078e000831880c305d40f980f904aa05ac03b85e700c105f600082691a5d01862b581e3047e07dc1f783b100c21254042836702fa01a427680cb0522087211fc009047e000413a8393023a01243af8fa907163a920f1c107048e07dc00081e304e908fe083823f0842091c134c495063908fe0048001063206e41c9811d00921d7c1be8ea483c706e41c9811d00921d4c1ef8e5482eb04d40f980f902d601dc13485e7047e3efc1f783b100e2000420480851fc634840ba81e2847f179c11f426982d609a213bc22d0bf109d60248d1284e7091c737426980923e0212ac5e704aa0f341e884ff02250956218818b02260aca07cc13501f1093e2438ec883fb016c334853481f303e40b5804305dd03e60b580f8804706e41c98023034103e609a80f883ef01247c8416b83e601dc0fb816b0cde07f2126c375042b1e7409b41fd842a07f210fc001066107f62f38009067e07f41d88409057e1e7c30d835483fb0934037804f043e311c621802103f909361ab83bd043d08560388214826704cc2de424787de0ec41e7808504f107de33781f683fb000468d415582aa186413441f7809218aa0f9c03d03fa07dc0fe803d03e508fe0e182258002348210fcfc10386085e0008d22842b179c28781c30cce000469441038206364a0fec03d09b107de33481351b6d07ce09a8d9283e304d46cf41e98a9e0e820e1c393023a04da0c6c1dd224a0d1a0c4c669206d01762d1805c827309340f7407780ee003409c816b80860baa0acc1f902d5051e2f387e107ea186432686c904261b0c0c640718bce0fbc2c78070813f011470040718a7e027c159836909fe0eb403840e18172038203bc315027100d601a8585042e0fbc1d88077079d00d62c28217141a0ec401a84e481ef055407b84330d7e1bfc12286630d8e190a019c543015a12dc2578032827304d418b800d00860bca081c6691b6d02b61ff85430a06179c3f884b7020614ac36880ad0d9503fe122851681af007c09c4093808235c200fc01f03d20ac400f81c30126155c0ac836b0b52168c0f9858501ae19a41d581f10cd206ec2c482b101fe0f7c29c874f008e413c0d0822703de07d40a382b1081e078c0c441f18b0a07c206bceef1de2088c77d840f0376035c3a79057209e0dd4082839506d907ce0f986690756046479841f39df6046477841f184463c2a0acc1c30745024e0e1801f0562155c04983a302b207a61b585ab06c5056602685851dbe3b741118e3f0a723a340048254812707a40268edd01263b4c2d5866d1dd9024e1b783cb02b2168c04941e983d216a41d541e9809a024a0e1c01f06be16741b241ad87260b8c05d8794828f3a540048de2828b01040268d64814319a43a8407d8bd21b8c11f80a10792115403e413986660e6a085c3331de9024e1ac8eec803f0ac400f800b008e0e346f2401f86c60ccc00f405da09e415c37185e10346068414d8227211e0adc323401f803e0e6a017c4a12119007e1b581c300ba0ac400f855709aa0e8c00181bb002e00bc049804706d9024e07f86690a723a5a017c017092641ec23884fb09ee12c403880e9008e0d9c10a845106760db43348f2d1e6207f46b7401f80ba0dac08581c3015e1354158855703ee0ebc0dd83ab0126124c247848b003e11d40b785fb03e21b1c0f9401f856200bc10f81df0396425c17d801e812706ec2388473096213dc049821f0dc606b40a2821502720b940a380ff03d20a0c139414588e212c425c84730446091c2c382970d9a0514186421f837607c43348f2d1a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x87c7c283d5053e212210fc5db0b1a016c0b341fd8cde08fa0fbc62b1f0107ae2ae8416836711dc2d7411d823a1a020bcc00d1ef9041e0d98f7e8167041c01480d7006e07ac0bc8001044a017c0fb804b0b1e17a402d8029044600dc0fe80b3037209a415e82a10546087a134c22300521c72059c037000200a405941fd8002398c7f08d1f03fa1cb400482e11d6507f62f4813683ef0794025858f03ee07f47e583b51a6508960f58179020e00a406b858f0bd2016c025870082f307ac01480d704e600a401b804b0092163c1118f7f1ca609f40bc8d1104ce0a841124179802e05e20f9c00d202507ae01480d703d607cc0258fbd0bd216c4334866d0bbe016c80041f383d600a406b8029009601247c741eb84e609a401480d7006e09e402585e900f200040f54079826e01e43aa81f284f300a406b804b0052035c02485c70ca103b60dc81ad04fa0af425180ed02ca0a841ed851508fe12b213bc04904eb00f46c2416d881e05b43e04273820e00a406b804b0e3d09a601480d7009609a2135c001006d09a611f8029006e003436f4253801a3e5a11fc037001a00a47e541078cde041a112c0091d45087e0048ec6842b00347e541df8002347a0eec0011a1905ee0008cf682f30004688415d800233ca083c02901ae012c2fe40fb801200da03cc21503b9014e01485fc806f00dc014810701ae014c03c815d0cde05e407d804d0bb105e670e85070f4641ec0ef8e210cca12fc711415d80f2014c01b8029020e035c33781790b1e19b42ec85e90256057203cc04500f2014c01b8029020e035c0bd821f008e08fc28387a3025641ec2508fa31ca6112429c83791d46000c688417b806e014c337866d008e163c01b8029020e035c0cf817b0b3a42ac2e3417ba05205ec7d34079808a01e20fed013044639da03cc04700a600dc014810701ae19bc336822503fa08fc00e8078844b163c11281f70b3a00748558fa083ef07dc7cb423f9f4213448104225a052017c80c41fd9f2e134480a4079a05a13447d3405380a600a401b807902f3013406440fb811600ac095822703ea13c4712405383fa01e401b8029020e035c0298df5025619bc7094053806e00a408380d7043e08942ec808b005604ac3dc822703ea389c16983d519d605e46e3814100a61cf407d8477018e09ec88c417987aa05e2112c225025601046a94225808235320bcc1791c51014e16e8053011507f603c80370052041c06b8df9025607f203cc04500f10706811902904d6409203cc029020e035c01b8079008e3e3c09585ee80f3011c03c41739caa397400e8e5080f300a408380d7006e05cc03c812b0ab901e613e866f1f421e8c25080791a2205943038f97003a3e9a03cc00700063e5c75182a100f105ce0e080370052041c06b821f02e604ac2da41739ca63e84075c1410a0e1e8c04d873b01d605ca10fc66f006d070602280370052041c06b803b038204ac023866f1b5507060238d8482570b74283812b0f4506ce3378fa082f7141c33f822482b30cc469040538e76048c280817a806f00a408380d7006e014c703815909a237ca0acc02900a601347014053836600a408380d7038213440ac823f008a13447c28f81043e141c3d78f890cca3e2c02986e3212e123c32d423f808a1344315421f8f1e3e1c20a85f882b33f6c0ac8f7e838300dc01480471fb106ce01b8029020e035c10f8e0705d6381428387a303661e8c0dd8df3038238343328e0f09761fd40448e00838312840dd8e0b045a191425d8e010b42070210fc047043d014e7c0801d1ef6014c7be421f8052041c06b8e030a8e1ee43b240378052041c06b8037043e08fc139802b05ba09a4129870884e70b7428387ab052e04a2134c02b05ba1b6c129c5e10dc6094c0ad424d9f123e043d184bb0cca3e2a10fc21f0052041c06b819f049a089428380470c9d09360238246847f087c11f8247809a37ca11fc047043d08d60268f7c806f087c02380370c89089616e808b074a00aa10fc029020e035c10f85070f46194c7bf81b385ba04ae0d9812a843f00a420b421d8cde0bba103cfc5212e3f220fec66f1c3907de2f4805b203107ce25087a9068d078e70180290191041e02580290086041a0efcdc51b9e387c29c8e0282ff19a470d416d94a20b8a067cd33002233ea02fc59f0b1e05fc067848b00be05b422d877a8387178437185a30be60f220d2c66d205906863348ec4830b19947c44053837610441c880530b3630aa0b5c089212d057602d8e2a82b71b8c2f081df024f1b3429286bc823f19a469d410d9f8a3f040dd805c820f380c064c6691c4102f633490328167347c038c66d1a79018e02580430c5900a609a807100520c2c01480711e7d00a60388029020e05ac03180b30a120e04004863107de0f8408f83d3085a102400080bd200a3af469781f9054206e43a040bd8cf60f1418c40b380c605ac28483e10702047c01484090b7601c408680bd024e02cc0648db51b6209dc6d940c9807e018a05ec10d00c605ac28483e10702047c01484310b7601c42f3812701660fac05e858f075a016c26583a1064e1a9c19b831f0191049e01f8d9e821b018c0b5850907c20e0408f83d3005210b4204810700e204341e281e2821b00fc6d34063805205ac1f080630a120e0408f8071087a041e0148071024e) (ReplayFast.packedGroup 6 0x13c02580d70f4612840048ead02f600741bc8ea0811301cc01080370052012c06b804d00121344752407380de00dc01482a10a7219a41c5877d07121d7c3ab81f504f61d340398089013602ec06b803d016636b205dc12b0b8d02ce00087551cfe003431a85e903de020c03483d3016602ec69981cd1a5902ee0df8ffe8167124c83d83f708e20844065409b811201bc33480210052409a044c07300de0e2c3af872d0f3a0a843348539004200dc014804f0096010406b8faf0f46128406e814f013619b46c48141000205cc3b08cf080e701bc1c5875f0e5a0a841c4827b0cd214e40108029007e013402480d7204e1e8c25080db01e236b406385b280df02ec03780b300a600a403980bf01a206ec07982c5011201340f28fdf059e398c226865101ad02260dd8fbd1f92097c0868fc5040e1d3c04487471f8503ce05f8037005201340ef40d1817e014c014804d1fb102fe03980bb00de02cc01480bf03760344079804f1ef63e241678e4d026f113406740f39efe3ef42f483990f3a1c6c3b082c30942423473140d1817e00dc01481df009e077205fc0bb00a600a47c18fd9015f04ac0674073817601bc1b780b300a600dc014819f06ae01cc09b81bb072205a400080af029a02fc1448409009a05a47f080d10046089c11680311fb9034606880f31cc502fe1c881bb1a3e34ac11d80bf1a4e05ac6924137842e3f640dc839302da175405f8fef1fe605ac7f64073817601bc0598053006e00a409b816503760e44027811902d23e1c7c58073212e0f540448f848063178401841c180823dfa0b2cf830bd201e410b40bb80a600847f180291fae013c05d406f806e00340378029020301347e5406f806e003403780291f96013c7be40b38166014c01b8029020203ec75b816501ae1e8c3d784a108ee0704000844d19f2063475741c1800233e42bb837882cb03ec014804b1d6504de7bf85e900f2077a080c02101f63ad2059c0b3006d01be0298037001a3f3a027c029026d00863378037020205940298029009e0084037813789a2033e02580d680df00a401b805302ca040401085e9042e00347e784a9026e1e74826804b03823fba010c06f189e314c0108fd8809f013c02080ce8383091404580d68367000469c41ad80023452080c16500a600dc0148101009a01bc6278c531fb200fc010c1df00420852080c06f020230a47c18f7f001a3df4020802103b9059601b8009067d047e01f8f7a819f014c0148fd91b2200a4268803d01ad02ce00680091d61014e13580cf0166014c01581f50116089c095866f05a60c62067c0b300a600ac0fa808b044e04ac13582d302b101c6207829880bf11e42e7847b1fd1014e05980370052014c3d187af094211dc02f8001089a01c4067811f009a15440c68438823f0034026868e819f00a401b805301661e8c3d7847700be00042268071001a128411a804d035a3dea038c00d094201c436f80cf031a18a2067c00d0dbe34b469d827f02c901c67de81c11a3d017e01b802900be01c42c780010cfe002402680cf0b66047c0dc82bd05420682067ce631a3e3f7c7ee8283045a090a038c05f0166014c01b8029009a1e8c3d78477094200040d98071019e09f40b28d2d03720af400482a11d7505962508165023d033e736818d19e901c60eb827d0f46033c15082671a66007403840cf819e181c22241d79cee007438e41b38f5e11dc3d184a11f7a347c0d981c1831a3f2a0d9c01d0df9017e05980530f46128401b802900be06cc2c780010cfe05e40e08551037200242e582a1045e0af42078e58838339346868f891f0e06e43f38675209906ce02f80b300a61e8c3d784a1006e06cc1358551037200240e082a106260af472741c19d3e38e413e8164836711dc7bd8001035b063468641798b8e3dfa02fc05302f2017c367417984d600dc059805302f206b43d78477036600340dc8f8d1ca209f430388491f3e0f542ce85b71f3506ce687801d0ae106b6232824d1ef905e601b802904a5014e014805302a7158c076c04d0ab9019e000817480bb00247604053806e017400080531f0234842c780671fce425c3894067845a0b4c38981f90b3a13547f240538c560134029405d805209ac02e80ed02ea019c33781ac80cf02cc01b802902f219bc02681b9001a3e641c980411b0e019c1e984a306ba09ec3c68153018d05e63378fa1001a404c1c9803f1b56019c01183d303ce1a0a0bac66f063103b607680290237041c7de40ed80ba09ac014811b016603b40298175009a05e2033c1b9028218e403381f5012208a43b64179806e05e40208d8082f3002474e84a903ae06cc0b24175806e01340bc40ed843e0134686405d84d600a402e817501da06b67fd804d1f2103b601481f3063203b40fe827d035a0f0c25140ed9cf63e8464e8c9904fa06b43038243081203b411681c083e700dc0148319037207cc11283df0ea601343aa8f990b3e16dc7d5828f20b50896014803703e607f60268e5482eb0174014811b9fae02ee0268f8080bb19bc02e80bb020f01347bd40bb8052188202ec26b03fa02ec3378107009a06e4726847b035a0d1c335840f0f1a3e2c02e8f86820f013412540bb8cde00a40838e6308f6087c0dc83930176046c3ab8174843f00a416b41fd83fa013433781fd04d6343472681b908f6)) (q (ReplayFast.packedGroup 6 0x1e20d9c021015a165c2f3814e83530084056858301e105ce10281d103310416528810481a33a740048df280f305cc03c82b0819303440648df881d30fac1f280e90581006600e801881c30d5c07040f38cde03ca086c0450219036e0ea80da834b061c04f41a18016027a0c7c529031d05f6118828681f32f3c07c41138dc606e423940f98f261e7c2a440d7899e364a05dc5e703520f3c1e8842f0225026e24785030a8607a404d409f800a035c07c809f017605f4095824681f302ec0be8e0502fa0baa04fc0bb02fa380c04f80bb02fa035c67380f90f0a06846ff40f9817605f406b838107de353c07c803f1be506861f0838108120f4c197417d808e02ec0be80d7026a04ac2a3417d808e02ec06b8045082e05f40fb40c98076361205dc0bb0342069406b80c90cd206ca0dcc1cb0a56196a0d9c12b035b01346fe40bb808e01140d081a50176035a00cc58f0031068610e86690342069609a821d0cd2035c02281b3035a18c40d241ad834a06b47da41b38bda06942b181ad87020fcc28485e700da0b743b541a581f200ec6c440d7834a035c0d680451bb5069606b81ad1dba0ccc0d28ef4835b010c06b81ad0096380a0d6c0d705d604d4702417b87fe05ec2a141ab8c1a3f920d0c66f008e409a01ac5890069035e0d581ad0342035a0d6c1b3035706b40218135035506ce09a821c835719a42ad41a1809603220bfc4ed077504360268498813f04340d08013013d043608681ab02fd06b602180d6835701140d041298bce14241c084df025106860d080131efa06ac7e68e01008606920d5c1a1002618420d0c1a100261b720d2c12b026a035a0d0c1a1003a04d436f41a1803a011c0258df7025637720c2c3930309059627f816482e7012c13b4145809a3642092c7070eb102360468124827b00742f581a0815b05cc00fc0ad0256007c09a86a281a704ac00fc1350096007a00cc0190916034c23a84fd027a0fdc0ec40d38972051406941a18a0a184c37d835b087d06361ea83c480ff0fec03f82130d920ff4034417d82fa03e20c5c393030a02f20c4c47502f611ca0c2c7a30f5e05ee25082e882e70c24187416f87c20e0420483d3078905161d48162815b02b40a28f3882db013479e416b897e11d20a2c04d015a051479e40ad815a01340a285c882d30fb4051416583161aca0a7c05b01e1051609a81450cd20ad20a2cf45026a199c79f41378916114a091c4a109d1046620c823104110436337801d002603ca084c0470082353a07dc01d1b6d03ce3348f7300423d2a078c73f0e2503863c383d6803b003400e40a181423e9c02680411b15033e02680411b050146028861c8127012c04940bd809a0372056c6691e750286026803f1b5d00ce33681848063083409c87de803b007401887230a06150c01983850ae500c600e802d00621654056401d819e00c40508e03017a388c2d4801d0b2e42ac070401d819e028405e8e230022373c25d8e030062384400e801308e237ac23b8007054233a416685831c3d007605080cf1bf2033c05080bd003a388a01bc0b3006d038633480371f4a007600e80dd80920ac2067c0a1017a00dc00e8043056102f605080b38cda1be201bc0bd1fc100c609a80a1002602cc018801d0086007a018c013026a02841b780311eb608fc79e4031806200dc21a40b383c637aa050c0470166033c00e83bf00960282059c04b009a02cc6ed40cf808e191402380ce81b70a2c87240d18082011c0268d4c819f19b417640c788523d5a060c16f08e102fe3368738816704ac6f94033805a00ca04dc48b0181017e1ab805e80bb16ac02e408b85a206aa044c59301c1021e1a1810880f3012c0a240738082073a037c2a70a4100860c3802080bb0ce415640538d4237a2017c39108cd008e011866f005d008e01180210611013e3e087d30edd00c63368f48805f008418740239e7e008601b8023009e014c014802f1f4617a4010902100de00c402e8e7d000234e403c8ffd044619a42ef405d80e60a840048ec2805f013c0118053006e01740178089010e1e8c3d7844d000204ac25084771f26063468a4087805e022401b804f004600840298fa905ba022c0208db1010e048a017c04f004601bc0298037005e02240958e57035a06e415e800905423a9a044c029019d0176011806f00a600dc00682f6809f008c0108053006e00a40269021009e022402e87a30f5e113400084a108ee3ff40c68d3881130084029802900460134810806f006e39f402e87a301123b0c25f81a481130a84039c2bd037206ca02ec02300a600a42fa404f80a600a4011804d006e00c60069014805f01bc02980210312008e014803700e6008c018804f00ba02240048ea30bd2186c000879f19f601e43b0802f1d750226011809b00e600dc01480091c79017607d804f0062008c03980370052012406b87a3000212841a5837919f5013e0118073006e00a400480b28063008c0398021006e00a402e4023806e002405f804f009a01cc0378031072a008c75682a303fe3aaa018c073009a013c0bd8036804701cc026809b017e013c71c8089018e3a7c08c828900463aa420482270061031e0148136817f00dc004804d00e600dc027800d1d41026e0398037013600240378029034102ce0068ebe81370134044806f0cda09f403980370052) (ReplayFast.packedGroup 6 0x4ac0258eee80b3016400a805101d601340238df3000234340c2804b1db9016605980f5020a03ac0288015004a16442ca85870b0a0e447f08f7f00b200040c58d1e80b33f6c1b7819f00b2380c087c2631fb903d600a80f50049041600a8104820f09d415841059b2200fc7bf40f58b223f62075c0eb002a008c08340eb802a008c7de4051802a01440f540c181ea3ee2028c04d03ed0056334801500a2022c00e812b202e02e602583aa811707ac01a800d00ab011c1814051802a19a405c801d021d005601286690b2216542c3819f00a20154095808b01d608340f78227018204141c8811b002a0426025836a802b161c10681ef0b7201b409586690b22161407e8015048a012c798401586de00541bd81a70211046e20784670412112c6a282a100063b2a082c0250cd2061c025853c8183015401285910b2a0144095808b01d6161c10681ef044e01b41b78669033e00dc08280c1206104162c8902b07221654817828704c6068a075c66901d6024e020804b1add022e01285950b22014402a812b0cd2061c0118fff009613ca02ac6690cda041402a80250b2a164402886690b0e16140458093009a03d2084c0471c6903d62ca84cd032a011c7db8dfd013200040de8d1681270dbc334819f205e40ac7d280932062016404c8001037a34ea049c3910cd2098c06e81a2811702146c4804d1b590216020803f1f490156334802300a90146334866f004640e409981eb206e0f54023830300120004764817505420142012c025026a024c0428777011600dc02083868117024c0428777004a067c2c1808b021203d2049c66d010a1ddc012812b0236024c01b411b810a1ddc012812b033e160c045807301d719a4158803d1b5902160128085003a03ac080c1011ef903ae0118025010a046c086804d0c4e009402681271a3e000407580bc824f062c012410d9efe04346868001024d04360c28651074d02163368669020a02143349097206201347db40858cd219b40428105806e01347dc4085804a19a400e810f004a06742ed805b004619a402a808500ae06dc086804d2056037408281a3834634ea086c6691f66063400480011d56345c150810c833b0094334801d033a043a0d1c0011c41067601180250cd201540ca804d01ba34ec000819b808a388206ec18501b906567d28171000205ca0c6cfa502e7011c6fe41719f4a3ed468b840f0319043e80b804d1f3902163348085011301340b940858cd201d67d280411b1101567ca804d1ffd009603a817f00ea022404280a5051a179c01180f10266032c012805b00aa0d4c0ac8061037a1f5c12c81aa80eb19bc3348141010a0224011819f0cd219bc052828d0eee179c07881331b6e40e403b802500b60154087903708c2067432581f500e90216042817102ff03c484b829882e3021404485e7004603c4099811d019601dc02d835302a6059c037816b807e035a0b3c1571fc9054e0118133072208b40a94157872208b43338ff502a70a1c131815900020c0a042c66f0cd202140a0c0f1212e40ea042c089010a032e0788077006902161b786690cde02242f380f1023a016c81b8067007e0c14037c06f0c3202142e04067804604cc1c8822d0cd219bc81c8263050e019c181408981961ddc08e808901961ddc0a9413f82ce3e02099c6010c2d04a60d78156821b03e430e40c1834e091406084bf021903f609f84bf02d61b1c2fd405980b2036a07ac12b0eee03be158803d1b21022e09587770bd2000405280f5021e0814045819a8177083411985e9039201b405d81a70ad603f4291837b051605c426e8015032e095c0774127808e37ca088c2dd0251022e04581e0821b0dec00a4055851a08041548054804b17a416d86e7004900e601c80ec80df01bc30c85c10b8a1f82082c105058d03b62d185f081330e442d186e301320a6c84786a509421ab41b081568133068c04c875709421c340994059891a056c227831b02820164088824881b71b8c0e186470a3210ec2a685fa819304340644025824e1b4a011c0210046088c2cb80ac8047008c012859701e200d403b85a921560474044859701e2009401a85a92156047403b80ec806b1b7437740258042067c01280f30bfd00962cb80250eee00d405cc11d01da02260268416804b165c05c836f0112047406d80a5004a032e0658165882e03a607480411b2503a633380e380823662065c66f0cd20c1402090268113165c078909703720a64116804d082e179c04480d50366016c074835302b20e5420e81aa804b17a42cb80d507d60f9406f8165040a03a40ca80e302fe032c145802504421c820b2c56b02c906ee2f3837081570fdc0554173807e36b208cc5e1212e1a641e481c30b2609ba06dc28d01b605cc09d90b500a902e601080ad0b2e0c0c05c8777008a047205cc36f0232008405680f10b2e425c05c876900760c1205cc0b907020f940d9843f07c106a6204844a8233046401080ad0b2e1ddc01a80bd023900d601a8722823300840568597037617a4146811905520804078805505b61b9c36986cd21ae029435e411983520084056859701e2425c0df8159053204641a941bf860a00ec10e41bb823a06e42ac41198232193a0dcc03f060906ce2b484ff0dca0e82087c28b0366066408781e0836717a4102820b04420c020d4c1b30352))) (q (q (ReplayFast.packedGroup 6 0x6400a802500ae04d402f8353009200d40168031800e0034018830280930e4427a840900920f8408540578032165c2c380150266140c1e7847308ea0fcc11e4025804a000402b803b81ae00ec1814057805e00640c98558809f0074152402f803200bc09a80ca805f013c02b8669003204d42f3866f0a4e050481c805b045a012481b8f1f090a00ba02bc033009e006401581bb0c01013e00c80330196013c01980190bce06ac078817f00b608b4024835302ae00bc2428ef4809f00cc0998019037600de0b58033826a006601b8179006e047400c803702e619a40194019803a00cc0278019006e19a43368f9501823e72027c04f0066006401b801500ce027402b8219036e0b2c14982ff015201940488669003a3e547ce8d17072602dc150806e80cf00cc01b8019003a19a43368f951f723e7484b8fb7000205c2019c037023a00dc00e8f7d003204347bd4019806e05e401b8069003200cc01b8669031900ce01b85811be5006601b80150d7600dc08e80330012000401b804f0cd219b47dc8f9d1a2e3aac02583a700321e8c0338fb2806700dc7be811d006e002474e8001006e013c68680331f16194476e80190f46019c7c1406f80123aaa01bc037009a01c432a8037800201340f5806f006e013400e8669202e34ec06e8ffe80df007401b804d1a3e3f2c0c58fbc806f013401b806f000201c2037c04d006e00043294037809a07ac037804d006e01c6334819a806f0024026806f0b2e005433480371d8a054484b82a1206208b42aa87a5017901be02681eb009a013c32980091d66005400e8fcb1a3e398c01b80bd00321e8c7ec806789420b9a028c2a700de170402b8619001a09c201fc5e30f4d00ae01f8025023a04d4015403f804a013c09a866f007e01140008d52809f0094015c001019100960128051004a00ac02785970651013e012802b0cd2345c334804f02ea01cc0268d3a809f00fc66e40258056061c01285970b2a1644099801d026a0534200804f0a1a144c7bd8fc1068a3ef40fd83d9037a26cc0c8897a809f19a40678ffe804b0054012802b00e2013c726806700d3007408e40679b023df403380730381019e09f8f8100823dfc2f386991f0600ec1a880d0809f0094015807102d601cc033402580d20094334866f009e3ebc0398074809f009403b808500e6179c336866f007e018c6d38db51b7236cc34c8db1037a0e5402740858cd2022203bc66d0cde425c03b8073007e36e203bc66d01410096334802b1f2a00ac012866f007e07c2012c02b004901ce0b4809b07fd01c608f8d8c80c717741f680d48057005401585950b22018c038801d02ea0562038c33100e2336c6798d291a4a348c68e8d2109060f74094803d09421e8c67e40718cd205d46718d371a8a350c042854309421032031c06300e200740b5811c80e301c46c7807301ad01c601f81f71efa04d40c28041020d018e0318069803a06e408e40638cd2018c2b18f9d1b1201c404240638cd2005401f83051b520e4c0388068805700ac0458099003a029c0318077027d029e00e80cb00cd02667be803f1b1d022e045801d0ac6022c334866f007e03ea045c66900563e74337808b007e04d46d3408b807e01346d2402b8056022c04c8cd9009a04d466f4099811600ac09a803f00823442045c02b00e7061403c8071872605ea034c04d017a03246ad87a3001212846b082a1024900ae015806900e200fc08140719f4201046c34069805601a4190816f007e01246b440699b0e344c0b7803d1dc500ae337802b00c619bc033c03f0289018e0e08d80805719bc01580519a1a00fc66d402b8cde05bc2ac866f1b0200f476e4025809a00fc6ce402380c601cc1584015802a04d400a80250b0a00ac078805100da083411980230012095409d828b0a46065c3708490804700ac00a8051041a08cc11380250b0e16e416a81c9004604cc2c88595033e0c0c033802d000e00441288031010e19bc334827b0037006c7644067804a0054015830300a2083411982270b0e16e416a81c90b2a03c40d98023026612cc2c88585033e02ec09c825100d20d2404383e904f610fc25286c707820a6c15d907d006101460128015005612cc02880670cd20c1401e8f1e80cf035c02cc03d1de90146333866f066600f46cc403186a606ac14c817d02b100ae00a80250b22165408e8031005603c4011813300a20d4c0ac839100020c0c11581ab02a600fc14c80d702aa03dc20480a680a300ac0788023026619bc33481b902ea40dc000839100ce093c181903b054208ac0d48154805700c40788023026600ac3378669206e06f40338099207500ae078802302660d4c0de80990532054c0b34015802a00ac0288059003a04ac05c8fca80b300ac045405180a200ac00a801d020100c601a800d008a0c0a015c015004a16442c38585033e016405980eb07220414036820d005607bc113807101f2043c084820d03de00ac0e485b900da03f4093800106f60abc1e0829d034e1b1c01880c508e5049e0258cfc821f16547ed8d1f00020dec70181a7021d03e607c860e80e3161c10681ef044e03ac0f5807102b20156000805480e303c40de8209013201c2082c1650256041408dc0410501041609580ee81eb00f415840eb8b223f641aa8fe30256012c77b40b380b2005401181331f7a) (ReplayFast.packedGroup 6 0x17ac009802f012a16ac0bb834d007a1d8a009c4b3002500b60d080f2805707142f4802c802704d400985970265004e09a80130b220d542c88187064a1512009c04f001616542c88013072200cc18180f1005601f40da822700b219a40218f1e80b33f9429982988067199c01980430665004e02d8059009e19bc0098fd480b7199c02cc04f00260c5a027c003006a04d40274057809e00d202ac003006a000c027c66707c5012e0238052809319a47b1403f800600de3348035806e00d434d403b826a1a6a01bc037009a3d5201cc0470d3500de01a869b006e012c76c40378e6604ac7b940358e6604d47b94019803202b2019c02505d638a2018c0151bed0096007801d05f9003e01980250cd200c404f8537001e04d471a8e211c62103c01a8e1507aa0f140028cec806b027c2cb877303590096018800f026a007470185a1004a17a41234025813e14dc28585cd1c0e165c6ff81170f8d003e09a8031013e00742f083110a1600cc012807d0a0e003c03c4033867a19b43224031801a014a017c57f0341003e2d3809f0a16036c11c8031001e00ba018c09f038e00e2017c50b00ba1b8c2d3802f06820aac0ad908f0d4a0b7c05a84e10d7a072c283872e805f1b8c0768161032e0604180402b838a00ac0c1402d828600ae16c826c805304dc23840278b46169c7b340258226425a00cc0190016069200cc02500323d9400e8260803300947b180191eb2009c7ad802b0052061c01680411af100b60168f610dae01fa016cd0b005a16742c790aa805b3d7c1968202805700947b18f59004e3d6c2078f570052342c1e2804100960f546bc8ed50f723d82014c025004e3d6c02380011bd1009e0128f650cce04d47ae4025804a1a5c0c3813501e500960c380f300370efc0c380ae803300640c381a1069d00660c381a1017d004601080030021005602680451c310046014816c801b0084003c0ad00070054003801d00060c1c00a80070006013a003c003002a001c3448003002a003409a8307001a04d40018015054900360018015066a00641068003002a00342c385970b2207bc1138011003600043348e7f008e372a00dc019002a0522008c0151cc639947338e5f008e03e40ae8dc2801b006400a819f0e4e1104149840b05ea00cc12d4007800600540038e69060e04d401740078cce00bc00180150cd204d47324003803200540cf80250bd6001c10681c90466000c016800d04a208dc0434003803200942f580070afe164410680df002200ac001801b0cde3f547f88fc705723ae200dc007003208340158025004e08cc0cf80150bd6072401881a703a6065c13d85b9026a000c008822705aa006c7f4402b8022001c01280190bd615fc1068233044e164406f802b0cde3f5402f8fc6805700640128007041a17ac2bf8591026a0044119822701be016a008c66700320094003820d0bd615fc0cf8591002a07241198011006204d411380df028e00ac0a59005206a0b2469f40318002094411b81b08057006401285eb000e15fc2c88011041a08cc11380df026a19a47f38159006a04cc20f8fe28023199c00840278bd616e4106821b05f2065c01387de802300640128007041a17ac2bf859101be072400a8669026a03c401a81331fc6173c0918130800f0064012819f005600b40038595041e00340244007804a00ac00e80190bd600fc0188019005600dc003866f003a003401d4007803a3fa481b9009000e350409680111d9100de00e836f006d012611982f10636094413281988063199c015801d004a00642f5803f004a00ac0248669003a00b40188fbe809300ac00e836f009100ae00c80a5005619bc02a80570032009402c803d02223bf202cc0250032036406f83eb0e8600f41b98efc80af00ac2328055060a366202ac6670057006401285eb00ae0154015803f812e03c2015c019004a17ac00a80970056083c01f823300b2033401e86ab1df9015600c80a500a9016e80d90372012016c6a040598bd6016409e405f9fe234a402dc06100f5015602b802500aa36dc80d90372072016c80483dd0f8e00f420483e11e3d016e012801901b2037c1f58743007a0dcc78f40578032029402b40598a0a130c0468612807f164401f405780ae00ac00c80250b2217ac0a7402b803200942f580970b22140c015867f01461bec120818f022a11ba02bc05700aa0c9202bc05500ae00d42418025072213d420486691b260f8402c405780aa04cc012801900c6037c06c83eb0e8619a46c9837300b1015609a8025804a07ac01780250032005402a814880a3165c3bb402f804a00bc0f54049803200de2cb8036805f00bc01280e300820c1201bc0f10dee00d2017c66901d2009600c802f006e0054012812b02920ac400080431c4100be01b80251b5a00bc00c4037804a0064024820d006e00542f4806d03de0974041804b0ea101260128037012500963348019002a0094024812b02920ac400080431c05012601b8019004a083400a85e900da07bc12e8083008e04ba01bc12b003100ce04181ec805f04ac07a4025803204ac07780190256046a00cc025003204d408e402b8b2e01ca012c019004a01440158036804b00540128033060e00cc024802f004a061c3378669008a15141818001001205d40968ec8809300bc012859700661802012c02f0b22)) (q (ReplayFast.packedGroup 4 0x1c0074001800a003c0008003061e003c00080030611003e002811c801b0014016400980ae0016006800f026a002c012800500121602007c009000a3d44026803a8013003c004800b004a04d400280470b8d003e0048013008a002c0074013826a002400e801300160052009c005003a3e5c00580470061002601f80370042007a003c021000100160008021000e000600081a1000200ac00081c7068200240e2801300160014011820d00d6065c14580b104b9002600080130bd204ac16e815f0606011c0f5400180ae007434f801b0002005c00c80130d36012c004847308ea009c213843702c5009e239848f048a03fc08c85e5004e1ba407340278d96190c3058742801304ac12286ff001211b407280d280131b1c23880290926076c05584270c86020404780090241006e0638001003200bc02980ff048a1bfc2f280130d360104013801b0065009e1c98189078a102401a86650cd2009c1db4001805e014c00080350cd2342a019c0130d360f540198d73041e0382019c20d04263cda017c0130071006601a801900261a6c020802f0cd235e40288f56805f1ae4009869b0082012401786691ec2030c6bc402f80261a6c1ea866907ce160c7af4013805e004c09a84128027004c04a85ab026a03c2009c013034100be39a84650342) (ReplayFast.packedGroup 1 0x3001a00140088000800b001c0044003830e00140058002800f002c002c005060601140004003815a001402a40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30362 : (runProg 6 (evenMask 217) (s30362,get4 s30362 0) p30362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h67 h89 h122 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s30362 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3868,Z7746,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1119,Z5576,Z1119,Z1119⟩,⟨Z1973,Z6396,Z1973,Z1973⟩,⟨Z2770,(R Z7119 u89 89),Z2770,Z2770⟩⟩,⟨⟨(R u67 Z331 67),Z5001,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1317,Z5784,Z1317,Z1317⟩,⟨Z2155,Z6564,Z2155,Z2155⟩,⟨Z2999,Z7270,Z2999,Z2999⟩⟩,⟨⟨Z614,Z5225,Z614,Z614⟩,⟨(R u96 Z1558 96),Z6000,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2337 125),Z6786,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7444,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5376,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z6210,Z1799,Z1799⟩,⟨(R u112 Z2485 112),(R Z6971 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,(R Z7636 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4752,Z7797,(R (R Z164 u2 2) u3 3)⟩,⟨Z1145,Z5637,Z1145,Z1145⟩,⟨Z2006,(R Z6440 u122 122),Z2006,Z2006⟩,⟨Z2786,(R Z7149 u122 122),Z2786,Z2786⟩⟩,⟨⟨Z375,Z5061,Z375,Z375⟩,⟨Z1374,Z5815,Z1374,Z1374⟩,⟨Z2189,Z6606,Z2189,Z2189⟩,⟨Z3045,Z7334,Z3045,Z3045⟩⟩,⟨⟨Z660,Z5261,Z660,Z660⟩,⟨(R u96 Z1603 96),Z6048,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z6832 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,Z7472,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5413,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z6262,Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R Z6998 u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3653,Z7660,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4861,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1188,Z5683,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z6488,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2836,(R Z7191 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z498,Z5104,Z498,Z498⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,Z6660,Z2235,Z2235⟩,⟨(R u125 Z3134 125),Z7370,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z702,Z5291,Z702,Z702⟩,⟨(R u96 Z1648 96),(R Z6092 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6866 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R Z7516 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1014,Z5479,Z1014,Z1014⟩,⟨Z1873,Z6302,Z1873,Z1873⟩,⟨Z2664,Z7038,Z2664,Z2664⟩,⟨Z3741,(R Z7691 u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z289,Z4921,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5743,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R Z6520 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R Z7239 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z544,Z5164,Z544,Z544⟩,⟨(R u32 Z1520 32),Z5956,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6724,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3235 u61 61),Z7425,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z743,Z5336,Z743,Z743⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6138,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6924,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3506,(R Z7583 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1040,Z5537,Z1040,Z1040⟩,⟨Z1948,Z6344,Z1948,Z1948⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7076,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3826,(R Z7710 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3876,(R Z7751 u122 122),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1125,Z5586,Z1125,Z1125⟩,⟨Z1977,(R Z6408 u89 89),Z1977,Z1977⟩,⟨Z2774,(R Z7123 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u67 Z344 67),Z5020,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1333,Z5792,Z1333,Z1333⟩,⟨Z2162,Z6576,Z2162,Z2162⟩,⟨Z3005,(R Z7280 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R u5 Z620 5),Z5240,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1573 32),Z6008,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2341 125),Z6791,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3328,Z7449,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5381,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u67 Z1810 67),(R Z6224 u122 122),(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2511 113),(R Z6979 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z7640 u89 89) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4774,Z7801,(R u67 Z174 67)⟩,⟨Z1155,Z5649,Z1155,Z1155⟩,⟨Z2014,(R Z6451 u89 89),Z2014,Z2014⟩,⟨Z2797,(R Z7155 u122 122),Z2797,Z2797⟩⟩,⟨⟨Z380,Z5065,Z380,Z380⟩,⟨Z1380,Z5832,Z1380,Z1380⟩,⟨Z2204,(R Z6618 u122 122),Z2204,Z2204⟩,⟨(R Z3049 u121 121),Z7339,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5265,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z6056,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),(R (R Z6836 u89 89) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3412,Z7477,Z3412,Z3412⟩⟩,⟨⟨(R u67 Z968 67),Z5423,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1856,Z6272,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z7006 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3660,Z7667,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4875,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1195,Z5692,Z1195,Z1195⟩,⟨(R u48 Z2045 48),(R Z6496 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z7208,Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5137,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z5865,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z6676,Z2240,Z2240⟩,⟨(R u125 Z3151 125),(R Z7380 u122 122),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z720,Z5303,Z720,Z720⟩,⟨(R u96 Z1652 96),Z6108,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6885,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,Z7544,Z3462,Z3462⟩⟩,⟨⟨Z1018,Z5487,Z1018,Z1018⟩,⟨Z1899,Z6312,Z1899,Z1899⟩,⟨Z2672,Z7048,Z2672,Z2672⟩,⟨Z3760,(R Z7695 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4930,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5749,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u57 Z2086 57),(R Z6528 u89 89),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R (R Z7245 u89 89) u122 122),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨Z548,Z5185,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5966,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6740,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u125 Z3251 125),Z7430,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z748,Z5342,Z748,Z748⟩,⟨(R (R Z1761 u66 66) u97 97),Z6148,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z6939,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3517,(R Z7594 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5550,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1954,Z6362,Z1954,Z1954⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7096 u89 89),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,⟨Z3830,(R (R Z7715 u89 89) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3880,Z7761,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1129,Z5594,Z1129,Z1129⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨Z2778,Z7129,Z2778,Z2778⟩⟩,⟨⟨Z353,Z5041,Z353,Z353⟩,⟨(R (R Z1355 u89 89) u122 122),Z5798,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2169,Z6588,Z2169,Z2169⟩,⟨(R u57 Z3015 57),Z7301,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z628,Z5250,Z628,Z628⟩,⟨(R u32 Z1577 32),(R Z6020 u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z6821,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨Z922,Z5391,Z922,Z922⟩,⟨Z1821,Z6242,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6984 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7645,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z184,Z4789,(R Z7812 u122 122),Z184⟩,⟨Z1167,Z5664,Z1167,Z1167⟩,⟨Z2018,Z6462,Z2018,Z2018⟩,⟨Z2822,(R Z7164 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z404,Z5069,Z404,Z404⟩,⟨(R Z1408 u89 89),Z5837,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,Z6632,Z2218,Z2218⟩,⟨Z3066,(R Z7344 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z677,Z5271,Z677,Z677⟩,⟨(R u32 Z1633 32),Z6068,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6845 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,(R Z7483 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u67 Z979 67),Z5459,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1860,Z6280,Z1860,Z1860⟩,⟨Z2628,Z7016,Z2628,Z2628⟩,⟨Z3677,Z7671,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4900,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1199,Z5702,Z1199,Z1199⟩,⟨(R u112 Z2058 112),(R Z6502 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,Z7229,Z2864,Z2864⟩⟩,⟨⟨Z512,Z5141,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6696,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7408 u122 122),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z735,Z5309,Z735,Z735⟩,⟨(R u96 Z1656 96),Z6120,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6893,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,(R Z7567 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1028,Z5507,Z1028,Z1028⟩,⟨(R (R Z1923 u69 69) u97 97),Z6322,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2676,Z7061,Z2676,Z2676⟩,⟨Z3764,(R Z7700 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4940,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1244 96),Z5764,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6542,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z2947 57),Z7252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z5196,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5980,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,Z6752,Z2310,Z2310⟩,⟨Z3264,(R Z7435 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z774,Z5357,Z774,Z774⟩,⟨Z1770,(R Z6160 u122 122),Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6944,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,Z7614,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5559,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1958,Z6370,Z1958,Z1958⟩,⟨Z2749,Z7105,Z2749,Z2749⟩,⟨Z3858,(R (R Z7720 u89 89) u122 122),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4739,Z7774,Z158⟩,⟨Z1140,Z5610,Z1140,Z1140⟩,⟨Z1996,Z6426,Z1996,Z1996⟩,⟨Z2782,Z7137,Z2782,Z2782⟩⟩,⟨⟨Z359,Z5057,Z359,Z359⟩,⟨(R Z1359 u122 122),Z5811,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2183 u122 122),Z6601,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3034,Z7305,Z3034,Z3034⟩⟩,⟨⟨(R u5 Z638 5),Z5257,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1599 96),Z6038,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6827,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R Z7465 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5404,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1839,(R Z6252 u89 89),Z1839,Z1839⟩,⟨(R Z2574 u122 122),(R (R Z6989 u89 89) u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3645,Z7653,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4843,(R Z7824 u122 122),(R Z193 u66 66)⟩,⟨Z1181,Z5671,Z1181,Z1181⟩,⟨Z2024,Z6476,Z2024,Z2024⟩,⟨Z2832,Z7176,Z2832,Z2832⟩⟩,⟨⟨Z472,Z5077,Z472,Z472⟩,⟨(R u32 Z1419 32),Z5849,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R Z6644 u122 122),Z2227,Z2227⟩,⟨Z3078,(R (R Z7350 u89 89) u122 122),Z3078,Z3078⟩⟩,⟨⟨Z692,Z5280,Z692,Z692⟩,⟨(R u96 Z1644 96),Z6080,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6857,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,(R Z7501 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z992,Z5470,Z992,Z992⟩,⟨Z1868,Z6288,Z1868,Z1868⟩,⟨Z2648,Z7020,Z2648,Z2648⟩,⟨Z3708,(R Z7685 u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z263,Z4905,Z263,Z263⟩,⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R Z6508 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2869,Z7234,Z2869,Z2869⟩⟩,⟨⟨Z531,Z5147,Z531,Z531⟩,⟨(R u125 Z1501 125),Z5930,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u48 Z2260 48),Z6719,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u61 61),(R Z7420 u122 122),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z739,Z5317,Z739,Z739⟩,⟨Z1723,Z6130,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z6903,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,(R Z7579 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1036,Z5525,Z1036,Z1036⟩,⟨Z1934,Z6332,Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z7070,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,(R Z7706 u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4985,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5775,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2144,Z6552,Z2144,Z2144⟩,⟨Z2958,(R Z7262 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5992,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2329 125),(R Z6768 u89 89),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7439 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5368,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6174,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6960 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R Z7630 u122 122),Z3564,Z3564⟩⟩,⟨⟨Z1102,Z5565,Z1102,Z1102⟩,⟨Z1968,Z6380,Z1968,Z1968⟩,⟨Z2763,Z7110,Z2763,Z2763⟩,⟨Z3862,(R (R Z7730 u89 89) u122 122),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3873,Z7748,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1121,Z5581,Z1121,Z1121⟩,⟨Z1974,Z6402,Z1974,Z1974⟩,⟨Z2771,(R Z7120 u89 89),Z2771,Z2771⟩⟩,⟨⟨(R u67 Z332 67),Z5007,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1327,Z5785,Z1327,Z1327⟩,⟨Z2156,Z6570,Z2156,Z2156⟩,⟨(R u57 Z3000 57),Z7273,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z616,Z5227,Z616,Z616⟩,⟨(R u96 Z1559 96),Z6002,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 Z2338 125),Z6787,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3318,Z7446,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5378,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1800 67),Z6212,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2487 112),Z6972,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,(R Z7637 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4757,Z7798,(R (R Z165 u2 2) u3 3)⟩,⟨Z1146,Z5642,Z1146,Z1146⟩,⟨Z2007,Z6442,Z2007,Z2007⟩,⟨Z2787,Z7150,Z2787,Z2787⟩⟩,⟨⟨Z377,Z5062,Z377,Z377⟩,⟨Z1375,Z5816,Z1375,Z1375⟩,⟨Z2193,Z6608,Z2193,Z2193⟩,⟨(R Z3046 u121 121),Z7335,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5262,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z6050,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z6833 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z7474,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5414,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z6264,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6999,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3654,Z7661,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4862,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1189,Z5684,Z1189,Z1189⟩,⟨(R u48 Z2038 48),(R Z6493 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2837,Z7195,Z2837,Z2837⟩⟩,⟨⟨Z501,Z5116,Z501,Z501⟩,⟨(R u32 Z1432 32),Z5861,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z6662 u122 122),Z2236,Z2236⟩,⟨(R u125 Z3141 125),Z7371,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z706,Z5293,Z706,Z706⟩,⟨(R u96 Z1649 96),Z6096,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6871 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7517 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1015,Z5480,Z1015,Z1015⟩,⟨(R u5 Z1875 5),Z6304,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2665,(R Z7042 u89 89),Z2665,Z2665⟩,⟨Z3756,(R Z7692 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z293,Z4924,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R (R Z6522 u89 89) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,(R Z7240 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z545,Z5177,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5958,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z6728 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 Z3248 125),Z7427,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z745,Z5337,Z745,Z745⟩,⟨Z1749,Z6140,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R Z6929 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,(R Z7584 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1041,Z5543,Z1041,Z1041⟩,⟨Z1950,Z6350,Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z7078,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3827,(R Z7712 u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3877,Z7752,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1126,Z5589,Z1126,Z1126⟩,⟨Z1980,Z6412,Z1980,Z1980⟩,⟨Z2775,(R Z7124 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R u67 Z345 67),Z5028,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1347,Z5793,Z1347,Z1347⟩,⟨Z2164,Z6578,Z2164,Z2164⟩,⟨Z3006,(R Z7284 u122 122),Z3006,Z3006⟩⟩,⟨⟨Z621,Z5241,Z621,Z621⟩,⟨(R u32 Z1574 32),Z6012,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z6807 u89 89),Z2343,Z2343⟩,⟨Z3331,(R Z7450 u122 122),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5386,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u67 Z1811 67),Z6234,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6980,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3632,(R Z7641 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4778,(R Z7805 u122 122),(R u67 Z175 67)⟩,⟨Z1160,Z5651,Z1160,Z1160⟩,⟨Z2015,(R Z6452 u89 89),Z2015,Z2015⟩,⟨Z2807,Z7156,Z2807,Z2807⟩⟩,⟨⟨Z383,Z5066,Z383,Z383⟩,⟨Z1395,Z5833,Z1395,Z1395⟩,⟨Z2209,(R Z6620 u122 122),Z2209,Z2209⟩,⟨(R Z3051 u121 121),(R Z7340 u122 122),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5266,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),(R Z6058 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),(R Z6837 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,Z7479,Z3427,Z3427⟩⟩,⟨⟨Z969,Z5427,Z969,Z969⟩,⟨Z1857,Z6274,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3663,Z7668,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4882,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1196,Z5694,Z1196,Z1196⟩,⟨(R u48 Z2047 48),(R Z6498 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,Z7213,Z2841,Z2841⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5138,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z5867,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6680 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7389 u122 122),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z721,Z5304,Z721,Z721⟩,⟨(R u96 Z1653 96),Z6110,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6886,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,(R Z7549 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z1019,Z5503,Z1019,Z1019⟩,⟨(R Z1918 u97 97),Z6314,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2673,(R Z7050 u122 122),Z2673,Z2673⟩,⟨Z3761,(R Z7697 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4931,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z5751,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6534,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7246 u89 89),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R u67 Z556 67),Z5186,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1531 32),Z5968,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6741,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 Z3252 125),(R Z7431 u122 122),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z749,Z5345,Z749,Z749⟩,⟨(R (R Z1762 u66 66) u97 97),Z6152,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z6940,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,(R Z7602 u122 122),Z3521,Z3521⟩⟩,⟨⟨Z1070,Z5551,Z1070,Z1070⟩,⟨Z1955,Z6364,Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z7099,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3831,(R Z7716 u89 89),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3881,Z7769,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1131,Z5596,Z1131,Z1131⟩,⟨Z1992,Z6420,Z1992,Z1992⟩,⟨Z2779,Z7130,Z2779,Z2779⟩⟩,⟨⟨Z354,Z5053,Z354,Z354⟩,⟨(R (R Z1356 u89 89) u122 122),Z5801,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2171,(R Z6590 u122 122),Z2171,Z2171⟩,⟨Z3018,Z7302,Z3018,Z3018⟩⟩,⟨⟨(R u5 Z632 5),Z5252,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1578 32),Z6024,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z6822,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7457,Z3339,Z3339⟩⟩,⟨⟨Z924,Z5393,Z924,Z924⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6985 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,Z7646,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z185,Z4793,(R Z7815 u122 122),Z185⟩,⟨Z1175,Z5666,Z1175,Z1175⟩,⟨Z2019,Z6464,Z2019,Z2019⟩,⟨Z2823,Z7165,Z2823,Z2823⟩⟩,⟨⟨Z405,Z5071,Z405,Z405⟩,⟨(R Z1409 u89 89),Z5842,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,Z6636,Z2219,Z2219⟩,⟨Z3068,(R Z7345 u89 89),Z3068,Z3068⟩⟩,⟨⟨Z678,Z5272,Z678,Z678⟩,⟨(R u32 Z1636 32),Z6070,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6848,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R Z7486 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u67 Z981 67),Z5464,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z1865,(R Z6282 u122 122),Z1865,Z1865⟩,⟨Z2645,Z7017,Z2645,Z2645⟩,⟨Z3679,(R Z7675 u122 122),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z4902,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1200,Z5704,Z1200,Z1200⟩,⟨(R u112 Z2061 112),(R Z6503 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z7230,Z2865,Z2865⟩⟩,⟨⟨Z518,Z5143,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6702 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7411,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z736,Z5311,Z736,Z736⟩,⟨(R u96 Z1657 96),Z6124,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,Z7571,Z3495,Z3495⟩⟩,⟨⟨Z1029,Z5508,Z1029,Z1029⟩,⟨Z1924,Z6324,Z1924,Z1924⟩,⟨Z2677,Z7063,Z2677,Z2677⟩,⟨Z3793,(R Z7701 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z308,Z4942,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5765,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6544,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z2950 57),(R Z7254 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z567,Z5197,Z567,Z567⟩,⟨(R u32 Z1535 32),Z5984,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2317,(R Z6753 u89 89),Z2317,Z2317⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7436 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z775,Z5359,Z775,Z775⟩,⟨(R (R Z1787 u3 3) u33 33),Z6164,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2478 112),Z6946,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3534,(R Z7615 u122 122),Z3534,Z3534⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5562,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1959,Z6372,Z1959,Z1959⟩,⟨Z2750,(R Z7107 u89 89),Z2750,Z2750⟩,⟨Z3859,(R Z7721 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4744,(R Z7779 u122 122),Z159⟩,⟨Z1142,Z5616,Z1142,Z1142⟩,⟨Z1997,Z6428,Z1997,Z1997⟩,⟨Z2783,(R Z7142 u122 122),Z2783,Z2783⟩⟩,⟨⟨Z360,Z5058,Z360,Z360⟩,⟨Z1360,Z5812,Z1360,Z1360⟩,⟨Z2184,Z6602,Z2184,Z2184⟩,⟨Z3035,Z7312,Z3035,Z3035⟩⟩,⟨⟨Z647,Z5258,Z647,Z647⟩,⟨(R u96 Z1600 96),Z6040,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z6829 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5405,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1843,Z6254,Z1843,Z1843⟩,⟨(R u113 Z2602 113),(R Z6990 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3647,Z7655,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4846,(R Z7827 u122 122),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1185,Z5679,Z1185,Z1185⟩,⟨Z2025,Z6480,Z2025,Z2025⟩,⟨Z2833,(R Z7177 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z475,Z5078,Z475,Z475⟩,⟨(R u32 Z1420 32),Z5851,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6646,Z2229,Z2229⟩,⟨Z3086,Z7354,Z3086,Z3086⟩⟩,⟨⟨Z694,Z5284,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6084,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z6860 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R Z7509 u122 122),Z3451,Z3451⟩⟩,⟨⟨Z993,Z5472,Z993,Z993⟩,⟨Z1869,Z6294,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7024 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3710,(R Z7688 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z267,Z4910,Z267,Z267⟩,⟨(R u32 Z1216 32),Z5720,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z6510 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2876,(R Z7235 u122 122),Z2876,Z2876⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5150,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u125 Z1507 125),Z5934,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u48 Z2261 48),(R Z6720 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,Z7421,Z3184,Z3184⟩⟩,⟨⟨Z740,Z5325,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z6132,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6909,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3501,(R Z7580 u89 89),Z3501,Z3501⟩⟩,⟨⟨Z1037,Z5526,Z1037,Z1037⟩,⟨Z1936,Z6334,Z1936,Z1936⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z7071 u89 89),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,⟨Z3813,(R Z7707 u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4992,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1307,Z5776,Z1307,Z1307⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨Z2959,Z7265,Z2959,Z2959⟩⟩,⟨⟨Z593,Z5211,Z593,Z593⟩,⟨(R u96 Z1549 96),Z5994,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 Z2333 125),Z6771,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7440 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5373,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6184,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6961,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R Z7633 u89 89),Z3566,Z3566⟩⟩,⟨⟨Z1105,Z5568,Z1105,Z1105⟩,⟨Z1969,Z6384,Z1969,Z1969⟩,⟨Z2764,Z7111,Z2764,Z2764⟩,⟨Z3863,Z7741,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3874,Z7749,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1122,Z5583,Z1122,Z1122⟩,⟨Z1975,Z6404,Z1975,Z1975⟩,⟨Z2772,(R Z7121 u89 89),Z2772,Z2772⟩⟩,⟨⟨(R u67 Z333 67),Z5014,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1329,Z5787,Z1329,Z1329⟩,⟨Z2158,Z6572,Z2158,Z2158⟩,⟨(R u57 Z3002 57),(R Z7275 u122 122),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z617,Z5230,Z617,Z617⟩,⟨(R u96 Z1560 96),Z6004,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,Z6788,Z2339,Z2339⟩,⟨Z3320,Z7447,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5379,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z6216,Z1808,Z1808⟩,⟨(R u113 Z2506 113),Z6974,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R Z7638 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4768,Z7799,(R u67 Z172 67)⟩,⟨Z1147,Z5647,Z1147,Z1147⟩,⟨Z2010,Z6444,Z2010,Z2010⟩,⟨Z2795,Z7152,Z2795,Z2795⟩⟩,⟨⟨Z378,Z5063,Z378,Z378⟩,⟨Z1376,Z5825,Z1376,Z1376⟩,⟨Z2202,Z6612,Z2202,Z2202⟩,⟨(R Z3047 u121 121),Z7336,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5263,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z6052,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6834 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,Z7475,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5416,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6266,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z7001,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3656,(R Z7664 u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4865,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1190,Z5686,Z1190,Z1190⟩,⟨(R u48 Z2039 48),(R Z6494 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2838,Z7197,Z2838,Z2838⟩⟩,⟨⟨Z504,Z5127,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z6664 u122 122),Z2237,Z2237⟩,⟨(R u125 Z3145 125),(R Z7374 u122 122),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z715,Z5297,Z715,Z715⟩,⟨(R u96 Z1650 96),Z6102,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6875 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,(R (R Z7519 u89 89) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z1016,Z5484,Z1016,Z1016⟩,⟨(R u5 Z1886 5),(R Z6306 u89 89),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2670,Z7045,Z2670,Z2670⟩,⟨Z3758,(R Z7693 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4926,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R (R Z6524 u89 89) u122 122),Z2083,Z2083⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7241 u89 89),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R u67 Z546 67),Z5183,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1522 32),Z5960,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6733,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3249 125),Z7428,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z746,Z5339,Z746,Z746⟩,⟨Z1750,Z6142,Z1750,Z1750⟩,⟨(R u48 Z2469 48),Z6934,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3512,(R (R Z7585 u89 89) u122 122),Z3512,Z3512⟩⟩,⟨⟨Z1042,Z5547,Z1042,Z1042⟩,⟨Z1951,Z6352,Z1951,Z1951⟩,⟨(R u113 Z2720 113),(R Z7079 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3828,(R Z7713 u89 89),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3878,(R Z7756 u122 122),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1127,Z5590,Z1127,Z1127⟩,⟨Z1988,Z6414,Z1988,Z1988⟩,⟨Z2776,(R (R Z7125 u89 89) u122 122),Z2776,Z2776⟩⟩,⟨⟨Z346,Z5029,Z346,Z346⟩,⟨Z1350,Z5794,Z1350,Z1350⟩,⟨Z2166,Z6580,Z2166,Z2166⟩,⟨Z3009,Z7295,Z3009,Z3009⟩⟩,⟨⟨Z622,Z5247,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6016,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R Z6818 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7451,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5388,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z6238,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2549 113),(R Z6982 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,Z7643,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4779,Z7806,(R u67 Z176 67)⟩,⟨Z1161,Z5652,Z1161,Z1161⟩,⟨Z2016,Z6456,Z2016,Z2016⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7160 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z5067,Z401,Z401⟩,⟨Z1404,Z5834,Z1404,Z1404⟩,⟨Z2212,Z6624,Z2212,Z2212⟩,⟨Z3052,Z7341,Z3052,Z3052⟩⟩,⟨⟨Z671,Z5267,Z671,Z671⟩,⟨(R u32 Z1629 32),Z6062,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6840,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3428,(R Z7480 u122 122),Z3428,Z3428⟩⟩,⟨⟨(R u67 Z970 67),Z5430,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1858,Z6276,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7013 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z7669,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4888,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1197,Z5695,Z1197,Z1197⟩,⟨(R u48 Z2048 48),(R Z6500 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2861,(R Z7227 u89 89),Z2861,Z2861⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5139,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z5869,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6684,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7395 u122 122),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z723,Z5305,Z723,Z723⟩,⟨(R u96 Z1654 96),Z6114,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6889,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,(R Z7554 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z1025,Z5504,Z1025,Z1025⟩,⟨(R (R Z1920 u69 69) u97 97),Z6318,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2674,Z7053,Z2674,Z2674⟩,⟨Z3762,(R Z7698 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4932,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),Z5757,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6536,Z2110,Z2110⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7249,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u67 Z558 67),Z5189,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1532 32),Z5970,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R Z6745 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3255,Z7432,Z3255,Z3255⟩⟩,⟨⟨Z772,Z5353,Z772,Z772⟩,⟨(R (R Z1763 u66 66) u97 97),Z6156,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6941,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R Z7609 u122 122),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5555,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1956,Z6366,Z1956,Z1956⟩,⟨Z2734,Z7100,Z2734,Z2734⟩,⟨Z3832,(R Z7718 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3886,Z7770,(R u67 Z139 67)⟩,⟨Z1133,Z5597,Z1133,Z1133⟩,⟨Z1993,Z6422,Z1993,Z1993⟩,⟨Z2780,(R Z7134 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z356,Z5055,Z356,Z356⟩,⟨(R (R Z1357 u89 89) u122 122),Z5806,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2177,(R Z6592 u122 122),Z2177,Z2177⟩,⟨Z3031,Z7303,Z3031,Z3031⟩⟩,⟨⟨(R u5 Z633 5),Z5253,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1580 32),Z6030,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z6823,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R Z7458 u122 122),Z3341,Z3341⟩⟩,⟨⟨Z927,Z5394,Z927,Z927⟩,⟨Z1828,Z6248,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R Z6986 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R Z7649 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z186,Z4831,Z7818,Z186⟩,⟨Z1177,Z5668,Z1177,Z1177⟩,⟨Z2021,Z6466,Z2021,Z2021⟩,⟨Z2830,(R Z7167 u122 122),Z2830,Z2830⟩⟩,⟨⟨Z459,Z5072,Z459,Z459⟩,⟨Z1411,Z5846,Z1411,Z1411⟩,⟨Z2223,Z6640,Z2223,Z2223⟩,⟨Z3075,(R Z7346 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z679,Z5274,Z679,Z679⟩,⟨(R u32 Z1642 32),Z6074,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6849,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z7490 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R Z984 u81 81),Z5466,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1866,(R Z6284 u122 122),Z1866,Z1866⟩,⟨Z2646,Z7018,Z2646,Z2646⟩,⟨Z3680,(R Z7679 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z6504 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,Z7231,Z2866,Z2866⟩⟩,⟨⟨Z519,Z5144,Z519,Z519⟩,⟨Z1466,Z5879,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6704 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,(R Z7412 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z737,Z5312,Z737,Z737⟩,⟨(R u96 Z1658 96),(R Z6126 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z6898 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3496,(R Z7575 u122 122),Z3496,Z3496⟩⟩,⟨⟨Z1030,Z5520,Z1030,Z1030⟩,⟨Z1930,Z6326,Z1930,Z1930⟩,⟨Z2679,Z7066,Z2679,Z2679⟩,⟨Z3794,(R (R Z7702 u89 89) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z309,Z4946,Z309,Z309⟩,⟨(R u57 Z1258 57),Z5767,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6546,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u57 Z2952 57),Z7255,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z588,Z5198,Z588,Z588⟩,⟨(R u96 Z1546 96),(R Z5986 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u61 61),Z6756,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7437 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6170,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6948 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3553,(R Z7620 u122 122),Z3553,Z3553⟩⟩,⟨⟨Z1095,Z5563,Z1095,Z1095⟩,⟨Z1960,Z6374,Z1960,Z1960⟩,⟨Z2754,Z7108,Z2754,Z2754⟩,⟨Z3860,(R (R Z7724 u89 89) u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4745,(R Z7784 u122 122),Z160⟩,⟨Z1143,Z5624,Z1143,Z1143⟩,⟨Z2002,Z6432,Z2002,Z2002⟩,⟨Z2784,Z7145,Z2784,Z2784⟩⟩,⟨⟨Z372,Z5059,Z372,Z372⟩,⟨Z1368,Z5813,Z1368,Z1368⟩,⟨(R Z2185 u122 122),Z6603,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3042,(R Z7332 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z648,Z5259,Z648,Z648⟩,⟨(R u96 Z1601 96),Z6042,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R Z6830 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7469,Z3359,Z3359⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5407,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1844,Z6258,Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6993,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3649,(R Z7657 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4848,(R Z7830 u122 122),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1186,Z5680,Z1186,Z1186⟩,⟨Z2027,(R Z6481 u122 122),Z2027,Z2027⟩,⟨Z2834,Z7180,Z2834,Z2834⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5091,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5852,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z6648,Z2230,Z2230⟩,⟨(R Z3101 u122 122),Z7355,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z695,Z5287,Z695,Z695⟩,⟨(R u96 Z1646 96),Z6088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6861,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R Z7514 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z999,Z5473,Z999,Z999⟩,⟨Z1870,Z6298,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7028 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3719,(R Z7689 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,Z4915,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5727,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6512 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2887,Z7236,Z2887,Z2887⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5156,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u125 Z1512 125),(R Z5942 u122 122),(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u112 Z2269 112),Z6721,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u122 122),(R Z7423 u89 89),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z741,Z5330,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6134,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6914 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7581 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1038,Z5529,Z1038,Z1038⟩,⟨Z1943,(R Z6338 u122 122),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7073,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3821,(R Z7708 u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4994,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1315,Z5778,Z1315,Z1315⟩,⟨Z2146,(R Z6558 u122 122),Z2146,Z2146⟩,⟨Z2962,Z7266,Z2962,Z2962⟩⟩,⟨⟨Z607,Z5217,Z607,Z607⟩,⟨(R u96 Z1556 96),Z5996,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R Z6782 u89 89),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7441 u89 89) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5374,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,(R Z6190 u89 89),Z1797,Z1797⟩,⟨(R u112 Z2483 112),Z6966,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3613,(R Z7634 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1114,Z5571,Z1114,Z1114⟩,⟨Z1971,Z6388,Z1971,Z1971⟩,⟨Z2768,(R Z7115 u122 122),Z2768,Z2768⟩,⟨Z3864,Z7742,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3875,Z7750,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1124,Z5585,Z1124,Z1124⟩,⟨Z1976,(R Z6406 u89 89),Z1976,Z1976⟩,⟨Z2773,(R Z7122 u89 89),Z2773,Z2773⟩⟩,⟨⟨(R u67 Z343 67),Z5015,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1330,Z5788,Z1330,Z1330⟩,⟨Z2159,Z6574,Z2159,Z2159⟩,⟨(R u57 Z3003 57),Z7276,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z618,Z5235,Z618,Z618⟩,⟨(R u96 Z1561 96),Z6006,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2340 125),(R Z6790 u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3324,Z7448,Z3324,Z3324⟩⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨(R u67 Z1809 67),Z6220,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2507 113),Z6975,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R Z7639 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4773,(R Z7800 u122 122),(R u67 Z173 67)⟩,⟨Z1148,Z5648,Z1148,Z1148⟩,⟨Z2013,(R Z6450 u89 89),Z2013,Z2013⟩,⟨Z2796,Z7153,Z2796,Z2796⟩⟩,⟨⟨Z379,Z5064,Z379,Z379⟩,⟨Z1377,Z5827,Z1377,Z1377⟩,⟨Z2203,Z6616,Z2203,Z2203⟩,⟨(R Z3048 u121 121),Z7337,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z668 u69 69),Z5264,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z6054,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6835 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,(R Z7476 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z967,Z5417,Z967,Z967⟩,⟨Z1854,Z6270,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7002,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3658,Z7665,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4867,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1193,Z5689,Z1193,Z1193⟩,⟨(R u48 Z2044 48),(R Z6495 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2839,(R Z7199 u122 122),Z2839,Z2839⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5129,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z5863,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,⟨(R u125 Z3147 125),Z7375,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z719,Z5298,Z719,Z719⟩,⟨(R u96 Z1651 96),Z6104,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6884,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R Z7543 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z1017,Z5486,Z1017,Z1017⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6308 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2671,Z7046,Z2671,Z2671⟩,⟨Z3759,(R (R Z7694 u89 89) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4927,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z6526 u89 89),Z2084,Z2084⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7242 u89 89),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R u67 Z547 67),Z5184,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1523 32),Z5964,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z6737 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 Z3250 125),Z7429,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z747,Z5341,Z747,Z747⟩,⟨(R (R Z1760 u66 66) u97 97),Z6144,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R Z6935 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,(R Z7586 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u5 Z1045 5),Z5548,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1953,Z6356,Z1953,Z1953⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7080,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3829,(R Z7714 u89 89),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3879,(R Z7760 u122 122),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1128,Z5592,Z1128,Z1128⟩,⟨Z1989,Z6416,Z1989,Z1989⟩,⟨Z2777,(R Z7126 u89 89),Z2777,Z2777⟩⟩,⟨⟨(R Z350 u69 69),Z5035,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1354 u89 89),Z5795,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2167,Z6584,Z2167,Z2167⟩,⟨(R u57 Z3011 57),Z7300,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u5 Z627 5),Z5248,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1576 32),(R Z6018 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),Z6820,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7455,Z3335,Z3335⟩⟩,⟨⟨Z920,Z5389,Z920,Z920⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z6983 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,Z7644,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4780,(R Z7809 u122 122),(R u67 Z177 67)⟩,⟨Z1164,Z5658,Z1164,Z1164⟩,⟨Z2017,Z6460,Z2017,Z2017⟩,⟨Z2821,Z7161,Z2821,Z2821⟩⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨(R Z1407 u89 89),Z5836,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2217,Z6630,Z2217,Z2217⟩,⟨Z3054,(R Z7343 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z676,Z5269,Z676,Z676⟩,⟨(R u32 Z1632 32),Z6064,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6841,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,Z7481,Z3430,Z3430⟩⟩,⟨⟨(R u67 Z972 67),Z5453,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1859,Z6278,Z1859,Z1859⟩,⟨Z2626,Z7014,Z2626,Z2626⟩,⟨Z3675,(R Z7670 u122 122),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z4893,Z247,Z247⟩,⟨Z1198,Z5697,Z1198,Z1198⟩,⟨(R u48 Z2050 48),(R Z6501 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2862,Z7228,Z2862,Z2862⟩⟩,⟨⟨(R Z511 u66 66),Z5140,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1452 96),Z5870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6692 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 Z3155 125),(R Z7400 u89 89),(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨(R u96 Z1655 96),Z6116,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R Z6890 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3489,(R Z7558 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1027,Z5505,Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u97 97),Z6320,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2675,Z7060,Z2675,Z2675⟩,⟨Z3763,(R Z7699 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z300,Z4939,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5760,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6540,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7250,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R Z561 u73 73),Z5191,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5978,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,⟨Z3262,(R Z7434 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z773,Z5355,Z773,Z773⟩,⟨Z1765,(R Z6158 u122 122),Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z6943 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,Z7610,Z3531,Z3531⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5558,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1957,Z6368,Z1957,Z1957⟩,⟨Z2748,(R Z7104 u122 122),Z2748,Z2748⟩,⟨Z3854,(R Z7719 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4734,(R Z7773 u122 122),Z141⟩,⟨Z1138,Z5603,Z1138,Z1138⟩,⟨Z1994,Z6424,Z1994,Z1994⟩,⟨Z2781,Z7135,Z2781,Z2781⟩⟩,⟨⟨Z357,Z5056,Z357,Z357⟩,⟨(R (R Z1358 u89 89) u122 122),Z5810,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2180,Z6596,Z2180,Z2180⟩,⟨Z3032,(R Z7304 u122 122),Z3032,Z3032⟩⟩,⟨⟨Z634,Z5255,Z634,Z634⟩,⟨(R u32 Z1582 32),Z6036,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z6826 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5396,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1834,(R Z6250 u89 89),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z6987 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,Z7652,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z187,Z4839,(R Z7820 u122 122),Z187⟩,⟨Z1178,Z5669,Z1178,Z1178⟩,⟨Z2023,Z6472,Z2023,Z2023⟩,⟨Z2831,(R Z7170 u122 122),Z2831,Z2831⟩⟩,⟨⟨Z471,Z5075,Z471,Z471⟩,⟨(R u32 Z1414 32),Z5848,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z6642 u122 122),Z2226,Z2226⟩,⟨Z3077,(R Z7347 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z680,Z5276,Z680,Z680⟩,⟨(R u96 Z1643 96),Z6076,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6853 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7496,Z3437,Z3437⟩⟩,⟨⟨Z989,Z5467,Z989,Z989⟩,⟨Z1867,Z6286,Z1867,Z1867⟩,⟨Z2647,(R Z7019 u122 122),Z2647,Z2647⟩,⟨Z3697,(R Z7682 u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z262,Z4904,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R Z6506 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,Z7232,Z2867,Z2867⟩⟩,⟨⟨Z522,Z5146,Z522,Z522⟩,⟨Z1480,Z5891,Z1480,Z1480⟩,⟨(R u48 Z2259 48),Z6716,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u61 61),Z7416,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z738,Z5314,Z738,Z738⟩,⟨Z1712,(R Z6128 u89 89),Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z6902,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3498,(R Z7578 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z1031,Z5524,Z1031,Z1031⟩,⟨Z1931,Z6328,Z1931,Z1931⟩,⟨Z2680,Z7069,Z2680,Z2680⟩,⟨Z3799,(R Z7705 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z310,Z4979,Z310,Z310⟩,⟨(R u57 Z1267 57),Z5773,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z7257,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z590,Z5202,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5990,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2327 125),Z6767,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7438 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6172,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6956 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3555,(R Z7624 u122 122),Z3555,Z3555⟩⟩,⟨⟨Z1101,Z5564,Z1101,Z1101⟩,⟨Z1963,Z6378,Z1963,Z1963⟩,⟨(R (R Z2757 u50 50) u53 53),Z7109,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3861,(R (R Z7727 u89 89) u122 122),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4751,(R Z7788 u122 122),Z161⟩,⟨Z1144,Z5631,Z1144,Z1144⟩,⟨Z2004,Z6436,Z2004,Z2004⟩,⟨Z2785,Z7146,Z2785,Z2785⟩⟩,⟨⟨Z374,Z5060,Z374,Z374⟩,⟨Z1371,Z5814,Z1371,Z1371⟩,⟨(R Z2188 u122 122),Z6604,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3043,Z7333,Z3043,Z3043⟩⟩,⟨⟨Z654,Z5260,Z654,Z654⟩,⟨(R u96 Z1602 96),Z6044,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R Z6831 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R Z7471 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z936,Z5408,Z936,Z936⟩,⟨Z1845,Z6260,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6994,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,Z7658,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4854,(R Z7834 u122 122),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1187,Z5681,Z1187,Z1187⟩,⟨Z2028,(R Z6484 u122 122),Z2028,Z2028⟩,⟨Z2835,Z7190,Z2835,Z2835⟩⟩,⟨⟨Z497,Z5100,Z497,Z497⟩,⟨(R u32 Z1430 32),Z5857,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2231,Z6656,Z2231,Z2231⟩,⟨(R Z3104 u122 122),Z7362,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z697,Z5288,Z697,Z697⟩,⟨(R u96 Z1647 96),(R Z6090 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6864,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R Z7515 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1005,Z5478,Z1005,Z1005⟩,⟨Z1871,Z6300,Z1871,Z1871⟩,⟨Z2661,(R Z7034 u122 122),Z2661,Z2661⟩,⟨Z3733,(R Z7690 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z288,Z4916,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5733,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R Z6516 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R Z7238 u89 89),Z2890,Z2890⟩⟩,⟨⟨(R u67 Z543 67),Z5160,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R Z1513 u89 89),(R Z5943 u122 122),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2273 112),Z6723,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3234 u61 61),Z7424,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z742,Z5332,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6136,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6917,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3505,(R Z7582 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1039,Z5531,Z1039,Z1039⟩,⟨Z1946,(R Z6340 u122 122),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z7075,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,(R (R Z7709 u89 89) u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z320,Z4996,Z320,Z320⟩,⟨Z1316,Z5779,Z1316,Z1316⟩,⟨Z2151,(R Z6560 u122 122),Z2151,Z2151⟩,⟨Z2965,(R Z7269 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z613,Z5224,Z613,Z613⟩,⟨(R u96 Z1557 96),Z5998,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2335 125),Z6784,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7442 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5375,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u67 Z1798 67),Z6200,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2484 112),(R Z6968 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,(R Z7635 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1116,Z5574,Z1116,Z1116⟩,⟨Z1972,(R Z6392 u122 122),Z1972,Z1972⟩,⟨Z2769,(R Z7118 u89 89),Z2769,Z2769⟩,⟨Z3866,(R Z7745 u122 122),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30362 ok30362)
