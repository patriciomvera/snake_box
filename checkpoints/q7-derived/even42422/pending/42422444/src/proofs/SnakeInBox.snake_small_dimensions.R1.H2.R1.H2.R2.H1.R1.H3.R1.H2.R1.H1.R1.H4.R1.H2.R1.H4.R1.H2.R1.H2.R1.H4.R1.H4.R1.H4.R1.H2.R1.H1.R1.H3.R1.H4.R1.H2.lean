import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35308 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 3539287) (lf 1125993373518610458) (lf 122889)) (node (lf 131403519221903) (lf 7600842277067709333544) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 141303082745876) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253582) (lf 1107962482066112524) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 44533509398537) (lf 8043483056850111528976) (lf 765703201621360678) (lf 44533509398537)) (node (lf 3825541145) (lf 9371909858729212428340) (lf 3825541145) (lf 3825541145)) (node (lf 122060287959238) (lf 765703206922960934) (lf 122060287959238) (lf 122060287959238)) (node (lf 135805189939383) (lf 7231889366900686536718) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52228882915351) (lf 8043735262827291246616) (lf 1071964471239229508) (lf 52228882915351)) (node (lf 17114325175) (lf 8855419053356566134862) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1071967772794011722) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634616894) (lf 91267250044948) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121808009) (lf 8855419025868775440412) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 725157614727577612) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 1062924286098063368) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260709) (lf 909834881834975254) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 127550328815642) (lf 40134926082057)) (node (lf 3288719377) (lf 9150666016837537234984) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 10805198870) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 8707754992490189996044) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1243039680132481045) (lf 9297933711458680799248) (lf 1107976775717765158) (lf 1243039680132481045)) (node (lf 34638576050203) (lf 8855419040162426601526) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 91270270582822) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186360) (lf 8560181040999756775438) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270367) (lf 7822131141761518780444) (lf 1107994367904088134) (lf 270367)) (node (lf 1564849) (lf 9298140915524447191126) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 141304022384722) (lf 761937) (lf 761937)) (node (lf 1056881) (lf 135247849734164) (lf 1056881) (lf 1056881))) (node (node (lf 129205167038635) (lf 6862972508620426952734) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1157555955514064908) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 8707610875103090622472) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506477) (lf 1044946171204288534) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1207006484530069517) (lf 3408249) (lf 747687705881919524) (lf 1207006484530069517)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 141300398063642) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107209818288) (lf 78070828662798) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84626873552489231146975240) (lf 5829873772398985314328) (lf 891806190211219498) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 8855401027962940342330) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 141298653626410) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067032763) (lf 1062927585170522126) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125906229502117) (lf 8855211860285916020764) (lf 1126027458379579474) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 10805583898) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 1157562559026380908) (lf 1777825) (lf 1777825)) (node (lf 3293453) (lf 129749620047894) (lf 3293453) (lf 3293453))) (node (node (lf 103915460059301) (lf 7379535385880762466334) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 1157518572252381198) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 909801897023062024) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 1126029657402867734) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863553039) (lf 3383707) (lf 909817292467552292) (lf 43433863553039)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 120960776315076) (lf 137449758998554) (lf 120960776315076) (lf 120960776315076)) (node (lf 68727329169461) (lf 765690004797341710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944730714125) (lf 6641602569237720039448) (lf 9224480015829785559082) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 9371909869724328706120) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853197) (lf 1044943976006484038) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419772) (lf 127550328324116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1384489) (lf 7600896313666168111132) (lf 1108016358136643694) (lf 1384489)) (node (lf 118211393167559) (lf 765700456466169864) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 639585919380340744) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 1125990074983677974) (lf 3522841) (lf 3522841))) (node (node (lf 8707709976289488486540) (lf 8043708244528061857822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 141296774578190) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 9224479997138087886856) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244363) (lf 1125990074983677978) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 188431) (lf 3318163) (lf 1062957271447273498) (lf 188431)) (node (lf 105015105904783) (lf 7379535391378320605224) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 135250735710228) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 738667310205927436) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 882796794214907942) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 8043618185729653817398) (lf 12416639145) (lf 12416639145)) (node (lf 135254830145734) (lf 1157533967026012198) (lf 135254830145734) (lf 135254830145734)) (node (lf 1117028512710705334) (lf 8781415869095107444750) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 34636696838159) (lf 9372026936926361485336) (lf 909835984165224518) (lf 34636696838159)) (node (lf 9371806279240076607646) (lf 9298239990318203011150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 1107996569813041226) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889919) (lf 93463991631892) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8560118009301034123428) (lf 9372026939125384740892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 141296639623180) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 1125974681820774408) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408169) (lf 1071964470836232214) (lf 3408169) (lf 3408169)))) (node (node (node (lf 92369178460297) (lf 3309935) (lf 135247849734170) (lf 92369178460297)) (node (lf 3288670225) (lf 7822230229749414133804) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 141303082745878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 909804098328018956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 1062940779310055462) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 8043681238323460374586) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 1157562554328760358) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 9224263827654508593166) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1071967769371230282) (lf 1319071)) (node (lf 1548465) (lf 9372062999808240975958) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 127554154299496) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105585) (lf 1108015258624950292) (lf 2105585) (lf 2105585))) (node (node (lf 128655344107691) (lf 8043564129339985739806) (lf 128655344107691) (lf 128655344107691)) (node (lf 181425459003467) (lf 1157562552583929868) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 765686708946944008) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 1107996566926999574) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552868493) (lf 3506553) (lf 765702102109732900) (lf 112711552868493)) (node (lf 1532087) (lf 8043618181331607306286) (lf 1532087) (lf 1532087)) (node (lf 14027399313) (lf 141300800765978) (lf 14027399313) (lf 14027399313)) (node (lf 1007733) (lf 765690004797308942) (lf 1007733) (lf 1007733))) (node (node (lf 101165808427144) (lf 8043483061248158040088) (lf 909820591002435626) (lf 101165808427144)) (node (lf 8389107757) (lf 9150566947541339553850) (lf 8389107757) (lf 8389107757)) (node (lf 137453719216330) (lf 891820489163980868) (lf 137453719216330) (lf 137453719216330)) (node (lf 1144052860663447738) (lf 9076870019049658892302) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 125356406571173) (lf 6862972507520915324956) (lf 1126029657402867794) (lf 125356406571173)) (node (lf 117111747322053) (lf 10805583988) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1157560360137310318) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 137447140966422) (lf 3440913) (lf 3440913))) (node (node (lf 130304812884139) (lf 7896044219945569435678) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 1157533965415399438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868396) (lf 1062924286098554888) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195205) (lf 135247850012694) (lf 3195205) (lf 3195205)))) (node (node (node (lf 113810124972175) (lf 3539327) (lf 1071946878650302500) (lf 113810124972175)) (node (lf 12416639143) (lf 9371909855430677545006) (lf 12416639143) (lf 12416639143)) (node (lf 14765695172) (lf 891802896977936420) (lf 14765695172) (lf 14765695172)) (node (lf 69827109511255) (lf 6125057700878335901710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069837) (lf 8043555118842196099096) (lf 909834882371895364) (lf 51129237069837)) (node (lf 8523341883) (lf 9371873843126332932172) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1071965573770756166) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180253) (lf 135247849242644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 57727112224777) (lf 8855274910680699322396) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661570236615) (lf 909815644542287880) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040911047) (lf 74768535683080) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 1071947978161569814) (lf 3375389) (lf 3375389))) (node (node (lf 61026184060971) (lf 8043735266125826129950) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132676) (lf 1157562552718147598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7305550241306580729868) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391821) (lf 91264968343578) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 581655) (lf 3473761) (lf 108857154650138) (lf 581655)) (node (lf 131404458745999) (lf 9371783751342576058408) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 91270269943830) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 747674511742386188) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015049) (lf 7600770206279531741200) (lf 909818389697478694) (lf 97316511015049)) (node (lf 12416622745) (lf 9371873831031705026614) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 91270270304294) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 882783597793673230) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 1062958370959016006) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 8855419056655101018196) (lf 1056831) (lf 1056831)) (node (lf 14967038111) (lf 127554154201170) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 108859436351508) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8560118009301034107016) (lf 6862945487022662680606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 765700456734605324) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 74772293828616) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522857) (lf 909835981346619414) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294652559497) (lf 3457393) (lf 129750157590554) (lf 900812294652559497)) (node (lf 11879702697) (lf 9297996777246626889772) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 141303753916438) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 76973599244300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 8043618164838932889616) (lf 9076870032243798425638) (lf 3691241495)) (node (lf 12819325099) (lf 9371864826031473524794) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 1157536166317735978) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389615675) (lf 1044913185855520782) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 8043537106642709839900) (lf 1044946172009840714) (lf 1351717)) (node (lf 1515681) (lf 9372026973210245202010) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1126027460996972648) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 1126035154961088532) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 8043591150937750011934) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 141296773808142) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 130849266352150) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112161729937549) (lf 3375485) (lf 8781532974780047196196) (lf 112161729937549)) (node (lf 33538661720085) (lf 7600959373956556062766) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 141302814277658) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 78070828679182) (lf 1007699) (lf 1007699))) (node (node (lf 972878685320454280) (lf 7526983234382605828120) (lf 93466273660970) (lf 972878685320454280)) (node (lf 12685107357) (lf 9372026955618059157562) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 141300398178372) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 1745010708) (lf 2072701) (lf 2072701))) (node (node (lf 1324087980348211239) (lf 9371729701549977747484) (lf 135247850012754) (lf 1324087980348211239)) (node (lf 125358017413317) (lf 725157614459142152) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906709733) (lf 137449758998644) (lf 15906709733) (lf 15906709733)) (node (lf 3227925) (lf 891802890870751254) (lf 3227925) (lf 3227925))) (node (node (lf 130304007577741) (lf 9297996769550045495326) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 141296774299662) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 1125974681821265928) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 882795691481792538) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113261375783055) (lf 7526956208386795044880) (lf 1044925281288912932) (lf 113261375783055)) (node (lf 16577454263) (lf 9372062977818008420398) (lf 16577454263) (lf 16577454263)) (node (lf 47834326425623) (lf 1044925284308811812) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672231) (lf 738668411999256590) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 121508719730829) (lf 8855256894083166552088) (lf 1062957271447388228) (lf 121508719730829)) (node (lf 8523341871) (lf 9372026965513663807564) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1157560357452955718) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606779068) (lf 7784841236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 101716168335525) (lf 8043681221830785957916) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 1062938031873163272) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 74768535699464) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 882798990016725014) (lf 3490077) (lf 3490077))) (node (node (lf 61026049810447) (lf 9371909846634584522782) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 141298384551956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 76971317035020) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359055) (lf 1107976775717404698) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 4899151881) (lf 3178857) (lf 1107994367903711258) (lf 4899151881)) (node (lf 8781505959783715651726) (lf 8855401018067335692328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532717199) (lf 141300398063638) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407411798191) (lf 765688910251900940) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 29139004497941) (lf 9297870661063897497616) (lf 1044926379995054118) (lf 29139004497941)) (node (lf 16711622809) (lf 8043744286519220420662) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 1062940782329954342) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 882783600075374606) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122058542678175) (lf 6862900449926877265948) (lf 1126008766681727046) (lf 122058542678175)) (node (lf 1056817) (lf 9298239993616737894484) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 141303216980050) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 127550328815636) (lf 2105473) (lf 2105473))) (node (node (lf 163830319906859) (lf 7527046288075924013086) (lf 163830319906859) (lf 163830319906859)) (node (lf 8560262142083443769540) (lf 88520081948684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 738665111182671880) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309867) (lf 108859436351510) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217707533) (lf 3424627) (lf 137447141703706) (lf 42334217707533)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 141298384551962) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 9076861010750892507148) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13745439023113) (lf 8043708236831480463376) (lf 882798990956462122) (lf 13745439023113)) (node (lf 1126004373065261226) (lf 9298086856935755857978) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626072694811) (lf 1157554858015686698) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 1107963581578231822) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160532187676709) (lf 6862963500321660567580) (lf 1126010965705261130) (lf 160532187676709)) (node (lf 2105505) (lf 9372081032898448162936) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 129753177555052) (lf 2105565) (lf 2105565)) (node (lf 3514795) (lf 107756703137814) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 8043600158137004769310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491853515) (lf 1157515273717448718) (lf 128657491853515) (lf 128657491853515)) (node (lf 15772246187) (lf 7453376393276635529224) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 127551134302230) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2080514063) (lf 3473789) (lf 891802891676336164) (lf 2080514063)) (node (lf 93091568025198314593222676) (lf 9371864819434403758126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995510293) (lf 141303216979994) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 78073110380558) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738740763) (lf 9371657641756916432920) (lf 1062942978333311018) (lf 50031738740763)) (node (lf 16980091061) (lf 8855365006862502707272) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 909835987185123398) (lf 8389369933) (lf 8389369933)) (node (lf 68727732019293) (lf 107756703105044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 100067236446375) (lf 8043600157037493141532) (lf 1126027458379677800) (lf 100067236446375)) (node (lf 5302198343) (lf 141296371154952) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 630578722407284744) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 1062939679260966934) (lf 3408153) (lf 3408153))) (node (node (lf 130304812884109) (lf 8043699237328807100446) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 1157554856136638478) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1071931485890396168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490121) (lf 1044925280483049498) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 1107975676206415908) (lf 9346855575561)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 1157555957124677668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 8707610878401625505806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224588) (lf 8855355973274968883224) (lf 1126007667170099268) (lf 990895282853224588)) (node (lf 12819325087) (lf 8855401038958056620110) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 141300800831562) (lf 6376087583) (lf 6376087583)) (node (lf 69827243729007) (lf 90167738400788) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128104984289447) (lf 8043708243428550230044) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 88519813791752) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 891787497707847688) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 93466273333270) (lf 3490079) (lf 3490079))) (node (node (lf 97318524510375) (lf 9371927861033094037534) (lf 97318524510375) (lf 97318524510375)) (node (lf 43435743043599) (lf 141300532297748) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 909804095509020684) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293523) (lf 93463991631898) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 188425) (lf 3359067) (lf 891820483057057818) (lf 188425)) (node (lf 105015105904807) (lf 7895990182247599030312) (lf 105015105904807) (lf 105015105904807)) (node (lf 61029271330831) (lf 141303216979988) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648386740367253550) (lf 765688905285713932) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 82208726765350394861289480) (lf 9297861653864642740240) (lf 9076563787469136674854) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 8855419039062914973748) (lf 8120639529) (lf 8120639529)) (node (lf 135254830153943) (lf 1157518573862993958) (lf 135254830153943) (lf 135254830153943)) (node (lf 1144050661371723990) (lf 7305676343195658960910) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 34636696870927) (lf 8855401009271242670104) (lf 1107993268392460356) (lf 34636696870927)) (node (lf 12819226783) (lf 9150566958536455831630) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1157555959674814538) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 1107976775717404692) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168319113) (lf 9150566931048665137180) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 141296639574028) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 1071931485487022088) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309861) (lf 107757643005974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 129749620506650) (lf 110511187435657)) (node (lf 7583703087) (lf 9298239969427482083368) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 17247649814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 891789699818504204) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1243039680132513813) (lf 9371720687753653223440) (lf 1125991174495682598) (lf 1243039680132513813)) (node (lf 67624193450011) (lf 9372026953419035902006) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 141298385190950) (lf 14564368537) (lf 14564368537)) (node (lf 1153058410315055288) (lf 8707754993589701623822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 1126008766682005574) (lf 270365)) (node (lf 1564833) (lf 9371927891819419615318) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 1157554862176436328) (lf 729169) (lf 729169)) (node (lf 2105599) (lf 137447141425172) (lf 2105599) (lf 2105599))) (node (node (lf 129205167055019) (lf 7379481342685233922078) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 88520082227212) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579047833768) (lf 747672312719130632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522861) (lf 1062960569982205974) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1207006484530167821) (lf 3424633) (lf 9076545771971115532324) (lf 1207006484530167821)) (node (lf 12550856885) (lf 9372080991117006307372) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 108862456250394) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 78073110364174) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 6346382606463792283672) (lf 8707755008982864412714) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 9298122885732774887482) (lf 4094074909) (lf 4094074909)) (node (lf 122060556427466) (lf 1107978977626996778) (lf 122060556427466) (lf 122060556427466)) (node (lf 140204578791611) (lf 9076861011850404134926) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 98967590600869) (lf 9297933718055750565916) (lf 1071986461069115474) (lf 98967590600869)) (node (lf 178125984563269) (lf 141302814277665) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 130852689182830) (lf 2105553) (lf 2105553)) (node (lf 3326221) (lf 130849265893398) (lf 3326221) (lf 3326221))) (node (node (lf 95119232770189) (lf 7527109338470707314718) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625469003) (lf 882794047180668942) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 909801899304763400) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 130849669234710) (lf 3522881) (lf 3522881)))) (node (node (node (lf 3154370575) (lf 3441023) (lf 9224281854147646013476) (lf 3154370575)) (node (lf 65424633159703) (lf 9371873826633658515502) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315076) (lf 141304022384666) (lf 120960776315076) (lf 120960776315076)) (node (lf 2023543) (lf 78070828711950) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 6862963498122637312024) (lf 891820483862380612) (lf 33537051025429)) (node (lf 4228341815) (lf 9372026963314640552008) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1157552660871446598) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 129749620015124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 22542605918217) (lf 7822257242551085383708) (lf 1126030756914561134) (lf 22542605918217)) (node (lf 127007486189767) (lf 882794046778015752) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 639585921662042120) (lf 15638257863) (lf 15638257863)) (node (lf 3277083) (lf 882796790993436694) (lf 3277083) (lf 3277083))) (node (node (lf 8707709974640019669132) (lf 8855364983772758523934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1107974028549603342) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 6051171644292049518604) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260747) (lf 765703198936973338) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 319503) (lf 3375457) (lf 107759924707354) (lf 319503)) (node (lf 131403384971407) (lf 8043618178033072422952) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300559) (lf 141303753916436) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090799) (lf 738667312487628812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 6862900443329807499280) (lf 7453376409769309945894) (lf 79724190736521)) (node (lf 12416639129) (lf 9371846809433940754486) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 909818394999078950) (lf 5973401625) (lf 5973401625)) (node (lf 1144050110474928310) (lf 765690009763528718) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 52228882882575) (lf 9372062965723380514840) (lf 9076707920249398837318) (lf 52228882882575)) (node (lf 516157) (lf 9372081009808703979598) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 1157560357721391178) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824415) (lf 93466273333268) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8560081976655523119240) (lf 9372062967922403770396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 738678858970333196) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 738665108095582216) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424553) (lf 107759924707350) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109961364504713) (lf 3342703) (lf 137447141425178) (lf 109961364504713)) (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 141303216979990) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 9076707888363561631756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691192343) (lf 8043564121643404345360) (lf 9076861025044543668262) (lf 3691192343)) (node (lf 12685107371) (lf 9371846811632964010042) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 891806195512819754) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 909805195557945358) (lf 8523849851) (lf 8523849851))) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 111058459705418) (lf 1319069)) (node (lf 1548449) (lf 9372081014206750490710) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 141302814376040) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 130849669234708) (lf 3187075) (lf 3187075))) (node (node (lf 128655344124075) (lf 8855220868584682405918) (lf 128655344124075) (lf 128655344124075)) (node (lf 181425459019851) (lf 88520215658510) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 765686711228645384) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1126010965704917014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 8781415881189735350308) (lf 112711552966797)) (node (lf 12483739828) (lf 8855274920576303972398) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 10805198874) (lf 16174948497) (lf 16174948497)) (node (lf 958547) (lf 882783596853772302) (lf 958547) (lf 958547))) (node (node (lf 118757994471560) (lf 6198817661073102192664) (lf 1044928579018309674) (lf 118757994471560)) (node (lf 8389107741) (lf 9298140900131284402234) (lf 8389107741) (lf 8389107741)) (node (lf 137453853434058) (lf 1157533969039278148) (lf 137453853434058) (lf 137453853434058)) (node (lf 1144052860663316666) (lf 1107963581578510350) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1368103) (lf 7600842270470639566876) (lf 130849669234770) (lf 1368103)) (node (lf 125907840344261) (lf 137449759055994) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1126030759531855982) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 747687700647411734) (lf 3457297) (lf 3457297))) (node (node (lf 130303739125901) (lf 8043618172535514284062) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 909815644944941070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329504812) (lf 1071931485487513608) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227973) (lf 137447141703702) (lf 3227973) (lf 3227973)))) (node (node (node (lf 113811198713999) (lf 5756068777307456864272) (lf 90167738777636) (lf 113811198713999)) (node (lf 16577405111) (lf 8855419035764380090414) (lf 16577405111) (lf 16577405111)) (node (lf 120960776315076) (lf 909817295487451172) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827109511223) (lf 6272631653468280750094) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 7895990173451506008088) (lf 909834884653596740) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 8855392030659290234956) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1157555959406379078) (lf 14832803997) (lf 14832803997)) (node (lf 139105067180221) (lf 137447140933652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 89464347826477860678582280) (lf 9150422815860589019164) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 126457663258823) (lf 88519813513224) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040911015) (lf 909801896485748744) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 91267250044950) (lf 3391773) (lf 3391773))) (node (node (lf 25841409253391) (lf 8855392005370522796062) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 17247158292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 639588118403596300) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457357) (lf 1062940778772611098) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 581671) (lf 3490145) (lf 1044943972181000218) (lf 581671)) (node (lf 7010555477762724118670) (lf 7896107275837910876200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532717255) (lf 141298384551958) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 9076545758776975998988) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 909818391979180070) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 7896161326730020814902) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 141298384912422) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 8560172033800502018062) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550765582) (lf 6420178592157042720796) (lf 1071965570347974726) (lf 86441664369572614550765582)) (node (lf 499769) (lf 9150566961834990714964) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 141302814277714) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099733975230) (lf 111056177938452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400875) (lf 7895963155152276619294) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 882794047046451212) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 74774575529992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 108857154650134) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1108015258624950298) (lf 1155085)) (node (lf 11879702673) (lf 8043699245025388494892) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 137449758998550) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184944) (lf 1107962482066604044) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 7600959357463881646096) (lf 1107976775718043686) (lf 47832447049751)) (node (lf 16845889723) (lf 7896134307331279798330) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 93469293559850) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 1062927584633438222) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447624741) (lf 8855193845887406506012) (lf 1062960570519355466) (lf 1315079681447624741)) (node (lf 2105529) (lf 9298276037806919712880) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1157562558757945448) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 90162369609750) (lf 3416479) (lf 3416479))) (node (node (lf 59926403964941) (lf 8855247890182446678046) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314800843) (lf 88520215707662) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 7785299990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 882795694703280164) (lf 112161730035853)) (node (lf 64324987297813) (lf 7896107279136445759534) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 129753177489434) (lf 64327135158341) (lf 64327135158341)) (node (lf 1666398940256174162) (lf 1044913185855029262) (lf 1666398940256174162) (lf 1666398940256174162))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 1107978974741020714) (lf 32437673631771)) (node (lf 16980091067) (lf 9298276008120105762874) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1157554859760517188) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 90162369576980) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 137447141703762) (lf 100617059377319)) (node (lf 125358554284229) (lf 1157503178686709768) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638241477) (lf 141304022384756) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 909817289648668694) (lf 3277077) (lf 3277077))) (node (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 1044923633766301710) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9076842994153359736840) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211591) (lf 891802890870751258) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837191354318991) (lf 7895891089861657165840) (lf 1062939679798427684) (lf 927837191354318991)) (node (lf 16577388711) (lf 9372080992216517935150) (lf 16577388711) (lf 16577388711)) (node (lf 65426781003799) (lf 1157552658589745188) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 9076536752677232869390) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103364831715468) (lf 9150404799263056248856) (lf 1071964470836346948) (lf 103364831715468)) (node (lf 8523341855) (lf 9372062994310682837068) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1126008769299300422) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513899808129212) (lf 137447140966420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 92919941079177) (lf 8043699236229295472668) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 1157554855733985288) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 738665108095549448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 909820588183601174) (lf 3359007) (lf 3359007))) (node (node (lf 61026049777679) (lf 8855419026968287068190) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 141298653020180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 76973598736396) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457359) (lf 1125991174495322138) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 22541666230281) (lf 3211625) (lf 1126008766681628698) (lf 22541666230281)) (node (lf 8781505959783715618958) (lf 9150548923247225389096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 108862456250390) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452495) (lf 882782498282045452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 6862963493724590800912) (lf 1062940778772971558) (lf 46731190542357)) (node (lf 1531963) (lf 8855401025763917086774) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 1157554857747251238) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 9076680867865308987406) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609742) (lf 7379409283991684235292) (lf 1044943972986585158) (lf 999903581619609742)) (node (lf 96718788214909369626001440) (lf 9372026969911710318676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 17247928402) (lf 778329) (lf 778329)) (node (lf 1056895) (lf 129749620506644) (lf 1056895) (lf 1056895))) (node (node (lf 163831125213227) (lf 8043555122140730982430) (lf 163831125213227) (lf 163831125213227)) (node (lf 7969930299079227113608) (lf 141296640081932) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 738665113464373256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326251) (lf 1107994367903711254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 1126035154961088538) (lf 42334217805837)) (node (lf 16174686381) (lf 7896134299634698403884) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 93469293232154) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107241) (lf 1107962482066882572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 9298113855443775946768) (lf 882798993238163498) (lf 31337759301641)) (node (lf 4094124085) (lf 9371873833230728282170) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 1071950180607967274) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 1125977980356149262) (lf 8255135803) (lf 8255135803))) (node (node (lf 99517413531813) (lf 7527046286976412385308) (lf 9224480033421971603530) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 88519813898248) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 141303082811500) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 111055640674326) (lf 3547567) (lf 3547567))) (node (node (lf 97318390292645) (lf 8855256897381701435422) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491869899) (lf 747686058359308302) (lf 128657491869899) (lf 128657491869899)) (node (lf 9224444023324234301610) (lf 891787498513547272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 1108013059601661974) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3154255887) (lf 3506557) (lf 8781541981979301953572) (lf 3154255887)) (node (lf 12416622757) (lf 7896134300734210031662) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045589) (lf 10805477402) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1107963581577740302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270064574955225115) (lf 6715371531134182948888) (lf 1071950177588068394) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9371873840927309676616) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1157536168196784198) (lf 6241755165) (lf 6241755165)) (node (lf 68727732019261) (lf 108856348950548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 126455515512999) (lf 9371765730346996776988) (lf 1108015258625015916) (lf 126455515512999)) (node (lf 5839069255) (lf 88519813054472) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 9076428662987640897544) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 1071946878649925654) (lf 3424537) (lf 3424537))) (node (node (lf 6936768500368374268044) (lf 8855355976573503766558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1071945231530573838) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 9076870015751124008968) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539273) (lf 1071946878649925658) (lf 3539273) (lf 3539273)))) (node (node (node (lf 26939175854089) (lf 6346382602065745772560) (lf 1125990074984333348) (lf 26939175854089)) (node (lf 3825639465) (lf 9371864822732938641460) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 90170758955044) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 747675611254013966) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282853224588) (lf 9371864807339775852568) (lf 1044942873474957380) (lf 990895282853224588)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1044946175029739594) (lf 8523604055) (lf 8523604055)) (node (lf 69827243663423) (lf 882796790993436692) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 141296371925000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 909801896485765128) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 1107978974740693014) (lf 3178789) (lf 3178789))) (node (node (lf 97318524510351) (lf 9298239963929923944478) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271330891) (lf 10805198868) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574767) (lf 76971317051404) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391829) (lf 1044928579017981978) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 319497) (lf 3391835) (lf 909834881834975258) (lf 319497)) (node (lf 96218744414351) (lf 7896026211044618059816) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 10805477396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648379043718479918) (lf 76971317084172) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82209907429036952849072140) (lf 9371648630159615164432) (lf 9224137740059081523238) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9372026952319524274228) (lf 8120639513) (lf 8120639513)) (node (lf 135254427492550) (lf 882796797234806822) (lf 135254427492550) (lf 135254427492550)) (node (lf 1144050661371723958) (lf 765690007481827342) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 52228882915343) (lf 9371909843336049639448) (lf 1126007667170377796) (lf 52228882915343)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 111061479882826) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889967) (lf 1125991174495322132) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447385737) (lf 9298140883638609985564) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 141296639590412) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 74774575497224) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326245) (lf 1044942872669356054) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 130849266352154) (lf 110512261177481)) (node (lf 3288702993) (lf 9372026945722454507560) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 141302814277654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 9076689873965052117004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 7379481334988652527632) (lf 1044926380800540710) (lf 2080579607)) (node (lf 67623924883483) (lf 9372062982216054931510) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885001) (lf 1157560355305472038) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 891790799330131982) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 1044946171204354122) (lf 270361)) (node (lf 2105535) (lf 9150666042126304673878) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 1071984265468428392) (lf 1056857) (lf 1056857)) (node (lf 2105597) (lf 127551134302228) (lf 2105597) (lf 2105597))) (node (node (lf 102266259734699) (lf 7822203200455068467230) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486237360290627659) (lf 141296640360460) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 9076545756577952743432) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457327) (lf 1071967769371164694) (lf 3457327) (lf 3457327)))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 9224119724561060380708) (lf 95118293082253)) (node (lf 1499317) (lf 7896026214343152943150) (lf 1499317) (lf 1499317)) (node (lf 14027432081) (lf 141300532297754) (lf 14027432081) (lf 14027432081)) (node (lf 9445818463007429755056) (lf 1125977980355641358) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107210760) (lf 6862891440528599253016) (lf 891806192492920874) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 9371909862027747311674) (lf 8389107765) (lf 8389107765)) (node (lf 137453853442267) (lf 1157560355573907498) (lf 137453853442267) (lf 137453853442267)) (node (lf 140204578660539) (lf 9224434964440348983310) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125355869667493) (lf 9371720694350722990108) (lf 129750157590610) (lf 125355869667493)) (node (lf 178126521434181) (lf 141303082745889) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 141303217029230) (lf 1712289) (lf 1712289)) (node (lf 3375377) (lf 7784841238) (lf 3375377) (lf 3375377))) (node (node (lf 130303739125925) (lf 7600896314765679738910) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 1157532865903755278) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 9076707886164538376200) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1108016358136594454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863667727) (lf 3473791) (lf 1044925280483426340) (lf 43433863667727)) (node (lf 11437260579666835849238) (lf 8855401021365870575662) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14765719765) (lf 747687708901818404) (lf 14765719765) (lf 14765719765)) (node (lf 8523817079) (lf 78073110413326) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069845) (lf 7527046284777389129752) (lf 891820486144081988) (lf 51129237069845)) (node (lf 4228341807) (lf 9372062992111659581512) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1062958374515998790) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 130849265860628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241189) (lf 7896044218846057807900) (lf 1126035154961088628) (lf 57727112241189)) (node (lf 127008023109831) (lf 891801246032773128) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 9076437670186895654920) (lf 15638257831) (lf 15638257831)) (node (lf 3293467) (lf 909818389160312854) (lf 3293467) (lf 3293467))) (node (node (lf 8707709976289488437388) (lf 9298086841542593069086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1157560353694859278) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 6272532573176966791180) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293515) (lf 891803990382395418) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 581647) (lf 3408225) (lf 1126007667169984538) (lf 581647)) (node (lf 105015105872015) (lf 8855274917277769089064) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 90170758299670) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058031) (lf 747674509460684812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316511015053) (lf 7379409277394614468624) (lf 891803991187963942) (lf 97316511015053)) (node (lf 16711622839) (lf 9371864823832450269238) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1157536166049300518) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 9224137726864941989902) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431767) (lf 9372080980121890029592) (lf 9224281872839343685702) (lf 52231030431767)) (node (lf 516153) (lf 8043744303011894837332) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 1126010968322555978) (lf 14967038159) (lf 14967038159)) (node (lf 140204578824383) (lf 107757643005972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560118005452542083208) (lf 9372080982320913285148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1157515273583230988) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 747672307484540936) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 1107993268392067094) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109962438246537) (lf 3408241) (lf 1062977062656868378) (lf 109962438246537)) (node (lf 7583703057) (lf 7527109346167288709164) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 10805477398) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 1044912086343893004) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 9371765723749927010320) (lf 9224434977634488516646) (lf 5838675991)) (node (lf 16845873339) (lf 8043699252721969889338) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 1157533967294447658) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979483) (lf 909805197839646734) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1107996566927065162) (lf 1319065)) (node (lf 2105533) (lf 9150666044325327929434) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1108013062487457896) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 135247850012692) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 9297942726354516951070) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 141296773791758) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 9076563770976462258184) (lf 15906726059) (lf 15906726059)) (node (lf 3473719) (lf 127550328815638) (lf 3473719) (lf 3473719)))) (node (node (node (lf 94568470151309) (lf 3187075) (lf 9224137738959569895460) (lf 94568470151309)) (node (lf 1482805) (lf 9297996778346138517550) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 17247649818) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 891790796242731022) (lf 1007735) (lf 1007735))) (node (node (lf 118759605141657) (lf 6420178589958019465240) (lf 1062942977796227114) (lf 118759605141657)) (node (lf 12685107381) (lf 9371927876426256826426) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 909834887673495620) (lf 6241869909) (lf 6241869909)) (node (lf 1135045110511911098) (lf 1125977980356427790) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 30239724216359) (lf 8043564128240474112028) (lf 1108016358136594514) (lf 30239724216359)) (node (lf 125908377215173) (lf 725156514947497992) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1157562559160598638) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 765702099425329174) (lf 3490065) (lf 3490065))) (node (node (lf 97318390243469) (lf 8855274911780210950174) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1157536164438687758) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441399271468) (lf 74774575988744) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3260741) (lf 1126035154961088534) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95668115996815) (lf 6346364587667236257808) (lf 1107975676206137380) (lf 95668115996815)) (node (lf 135802102669479) (lf 9371927869829187059758) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1157536165915082788) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 738668409717555214) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 7527091320773662916632) (lf 9224281871739832057924) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9371900864724097204300) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 141300532674630) (lf 16980353229) (lf 16980353229)) (node (lf 139105067049149) (lf 91262015455252) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 89464347826477860678565896) (lf 9297996768450533867548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126458200129735) (lf 1044923633363648520) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 74772293779464) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 1107976775717404694) (lf 3440925) (lf 3440925))) (node (node (lf 61026049810471) (lf 8043744273325080887326) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 10804740116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 8707502790911056789516) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490125) (lf 1071947978161569818) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1062958370958917658) (lf 1122313)) (node (lf 8781505959783715651750) (lf 9371864816135868874792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 141298653020182) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 9224119711366920847372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 9076707902657212792870) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 8043735279319965663286) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1044926383820439590) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 8707745986390446866446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 104464343359630) (lf 6641539521041959993372) (lf 108859436449862) (lf 104464343359630)) (node (lf 499761) (lf 9371927890719907987540) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 141303082745938) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099197104318) (lf 111058459639828) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 32438747504683) (lf 8043537107742221467678) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 891801246301208588) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 1107960283042889736) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 1044943972181000214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 130849669234714) (lf 24740957921293)) (node (lf 16174686383) (lf 8855355984270085161004) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 141304022384662) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 1125976880844521484) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838921751) (lf 8043681215233716191248) (lf 1125991174495961126) (lf 5838921751)) (node (lf 138001528610987) (lf 8043708259921224646714) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694859) (lf 141298653347882) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833435) (lf 1071934784022396942) (lf 8523833435) (lf 8523833435))) (node (node (lf 160531650773029) (lf 9371702679952213475356) (lf 9076861044835752968266) (lf 160531650773029)) (node (lf 1450145) (lf 9372063014101892137072) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1071986464491683948) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 91262015455254) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 141296773840910) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 8781532959386884407304) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 135247849734166) (lf 3522875) (lf 3522875)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 9224254832549881741348) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 8855337970971087274030) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 46734814781461) (lf 141303082745882) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 1062927584632946702) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 1125993373518938154) (lf 50029859676187)) (node (lf 12685058221) (lf 9372062984415078187066) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1157555959272161348) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084829) (lf 91262015422484) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 127005338443943) (lf 7822230220953321111580) (lf 1126035154961088594) (lf 127005338443943)) (node (lf 125358554316997) (lf 141296371138568) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638241445) (lf 1157562559697469558) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 90165456699414) (lf 3293461) (lf 3293461))) (node (node (lf 130304812884133) (lf 7600959365160463040542) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1157552657113350158) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1062924286635638792) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424585) (lf 909817289648668698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 113261375897743) (lf 8043465042451602014224) (lf 1071946879053185060) (lf 113261375897743)) (node (lf 135802505322663) (lf 8043600170231632674868) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 1157554857613033508) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672183) (lf 9224110705267177717774) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120957017759884) (lf 9371765728147973521432) (lf 107759924822084) (lf 120957017759884)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1157562556476244038) (lf 6376087631) (lf 6376087631)) (node (lf 1153060608667254972) (lf 882795691481792532) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 128104447402149) (lf 8855355975473992138780) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 1071945231127920648) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 765686706262425608) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 93463991631894) (lf 3408159) (lf 3408159))) (node (node (lf 61027123585039) (lf 9150566932148176764958) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 141300398063636) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 738667307118805004) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227987) (lf 882798990016725018) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 40133852274697) (lf 3178861) (lf 111056177938458) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 9371909852132142661672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 141300532297750) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 882782500563746828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 7527046280379342618640) (lf 1071947978161930278) (lf 46732801155093)) (node (lf 33539064422427) (lf 9150548930943806783542) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 1071947981584711718) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 9224254820455253835790) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999903581619609742) (lf 7526983236581629083676) (lf 1062958371496099910) (lf 999903581619609742)) (node (lf 1564861) (lf 9372081013107238862932) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 135250735710290) (lf 778321) (lf 778321)) (node (lf 1056893) (lf 130849266352148) (lf 1056893) (lf 1056893))) (node (node (lf 163831125229611) (lf 9297933719155262193694) (lf 163831125229611) (lf 163831125229611)) (node (lf 8560262142083443769480) (lf 1157554856002420748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 9076536749378697986056) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391789) (lf 1126008766681628694) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1206988891270283277) (lf 3252619) (lf 7231871364596804927524) (lf 1206988891270283277)) (node (lf 11879653521) (lf 8043708252224643252268) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 141298653020186) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 1125976880844800012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 48929945346057) (lf 9372026932528314974224) (lf 9076680883258471776298) (lf 48929945346057)) (node (lf 4094124077) (lf 8043735281518988918842) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 1157555957527330858) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140459) (lf 1044913186661007374) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 125905692598437) (lf 7822194192156302082076) (lf 127551134302290) (lf 125905692598437)) (node (lf 1613893) (lf 88520082333708) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 1157560360003092588) (lf 1777873) (lf 1777873)) (node (lf 3178765) (lf 5503139862) (lf 3178765) (lf 3178765))) (node (node (lf 97318390292621) (lf 9150404802561591132190) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1157516373229092878) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 891787500795248648) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 129750157590550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25840603766799) (lf 3539325) (lf 891802893958037540) (lf 25840603766799)) (node (lf 12685058213) (lf 8043708253324154880046) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 17247928346) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 1125977980355657742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1270064576834273307) (lf 7895963151853741735960) (lf 1107978974741299242) (lf 1270064576834273307)) (node (lf 16980091053) (lf 8855401035659521736776) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 108862456348742) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 111055640641556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 126456052383911) (lf 7379535384781250838556) (lf 1126029657402933356) (lf 126456052383911)) (node (lf 5839118407) (lf 738678858701897736) (lf 5839118407) (lf 5839118407)) (node (lf 1062977070777794724) (lf 639585915353808904) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473689) (lf 90167738400790) (lf 3473689) (lf 3473689))) (node (node (lf 8707709976289488486564) (lf 9371864810638310735902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1157555955648282638) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 1107960283043627016) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162443) (lf 90167738400794) (lf 3162443) (lf 3162443)))) (node (node (node (lf 26939175837705) (lf 6862891436130552741904) (lf 9224480012531250675748) (lf 26939175837705)) (node (lf 3825639449) (lf 7896161325630509187124) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 141298250973220) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 9076545759876487626766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 17044242358287) (lf 7896134288639582126104) (lf 1062957271984472132) (lf 17044242358287)) (node (lf 12819292335) (lf 9298122896727891165262) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1157552661139882058) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747998) (lf 909818389160312852) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128105521160359) (lf 8855392004271011168284) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 1107974028146950152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 74772293795848) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 1125993373518610454) (lf 3195173) (lf 3195173))) (node (node (lf 97318524477583) (lf 9372026940224896368670) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 17247649812) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856700463) (lf 1062926485121318924) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359063) (lf 1071950177184858138) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 581641) (lf 3539291) (lf 107757643005978) (lf 581641)) (node (lf 131403384971431) (lf 9371765736944066543656) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 17247928340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541343790) (lf 76973598785548) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 82209907429036952849072136) (lf 6198817656675055681552) (lf 882796791933206566) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 9372080995515052818484) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101254) (lf 891803996489564198) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144050661371592886) (lf 8707628892800135020558) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52231030431771) (lf 8855419023669752184856) (lf 909835981883523142) (lf 52231030431771)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 141300801110090) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889951) (lf 891806189405683732) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 6789194545579406164104) (lf 9371927859933582409756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 88520081489932) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 1107960283042856968) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 1062957271447273494) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 7785299994) (lf 110512261243017)) (node (lf 7583703085) (lf 9372080988917983051816) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 129753177489430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 909804096046317580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 7600842263873569800208) (lf 9076843010646034153510) (lf 30238650343447)) (node (lf 11585104751533025091626) (lf 9372080996614564446262) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564270233) (lf 1125991177113255974) (lf 14564270233) (lf 14564270233)) (node (lf 1153058409375531192) (lf 9076689875064563744782) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270353) (lf 8855148809891132719132) (lf 1062960569982271562) (lf 270353)) (node (lf 1548473) (lf 9372026971011221946454) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 1157555961688080488) (lf 1056849) (lf 1056849)) (node (lf 2105593) (lf 129750157590548) (lf 2105593) (lf 2105593))) (node (node (lf 128654538801323) (lf 7895990176750040891422) (lf 128654538801323) (lf 128654538801323)) (node (lf 181424653697099) (lf 1125988426924900364) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 9224119709167897591816) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 111058459639830) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112710479126669) (lf 3473785) (lf 7453250307880231714852) (lf 112710479126669)) (node (lf 1532085) (lf 9150404811357684154414) (lf 1532085) (lf 1532085)) (node (lf 16174948553) (lf 111061479538714) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 738668406630432782) (lf 974965) (lf 974965))) (node (node (lf 84628054252200188107194376) (lf 7526974227183351070744) (lf 909820588720734250) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 8855419042361449857082) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051466) (lf 1157562554597195818) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1144052860663447770) (lf 1071934784425279502) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 125356406538405) (lf 6715398554930970476572) (lf 1108015258624950354) (lf 125356406538405)) (node (lf 178126521466949) (lf 17247928353) (lf 178126521466949) (lf 178126521466949)) (node (lf 9445732885817342951584) (lf 1108016361022341230) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408145) (lf 135247849275414) (lf 3408145) (lf 3408145))) (node (node (lf 103915460059277) (lf 7822257243650597011486) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551661581) (lf 891801246435426318) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868428) (lf 1044909887320637448) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178821) (lf 1126030756914511894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 96217938927759) (lf 3506559) (lf 1062939679261343780) (lf 96217938927759)) (node (lf 11437512784544570728470) (lf 9150548926545760272430) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14497259716) (lf 765702107411333156) (lf 14497259716) (lf 14497259716)) (node (lf 8121147447) (lf 1125977980355690510) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 7822194189957278826520) (lf 9076689904751377694788) (lf 33537051025421)) (node (lf 4228341791) (lf 9372081006510169096264) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1157554859894734918) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792886373586534460) (lf 7784808468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241161) (lf 8043618171436002656284) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865450695) (lf 1157533965012746248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577847527) (lf 9224011622776840503304) (lf 16577847527) (lf 16577847527)) (node (lf 3326235) (lf 91264968343574) (lf 3326235) (lf 3326235))) (node (node (lf 1433647) (lf 7896161313535881281566) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1125988427059118094) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 7231763265011608305676) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342667) (lf 909818389160312858) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 319511) (lf 3440993) (lf 909835981346619418) (lf 319511)) (node (lf 131403384938639) (lf 9150422822457658785832) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 141298250317846) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 8707610877302113878028) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059469) (lf 7526983229984559317008) (lf 891803993469665318) (lf 114908697059469)) (node (lf 12416622761) (lf 7896134305132256542774) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 91264968343585) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 7305793436785970806798) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550798358) (lf 6198817663272125448220) (lf 1044943972181098566) (lf 86441664369572614550798358)) (node (lf 516145) (lf 9150548947436481200212) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 1157562556744679498) (lf 17114587351) (lf 17114587351)) (node (lf 140203773386943) (lf 108857154650132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8560118009301034123400) (lf 6715371534432717832222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 747686058225090572) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 765686706262458376) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506473) (lf 1126007667169984534) (lf 3506473) (lf 3506473)))) (node (node (node (lf 109962438312073) (lf 3441009) (lf 1071984262045827098) (lf 109962438312073)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 17247928342) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1062926485121810444) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 7822257235954015617040) (lf 1071947978564812838) (lf 47832447000599)) (node (lf 138001394393259) (lf 9298077849736501100602) (lf 138001394393259) (lf 138001394393259)) (node (lf 52232909905947) (lf 909820594022334506) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979451) (lf 9076707889463073259534) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 6862945485923151052828) (lf 1126010965704982602) (lf 1319057)) (node (lf 1515697) (lf 9298239996915272777818) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1157560359734657128) (lf 1827025) (lf 1827025)) (node (lf 3252619) (lf 137447141703700) (lf 3252619) (lf 3252619))) (node (node (lf 24741897609229) (lf 6862999530218191224862) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 88520215674894) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 882780299258789896) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 129749620506646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112160656195725) (lf 3219847) (lf 882795692421578788) (lf 112160656195725)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 1522266157846528083) (lf 127554154201114) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 974931) (lf 909805195020648462) (lf 974931) (lf 974931))) (node (node (lf 972878685320454280) (lf 6862900447727854010392) (lf 1071950177185185834) (lf 972878685320454280)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 107762944720964) (lf 6241869901) (lf 6241869901)) (node (lf 1144052309766652090) (lf 9224480000436622770190) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 3154452519) (lf 8855220867485170778140) (lf 1126030756914511954) (lf 3154452519)) (node (lf 116561924391109) (lf 1157502079175065608) (lf 116561924391109) (lf 116561924391109)) (node (lf 15705358564) (lf 141303753916532) (lf 15705358564) (lf 15705358564)) (node (lf 3522833) (lf 882795691481792534) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577765) (lf 9150422816960100646942) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 88520216166414) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 1107960283043348488) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293509) (lf 765702099425329178) (lf 3293509) (lf 3293509)))) (node (node (node (lf 113260302041231) (lf 6862873421732043227152) (lf 1125990074984054820) (lf 113260302041231)) (node (lf 12819292327) (lf 9372026949020989390894) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 90170758676516) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 8707601871202370748430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736230924) (lf 7896026202248525037592) (lf 1044942872669470788) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9371927886321861476428) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1107994370789785670) (lf 14832738461) (lf 14832738461)) (node (lf 1153060609606910140) (lf 5503139860) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 97318121824421) (lf 9371783744745506291740) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200178887) (lf 1157552656710696968) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781927) (lf 74774575480840) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 1125991174495322134) (lf 3473693) (lf 3473693))) (node (node (lf 61027123585067) (lf 8855401012569777553438) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132620) (lf 91270269943828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 639588120685297676) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539277) (lf 91267250044954) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1677860873) (lf 3539297) (lf 108859436351514) (lf 1677860873)) (node (lf 8781442908838841073806) (lf 7896134297435675148328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 107762944606230) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485231) (lf 765688907970199564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 8855148803294062952464) (lf 9224281855247157641254) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 9371900852629469298742) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950943288) (lf 8781532962685419290638) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122056529404046) (lf 6715326497336932417564) (lf 1107994367903809606) (lf 122056529404046)) (node (lf 466993) (lf 9150666041026793046100) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 130852689133650) (lf 17114587295) (lf 17114587295)) (node (lf 9445881518900173848766) (lf 1107996566926999572) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1342104577880981547) (lf 6862963501421172195358) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128106595131529) (lf 909815644810723340) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 7231862342004387381256) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244331) (lf 1071965570347876374) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 135247850012698) (lf 42333143965709)) (node (lf 11879686313) (lf 9298077842039919706156) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 91270269943834) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 1062926485658894348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 9224480013630762303526) (lf 1253401)) (node (lf 16845856939) (lf 8855364999165921312826) (lf 16845856939) (lf 16845856939)) (node (lf 50033349713947) (lf 1157552658992398378) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523833403) (lf 78073110872078) (lf 8523833403) (lf 8523833403))) (node (node (lf 160532187643941) (lf 6641602571436743295004) (lf 1107996566927343690) (lf 160532187643941)) (node (lf 2105521) (lf 9372081028500401651824) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 1157555961956515948) (lf 1810641) (lf 1810641)) (node (lf 3482023) (lf 93461307146262) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307651596) (lf 7527091324072197799966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128656686547147) (lf 738678859104550926) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250155) (lf 882780301540491272) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 137447141425174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171471) (lf 3441021) (lf 7453376408669798318116) (lf 1171471)) (node (lf 11363716799950966136852) (lf 8043699246124900122670) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158293) (lf 130852689133594) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566517) (lf 1071934784021905422) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 8855148807692109463576) (lf 1044928579823796266) (lf 50031738724379)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 141300398456900) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 93461307113492) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127005875314855) (lf 6863008536317934354460) (lf 1108013059601760360) (lf 127005875314855)) (node (lf 1630279) (lf 88519813021704) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 630578720125583368) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 1044925280483049494) (lf 3326229) (lf 3326229))) (node (node (lf 130303739076749) (lf 8043681222930297585694) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1062938032275816462) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457353) (lf 90165456699418) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1187857) (lf 9297843639466133225488) (lf 9076870031144286797860) (lf 1187857)) (node (lf 1107989974287311014) (lf 9371765743541136310324) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 1071946882073083940) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 747675608972312590) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 120958896832669) (lf 8043618169236979400728) (lf 1107993268392181828) (lf 120958896832669)) (node (lf 12819325103) (lf 8043744299713359953998) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 111061479604298) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 90165456699412) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824393) (lf 9371864809538799108124) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 1157555955245629448) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 882780298318888968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 1062942977795899414) (lf 3473695) (lf 3473695))) (node (node (lf 91276186993368266130636814) (lf 9298140884738121613342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556295) (lf 108862456250388) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 882782497342144524) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 891806189405683738) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 40134926016521) (lf 3244397) (lf 111058459639834) (lf 40134926016521)) (node (lf 3288719401) (lf 8855419032465845207080) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 141300800765974) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 891789697536802828) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 8043555114444149587984) (lf 91267250405414) (lf 46732801187861)) (node (lf 67624059232283) (lf 9371909859828724056118) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 1157555957258895398) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 891790797048430606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1071965570750857286) (lf 1318945)) (node (lf 1564857) (lf 8855419057754612645974) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 141303753916498) (lf 761945) (lf 761945)) (node (lf 1056889) (lf 7785299988) (lf 1056889) (lf 1056889))) (node (node (lf 102816082665643) (lf 6715398556030482104350) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 1071945231396356108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 747672310437429256) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 111056177938454) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1207006483456327693) (lf 3375481) (lf 747687703600218148) (lf 1207006483456327693)) (node (lf 16174686377) (lf 8855364991469339918380) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 107762944606234) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014896) (lf 9224479999337111142412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 48929945329673) (lf 9372080975723843518480) (lf 7453376411968333201450) (lf 48929945329673)) (node (lf 4094124061) (lf 8043744288718243676218) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 93469293838378) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140411) (lf 9076842997451894620174) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125906229469349) (lf 8043555121041219354652) (lf 1108013059601662034) (lf 125906229469349)) (node (lf 46734412161093) (lf 88520216551438) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 1126029660020228204) (lf 2105561) (lf 2105561)) (node (lf 3244301) (lf 127550328356886) (lf 3244301) (lf 3244301))) (node (node (lf 130304007577771) (lf 9371765731446508404766) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 765700456868823054) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 9076689871766028861448) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 1108015258624950294) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43432789811215) (lf 3359103) (lf 909817290185850916) (lf 43432789811215)) (node (lf 103366442524836) (lf 9150512897748741242926) (lf 103366442524836) (lf 103366442524836)) (node (lf 102762974726248130400518164) (lf 141303753916442) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 738668406630465550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 8855193843688383250456) (lf 1125993373519216682) (lf 1286173)) (node (lf 16980091037) (lf 9150548940839411433544) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 141300532396102) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366077) (lf 5503107092) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 126456052433063) (lf 7527109337371195686940) (lf 9224480052113669275756) (lf 126456052433063)) (node (lf 1468220762757857351) (lf 747686057956655112) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040927463) (lf 6272532570977943535624) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 1107975676205760534) (lf 3490073) (lf 3490073))) (node (node (lf 8707655931444491223180) (lf 7896134291938117009438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 88520216444942) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1125974681821544456) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195211) (lf 1107975676205760538) (lf 3195211) (lf 3195211)))) (node (node (node (lf 44531361882121) (lf 7895909104260166680592) (lf 7453250308979743342630) (lf 44531361882121)) (node (lf 8120639541) (lf 8043735278220454035508) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101254) (lf 1157560355171254308) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204310192311) (lf 9224119712466432475150) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696870935) (lf 7896161310237346398232) (lf 9076861041537218084932) (lf 34636696870935)) (node (lf 12819292319) (lf 9371909873022863589454) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1157554860163170378) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747966) (lf 91264968343572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128104447402121) (lf 8043744272225569259548) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 1125988426656464904) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098120) (lf 1044909887320145928) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227941) (lf 891820483057057814) (lf 3227941) (lf 3227941))) (node (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 141302814277652) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 76973598752780) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424599) (lf 93466273333274) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p35308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b40688639004e10cc54552898e461c9c5528725154e14fc29c865b08ca2a5a943c2cb09ba1a74373928590824a0e42a8852a503150c19c83370092025a93fc7830f9f20243e7527d8c6a015c2fb8218a4f71c8c3948aa30e4e2a942bb8a8b0c561c9493e85ed0bd649ec1f28cb986921c943918aa70e4e2a9454b865b197149ee391872915461c9c5528579140e0ccc196926324f549f63918727154a1c94553853f0a72155c2309279952e196c68d927919ad1d8639d8760a4f71c8c3938aa50e4a2a9c53b865d1a3614fc29c846119ae2a5c93cc455180d18ae3918727154a1c9455386550c5549de605868f17fd49d62d5854d0a961ca439387250a8616742cd813b249e17d2315c62b197149ce06b86b318c549c65488501137d18ae2d485ad0a9600cc2de87230e4e2a943948aa30e4a2a9c38c853f0a7218ac09881d7145617d411382c903720f943cf846b0e6e2a5c42c865b09aa1b9a315c333065a0c9412f82b9049518a6315854d0c5149be29c8339065a03ea65ccba50e4614e419c832d197203ec4ad4cb998ba03846034c7997c21c8c2a18339066e2dec04a807911591f1e65c8d3703da326a3bdccf507ee3532395c7c70e561dec63c8cd58e521c942d385ea98f31dec68a87290e4619443278d411a7a16bc5ecc5670c452e862b4836e8ef71f1c395877b1a6d295e12981388ef7351439487250bd616a43248d4c8e571ca439287230a92152c3118cbd1a6e15642f88d4518f206b40cc87930e561dec32b81388f8f1ca4392872317b216b493685f10a92295c2ab8559035a072c31184ab19aa351463c8ba11a060f043e3872b0fba0ea23e3c77b0f8e04e4330834697b31ca43918cff1a6e16cc31186290ad2082c67383f917b149b639487250b5a17aa52bc7290e4a1c8c2a4854b0c461b1c6818d371a9a17c42ab81cb19aa2e841e08a5715de2964359819f1561295e35786ad155a067c52b526b8b2a1a9a934d26905820af44a1526992720b244b652558882495291dd23b01dd499e1928531023549962f1854ea4c704ec12f52618a521c0442f880aa4bf0b5c92d52218e4e488292ec2d124b704ac07b52598ab6051a92bc22f03c149561a4839a93ab10ec283924913aa151c1d69253893e0d52322c729088e1912928c5310a660cea927c34909ce0faa926c5890b22153a925c7290c89492626f84e106a9491e3dd831aa48318c430249d5887649042a349a393aa018402f89a293ab275402e8a50a48b15940af522da45a0c6a921c13b03211ece3b882a90e721eca08bc129022d49061c08424a47f1cec40b523d8e6a210a91dc5290ed62154406523990aa1e7291bc5b10a9d48d609584ef2467012c07c48138e72204c2945231859248be26c85c503720f2c3d087ed902a1fb2916c7b910bf218442f522b875a130a831d06f096e418a914c8550f4d489e2a98352a44b0acc137824aa44715c42a752218b321a9a90fc5a90bdd2e362ad8148971708dc16a813b171a2e2c19d521d846e0b5409d81daa43716d41f440cf825a033c29f833aa4330d24230521781de09643b688450f5148562db854ea42715442a740c9825a032208ac129022948461a4839ea41f16a42a74bef97de2fc419d48cb825204b4465520d9902320c19d520b860a1c1410c52098b5e47ca903c6cd240b1c9427686f4a40715c40af51cf8c963c2a396c72d239d48061a5854ea3ff04f40ad519b874e466c0cd51fd8b5e47ee2b5854e819f04b406751f98ae20dba8fbc12905f204528fac7970fe947be2d791eea3e715a42a751f18b6647be2b3854ea3db156c2a751eb8b720eea8f4c7050ace1a2a8f2c5b723c91ebe43087aea3cf16c41dd51e5856e06aa8f1c5af0a9d478642a876aa3bf1c8431b91dd863620c441987bea3b7075c0a451d98e3a1c842e451d790aa20b28eac1c300991ff643087fc8fe321843f851d38f262076426881ca3a3466c1d451cf8f2a06628e6c1990f261cac40e85cca3971cac40e85c6a3931ca43928723161617ec58451c783da07cc5e051c58e521c943918a7314de16fc52c4a0f8a7214c42624a0d866e0c942d885b9042928263948727141e28242bb8a0ca3871a3c62e51c183d606723f0c7290e4e1f828dfc47118611e6e23283528e631cc43cd51bd875646ee8cd819c98ff05840b2814518fd1f862bd857d16491e5e41e87e08e5f1e5c09a872f0efd1e163988784a2e3003c8b851b987aa0d528dbc7290e4a0cdc19683d50bd6077402951b5836204e48d9d1a30f2546be3948725235d46c607080dc8ff320243fc47f7904e1fda8d7c1c50bd946b61c1859aa35707b40cc51a99a920fdc67851a781c2028a8d2c09d180d468e426877a8e7b213439e51a1811601c2538c66f14e1467e8cc83aaa33b464c1a1519b8f32466640487e498db31b40b28cfca32f0efc1d4519587520d1c8c9c7dd232321343e3518f8c8e35128c6cd0b0c8e341a8c5c6471a7545fe8bf8d44a30346046605189836a0f148c3c0e1008546161df8346a307317c3238c5ca303191c66247d3909e1f4a8bfc6471a9145f641e8796a2f7316468184b71a3145e6007801318391e1e4278786a2ef30ac0f68c14a2eb1ca439182070c4945ce0f6819ca2e330bc3258c22a2df09cc8b6c56f0d0945ae68c81ed192545a60a98188a2cf150c29f83610731) (ReplayFast.packedGroup 6 0x28542f585790a9a167469545f58e721c9439485f10e461c9c5798af515e229ec32e8a97038a15642f585a90b5617d46a94aa59a8a33043918337064a085465181ed14b12a5e39287290be206b419b832d03b631f493685510aae34ac66b85770af22a361a18a2ba4fe04d239cc7250e5217c42de87230e4e2bcc57a8af10e3214e419c832d0066075c5468015152e1ce45158a7b058a34ac5a385770af22b5c50a8025116e08b421b80890e8e1ccc42986e709ba2a8e07b8976952f1c9c3918af30e4a2bd4199832d0cba097c53d4a918ed621543ac4a8d8e4e1c8c579872515ea2a3432e8a2b14f52a3639287290be2075c393872315e62bc419b83330e72064450a8a8b8af234aa39cc7250e5217c40e580330b7a1c8c57887190a8614c419b83250aea15442f58cd50b5216ac5458977008a22dc093822d086e18e441a87390e9a021402b8219084e29640308ae895171c8c3928af50e3214e4298832d064a048c26e82cb0dce216c39c877101da0ae42638ab101ae2bba53bc7371061281e1998a0694571c9419987290be2075c503c32d04bd17d635487230e4a2bd429c8531065a0c9415c84c715621acc57745f18bea152c2f8495b81be06b42e0803500aa2e722d2c7290e4e34ac63e81850b4716942a485a2915b1ca4392854d0ae217b469e8263193518ce319837c8fd304c412f4633867a11aa315c73b0f21019e03384758a7e14e423243fb830a0512086c53f06720ccc06640678e461ca45518727154a019c54585770e4a2a9c54b865b021a489c695410d8e4a1c8c553872724f22a92033c62b0e461c9c552872915461c9455383fb151a16fc0338a970cb634ea033c543021a005429f8067073a15d4947833d0e461ca455183fb151a10bc3928aa70b7e13643938aa50e320ccc196847500660f2c3f487eb0e661cdc41688590c720c54113822b0dce28ac503865d24c629da033d28f067a18ac391872915461c9455383fb151a16fc5a2842f09b2043400a8727154a1c6419b8333064a0e0c6918579140e06440c7857102be11d401983cb0c661fa43998747101a20b42948067115a01441168085038649f2033c7230a860ce419b809500d6019c93844758e460fec546810d002a150c19c8337012e32e445643fb8a7e14e490c87230e522a8c1fd8a07021a00543928aa70a7e0ce419984750b8228ac94088ad003649ea23ac7250e462a9c3938aa5152e196c3158d3a87f718ac1fd8d3b0e461c9c5528725154e14fc29c865b24322a5a1fdc10d002a18ac391872915461c9455385430a7e14e42e0929514564a0445683fb07e60e7c019804b0aea256c23a92888c67043400a87230e4e2a9429f83390666125493d44758e4a1c8c55382cb09ba1ca45518437045a049c3938aa50e320ce432d848d0d3a210442187330e6a1dac3a4880f01da0214294810500ae499c4df43fb8e461ca45518725154e17045159295021a00543938aa50e3214fc29c833906660cb419e8349152e196c24684d507f615d434e88410e661fec22f80d111ea026c91943fb8e4a1c8c5538349152e13543938aa5091a196c3948aa3021a00542e08a2b250222b421b81270c561c642a1853f06720cdc199832d073a06440c7813b0ae2057c53b82c51a5618c46a28207041e07845f08c790096256c04f8c5d24ce48ec08289be821b18ac3918727154a1ca45518725154e0cdc19986330aea15e4503810d16e606442e08a2b027629dc32e8b7a821b1c8c3948aa30e4e2a943198579140e15d43158725154e1c649499297004e009447a88ad024a125421b810d151a13642df8cb9006602243a387490e961d3439987350e6e1ce43f4875b102220d41e583c9018a14a431a833d07f62a448b38a9f0d0e11d469e4cb98e461ca45518725154e16fc3158b9d006e4a42086c7230e522a8c3938aa50c6615e45038025115a009c47a9297252618ac2a18539021a32e41f95291a4de256a086c7230e522a8c21b8727154a1254092853906720cb401980890e921d2c39a87370eb61efc40880c5021a03dc4ad410d8e4a1c8c55387190a620ce419284dd059614a418d810d023226fa319d2950c664a4494752958e461c9c552853f06720ccc142929724f7034447a46338e461c9c5528a970e4a2a9c32d8b7b0e461c9c5528a97091a1c94553865b0e321a7442187350e921ca455186330b7e2a342e08a2b0c56150c29c929324f60fcc1cb8d2aa4f700cc02488ad024e49ea319c62b0e461c9c552872915461c94553871916e6348c1c68397252618cc417873510864a5c94a8a970cb6123434e529785060a14503802711e94a563158b731a460e5c94746338c561c8c3948aa30e32150c29c85310c7218cc217842b086e17dc5468a91115a0fcc0458428a52708ac1168a07004a22b2948c62b0e461ca45518725154e0d2454685bf16e60e5c691528f8a7e14e4235527b886e0222315c7230e4e2a943928aa70a7e14e493d862b0aae1544695865b251311ac54b462b8c561c8c3938aa50e521c9429f85390bd64a242468491152e48645454cf9897633e2946c22d086e18e2945c2c50dcd4a2639487250c5617ac2f687230a720ce41969289251648ce919895aa51749ec2de87230e4e2a943948aa30e4a2a9c38c853f06720ccc26e82cb0dce4a1c429831705060a143998a0711ea)) (q (ReplayFast.packedGroup 6 0x1c8c086890915da27f40548b270e6a14fc2988aef090529be391872915da27f40868909168a09145378c2e968b1c8c3948725166e1c9c59a853f0a722b5a579cc510d1e317a578d277180d2bbe393872322dd1e36419878c8f3b04943ce475b908a1d6a576c53106720c9408c4ae99312137404c89771522030a558c7bd06352a9629c8339065a03da39ac7230e520434484853106720c9439a8aa50e521c8c54287250e461ca459b8727166a197429c8339065a301c04c80f713112a9612280670232029c4fe4a6f814e019a39ac7351826002c5d84a0d8aa6166a39acab1141a1c8c3938729166a04344848285092a049401983370666015c53780150116031445e802900561d6c1c6873503121d240e18083044a2902537cab1141a2a940e18a6f15da158c5744aed96b2304c3948723066e0ccc612818f15dd2ba62aa854e94df1ca439383370666152c2a685b90b5a051457691ad031d283660987290e4630545748bb1141a29bc8bb841f0c5128366098c1515d22ec43918729066e0ccc1928215083e15a41b586230b4e28345768383070a30940c78b5915df059c5124aed983e30a42a1853918320fa41df810895d31ca43918337064a015c0f5821314dd2b5e32d846516352ac68bc8c12954b2d6460987290e460cdc1998187181e058c5124aa384862a1253dc125018e022452cc75b108a1d2251cc1f1193d1eae43087aa942b20543af49dd991232b40f68cea803f15ec00f4977859603ba4adc65d2515242e13f869c91f70cdc1999242828315e40a048b78ee6202a3ddc5290f4f1d6c422880e8e6f1cdc3a5477390c21dca3cec0c7152203ba39ccce71a2a11bc69e46978e521c9439186970e722cda3a3c0971179007e00f8b6e8e77242c33689048e73170c52146978e521c8c34b457d8e521c9c2d18723166a24245128ae30afa00845b746978b7e171452045f5843606aa084c1090e461c9457a872715e614fc29c8333065a097c086846514f623ec576865d234909661a38255a4fe04da113cb9d1802038462a41f58e761d3a0a0c01b16dd04262fa87230e4e2bcc3928af50e522bc40848a150af2050451c81450b82155469141418e4e1c8c579872515ea1954113814103ea070c393872315e61ca45788109142a15e469587a90b3a157c55242278e4e1c8c579872915e2042450a85790e4a2bd453d81470cba1554695410983ea00cc09887230e4e2bcc3928af50e522bc438c810915ae12442198577044e28e409d8a7b0cba0b1413f869d04aa2102113c2270b820b240dc863923ae1e72084c1f5006604c4391872515ea1ca45788259002a009445b8127045a10dc04487470e661e740848a7b027628e42e082c9037104263918259004e23ec01288b70e4e2bcc3928af50cba042212cc1f50e461c9c579872515ea14e419c832d04b2197453d813b01ee014a12cc1f5006604c4393872315e61c9457a853f06720ccc12c88b70d2e25dc02984dd059604ec53d827f0e72026455847398246485a34bc1f50bea1c8c3928af50e522bc4022895a84b317d4391872515ea1ca457882590276256a12cc7230a7e0ce41998a7b15620426391853906720cb408480991545095639987a704a90426393872315e6125413f872515ea0b143948af1086e08b409381f5006604c438c853106720c9412c87a70e661d1c3ac87bb010a030c18d8057021204744ee41f5826217d4393872315e61c9457a872915e2150c29f853906720cdc199832d03ea15d42bb857915ae285434b88b70e72049c52c81e1027629ec16280fb12ee2ba41ce818f01a215c447d8a970132300c3188c0095d309fc00a802711f6125404c80c704b248a43ac4a978b6645d252cc7390e461ca457885f50e4a2bd44adca390b8234ea39cc7230e4e2bcc3948af103ea15dc56b8579142a1a5c45b85f50e4a2bd429c8339065a197453d813b1472256c39c46978a860ce419b8025012d07d6391853906720cb40fa86970e7303ec4bb41f58e461c9c579872515ea195439c87290aaa1c9c2ce855f0e462bcc50a82830b461ea409887230e4a2bd41968539067203ec4bb82cb09ba048c29f833314b222dc0fa801515dd07d6394872315e210dc115872515ea1c6419b832502da1e243c587330e6a214c3a487bd105e1b9c043831b0c6e015c0fa821b23892966394872315e208ac3938af30e32150c19c8337012e0054011816d11f61e3424a8737108e1a7234bc7230d2e29ec39c85f50e4a2bd43948af10a860ce419b813b030a28e404b895b116d1ea62aa87290e4e15940ba859c8d2f1c8c3928af50e4e2bcc13f82c50cba04c438c82550f4e1ea439987351082215c34e86970a3e193437147398e461c9457a872715e6195469545f58e721c9439485f10e461c9c5798af50a7e14e419b832d152e196c57685f503b649b42ab84608beb1c8c3938af30e4a2bd432d8aed0bea1ce439485f10b7a2bc438c8337064a04c409d81c5028228542f58cd5050608ac2bc85a924ea32dc5a18d271a661b5c5a2801502da1e2c39a87bd105e0c6c31c81ef085610dc52c8ae9116e01ac10c4b458e7217d439487250be205042f592750e4e1c8c5798af1027628542bc85430a7e0ce419b8333012e2dbc45b8aef80362ac606888fa952f17d439c87250e5217c4391872715e62bc454b813b0282) (ReplayFast.packedGroup 6 0xce42a18337012600940118033144e24341418125092a2a449478b1d164e290c022898d0136148c06382c30ebe2a1c40a8a070f1e04c40b64b278e461c9457a807f0e5206b42e185f11a76334c5428c0095231c94391872716721254019853f0a7201240238a43131a0b1c59385238136135c3ce442f802a1c943918727167201fc19c85430a7e14e419b85230a4210dc21788bf15ea024c01280230092011c0198a27121a290c4c68283058e1e7404d8b268857042c115807f0e4a1c8c38c83390a8614fc298833717aa0e646718b1b152218dc21b842b085e22fc5858af501260f542124a91802a1c94391883110662a4459ac10d12192cc65ff825f04a62a1a548c75d108e2d0c67187250e461c9c59c87190a7e14c414284950d3603143318477152108ae03f87250e4608ac1168a27004a22fa58dc7250e46150c29885f7080210a45854a858e4a1c8c29f8539067a117459347d78a8614c419b83251635116e39287230e4e2ce429f853906660cb412f846b150e197c58e410b8e4a1c8c5738015067214c4192811d13fe0434486845b1a562f540858c2488b71c8c392810d121a2b9c00a87290e4e168c0bf81850e4a1c8c2988325067204744ff8a07150e1f5c22d8c0f02162ee23ebc53f0a6230bc24087d688b71c943918531064a0ce408e89ff04a62fac5d6810b8216116a421cd3b18ea094c60047d78e4e1c943918333064a2cac0598aa7150a09da22dc1210e4a1c8c3938b39092201fc2bb84330e3214fc29c8531050a02a459584870cc61a6c4218847109221144198815101e1f5c3af852906fa031c22d833d164f11ac58e4b1b8852086c3928723161601fc53985fd0e4a1c8c585872914e618a40308bdc95af20543a64ad1845a10dc0424aa3823a042c4ff4a91890e2caa542c5610d0505060a08a2694df0f1c1f98af494830a0c1428a27004e243200fc01f15cd15f639487250afa0422512c07f0e4a1c8c2e08035131928461c283508ee320543b849878e521c9c2b1859c8e771c9c391873a926b16e42a742278a720cb419c80f900fe1c9c3918227126a348a4b7c7290e4a15242a685710ac615a42f68c9f192e18c464d492d917a261c4b780d9125922f645e89d301aa2b324c5cc590c6231424c4c07f0e4a1c8c4c6898712de1acc2df8d4092a30d241f9469781b2318a19fc7290e4a04242f88697067d25168ee8638926b262c2bc893492130e1401648fb80fe1c9c3918ad50af2284245ec0d701a627e23b5c7230ed62542451cca91872320c442c2a503351dae392872314e629b49398a4e8e6b035c6314733854a293a19fc723066e0cb45ce81e1019f033c442803b1145033e01b8039128901fe19687350a720ce4391872900fe03ec4c4407f8e6a1c943918729166e1c9c59a854306720cdc199832d064a1ccc04b80cf117a242403f8109006e2d3c00e801b15c628945d2865d150a0cfc2bec5f10d2e2e7219fc337065a23ec09d921d0b2249b40f2407f8e461c9c3948b35066e0c9419683330e66033c484854306721cd404b88bd00fe1c9459b833f0cb6197458d8a85249e2b8c2be801d169e00d49318a40867f1c8c3948337064a0cb4199833f0e66033c4848b7b0172301a399c7230e520054399847516351d1e62483c517111cce03f87230e5214e42988339064a1ccc08c89fd01aa130c59847338e461c9c3948b350e4a2cdc16584dd0a7e0ce41998b59091a048c142809b018e2a44075407f867e1cd439487250e4614c419c8325023227f45378b3101aa13e45c4810d1212029c033807f01322a143998c630b6a1b1a399c7250e461ca459b86b315a101fe39187270e522cd414284950e4a2cdc16584dd02461cd438c854306720cdc075876b0e661d6440680c70a52005403f874694df1c8c394853f06720ccc5ac87230a621c9429c8a6f098a16d43644a6f8e461ca41928531067e0ce408c89fd0e4a2cdc3938b350e3214fc29c8495050a02a40538b2700ce120c26286630d52214c32e8aa290a70b2c26e86e3250a1a6222fc5550ac2153a19fc7250e461ca459b84dd0e4e2cd438c8a6f0e66214c19f845f0e6a2e1461487230e521cd41968337067e079452081b5181d1fee01d8b9c88bf16f44ad8a0715090cfe537873310a61c943918729166e0b2c26e8727166a1c6429f8539067e16f456b86e6867f0cfc53787330ff61c943918729166e137439a8727166a150c29f853906720ccc5a383f3067a0d2458d865b091a117c04d8b59819a24225a3ca6f0e6611d408488530e4a1c8c3948b37059613743938b350e322c6c32d848d0dce2d1c5ac4b738ab60d525acc7fb0ed613740918977078e117a5a3c7290e46026c0868908867f29bc39988530e4a1c8c3948b370596137439a8727166a1c642a1853915c611d458d865b0dce16f457483f302120cfc66b4ae98ab60d4a537c7250e461ca459b82cb02461cd43938b350a8614fc29c8339066e1d645378a85021a242424a8285018a030c00a809b012e2c6c45e801b003a28945718a07026204ec520803508d6089419e8349021210c49174ad184862b42537c33906661c8c3948727166a1d6453789090a7e0332537c27f0246125404c80c28e6b1c943918729166e1c9c59a8033021a24240928495050a29bc5428735154a2ba25a2c12509ba02644bb47358e52))) (q (q (ReplayFast.packedGroup 6 0x14e423581411639011669381ed192d009e2a18539066e0cb40f083ef067d007e022801f0e4a1c8c3938b39067214fc1998027180e0e5c068890d08ea2c7432f8a87048a2bb45538beb014e27fa022c01f0e4a1c8c19c853f0666009c1cb80d1121a11d458e809b154a2632013c01f0aa614fc29c879a803f007c02b87250e461c9c59c807f0672150c29f8539065a011423a8b1d091a10bc2bb857915ce289c1ce8025004e005411588bf121a049c21b8087050a1d2c419875d018e026c07b898c885f2ffc391872508ea2c7469584571a2510ae1a783530aae0fba022c07f0e4a1c8c3938b39008a2b9c2bb853f0a721d34248410b840a06aa022c7230e4a1c9c59c807f008a15e45138385067214fc29c832d021a119421780f7121a2c7404d898c808b0e145b787250e460ce429f833317fe034448680b91849007e39287230e4e2ce403f83370666011400f810b0856116c5ea85770af22b9c51383850321116e39487270ac60e0c506443394560d12215c10b178a2f8439287230a7e14e42308bd08217007c022810b08560e341c187250e460ce429f853906660cb412f80d108b611ac543890d0866301a215c10b003e011439287230e4e2ce403f853f0a720cdc199832d04be12445438579144e06440c48385004e10ac235890d0867027458e410b803e1c943918727167201fc5738577021610cc248cd2b18e61c943918333065a2cc2219c07f0e4a1c8c57384330e4e2ce4248804506ae15dc1bd87d9102a212400f87290e320ccc19685630b36154c12f845b12162a1a085c7250e462b9c19c8543066e005404a88bf00f2042a230c46108a62c722bec559235d0a0e141816c803f04c402287250e461c9c59c807f0672150c29f8539066e007c45f80950b3a2b9c2bb85a50afa1d362328ae88b3b1c943918727167201fc1c2838d004a15f45458a26803f011439287230e4e2ce403f83390a7e14e4196801f0b3a03ec4c6874d070a0e34235857d163a34ac6038ba5013e15e401a8a87144e04ec521474d8672007c03b853f06660334015459d802a01fc21b822d024e01141ab87250e461c9c59c803301121d3c3a587c51066205c3ed875d0b3a2b9c2bb849106f5167600a80450e4a1c8c3938b3900fe1c6419c853f0a7214c41928385071a11ac58e848d028215f45f08d2b19ae15e422c8a270a52009c4868285154603122bec7250e4614fc29c846b163a050422b8a8519a10506603857d17e9007e02287250e460ce429f853906660344486801f0066042c573814116aa301c00d8a27085e0e0c2358bf5163a15f62298bfc885f1c94391872716720cdc1998af115de063a0a0c7250e4600cc0858ae706720ccc29f80d1121a01dc0228727167201fc29c8aa5131a026c58e846b070610bc0a0410b8e461c9419c83330a7e03444868727167201fc00e874d16f62a145aa401f8e461c9419c83330a7e03444868131008a01fc29c832d01f616744c6809b01322c74543846b0ab6042c01a803714862bd409d8349144e261c00f410b867a1c943918727167201fc1998325169e1d3400d8ae7144e0d245c5857c808b1c9439183390a8614fc29c833706660cb40228095117e042c06880fb121a26342ce809b08ca2c722cecb8316aa01e45d6410b8e4a1c8c19c8531064a042c08e89fe8b130f54027410b8e4a1c8c552898d0066150c19b8339008a025445f8727167201fc29f853106660344486810b067a1d34573839d0aa6167400d8a270b1210bc5d68bf900ba017c58d8a731616004c60184250c322fc454b87a9236d167602287230e4a150c19b8339012a22fc552898d021614fc03f8727167200cc19980d1121a0cf43a68ae7073a154c3948b5316ce2d5402e805f163610bc5398b0b16ee187c2ce474d892a10dc11681270aee0074044837d0e9e1f143ed410b8e461c9419c83330a7e034448685430a720e6c2358ae7163a007404d8b54808b1c943918727167201fc19c853f0a620c9400a80450aee15e45738a270456009c012890d117e04941428495086e042c044874b10661d74062811d13fe02a42408b2a885f1c943918333065a263404d8099163a2a1c1a4825f02760152085c7230e4a01fc3938b39008a15dc5738579144e009445f8027121a150c29f8575073208ac00a83390a720cb4019810b02e61f5c2fb842f01f6263401a8099148604ec543442f806601fc21b87250e461c9c59c890d092a0a140928719018e1d7c40a88350c6a49bc4c68a25006e290c57a813b06922a1c58e865f180d042e019807f0e461c943938b39008a15dc5738579144e009c4868575066e0ccc0c4810b08571c94391872716722bbc578410b8e4a1c8c19c853906660cb407d825f131a026454340458e4a1c8c3938b3902162904085822b08560e5c21787230e4a011445f8127002a2a4440a874d010e022453788370f8a1e444188833108e1c9c59c8719164e289c0138185121a125422d869c94df00cc03f87250e461c642a185390c6e18e458d85bd14de332a593c16100661ca439387250e46150c29c8337065a05ac0b6814b02621f5c2af859d0aa20fcc0f28af50072290a548c7230e4a011445f810b08560e5c217822b002a1c9c59c807f0e321e3c41a86370bee1f5c0a5817f144e0a0c0b54045821610ac1cb822b002a1c9439187271672) (ReplayFast.packedGroup 6 0x2bfc2fd8af88ebf1d7c3b5866b0cd229123b5c7230e4e1d7c033866d14d11cd642788248e5b35240f68ca48e5715dc50d46b796421abc59146b5941a1934358c6491a9d170e35c86b3003d03e635b86b1003d01a63268d2e804f14e42988337065a0c9415c84c7004e01a46638cb1187a12ec07c8cbd0b8615c42b682150e5633122e1ccbd19621c9439185430a6232b421183f70ff62c1c3578b0481f3159c1d140698a7214c4263832d064a0ae4392806901f2343c62482a50b8633f435a8a6f14d91ad66818337064a08540aa856f130e23ea2e1cd03066e0c942b28561042a1cac68540f980d20cb419282b90a9a15243948725066e170c07c85eb0bda0ef491a81ad03321e6440487e5074e0ea43b58a27097608541fb8571188903e62e180690a7214c4263832d064a0ae4394833701f2158c2b8856d042a29b454886f91a7a34bc62f8631054a242a07cc5c300d214e429884c7065a0c9415c8543084603e43fd8723066e0c9432691a90ade085452486b5149d03e6196832505720cdc51282a518aa31141fb80f9131615942b0821518be1cae37c8a6c8b8701a41968325057215342a487290e4a0cdc2e18d410bd617b41de9235035a06643cc88090fca0e9c3b588b70ef5170e0348d4d065a0c9415c8729066e170c0ce879910121f9439585630ae234cc10a863114951cae39487250a8614c4211877b15722adc2df83a68b8701a46a68c630a7214c4263872906720cdc19285c30ac615c469982150c6229ac06c81191355170e6a687270e46150c29f8531066e0c94211877b01f218c469985650ac208546aa8a5f14c619a42438a5a81f31ca439286050f4e2c2441285c50e5901a62b3918d0a7214c426380690ace17dc196832505721ca439285c3033a1e6440487e50e6a12ec52491bd07522b1c565861f077a16fc39540698ad233d42b580131951009e29c8531098e0cb419282b9004e331c6588c3d097601a465e894f114603e455a48a38a8614c4211856d0747193466240f9929e1c8c8e486af160d01a62b39180804f079c1968325057215342a487290e4a009c07c80690bd617b41de9235035a1dac3f288090f32066c51281ed114615bc53840f98a7214c42638d0f1892340c15281ed129e323454587fa80d3009c29c8531098e0cb419282b90e52150c07c8069074622f40f6894f0ff6108c545896f1872242e25d8ac6917b1ca43928d37144e28bc56385c1159520c62a483508ff71c943918ab515761ab455c43a38e5228940ca82a503da315461c85650ae22a2c4c58c4507ee28fa07cc02703ce14e429884c7065a0c9415c81ad00d21fec0cd879910121f941d1876b246a03e21d1c3a30756289c25d81ed187215bc8c143a38e521c9439183a3159a2b1c56585ff0b7e34da3fdc7290e4e1c9451282a503da315461c8c5d0aca15bc3698af313162cca034c02703ce2fa46a681ed19522a2c5768074804f079c1968325057215342a487290e4a1c8c2a1853f066e0ccc2af856b0ace15a431483f5004e01a42f585ed1216075c1de81ad073206243fd8d0f189233f46468c6d054a28223fdca71233501a62b3855f065a0c9415c87270e4a01a46878c4919fa342c67f82a51a0e1b4c3478ad280d314e419683250572159c3918531098e1c9450680690e6a12ec56687478d562b2a39ac64d18bd170e152918281f31c940848aaf0d5a2ab2013c1e70e521c8c31483f5106215342a48725004e17ac2f683bd035a01a48cd8a8680d3159c53840278a720cb419c80f90a62131c19282b90e521c942a1833703c20fbc0138069032a1cd43fd86ad0e8e2b3c55785c319fd1fee3948967158e2ab42e187fa8e8f1c9452086ad155d1cd65d481b31a8101a62a1853907de14c4263872500d228bc5188a2d14821ab468740698a8614e41f7832d067203e429884c700d21d1c53982a51a1d01a65218a330e6a24ea013c5430a720fbc196833901f214c4263832505721c8c0138109131201a445e874694db1c8c00f8a6d0d66293a548c7251a9a28945374a8b8a8614c42b5857108452a1e2b3918c946b06cc51a4a85878a06cc5154a4187421d1c25d8a4094e70e843a382a5148129c68c182a5141929be52486ad149929461b98342948f05cc0a24a43945a1ae451947478e8e3152520cba9078a3502515d1d103351dae1d085390a62131c1d483a7144e1dac4a7c5ff0bfa01fa3b5c7290ed617e4525894f0d721cd2513cc5909763532512cc59054a3532506cd550c8e354a4c6c2b70d91261e37c8d0a9157243444a80651155243602f80611351242e2a685490e521c941f285ea906315342a18531106215a421248bf94a22b6c2fd8ad8916f15c410a48b3934622ca418c7290e460cdc19286290c4615ac10947db8246026c14080c68faf0074112803514f51ea621583ea8f4f18141d3879ba33220a23c8c5090e2d1d7e5238a7114cd1d3e22084e10a8d18de39086368e9b112404944e989d21bc207dc12b01f51d2e0cf92568cbf08e40f045a585961b922cec28b01a112462ab835088eb155c1aa4461865e0c7c22dc5710ad2086a217c529116e044a19fc127006e136c077422b82460b1c01a80ee82830a1424a85290f4e030a068c49d0199007e3928723154a263400f87250e4614fc29c846b163a034404d8b3481a31c94391853f003e)) (q (ReplayFast.packedGroup 6 0x1ad203fc07f03d607cc65e407f9472320a033c72700fe019a113c3ff0802336a0fbc5310a72131402b8325066e086c1998277044e07cc3af40f98a9a1c94391898c81ef11bc690407f8e4e1dec3f0872a804f0fe4681401f8a9a1c943918027131a007a033c77b15be15e4509401f941e03dc2b785710a7e14c423f856b0e46150c00f8be917922f742148be517a203e437c846f1645007e07b8027040a153401381ab01ee15bc2b8853f0a6211fc2b585650296064c124824715da0434412875f116e007c2fd86f9117a1f9467a401f8e461c6400f807f00ce1cec11182eb024a09e40fb87a510661efc3d6831b04ca0b140578a8081ef009c2a687250e46263407b432d865a33e4626432d897212d462440f78e5a15b42b480270e4614fc2988a0f090603dc5f48bb517ba2f945d887c717a103de2b4856d141e089c07b841523d5089e298853f09061c8c6548c39193e329460987c7192503de19683390a7203dc5768a0f0ada158c2b487230bd619bc1138d331a5e15f462842278ad215b4507866f06660c9413b824b0a6214fc24186b7044e355461a876b1a41089e2b68333064a09dc125854d0352158c3d48631044e281a2bec6f91259089e2be81c3027634f437c82268f531ca4392807f165e1abc56346b78ad215b4507866f0a9a281c2be87a88cdf14c429f84831a9a35248bd8c2b1a3211cc35b45eb8ada14c429f8483141e158c2b4872311f617ac6998d2f18a230943e38d128bd715a42b1856d141e152412388fb0a7e14e4232833906660334576866f033e01d41b183530bd61ea4456863110863502456c7290e4e2cb458889071506027457848438e46334c69e8d3b1802117437c8b148f5325bc29f853908ca1ca439288ff0c6201fc37c86ad1816347c6a78457163117ae2a685490e521c942a185390bd6072c3d4466f8ad2158c2b6854911f614c429f848306660c9413b8729066e05240c4890b108618c403f8aa1143e2c7c3378c7e908715242a687290e4a17b442188ad14e9242e485896f98c6348425b8d0e921715242a687290e4a17b447f863100fe1be43568c7f144523fe62a84b91a2922b62a4854d0e521c942f6856d115a30a247dc53f0a7211943938d4922f6349c6018d191a8a115c3478b128e5b009c2e1c54d0e4a1c8c4c685c30e5a33d2451c63116011fee394872522f634dc5828b010b8228f235ac7250e462bf457f86ad15ed170e2988539098a1ad439387230a7e12043438249002632a433687250e461adc2e18ac50d5a2b0a3e3c6f9097211cc591476b84c611cc54c473389760eaa35bc7250e461adc55f43a387461fec67843a38fca1f1a07cc54d095612d41dd8bcc80d31ca4391876b14b5009e391854d0e4a009c36487270a7e14c4034856d04921cca034c7230a9a1c9401386c70d921c9c29f85390a6201142b2856b0ae201a423f824915da119441288b7074603e466f8c1d19da2fe423988a281f315c429f853108fe14e426185650a9a152439487250a861f9407c83ad0bd60d541cc88fb117a18c48c548fb8e4e1c8c03f8b290aee2b8207cc72700ea055407c88bd0bf22a3c3358afa917b1ca43938b250cd62a6a45bc53f0a7211943938d2719d634646018d450fca228e22b868f161d209629f853908ca0ce419980cd0a6211fc6788d1f181630c46a7845708e2279c54980a711fd1fee66f847318391f96237847718451dee394877a8747193c689406997ca193c5e84045a2e232948b886471945009e0138045178201a4663853f0a7232b41d187e5182a32d42388a0f17e630f466084650972115c58647e58d021f921d1c3a3198d1f1e8df8d1e8ef728643f08adc8e5b194466f466d904a304a084c7290e4e1cb207cc7270e4601fc5948579143901163bd8027065a0c9415c804501f215c42b781090f8e1fec15288a30df223ec0ab866c914715bc35847fb8aea15342a487290e4e1c9439185430a7e317c62286f900fe18c462a85eb07a60e64620837323862b923e3c56f22fd042608480f88e5b299c501857914c904262b78a0c81f30cb419282b90ef61c943918337042a1cb43fd80f9117a1dec022872d0ada1fec196832505721f9407c8681004e1ca44ee87c703da042460985fb158220962388c928f8f31646158a0f22d612e42388abe821315d439387230a8614fc03f8ad5021218c42bb87c715560f4c1cc47fb8ada228c65447e58ada1c9c391853f0a621cce24086868e5b0cdc192877b042a01142ba832d0572009c391857300d22fa45ee8825176901a62a685390a62105426283ba808b01142b2856f00d119b6391872715aa14fc29880670cda121c5624045808a15842b687e5192d011619b83250ef6085419682b9004e1c8c45b80450ac61fec396890b193e30e43998ca492171c8c485896f149e1be48c7496f854a004c622490b8e4a1c8c62f82a5117b293c52686ad141e2922396c32d064a0ae4391872d117a327c61c86f9054a04241d68acd0972324a45ec72d03da463a022c7231a4e31440228d2f0e671be439948b7995234cc2b188a3802633d23fdc54d0ff5042603f801f0a9a152439487250bd604242df87c6904b0a945de8be5238e1be4527477b804e20943bd406980d234ca412c54d08321fee50783ba8fcb004c671477b97d2159c3268be48ebf1c9c391875e8ed7) (q (ReplayFast.packedGroup 6 0x207e142815690370dfc1b548198ac60e0c1b5481782c604d240ac1f10331203e2b1880e8bfb0e9c2fe85ca90231cfc18d480f87060db2406c3bd08a20d52405c29709360d92404d1b3033120162a9854e900745f40cc47ff8dee1b223fdc1eb03311fce12681488fd71b442e347e582c205123f0c17302851f6e36885cc8fb31c2c31147d790824a0c37147d58ad607fc0b7815a8f8f0efc1a147c183621f023e2c43d0f891dee3bd836a8f8b08fc92547c3877e11541a347c182d204d23dfc46d07ea0dba3dec7250f311ee6107815a8f6f0b7429847b582be05740f381610f511ec61b887ad87ea0daa3d4c72f03311e96228834e8f4706640b081e702b51e7e12681ad02911e4616781e08f17204c433477b87ea0e9a3bcc38500551dae1e283a68ecf18d43b2ca770d411d8e37b84ab0d9d1d7e21a87d682831c744294125824a05023abc71d250d148e24785228eab123c3ed45a58e3a16923a9c71f12b51d3609189768e071c9c935469d8e3e1a7234dc71f0d3503b609180ec81d7048c07540ef824603ba380c71b0e011bfe38d87028dfb1c6c37e41278e361bfa041c12701051a6638f86988dc31c743704089824e0222042c127010918e63908638818f049406340c3824a030a060c1250181031609280c48dc71c7437146e78e3a1b9a372c71d0dc918d639086348e971f143da47438f8a1e8a3a0c8150fb11cfe40a87788e771edc3b347398f6e1d5a396c7b70e851cae40487648e5320243aa472590121d0238cc8330fe51c5e41987ea8e2b20cc3cf46a3908a1a8a389c8450ffd1c4642287d48deb215440246f390aa1ec2378c86110051bbe41387628d6f209c3a946b5907a207a358c83d0e7d1a9e427881a8d4b213440c46539076194a351c8390ca514a640b85288d4320442944697901e14a2337c80d0a5119b6405852886371f0418d466b8f7e0c6a087c121021d04460908110810f049c04341138242044a321c7230f2113a639284e88c8304bc3a640d1825a034231fc2cf0e9518f60938ad08bd71c8494645c3893e49522cec441249d025e0978096812b04bc04a4093825e024a07ac12b01e903ce09580f2823304a408c457d8e52190a2a1c7290c8114fe394863e8a731ca431e40cb825a032a066c12d019914c639286f488ff1c9c353446f8e461c5a1d1c7270d490d9639386a286731c9c350411b8252046a19bc7230e290cce3918712865b1c8c38843258e4a1bca175c7250de1099639286ee844f04b42ce421d82d60c6c3de8217908a1e2a0fbc6d10d99055e18d8529247e1f0a08ec4ef07d104363dc831a82130c6c3e287c281f315a420f836e81ef022c028407f842e0c8410e40698b5a072c0d44067840a057a022c5f91599009e3188a1e803f007c02b8337064a009c2b485710ada086c022846d00ce01fc034875f00163292034c0270ada15c4199832504ed019e03380270ae20114236801f0ad215b407c81f70d623552033c0270ad201142b68d491a3211cc6154045803e015c013856d0a7e14c402280690906007c2b8856900fe015c19283370436158c113801f00ae15c419283370ad2086c03f872714ce1ca4532856306c6294c2bb9171192d011600f8057004e15c419283370ad2086c2b685630a9a0ce42a1853f0a620ccc0d3804500ce06240e1809300d2120c1fa811c80d30ce49334067804e15b429f85310906011400f8057004e15c419283370ad2086c394872300ce253c53285f914d1019e022801f00ae009c2b88325066e15a410d85631a4e042403280270ad2346400f8057067214e429880f91a9a13149338c59097227b2022c01f00ae009c2b88325066e15a410d856d0a7e14c402280f7090601a403340f7803e015c19b83390a8615c41928569043615340d38563066606240e18093031e0d8c086802a80cf45c464f4045803e015c0138571064a0cdc2b4821b0ada158c29f8531008a120c3948727142e2be457d80690af2349a022c01f00ae15c419283370ad2086c2b685630e460d8c1b28067192e349c69781f314d21be407c8d32804f01142b783a30a6214e42a68543003e015c022856b085214fc2b7847f066e0c9407b821904ca009c1dd87230e4a055c36484c482af007c022856b0a62150c02b84290a7e15bc23f8337064a03dc10c82650aca0bac0ab8aed044e253c45b882485d709240ac42658ade15ac2b287290e4e1c8c57c8aff15f601a46a48d270cd615e45478157142d0476113806100ca224a07bc53f0a6201142b7847f0a86007c02b856b085203e407b8a0f15da47ac01383a31566277c132869715ed03de07c853f0a6201142b7847f0a86007c02b856b085215942a685490e521c9429c84c523d6009c2be846f033e17b43fd82eb023a03dc39c832d11450bae13282eb1a8111be29f853108fe1c94391846f14c6298452e86ad01ed15f62988539098a14fc23f87290e4e1c8c0f3846f01ee0cb45818b01160e19a42fd8d4888df01a41328d4c81ef33d407b8d5485d71ca43928af915fa170451d411d99c634bc2378d12808b14fc2988481003e01142b385c300fe015c1928337043614c42a184290ac20ce408e8227001619b4644422780ae1ca439387230672150c19b8a5b14ca29a453389a70bf2017c69388a9021215dc04a802514a5009e113802719d5099629c8531098a) (ReplayFast.packedGroup 6 0x5742a085330ade15c42434b4d825e04b40b0801b00622d325dec09b013209525dcc37906e62d925dac2ad0d912d1e145815c851f10fc5a34287851e0a1c0ae40198e521f3c05080190689078e1c6836a83bf077c19481e2942715445094a59845a10dc31b4489850a12540628a59010d1216244852d09092ec602e82ef02252eb6144823102a6063a5d4c2850d3120c61ea8830974b127c24b836c89d31a2c342847b08fd07562958537084d073e0ea81cf067507360e681d306750c06180850f0cfe11ba16cc2d909d12e762b8820d00da0bfc0af4b9b882a0eda5c5c36f0c4e18a42d7858a92ef2c944bb857c971319144bb924a970b15c4573836f09320e7a5c1c23515da2c9457347b98ad61ee25bdc5650b3d2dde2b7854e96df1ce43e84b678aca05725acc4f124b52d5621e853896a7057417e8287003d145e0e181a884cb0994298852b09c611bc3674307873e0db208dc3070a2e046a312c56b0c492d3e101833a837710f457681a7037607149254b47846601ac0494b43838607141f94b398b720c1417d81aa966f12942508ae895f316e417e8af896270c145894b3196620eda311c6230c5b18b459ac23524952cce28285470932125c5744b318ab62dcc1dc8351093e141c26f843b0a8d2cbe2dc83b723d62cb61b5836f0e9f14143a74b298c62172a593c1a9034e05140a48b27059a2ca2595c5b3034d2ca617b823106752c9e0a4828f0289060e0c1814694e7070c539828f02911cee39d87e6964b111c2be45ed85b217b2591c17316392c862b5820f02bd2c7e2738546963b051416a814687e305d40a243ed87e214dc1f64b1b8d0a1a2c24d847e8a27144c19b4b1985a2013258ac37506852c4e2898a4c962308142d9856b16072c0c0854b0f83f208fc0ad4b0b82fe056a3a7c4990e9d2c26146847e83930724157c2af03512c1e1e883810a8d2c162b881ab1607056c0d382f505122bf2580c5150a2e18b257fc5b903512bf611b82cf06752bee0ad81590a9a2be617a81aa95eb05bc0dd815b0a9a069a579cc0d16ae2bc6097812d02e600a2577c12f025223f6102806c91a721cc05c864f181121ce0978129025a23f4439805f11a52bb621e8613046a15f2573c57106d517b62a685490be617b4221857c8f8b111c29c46838ace1c1434146258c4a18b43e2815a95cb0efc1d34ae1811603dc02782db24b52b7e2da83b88cef0a3442a847f0cee2b3a56ec67910a92b6e14b922091ff137494191e124721b9407682a5036d09fe13f865d0d31162e28783010cfe0cca254c4a9019916162c5860b0a9e1614306857c8c17174430585428b17176c2c5924a84af48a412b47bd836623fc3de819895b30f941a84ad5834e0bdc0d44ad38abe18ec3134ad180a6013c11c8094959f16a49094a0782fa09b40ae401f803e281a3a7c01f0e9d275600f89d48a8f007c2a3433b803e0cea0dfc57d0a7208d40df81a6959b2aac0764ac5954a27da3f2c0d512d9095612a83448b07160c3f285ca958705cc0ae4ac1882a0eea55dc50305e6498255cc50305e6055a4cdc97313b2034c55649979222266c06b8996956f017c02e88269567022c0154aaf81da18f4555c7370edd2a9e152819c931f263c50280a911b52a9656580d313092a8e25d82a523792a86232834e953320743ee4a97a3321e0a549c79707552a4691e8696951f15d42ae4a8b86e20d12543c3bd00a52a0e35a85ca950327244da80af119d274e35689d294eb0f541db45918052164401547d38dbe055a1afc7d306bd17162e2819894e7070c0a24a718cca1c02537c6630e0129b609d81dc94d746ec1d34a6984a604da533c7cb22fa065a532c1cb07d5298e2d3854e904f209c1d34a61835a04d2393c5ad0a9d007e530801e8e471054527401f803e1c9c3918a631a9e1a148b882731945298e3278d1a94c3191c32591711a3e2bbc6494a5f8b5a072c0d34a5ba50619ba4ddd19f0f3123c647880a91375294e0b9815a949f16ac1ec83b68df715642a74695845a10dc16584dd0246216c41a86e50dce18d431c86950df60c6a526c62108dd292e16d81e09487152c2a6838906da126c2cd4a4184d205f40ae4a3f846a150a51ec07f043208c40ae4a3b800a003c6bb4a3980ea01bc518c233012d289e0028dba944b00140078d78943f09140a145fd8bfa066250ec3f7074d286e289842294330c0c0374a178e5a1f9a47dd283248d08ee2aa8185071a23ec0a2836b04762132509c55f0a9d283e2c087e5835a1f92506c23703c1282608c8074940f0b54117833a940715a41b548618d9e1b24271886093cf2e6c5cc833a93bf3134625833a930f261c0cc49dd88a63c024c6c4a30199262e11d854292b715944ad49898dbe13440ab4987835a05124bbc43d06d525be288848292b705d40ad494fa45a1bfa3e3c3790f8d242e3cb83a8920f107c1b586450c4d23fe0d9804091f715540c2838d0b3d22f61b8846d06d9209e41387e6916f15241b548ad8e6220aa454c397244d1036206881a91471b3436483010c85224e36786c705a614c2430c2d90a612156146836490a7013c11782db03b9213e2a9838306a11dee1b8877a909b10f42a148458c62160a421c17902b521060008e4a907b1cb43e8483b86de0db41fa8371107346741d3483380de08cc10a48278e620662412c38506a5))))) (q (q (q (ReplayFast.packedGroup 6 0x198c2fb846e891b217409583350a8a492c4c086d10d960204094853b0aee25c424686e10dca196c26c897b13360d2490d86cc891b04ac19a8545249626042bb897110ba212c09480810b7e266c24686550dc5123624a85410a6604ac2a2853b06461b7426a8ba912f6198c1a4846f07d20e6420991e6824f1c74095812f110204a449280810a66047c2a28335064634fc0938333125a140c2468575249626041168631129d1236094812b124a140c38e812f1102047c2468981045a10dc084815710961b7434e448d825204ac49285030e3a04bc440811f0a8a0cd42a185f70dfe218c4338869247a042434e82210dba25344098613085a25e2093c71d025604bc44080810252047c2a28663091a15d434d883f1096217c0848225044208b449f894d1302262c30885f7024e24b2246c663010234fc38e812b025e22042a08129023e151429d8335249634c44c0822d0aee16fc08489711336212c246921912f5099e36888d50a820cc413386cb08fe0204095812f110212b45bf801d003625c42cc8930895b04bc09689ef0b3200a223cc03100362dfa133c6d10a660c8c133846f06660a7e2d786cc84cf0b0438e812902562494173812f11022354040811f0a8a0cd4331867512b2029c13c8c330e0a150c4c0822d021a1eac13340818a6604ac195853b06461aa4192874706660a7c33a867301021b5c46a847901a62a944bf84ad12b111e6094853b06561aa419289f7137227b405784788daf04a429d832b0d520c944e58acb157e2a24256c0b308f3309c3698c2c81031aa429983230666198c19b853b06560c94094811f025a12b425c84b3062213f43f2871d0102035436c8a811392122c34b871308f1020638e8129025e047c095891910fa255c4b280a704f20bb42458479184e20043fe86db0ec20434336808101890c46094812b0dad0a7e3a3853b06561aa4192812902560a7c18886d781b2035c359892a86231aa429983230666198c19b812f025631f418886d70db2035443e8437085a25a430789608daf13f424a82850a760cac35483250fca1c7425984ad025e047c0958545066a2a4440985751092492c34c86d702ae231406a887d045a25a2462c12f0252222c11689cc862314ec19586a9064a1f9427e853306460cdc2fb83330cc623141884c7d825204ac4e780d512d51f96094812b0fc92316097812b0db20354177887d129210dc30889688db304bc094888b086e10b44e6860f138913f6094812b025a231406a88ce86230c3c1868311096612b4094811f0256151419a84951522204c2ba8849106a492c34c86d30c6a273406a8968853f1aa429983230e8e0cdc2fb83330cc614ec1958325025e04a408f8545066a04b427e924b18ea0a7c4e588b1159623dc5648ac70e3a0b2c1428495045a10dc36c81f50ec2042408180ff128f18f407080c2853f04bc094811f053e0a8c46a80d313ea27dc44a894713e531d6097811f025604b44b38985130622044648981053e0a8c4a3c71d050a1254116843702121b6642588370d321b4c31a44fd8d5214cc19187470666198c19b853b06560c94094812b0aea31d414f82a30db213f4423c98301a627d227ec8d50cc604bc08f812b0e3e0a1424a869b107e211c42587ab14ee042463e8a9118fe034c28084fd020222044bc897f04ce0884310867f128d31fe2fb812f0252225452c822113e618444d44c7d8bee04bc0948c7d01a6225452c842d13e6183c4f04c7d8bee04bc095888114b210b44c0860f12f11b6629d832b0d520c94094812b18f2261436a86d91a7131e606984dd13ed2356094812b025a235406988c895231c7c142849515221a6a63ac5f7025e04a408f812b025a272c4588acb12ce23dc564871d09ba0a1424a869b108e212453b8a59158e183c55a8501085a204a639c545066a16549254747825204ac3a3892c98db021c39b866a8e8f14ec19586a9064a318c62f87469023029c13c88110225318e094812b0d721abc5624c5f825204ac35687e58fca274262ecc47170e0f146294c5984e615ac382868502ba0a5c2b582730e0a1a148f4849b08fe16bc2c7854e98ab0f5453a83b9173627541a84c5182ba00bc2d0828b09513136182861d043615bc2374c49845e079261ecc3d1df211548294c458a2a046418e831f05fe0be4620c25f049530f622984571de930e66cc864b1b3530d615581a8986306bc09a430798320c1a617c20502b518160f88604891b123432d86989857144408c4c298b720eda612c29308fd308e1e983b8983f16cc10581aa983b2e843a78a0298330db421d836e982b16a43674c138d4e1df2607c38506d907ee10481fb0675302e1ea83b4912716d44494781835e469c09c86b78d6e1e02604c5611009301e2b183830aa6167a601c5450a760fa45ea4bd9842a01b254fc27311452a6e3828bd893e3192c5ef49ef825e04b40154903825204b454d89ef014e240a482c129025a2a7c4f880a712093006195833503ba2f825ffc5450a7620142a7855107e52ff6097812900dd2fe6097812d00512fd6097812917e710540374bf197ce19245ef4beb8da6316a5f4c16315192f76097812902562f740274be598860dd45ad4be1825e04ac0264bdd875a01ba5eac12f0256013a5e8ccab06ea2d825e6c12f025201b25e4c75b15612f1616586e29783) (ReplayFast.packedGroup 6 0x13f40408545066a04b42a1924b0bee15d43c586ff0fca1b2c431886710d2134469f923d0d2231f4639859308f224ba348c12f025621f408f8285092a1a7440986df085a04244b082210c262522217c127025e04ac08680d510fa13e40408541066204a408f8545066a10bc4b48543054e183c3c5894912c201cc4b687e5044201742168bd717ce1c743828be306ca2f7c63e86910d261f4a217c12b021a035427e80810a820cc4217883f128e31f433a8957014e30cc3828364928f04bc09580d510fa252421b872109f213f408f849512da19b43b980a5176120fe08680d50256049c299832b0a760c8c41f442f824e043406a853302560cac29d8323085e20fe23783370cc620fc63e8947021a13f424a8285025e04ac06a887d086e08b4390812709f2047c195853b066a2a440ab8579125e14c43f286cd24d20b142db8a6d12a520fe097812b01aa21f421b822d0e4213e427e811f065614ec33a867312ae25940538279184e122c2988c2d13121f92217c12f0256035443e84370e4213e427e811f0bee18844b0805f12da20fc63e86750ce6255c4b280a7091610ba41fc495107d25b6095832b0a76251e268853112d920fe097812b10fa10dc11687210a82047c2a288130cda14a441a87f103ea18dc20380870aea15dc1ab8015073a2572093c12f0256043406a887d09fa04a418782f3020603fc17782ed125a25244ab82a70cea25a463e8437002e1222086c129025604344e58947158e049c17982ef125a0a9c5244127825604344b381291396151419a8947158e150c3c58aa5059613742fb812d11ee049c5648495050a20fc09788b10102047c4c1892d0a061bfc4338869102604242168221156a184c52449838a8a0cd42a1812f116204a44e5811f054e183c5248ab50442140421681568faf1f5c34e4947825a043447b8127159220fc0958967025e22c409489cb023e0cac29d81251305041e0838437045a055c18d80e501d22b5c50a863d01fa030a083c22d020d04961168495050a0b2c0928107820e0414080831b15ae28544a341258596137421b822d092a0a140ab8529020603fc0fa863d01c20492093c83f021a04b447b812b12ce04bc4588129139602042a08331023e0cac29d8127050209e45058a8918e619d4563892d086e14c41b28adb154a198c55484dd09262aea41fc10d0252272c095832b0a761c744c14127821a26c44c28127025a23dc0958967025e22c409489cb01021504198811f065614ec19a831b248e2ac456b88012506085c554883f1416006c298847f154a15d42c984dd0b4a05b45638131086e17040448a2f0066079241fc10d13622614093883e936304a44e5812b05e60bb4496867515112616095810d12ce04a44e5832b0a760b2c4c1c531154920fe09688f70256259c09788b10a82047c18d880115b62aa2400ca1515ae124c3894127825e22c4114822d141631cc563410d810204bc094811f0256235409380d3057e2254086851b0a4a122c249849513da275c4fa86dd0ce624b43d787fd021208a411689950e8e27ca3fec54102520a0456d89948f5f150419888690f1b1c0433183648ce71504198867306c91b76094812b05c60ba44dc86db8cea24b2086c129024e034c0978895057e23540408331023e04ac195810d132a006c11482810db624b43d789f30e4210dc24682e3137219d44fa85790dba29ec04480990e9226c410b87e905051b761408229003604a4095832b066a00cc01a80e1132e031c0f2875d02621e34141448d850208a400d831b091a2b5c36e47af825e04a444a811f0a8a0cd42a1860f054e278403989a9085a24341728b3f18d91b6e46a8281025e04a406988950452006c15f811f0a8a0cd438d82e9091a042418d80e110d22b5c044851d086e1bfc4f985f70a850436094812701a604bc44a88d50102047c095832b0a761b6c086830d04f20a144dc89f518e627cc21b8675125a1eac331867913da13ec3808867102614c463c47ab8a82215233ac5410cea2152086c12701a604a4040812b021a0b9417182e9135226e449681530f1627dc30586170f5614cc19186cd06651eae09486630cea27d432a81408c1714cc19a83230c151e2e195853b0a61182e19b821509ff16dc36642a78a8a0cd43088542821b049c06986db025e04a444a8081023e04ac19585450a760cd40868225044208b44cb89a913e6182c2a187470bee184c30889d713c224b4367843509fe0c9437f8c790f15043609380d30db604bc0948895057e23542a0811f15620c6c3ad8ad70e26275c0868adb13e9043609380d3025223540978895023e1b6c15f8ab10eb60c6c56b871313ae1d1c4f9810d0f5e042442e832b0a7614c409382bf01a60204094812b06560cd463c89f70b4a1b8c32e85c11362265c09d81dd03260a9a3a3c545066a165c9254713803a10d4370c0c70dbb038404446db82521c8438f89f318e627d236bc5b50a9d049e095832b0a76049c2988984891b006c1148bc9018d099e00a839c824f04a4095892505ce04bc44088d50a8a1b44160826713060a1424a81270d9612342ba86d7044a0884116893f129a2604308898a8daf1254142871d023e042442586550d3912363688285092a049c365871d025604bc4408533023e151419a83232496260411684370212212c246869b23be)) (q (ReplayFast.packedGroup 6 0x24a2256c12b025204b4460848b092a248c339892888f3043409380d9025204ac06b853b065614c449580810d96195c6a84283821a04ac0948533065614ec19184f7096212bc496874d0256043409380d701b204a4195853b05060b04217c53112550a0e093810d01b2035c094812b09ee24b427a891f0c42244c172861b0c2a17dc09688c109e6248c3398929050a04bc43c8217124e10dc1168081023e477c2bb891b06c21a4c2c58cf302be004c6534217821a049c06b80d9025204ac2a283350a86085c27b84f5125a183c48f4217821a049c06c80d7085e085c094812b0a8a0cd42a1924b0f1624ac16084d10e3a15d40978879025a230404085410662047c409869710b61e3c38886e30506246c00e837d067a11e44948c7306ca00c45bf87050d9511e6094812b0a8214ec32d846b12410a0e094812b0a8a0cd4925878b125615d40978879025a2304198832b095a1d1c494890f0cba006c11482830fd22452217c129025a04ac4608493092a246c2568928842f049c094810d01b2035c0958545066a150c3c5892b05821c742fb812f10f204b44608081023e14742168435123e246c23c8613095a24b4489892905d20884142894e824f0434040812f0252047c095832b0a8a14ec19a84fd024e2464445842f042e31f414286610a3a10dc21689cd138a150c23c86130a6217dc49689a10fca0bc411082cb129d198608684fd042e31f424a8285085e04a409581271232134c097888b0102047c2a283350cc224b427b88130a52219c0fa87610d2a150c2fb86ff061e1c4c37089c100361d1c4c84695821a13f410b8c7d092a047c094812b024e2464269842f0cc224b427b881310b62124433828501020cac29d86990d2a17dc34886ff0dfa0c94185868f0dc61f9234cc6650d351a56094812f024e222c08684fd0256246410b8c7d092a10bc269811f0cc224b427b89cd10260204195853b0a6204a4095892d0fca1b2c34a86311a95198608684fd042e31f424a8285085e04a409581271232134c299811f065614ec19187d310262124330846f0cc61a6429886550fc91986217810d09fa085c63e8495025204ac093891909a6047c3e985290ec207d44098849050a04bc4458545066a218c4e2866124960a9c2ba878b13421a743f2822100c2196c3898085138e1b7c4e046618252049c43189c50bee10bc08684fd042e31f424a812b1232134c08f87d30a521d840fa866d0fe2204c41a8285025e222c2a083310a8a0cd44e688c50cc218dc38986e10af2270400a899103220e7c1ce855b06ae15a420380611342185c2a748638bee10bc08684fd042e31f424a81290256049c48c84d3023e1f4c294876103ea204c41a8285025e222c2a083310a8a0cd423c86150c36273446286610c6e1c4c2bc89c113221b843ebc015032247b41cf46e18ec207d437047d3821a085c63e81290256049c040832b0a760cd425884af09ea271423c89cd0fa61f5c30a86210c361a4c1928d3f1a621f942e081ab0af2265c2a78991027a077241fc12906c2104c4e0857719f51a4e195853b0d251f5e299832b0a760c8c3a6c3370e9a33da3e9c1270252043427a89c508f2231427989c909fa085c63e8495050a04bc445812b123214cc19585450a760c8c2ba866108de0cdc331869b109220044e0836114361d362da86938a621b32330c575024e231409489cd021a13f410b8c7d092a0a14095891909a604bc44580810bee157c3c58a590fca20d441682cb15ae4a0c3eb85a50cb619742df85c1138e26bc4e18661132d11e62a283350c1e150a10bc42f0252049c086812b0d26085c23c84f309ee2724339892c885f04a4093832b0a761c7421742178252049c095810d09fa02042a08331091e122c24989c713922704339892d0dbe11fc25688c5025227343398693025e222c2998545066a0c8c09685750b32264400d828101121d2456b8217106a05ac31b814b0bee17ec2fc89a1138a08541b084230b721b3c0148b7e8dbf04a4097888b025624642a2853b006600dc4a889c2895b151419a84ac8d2704a4097888b0a8a0cd421b8435139a2704256c593249511e608681290256049c48c84d3025e222c27e811f0a8a0cd4409866f0a52216c3c791e103ea1d8423c89cd249631cc2c98991138208a4140871288f30434094812b024e2464269812f111613f4040854106620cac2a2853b0c5e08b423c853108fe0d943f285750ac216942df85c11386265c25689c70cc226bc13e8b450e2600cc4a889c08cc304a4097888b06620cac33080330112006c12f813b1321198619585450a760cd40f283f30aaa04ec1a4859e895b04a4097888b025624641958335013619843a689af00660794098813b1322006c140816c88f304a40958919065614ec5e2842f8a622742093c32b0a7614c4349812f0256043406a887d08f225a421b822d025210bc496871b024e13e427e8081023e1f9436584d11a7e352c3188d31095a31f4142849502ae204c36f88490d3912b6097812b10fa12b45bf801d003625742cc892e8d2704bc095810d01aa21f423c8969086e08b4094842f125a1c6c09384f909fa02042a08331023e0cac29d85f70dfe21944338a770c6e15d434883250fca1344409849508fe31f2348c5af0d9d11e6094812b085e24b438d8127025e043406a887d09f2) (q (ReplayFast.packedGroup 6 0xcc08680eb024d0a7e095812f0b1215042a2812d17ea2acc01481850731049e61b8c3b02560cd41918bb3042601748e089490f26134c40e85cd0b960b2c116843701da2aac04440bf817e02046298217187604342a2853b17c20fcc153812704fe066c3c9881d025a0a7c47142a7987609fc13e81990f26207409688e9053f0a7c00b8b5a853f04bc0968bfd005610642e5839718ae18c4627427f80b22eca093c10d09f20b9c1d0808118a6085c61d8127176604443ba86f503ee473413ec12f025209f20fbc4d10d6612f2093c081042e30ec0868c5300ba06643c9881d0b9a03ae35980eb0b6a3182075c1f718c102fe040812b042e30ec0868c5306560cd40968bd503c224ec4728a33145a134c27c82e7057e02fc6238adf065614ec1928c610d6628da05fcb41023e2adc08887750eee1dcc8f0873701d609fc21681270cda066405f8793010e207411685ca84ff0e9c41387dd044220742e58017086e021a10bc53b01020cac2988c5b09fe1924630410d8a760cac298810c832b0fe40f58826821b043415382bf04fe085c094808118a604bc14f8c570d9a16d42db8c471876065421785bf091e12b65d98bfd07ea09f4413448f87fe07c4413442f8a6604bc094832b0a8a0cd44fb8899133a134c0f08033155e015c1ff842713c9065615f812f02520cd419185c1032a06cc4fb8899135a134c557805704310a7e14f827e854f0cac29d853104fe0a7c08681291396134c097888b054e09fc10b808118a6151429d8c570d2616d42db86bd188e30ec4e882cb0b7e17044e1919b07de0ffc0198aae854f09fc3c586ca85070a0c35986af13f10a0e4e989ca84ff02046308c5317d604a40408c610a760cac19289f70d762742093c1e7025e04a41fa8126842f0204094812f0656151429d8335042e0c94630827f0a860a0c4fb89d111321ae44ff82a70c1e163409389ac8507085c0408c6117d6314a13fc9cd13e61acc4fd4217821a04a40408c5304fe10bc37b821703ce0a9c4f1862118ae123c36886070d9a20a441585b50b6e46643988c47187617141d34217885e09fc094832b0a7612b410b82830b1b04a4307878b13c912b6217827f021a02040948533025e151419a854313c6123c36886cd0b6a01b4213448f98a6315c094812f0a8a0cd42a188970dee04ac3008823103a171c2e483bd006e06b402a8b86885f09fc04086cf0d9616d43688c4718a604bc095842f077a11e60278c5c885f0e9c8e587dc84ff02040948545066a0c8c1fa827f085e1a44367854318ae16dc4fe85ff13562ff410c442f87ea04bc094842f054e01cc5d9878b113201844d6412780e6049a217c53b065604a4141c53113f509fe1fa80810da2085c62b86cd0b6a0a0c62342178da20a7a086c081025204ac0978545066a24644928879021a249c2a1878b12561acc63086cb054e183c10b410d825204ac49289190102314c0868c570f1624ac35985bf0b82318436685b50b6e311c61d827f07ea0a0e1ff8bfd176509fe299812f025204ac2a2891f104e109c13ec1e700d904360958129021a1e2c4954217922601cc48f812780c22eca086c1290256249448c80810da21acc14f8c6081031504198812f0252047c095832b0a7604b4040810d024e036406b88c110f2085c4938721045a10dc141827d0bee09fc496869105d20c9437f892b10ca217c2688a770cda18dc24a857508fe24a213fc27d0bee0a0c095810d024e0364097812901ae21e410b8927086e1c8408f832b0a7612b413f8a59106a10bc409427f821a049c06c80d7095a09f4141812b025e04a443c8217124e10dc1168721025a230404085410662047c195853b066a15d423c86630e0a0c9469f892b09a20b042e086971026265c91e847f12520a142bc827f0636243c48a82e30276245c139818888f315d423c84ad025604bc0948879086e08b4390812d118215042998331065614ec1918333074616bc49482850aee15e448d890f0b1a123c330842f89a210ba330c4ad025604bc0948879086e08b4390811f0d421cdc00480868b1b15041988545066a1f5a247c12b025e04a443c812d1182047c2a2853b018a1d743ad87370d2e022426784cd006624744a8892088f304ac097812910f215a42b5861d0c36244c039891f00c22f1c0098bba84fb123c2a682830256043409380d9025e04a406b8879042e249c21b822d0e4204b446080810a820cc4195853b0a6209f449586cd125a13441608d3f1a960ba431884791a6212542b083651251123e141812b021a049c06c812f0252035c43c8217124e10dc1168721025a2304040832b0a8a14ec298892b09a20b0413e892d0d960ba469f8d4b0b7e17e4318891d123e34c423c848f09261254490891b12520d242c683e9075e153a23cc129025a04ac4608541023e19b40ab885f04f20a1438089171252198c42a427d8256043409380d90252035c13e89150a760cac298892b05821344141812f10f2085c4938437045a1c8409688c1010214cc08f8545066a0c8c19b84ad0d9a19bc35085b50b6e4a0c39b86e50b7e170448e899707de0774019813b0112006c487427d824e04a408680d901ae04ac29d832b0a6224ac16084d1050604bc43c8217124e10dc1168721025a2304299811f064609f423c846f0cc612b434b8157247a0b8c13f89170cea) (ReplayFast.packedGroup 6 0x2b1c3818593141600c400d8b7881df04b447b8285085e09e4192828114160c5c040854106620cac29d87030cee2b1c17580ef08f1030e09688f701021504195853b067e2b2c17580c304f20a141928677085d030e29d812d11ee1504161812f11620c4c517822501c604b447b81f7023e030c292851f092a08ac217877113620c6a061c081065614ec19f8acb05d616a409788b1062628bc01a8225025a23dc0fb8541025204ac2a2875f1552030c29084db09ae29ec4cd8abd002a006c1a48a0b249a0e7a061c12f116204b447b8313145e1d7c5548035044a038c09489cb03ee150408f822b0f3a1db43b8801b0eb6282c0618adb01fe10bc38f831a867f12f4217865b157a197453c812d11ee0a1419f812f11620c4c5178035044a038c0fb80810b7a1504198832b0a76097c2358131069206e455488010f4112f609788b1062628bc11280ef158e1c74071812d11ee07dc2a08331023e11fc4d887030b26282c554828110020c6a19fc12f11620c4c517822501de2b1c01a812d11ee1504198812b155a015419f842f08fe1c0c2c98b4d14150cfe09788b108620c4c5178035044a1504198832b0a76197432d8a79157a097c2358131067a48c2189c12f11621504198832b01ce11e41658229045a282c5638703085e19749318a788597039c23c84dd025e22c409489cb010216f4299854501de2b1c2f08aad086200dc16587370e2e02141e4805700ba017c1d08a49156a184c21342cb825e22c404080e708f203bc56385e1155a038c09688f70a8214ec3b7833f0587026c2328abc81df137438e80e3025e22c409688f70252272c0fb80810b7a1504198811f0256049421b842f08fe26c42ba85eb106a20dc53b8ad7021212f413c8a0b064a2b6c33a8aa9125a124c28186a081cf038c09788b1025a23dc04085df0bd22b1c556803709b6039c3b780ef01362af429d854108c9039e09788b1086e08b404085bd0a66151439b871714ee18f41e4863500ae0ffc1d085f7084e2ad2071c1f701020c4c18a82c701ce0b0c07182cb145e29e456585df158e170409788b1086e04b447b80810b7a15040448a7b15ae125441a842f0c7215d461245c1945e02042ea8a79025e22c409688f706620cd400a801b003a282c554813b249a06422dfc22d086e25122c6c12b025e22044b381f701020894116893f0bbe12b2289c4370eca17aa256c1290256260406989f2804304a409581f70a660c8c199892d0a820cc41d188d5010204bc096863b0b2a164c0188513095a006c01088b48a2704a4095893101a6265225ec01b050202240738108895b2dfc5be86f916e910be0fb842f159111e60fb812902562b12217c1290256211a192c1f7025204ac54489b501aa255a154c39900550a9e04085a90d9a1b3c299832304fe15bc14fc56b08dd09fe2d4926484fb16a450942178abe20120fbcc5b06620cac19a83230c96277a0cbc12f0252278445c805d14b9049e509847e82230cc4195827304961bec12f410f866a0c8c109856b043104362a28335064618342be8565042903b6116863481d708b421b8766819f125440f40bf8b560f641dc40818256033c0978081035a0132040c0cf01020ef45ea408181d60204630853b06560c9405f80810256314c2a0812f0a7604b462d86d3110621dc5f68465013622ea075c0eb0b6a1a4a075c0eb042e020461d8c4707521f9c398819901da315c2d7869281db079c0978129091e01b45d940eb817e0204075812f025621f4096886f0a8214ec5f6809b08ca22ba075c10d0d52033c01980bf010204ac097812d05ce03ac0cb886a81d7043427c86a9019e00cc05f8081021e03ac26982bf01da12f4378876881d70b9c27c86a9024e03ac097812b065614ec088410f817e07dc093810e822313440884127825e04ac195853b058204462988882821f07dc08684f9021a0b9c3548081021e1dd437982a8821f02fc040812b042e30ec08685410a6604bc088810f091e02a462b812710fd07de08682e70d52033c0198081032f134c15f87b301d9049e34887050905033e05f8081042e30ec629812f0656151429d8335170e07840d980cf07de317444e40cf8256020405f8217066a0cac0f08c5318762e1c0d9812f1136227c06786a910f60afc269810d09f20b9c1d080eb897a201c3a582a8819f04bc195853b064a318435988a0817f020410b80bf01d6311c1de832b0a760c8c1dc83b50b6a16c41928c610a262f5461d8c53025e04ac1958335170e078401b81b3019e24fc356894281d70ef4097812b074211e205fc12b0102314c10b8c3b025e02fc0d681b3009a2e1a05fc0810252085c61d810d025e02fc6238ab7095902fe095808118a6085c61d810d025e0cac19a80bf03c200cc2c48c3f01d62d6c09384f904fe0e8402b827d17ea310c58a87cb22fa1ad40cb85cd0b9607dc31e81f5100d049e040812b01d62d6c629812f042e0cd419580bf03c2162461f8033021a15042a2805917662fd46218be507362c544b887cb0d6a17342e584dd155e0afc55440eb825602046298217066a0cac05f81e10066077461d810d064600545788c37053e2ecc109805d0ff61e4c40e85cd0b9608b421b808901d6253452482c109ba2b32075c08118a6085c61d8335065602fc0f081dd15e230dc14f8bb30ff61e4c40e85cd002a)))) (q (q (ReplayFast.packedGroup 6 0x12b449685a90bb2033e338854e810b04b40958021119209e44ac867501d1005e069812b0042259c0fb8129124a0b9c0978881019e14640718085125a041c00b80870e8a044c42f8a6e802f04b409588c9025e005c4404113825600844b3847905821c74094892505ce04b446485410662047c56b831b050a04361b2842e820f02143658129025607dc06780e30042249407e8c32810b04ac09481f708f2033c26c899b0042249409788810a660c8c0428979020e01744a686210c160a9c19b4107804204ac042897908f2033c26a897b025207dc26c899b0a32259c160871d01a62494173812d119204bc440811f1022256433a842f050a19ac18d87370e7e021c0898015003a02a44b8897f06c2170a042c12b004211e406784d512f604a40fb84d9133614644b382c10e3a034c49282e7025a23240978881023e017c40889590cea10bc142866b0e6e1c640438085002a007401989710b3a170c1d083570809038e23c812902560084492812f1102259c0fb853306461aa415286af0daa030c4968979066e017c5ef8cbf041601ca067c12b0042259c23c82c10e3a034c094892505ce04b4464812f110207dc08f80e30d5e24b4061897900be140440880cf12b219d421740c38d5214cc1918129025607dc23c802112ce1abc49683330cc60cdc2fb80810a820cc40618615024e31d2071c12b0042259c160871d02522494173812d119207dc04085bd0a820cc408f86e510a2217442f810904f20a144ac842f0cea24b4281878c81a704ac010896702522494173812d119204bc44081f7010216f42a0811f0a4e14842188437085a266c25689790bc2177423c926901861b9442e8109050209e4142893112b210bc2ca8b08818707dc299812902560c8c35486af010724b43078336804307dc04085bd025e04a406188d501a62254071810700420c3415186dd085e1254086847918f2169442b88590eb61cdc09280c7018a03840048082824b07dc06180d3025204bc44a88d501c6041c010830d010216f4151810d18f211e42d2885b1002275c42c8a7705ca26a417189b9002a006c4ca8bad0aea165c2f584ac821b07dc06188d501a6038c08380210dba10bc24a812902560ba449682e513520b8c4dc82a1025e225415f80810b7a14cc08f8545021a12b421b8125132e17a42f289d9006e136c115883515ae1fb4409808507920ff402b83a113c21884213422b825e04a444a84370a660cd4191863901da15e42fb899503730cdc23781530cfa485410a4125886e00d40db87a124722b5c41680890c72005400d8575175a2652086c129025e2254299812b0a8a0cd419185dd0bb218442ef89d900aa15f419b846f006e158490a8b90820f04bc09481f70186034c44a808102561c8438e84ad13ee17742ef89d900aa00dc59e40e3825e04a40fb80c301a62254040853302560c8c1128221045a265c4d484ad0ba2177c07180ef8c221b3419b40e3825e04a40fb80c301a6225411684ad010204ac11289970bc2276401b85df08f2176c2e8822113521b2c1418ba700d204342a74021825207dc06180d3057e235408f812b065614ec010851b0916125424989ed085e275c33987fd125a04243d786a905d6318a010c12903ee030c06988d5010216f409580e304f20a144dc842f0cea24b4074847918f21b2c63185a510b6214442f802109f627b433c87aa804304bc09481f70186034c44a811f102610dc38084ad0cc60082074c081065614ec072cc1505d5038e097812903ee030c0698895057e235404085bd0a82047c09585450cd60424923831b0e2a1c5c53b885d23c2285440089d701d2123407180ef02ae31e426d80e509ae266c06389e90bba00541a484ad073e15d42df40ef83ee030c0698129132a275c0978895057e02042de8545066a14640778635095a165c2be810708f21b94141860f0c2224344f04107825e04a40fb80c301a6225415f88d5010216f409585df0bba265c4ec8035037208ac5de83ca81df146402b812903ee030c069812f112a02042de85330256151419185f7080627842138429074216ac1b0836313da13ec49683370d9a09fc4ec80370791038e08f80c3057e491c074810910ba19ac53b8737025e04a40fb80d3112a02042de853302560c8c07180850a3200d401b8997133617a42f08479095a1b9407686a9050617dc19b40e9825e04a40fb80c301a6225415f80810b7a04ac2188437133612b42ee85e108f2265c01a88fe81c719ac0ab873701d20212061c12d11ee0b0c21784950e3e03bc071812f116204a44e581f70102047c195853b01862b1c092822d086e041c565810301fe0bbc17682eb0912292419285a9002a006c00e8a0b155249345d640c38252272c0fb80810a6604ac2a283350646030c17982ef125a2924308857d066e039e2378561159d030e09688f7058610bc24a871f01de030c071812f116202042de811f0256151419a83130aea15f40738109059621745178035174601542ee847909ba1b9a073c12d11ee0b0c21784950e3e030c071812f116204a44e581f7010216f408f812b044a08845178a4901ce17843088479155a24b426e86e70862140c52d43138e3e16f43ab869d1596212c2ef8109044a28ba161c0ef0186038c09788b1025a23dc0fb80810b7a1504198811f13622d2423f85750b7e) (ReplayFast.packedGroup 6 0x4ac29d888b123200cc4c8801b00f624b406380c3086210dc4e189cd0bc217744cb86cb058e00d45d3852307ca11ac4e3407b825200cc4c8812f1116008400b81f7010214cc191807b086210dc36c89c3139a0cdc2e785dd0d9901ee27e8129025e222c00d8229025624642698285092a1c7c2de8533023e0cac29d83230dc2217441b8529096613d42d289c50fca0bac03089cd010a183c07340618af217aa019c129025e222c0fb80810256151419a8033118a08941108997134217844e18431018e01ec308857c8067005c094812b1232134c097888b004207dc27e8285092a1c7c04085bd023e00cc49684f700c2270406080c3018e10c421b842d138627344e285e10bba2bb44cb87e513420b1c37282f111f5031e0fb8017025204ac49680c309ee2464269802109fa125438f80810b7a047c195853b1026216c2d280e50fc9030e195853b0d520bac62f40c1825204bc445811f0aea165c0604061803a10d437085288067005c094812b1232134c097888b004207dc27e8285092a1c7c04085bd023e00cc030857500f6030628989cc80f714cc191807a80c304a40958919025e222c2a0811f0a8a0cd406089cd0afa02142fb86d90c222714336852913421fc40fa87610dc201842038713002a0d5c1ce89c0818316f42998331023e0cd4191843701d614a42fb86e108de0cdc00a85a9031e06442b786fa806704a40fb801709fa008404085bd0a660c8c28e84b1095e13d427989c5139200cc04289cd018211bc19b8cf70cf616a407186cc818304a40958919025e222c14284950a8215142fb883f01da20d441b88010dc2099c4e040858a8a0cd4307857c806704a428e85bd0a660c8c2ba80330c72273403dc63b0b0e2b3c19b40338aea04a4259812b1232134c27e8285092a16f4299832b0a760c8c416882f250648f42d2869b0fca198c175827d08dd008600b81f7010216f42a08331025e04a408f812b025a008406a84d301ae222c46789cf00662b6c23f8703138215d403d89cd118a124c39085eb106a2004409827909ee1b6c1924033802e07dc01080d50252035c4c881f7002e008406b812d02520354467812f1116006c11489cf010216f42a0833102560d9423f856100f602140448033006a00dc4cb89c30bae2ffa042c129025e222c198854108fe01ec2ba812d119e006c114853b0e922b5c3ad8711106a1d5431c89c7139a164c4e084930c6501ee21b8435139a164c4e04021802e07dc04085bd0a820cc4097812b00f611fc010808509fa21f406080c3086e10d44b4859312b9030e097812b10fa24bc00d82290186021a060c12f025621f4497801b04520a0409489190662150423f85750b7a047c19580fd0206031c4b487210bd616fc41a8837142a18ac060816d0262094412f8952818f04bc096859300622d5a061c12f025621f4497801b045204a448c84f90662150423f8575023e14ec096874915ae07d438888350c7225a42c9803112ba2cec249837d0a520cf4266846b12c502161988541002e11fc2ba81f7010204bc094812b065604b406c88791182243c14082290036021449385930c7600c448d8b7516f2124c21a80c30f1e05b40b5813101d2021c3a4875b018e094c12f891481d3052c094812b066a0c8c02b81f30436244a061c12b025e04a443c8435025a230424985330a8a2b5c3a0808706f6015c1ab84010852247a042c129025a04ac0fb801701b223040978879003608a414080810b7a10dc2f58835106e2b5c3158087001605aa010c1f7002e01ec198854108fe15d404085bd00422b6c042812f025204ac27e887d123225a44ae822d086e17ac00e883515ae016404340858662150400b847f0aea07dc04085bd025e04a4095812d01b221e44608927123608b421b85eb0926007441a8ad70e82021c006837a80f704a40958c7d01b224a2010c541066204ac010870312d5008600b81f70a820cc4094812b01b21c0c494401783ee1504198812f025600844b38881002e08a41168931095a01ec381842e80f70204010801703ee04ac4b3812f110208b4256807b044a24fc2ed85d1045224c4110894d062e04a4492812d11920cc41918495010a031405380a912b225fc0a982770d02153a042c021002e163423c812b025e2204112893f010207dc4b3822d095a17844b984d908620c5418c8129124a16f408f87590eb64a0c34b86e50a02030c4bc407d81fa04143dd80c480f704ac0978881045224c4110894d044a24fc09688c90662151419a8015003a01f403d89710b2e06440c7857d03ae083c5c04017810204ac0108017010a015c0948925025e220402e894d00be25e407481018a66151419a83230c42313419b842701c709fc2d483b8810b005c195853b010a1aa41754085825a04ac01088c9002e04bc4408085003624c400e8971002a02042a083310a8a0cd406785a9249a034e1ce818f032215c437d40cf865614ec17540858a820cc4042810d025604bc010888101a604a4492812d1192150429984890152120c4bf4085825604bc010888101a6021c3a2885f15ae259c094892505ce04b446481f70cc602142178489014e02a4080895912fe1c0433f892c810b005c095802112ce04a449282e70102047c04280e306360af449f85d50bca033c07440e3825600844b381f7010204a4390871b1696)) (q (ReplayFast.packedGroup 6 0x1b32030c12b025e04a443c85f70c1e03b44934021825204ac0fb8033125a005c00d80d901ae020402f801d09ea247c279892300c212c428e8519004204b44608285025e21e438f85bd023e033c2d4827f0a9e24742f2899700aa00e45cb83c915fe1fbc5c882a100f5018629983230c3619ec237405f865614ec35482eb06210076094812b03ee00cc4968021002e006c06b812d01b2230424a812f10f21c7c04085bd0a66047c191805f06160b8c17289171226021400e892b0dca216c4098431086e247449385cf01dd007604080210e3e07dc00b801b01ae0364094812d0256230424a805f061600cc49682e3122e0b94489808501061d0c150830f025e21e42de8533023e0cd4191801d0d4229dc03e891d010e265c2ef85e5124e03ac03085f70372243a043c039036d01f600e85bd025204ac2ee85d30bd201f44934085825204ac195853b09a2133c495891d010a187413f82ea810b14cc191833708de19f413f407d825604bc0948879066a0c8c0308635121e17dc0a981a90429017e094812b03ee00cc4968021002e006c06b812d01b223041428495025e21e438f80810b7a1504299811f0a8a0c8c02f883700fa265c15e82250106148426884cf099a24ac48e89210bba249c2df86350aea15dc2fb891b066e11bc1a4827f0ada0e62041c85d0b7a04a408f812b0a521b9400e892a80fb04ac097812910f2047c03e8529086210dc48e85e1124d01f6094812b00f9017e01081f7002e006c06b8129025a04ac06c88c1050a04bc43c871f0102047c03d899700be01f626884cf125617a448e405f83ee04ac09480170036036408f80210e3e035c0978879025a2304142807b132e00cc4968495010216f42998331066a0c8c02f892b003a1a8453b85d50bbe1794493822d01d6144c03081570bee15d448782bb08de245409d854f0ade062203dc2bd044a042202fc02103ee005c00d80d7025204b409580d911820a1424a812f10f21c7c04085bd023e0b04372810910b608b41128813124e265c21885e1123900ce01081f7002e006c06b8129025a04ac06c88c1050a125409788790e3e02042de811f0d7213dc17480331256134416086e510b621744098109086210dc112891d124e17844cb403380360ba400b84f70d7200840fb80d7025204b409580d911820a1409788790e3e02042de8541023e151401984cf099a247449085dd0bd2249c4cb822d057a16fc08485750aee21a448d86ff0e020d242fc86690732247c1b08922806702040fb80170036035c06c801d05d213dc35c8021025204b409588c1092a1c7c08f866d10be29c200ec12b025e04a443c8431086e24742ee8926803700840fb801709fa0a1424a871f010204bc08f812b006613e406a887d00f625a4116843700be24e400d80c109a2133c3f285e912bd006e095801703ee00cc06a805f127204bc43e807b12d213e401084fd092a1c7c04085bd0a820cc408f8545066a005400d801d125e257403e87e50baa17a44af84cf0a2615d4069407d802e07dc01980d5025613f4097887d003624bc00a805f127201ec4b48437045a13e40108285092a1c7c04085bd0662047c19a84d10a2614a4042857502120644162813b12a5017e097812b002e07dc01980d510fa13f4040807d09a2133c26687e512be258c2e9805f0036020c497405f810207dc00b807d09a21f9401980d50256133c4af85d3065614ec17584cd12c604bc43e807b12d200842de808700ae017402f894912c2040436740838256257c097887d003a020c926895c810f04bc095887d086e08b42a0853b010e2b5c41a85eb0aee11ac1a4895c810704bc095887d0a82151400a801d2422257203ec12f0256005c0fb803301aa21f403d8969086e08b427c802109fa0a1424a871f010216f42a08331023e0cac2a2853b066a031c07585130a5224bc2fb85750aee07d44ae80830fca0bac2d4807d002a034a03ec07d010d021601081f7002e13f424a812f025600cc06a887d00f625a421b871f09f2047c29481f5010216f42898575050a031c497822d02060bbc176808712920c9400a8bac8107008424a811f002e13e438f881310b60a140fb80810b7a14cc094812b06460b243728ab90d520cdc496407b825e04ac00b81f70066035443e84f9004213f414284950e3e02042de85330252047c19180e3010624bc03d85290d42204c0fa871710b6030c49c82250112257c2ee80850fca49a435486ad02ae24b417783370c222522061c0e3025616f4198832b0bbe1f943a9926312a50226097812b10fa15042a28225007202241e58015003a0cf44ae8597073d021607185bd025617842ee92690dca1f9203dc01703ee00cc06a812b010624bc097887d004213f4142871f010204a4218842d086a257c4b0895d0bc2165c49c8085044a24b417980c300f5020e04081f7002e0354071812f025621f427c802109fa0a1424a871f0a6604a408f8323018e10c4216895f12c217743f280c50d521ab404140c581aa04ac097887d023e13f427c80e3018e10c44af85dd0fca1784934801b045216f403d86e501fe215c3ad80c481c704ac26884cf0fca17744af40c7803608a4060c07d0a5207d4043407b825e04ac43e85bd023e1484218895f0bc2177493487e5021221743724033804207dc00b84fd050a02042a0812f0252) (q (ReplayFast.packedGroup 6 0x89654187ca806700cc05f8225086b10b411dc007002235f2112c2f10c92101a019c03300223b7a019c3f50832133c20384cd188a152c01983b9044a0ef437b823a880f00447d9423b8a921174129834704b21f240b087350c12079c036815b011608ec26981ed213500ce20c84cd0d52300420b840b075a12fc21685470066191c2034033867a157421a803309ab00447d74435886a4542019c4d3006600447da40338a921a7c139815f0d0a01ac0fe803300a20b5412544d384a6117411d81b114ae1e0c3e7834506ea367c268c00f1af908ee840823b1b51133e0088fb0899b0bc432682f10916192421ad1451f6643440d8843707af003c84f42f180223eda104c4310a9608241788a75079f00447c1439d8172237a178c40b083206fc20b854b010a0bc42ba84930aba0ee4188c4c5086a14d413f808b073a0d3a178c40b083206fc042820908620bc432684310412102c20c81bf010a0bc42a583cf09260c441dc43cf8aa6192487a42f1a1f2154c8a042098862152c2a483cf07760edc10483d705e21314285850900de01240d482490d161322265c16502d2367a25ec4bd22811326264864d0c8e454a264c48b22a912f6326913e886b0eb426284e5009d0f3e2058419037e0cf42ae8575079d06fe2a5855107b2072c03481bf05950f3e1e7833d0aba19342a48649086912ce324914a86231aa420c84170a9615241d684c506221394027806b03560924019868b091719248a843cf88620f3c2a883d9017e450425f848a879f0cf4218855d079e12cc042c54b010a0adc8f281a900d6012c02783ad240d12ce00990a28963022c201850b00dd12be1398271023220cc03a4209876e08241dd44ad84e6019a254c5cb0af604d2253c2730d1112962a585490e0a18b408f44958c62180437b854b07721b1c1de87ea886f15241a444318a9610dc21884930772194432591231f3212fc57080031b79124e1ea83d90ab910c621b8430891b192c87244318a92193c32591211f32003c001908f086236f2245c08523ca496c035804e8913114c23cc4551e2110de3258651086e152c23483d5080e0ee2234c0111f1510de21b833d0aba0f6405f86510c96101e00380111b0a101c7e5420989820822233c013000e00446bb8f63011605fc21ec02902ba09a406444378a92193c32584358026001c0088f6b1f923614218c27305c50f3e57783ce87fb0ff482c842f80223d52104c2b723ca08240d48119009201ba216c3ad080f12fc570440584e6057a201c08b234201bc181c30302310ff6325905d07e300447ae43cf840a05f21bdc37b07973a7c1e4c0111ca10dee325837a86fb12dc3e183bf12161f2a1bdcea5002239621a4c2730f690cfe0b08844866709a40af432f801e39ea192ce990c963a4218dceb704a6390218cce710c9639b218bc20702bd0c4e73b864b1cf5012e92d804b06250c5692d8047062713941dc40c981920334253802c838f152c0e38c34862314ac29a8480861f013402884ef24b50c3619d92510a82120215ec25504b20dc41de82bd15cd07661f3854681b303a40bf815b02ba03640ec422d845a151c20483b686173acc1df8eaa85e710e41f442f187760edc28284e109890bbe208822c85db0e3401742d585aa0772175c1b10f69097e2a58549048e0a1c0d482d504bd0ba616a82cd15fd06f615881bc85cf1ad43bf42e588fa109a0bcc54902ba057c0bc858f24161a12116c3cf04590b8e0bf815c85a70bd417b9202859717c402982d316b10b1e17b815e858b0cec13682c085871c1436342c182f6057215fc50b022d07661b081d906c2168c21e86130a8508d6182833683b308d42d141bd855606f40fc833a83a307640e8833a837b0aac0d381bd067505f62a58549019e069c0ad815f02fa2be457e42bd95da17c215dc4b707510abe13c838d01d205fc204815b02ba28fc06c85a2854f05fc01742a388260eec60e83b685330a5c23f42338466086a142c2a522e50a0e15b806885031e0c534427f89be139c1dc427d8f9e2a2a13cc38d06d9099e234853508cd095e0b2837304a9089605f854b044a0ee211dc37502c60952042c1c7010908b61eb854684571d3c1dd42299c82117475b422587ae224a110c1b10f06295a0fbc45308aa390a0fac2c104ad078e2b684e8839308d42c241b98ac608ea088c56f022106de2b48b8a831b0dfc583418b960a480a041c439010505b61018afa82af07e457a40878aae021a093c5ab184504960c6832f0315047e2d78a9a8227169c569410d85160332083cb11164104162b08a06820716dc0e441018aaa0fc207fc1b3033103be1828a4c81db16e41dc40618ab20182019c2fb006503ae17f8c2a81d3158c0f140e78ab2476a072c57106d9038e2528ada81b3126c56e40d58aae2b62069c2990951033e2dc81aa818f156c1a840c586f20d12061c15d02be05c40b78b4e81830aac12e824a81130a54066408787a62842042c5b7055d020e29b853d08762a82040c4cb0a56132203ec327065245a203dc22f042501860eb814480bf15342a483cd06a210ec1db40338d8a142419b40218a622b3c175401d8a660c8c2b0855f08dd006e2b78688802f14cc094812b064602042de81f7002e006c06b80d9006624b402f801d0a32147427a891f004224ac16086e510b229dc03083370b52) (ReplayFast.packedGroup 6 0x3b7c7d78fb31f5a3e7c1df845d06e60d0400687cb1ca21e5c0098a1d1ece3ec41078a530475198600880c30ab21984335c64b1f791986330801109d20efc3e187cb0f2e0aec28046358a6a14f41f48ae084af12dc8cb40c38186004431a8f548187030c2a480110c6a3b7c7d785570aa23ecc7c18fad04a611741b9825704aa3d9c0b0815d04e6161231ac011018619ac32586348cd7030c00884e908aa1984280835d068a0dcc325862286bb1f2c3e687970fee115425b844f06ba0eaa1f8c64721ed0d5e32391468187010c1ab83f100223d547698f531e6612dc33583ab07520fe41df83c50066030a335c7dd23221f0c2ed45238a7e1f14120823f00590fc602183570022148c79e8f9f1dbe3ecc00680331bf6173c1f891888a4700441ab85010a46198425b800d0066192c6ff83c52312285c1d446618022010c27e465d8c963cf232dd01d0c96407a18ac315209d19061de80f68c7b156431cc64b21f918de325837a8c6b3e2c2ab8fbc857f022c056411b857e47dc08d86ce8c671524587853e8c5b41842ac91328c573d742aa8fb88c473ef42a88fb88b1f15d4098858e8c372c641874615a2621544899458f867a1572216c3c706230c448d343f18e4a1e0a1bdd0730aae414a021c37b00860fc40088f550ab63e0a1bdc37b00860fc421680111e7a3b7c0708f550ab215547d6858f1f5d10b61f8842d002237ea309ce1b0ab63822308d049207e1464736460fa0d615648a2458f8366163a306d06b0ab643d2203d06b0aaa44f203ed0490aaa432a021c37b085a0fc40088dfb035e101c2a58f3d1dbe176412980e10f061e04392872b08a2117402183bd07720edc25591b1054a141c6108f8304763edc1a78083097e01f22c7c3c70b1e182e41e8042880f0fc4203437b80220fc47ba800d1ca214641bd4609a1361464759451f82c2147a28ac5150231181e78485f99c82146477f45eb9d6e427c28c90d08bbf004c7b545db8c963e2c2ad8f5c8ba71c1436740c39bea156c6fb40c184e6030406145d18366461a1f8c5d10ba600442a4864f0c963f2400985771ed6149413983f1035e1ed22ecc1af14ad175607083c70085174e008800d0026192c2c845d1885a00443258dfe8b8b170c2e245cf836a295a2c8c5911ef1171607089548b8703cc16882db035116562a585490b2917060148641005d161e22a85868b7f11542298f268b4b11542298f248b3b11542298df28b2b081c8ff81a68b271e8c61845919cb214647b5458f878e29422c6cf010a32390a2c3c4531e1516163238fb48a3f09cc0ae443d893e128c559442d801a10b42a4851f002208ec1bd8e51011605cc21e457b89620eea2bbc007002236122afc0111e9514a60048f548a4f15441ec8a4f039601a452f8aed05950dee009837a8a3b06c43c1879908d31e8c09a442d86ae10b42ad851c885b192c21684688467070c5f0824905560c3c0618232892b08f4144442d8a3e156429184550ca2192c29380110a963ef47e5800d1cb210b41dd84b1000e3612216c373068a1f2c35a87c90e6a0fd420c8fc3000e12542168d848a4f192c28f855500223ee2292c2731585148e00884e88a43192c792451f86ae147600680328a37152c2a486228a332bbc281c54b0a920814581806689a70584014443f8c964102144c15b02be0a240c8437b80223d9a18ac55720cd0b9e015802906e20584546409585ce172a025c3b7009610fc04a8ad106520c52025c051009e0b6c025407d872a151a019c37b09a600cc03e850309e5144e3258f108a07000c27bc64b1f3113ce3258dbc879f192c82e407d879e3e4a019c03300fa13da269c37b006613cc27b823b06f600cc27984f709a514063258f4489fb192c7d344fb8c963f7227cc64b20c113de201852b0a5e14b4570843506960e642a883e8886b022c21a44f389e601f411d44f5835a021615b81a880fb311401980850aae01f2279c4f30aae311403e84d289e700cc622808509a513a63258ee689bb192c77844db8c963c5226cc64b1add134e00384d289af192c7c544d3802213363258d8488cf192c7ae42f38c963be2100c64b20a50216045806d010a10c421c82010aa60d2c559802d052a08c40c480cd041e14b4211420184021572042c08b00da0bcc1058083010a108c570852d069610d65598089811200b203ec5510066022c03684350bce0f9c187804d064e0b5c92e824b00fa02b221ac08b01ee2b8429a85370a7602141cc8211156600b414a81d087fb001c1fe4201811601b4218843907d214d404284ef040201340ee8327019a1642218c08b10a603da1fec0111ae50bce045806d041602141798ae0810b14ac29b84228067152c1fe843100663c3c7c9808514ea0eec1db90e309620ef46dd80b9222a0286129845d01420c465b78346815b03240144085806610c404290c107fa3e4c2a580ad21c6154c1ea83b9062210b41e740ada22a3c3c7c9833d08ba099c05681ad036244441ec80f7079f000c6dd40ad9e1e094c7c9854914ae003c3c1908d0e5210dc3da80a1090a09140568a7c837f193488b40858832102c0df803308620214104d1190c924452019c4310066152c1dd84b1047500ce1fe8431041200cc21a8557079d10d61fe8431041200cc2a58467092615741dc843506230ee420b840b0621119e2a4855308cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec0bb820d17060cec37585f08c5b19b42a885590a92178c6ee82cb84e610dc0ae9203035a07f45c1819105960a1c12545e38a92022c07b8ae1173a06b429d81d104d21ed22cec5510a923b2c7668d630b1b09cc62c815d240605ec51e870903c50a0e2a482830a32437470c8dab197e161e139808b01ee05745ce817b03a10a0e7668e8b050637ba066c6510c9e002424481bb0aa2152473290372072000c28c82731b263ffc0ae87b50d0205ec0d780cd08fe078c7038ab30d121c1c28bc361080512260fb81bb0ab2040c0219017096e00248ca83c10066388a047c3f5011d07de00486510c9e122422a8453029606ec2a88ef11e5a3cbc28b81f704e610dc62c9203035a06bc5c1859d0b0e0ef42f880530dd61ba492d45878206152415d80030fba35bc8c886810d220d0a28bc45308aa16342c341bb83761524327864b0a2e456c0018dd5001e149485445178c5a06ec08185e30a2e002434984b7232a0ef41e08003001e39e46d08e0f086310c407b8ae1011614ac027806d05b6046419081dc8d27003c7f5462d8a2e06ec3258103206212dc8ca83c1020606ec28b864b001240c425b9195077a178c3168ec1000638dc30a8dd4811f023c5c2462d808600cc7104615811610c45ce806d0a2a46822f1c1bb0c96003c00490a90a323b0228fc3710865145e0dd85be847711f420d836e820706ec08181310c5a15640dd823b08c60cbe32580091d8108ee2ac851e8207145c0dd8009020618b428b8009020606ec32786510c9618542ba80031d5a44cc89b91391b8608ec86486931a0a152c2a4843704e606b40d7815d240638a4118817b041a03dc19d81e30bc60f9c156870709861b3211dc5190d25040e231831908c6152c2a481030c9e19443258ecb1d9a3a2c5ef80031ac61a040fa8def035e10dc197410388c606ec2a585490c9e1944325869d1d963b345ef808523ca040c001822f1ac6003c11d8e7a8d3b118c760462d8c9618b228bc0090a2e192c01980430c9e388c862905d224206bc0078437211d122602184888a3f010c0dd84db8c9644720ddc4db0a921a741df87c30f961e5c15d81bb001e000c327864b206e3fbc2928d928713192c80b42c58c963ffa0ddc69d077e136c3e187cb0f2e0aec2de833d008606ec572800f00060fd47f282c51b19047608e804c858b03a42ae41bb8d3a0efc26d87c30f961e5c15d87d10f0a45f43e486a70012010c2a481bb15ca000c23483f51cbe362c7e9836b0cda193c07483711fb63f7c7ec851f108906ee34e83bf09b61f0c3e5879705761f343fb87d10f0a1ad41c4800903761154021854b0a923fdc1628e61074a19b425584b51ffa40043568ffb000618c46c785cb0b8e06b40da86d11c061b3404582ad061d1ab67ff80a114d202dc05c816105da363a234c1b108d11a760dd869d0c961a4a34ec69d03761524327864b226e1494350c0031b851a761c481bb0c9e192c89b90c920c206c421b8693801e424a348c37108690e260048389077e136c3e187cb0f2e0aec3e687f70d6a192c32884550086152480b83a5095640e4338c54b0d210e961d287bf089d0e260dd864b001e424c28c8eac858b411c34d8fce8477080c16241bb8c9600240dd85490476118c007864f000639ec76585251ac508ee0dd80430a92000c6de864f224214941c441bb8c9608ec231800903760c62305c3c701c2182c1a341bb8476002432781bb0362118c0078ecb086e39ea276c4631cc906ee0dd84631d1508ee32581bb09b6115402180090066193c82e8043218a010c11d8389801e423a11dc1b104760f1c1a384370f9640643589186847710dc71241bb8c96145c26d84550712152c19e85bd0ce61554231823b0a92069c2e180091cca2f7c75e8ec71bde2cbc31880e1037625f21c4c51708c616f419e854b0a9200242ae8bdf165e1024208864f0ca23b2c7668389056e151c25f83b909da13fa0bec54902fa071c10181f914820cea28bc64b0012003c3384225844a0d1a26dc51309ba145c34984db0d3715241df84b705761f743f191910fee0d061a088bd089d1a4e349854908a6000c6b7864f1e5a149434cc00f1e01145e28980090c9608ca231c54b0a920dca119c54b0a9230142318e42834f152c2a481c30a2e069c56a82328d2f0a6c36887fe8d2b03e420f847d080512a68c88343103a468c25442ef8d0210d2116c68103eb0bbc26084bf045905ae0fa878902d51a4e17986950c963c2c327800f03621a4c79646958012192c007858c81b3036413c4693886e3c02289c0430a251a4604282b709fe06b43ed4495883e083c3dc8691092a01c2348c41f041e1ee4038802506d50bbe1dd82ef07711a0623d838b06d919ee20a857a8c8b15542a5854908260a8c33a836b06460cd45fa86450426189a1b9cb9b082a2fd41b9467797ea030a33ac413054615145788b848ce7104c15183b70a761514095812f23aa0fca336c0f9041e2c8420f80eb00e90be61dd866d076d082e20f8c1f01f2082c03a82f9185519c6021908f0a323a92337c41305460edc29d854518020fca336c3ad15ce1d3c8fc43898712198623d836c88c72e6c20a8373965a0eea11dc54b0a9209fc5d2846281872e6c20a8ae7045647e2021c0c30ab600440218f830022030c02181310bb5010e00880c30aaa156402185490cc2) (ReplayFast.packedGroup 6 0xdbc1b580eb00de022c01183ed13b6029447c44078442002405080cd0a92183c2038eb7077e000c1148dcd229605cc529863102ba079c3d383f506de089c014807701161ef4718422180120e8405080cd0a9615246378e6d09a608848338551092a000c6cc86470c9241b483782730d5e05740af817702f608345c1833b055a1bac12586cd003e130c27085f084430284066833d0a9216f400182210ab9134e05080cd20d512261f68a34848314fc3e2824102ee00b219cd1d30b9509f60458403173a0fd430a81e70f4d088606c8d98822f0764066811703b20284066833d0a920024110827d0ab2155433b848904ce117426991251d56000c1148dc1225214940b98a530c6244b40ae8b830d1e09a419c8b1689a703342a4846300060c466b085250617191c75c4221a0be118c736407d8142033403e8311044240fc840855921360efc77f8fe908ba46148ca87cb095612ec35a86712145088618880a1019a152411090490c8e434c29280031b5108a62aa85590a9615243ea820f120d088603e83a103b20284066833d0a92146413380090c2208a42ac85550b2a055c0d38b890c120c2c7588eb507da18c4575407d83b20334188807d022f424423180091ced01f619e8267044215542ac81d9014203342a584d300fa431c659862d219a3c247fc84630cea0be422e80fd219e10442048631022e14e44f544d38aaa156419e826703b203342a585190b2a069c31985c3001208a43048deb04fa3ac435d8eb501c20c6e318897c8623033400485ea8443033405080090c2107660668043211a010c06680a120b244542a480031b7614940bcc647222d047666e850300123a7a050c00f023a03340048179062202840be8607035e3bfc21b86471e41028618d811d019a028477f8e0d04a611740018d9f0116134c1de80f7009e06b406f8a570d6e028a0e3c6b30441028618d8179038e047406680090b0e15240508df11c2e2e64129845d0db238bc2a880031aae191c3248e331c6a09cc21b815d02be06b40b0817b02ee083415e86eb0675028618d80cd001205e42c38311023a152405086d903b2094c22e86c5033a0ef412c82cb00060f7e3238dce8597154433681310a920b2a12cc0031b910766066854902f200242c380a10db23c6c18d8bfb023a000c3238d6d1e42178c3578681016f0f7c0ec40a1863605e40e3811d019a00242c3854919663c2405090cd000636a4045810d173a134c0ae83bd02f6074407b40a1823a03340e38f0908ba094c0bc80090b0e04c419e85bd077e15740508259000602dc0b082ed1b510c6e18881c7023a033400481790b0e0e842a48e851cee0c6c7208229033a000c1858d610aa2191c3248eb90b1a3aea188c1c7023a033400481790b0e15247778e631fd23fe40018d910d8a38141e086990bb1071e08e80cd001205e42c381310bf2094c22e85930622071c28c8e0d0d96000c6cf41c78a9639dc5e78deb0316097c10181f9038e192419d8ebb04d21b5615b824a8b27312c73185031fd104760078179019a00242c383a1067a152475b86d5213e17ac001811d0b2638c208ec11d1b9a022c08685e30bce0f9c026925f24ba092a08ec5491b9218d4086811d0f691b56066800902f2161c36a85490d661e0c3cc909f0a9211a486840f181e2432c0d68b288db31acc28e46d5819a002400786d48b0f04c4021803320223c3c70f911502fb094c22e831082f3003c0be80cd0012161c13e86db08ba094c35d81791d56431c84887811c4e1b14249c0031b8105e622e82530262152c2a484631d0a39dc5e787811bd6191c3248eb91d7609cc0fa81790d02124c025417d819a00242c3827d0db611741298131001e1b6419e826704fa1aec2a584631cee097c0be86770a4e17146f5417d979e0cf42de842d0aba05f46f546db819a161c00484888db33aac67b850321211b560c985ea8b0f033400486bb0262010c0198e9f1e1e387c2c3825308ba003c3c0908d0a32430235dc04320221aec73146d383620662365c131067a022c26983bd00a22b840e585350aba0e3421a419d8a9209641a38693232a05843e8879902b61ce40f380a301ae0672362c549021a022c3da84d3035a1902188c3c10621134e22e82530142096405b84d28d7b2b948c991848b2706bc1e086930f061e642c946bb88c64072086c08b173a18540a9802d00520e2c086461581164684036841d023103c630a808b0c6a0c3c026843501e20e1c1f445178a2e10d235ccc1310891ace1df86928d5f11f420e836e8d5b0ffc889469d893a10d234cc7830d271f3c8cc86918ef60d0a08ec1ad035e38bc21a808b01ee0e1c08e4677a24e118c759462d9d0a19dc863459d867a16f42ae4587819a010c88a4489a2560a0e2318eb684fb3c4c2318e408377144403740cd8c960332081c27d06d5033600782830206033400481bb096e010c2a4908f1cf6000c6d1864f232a42cc1de83c10d02384421a8ae106e214ac1a284030f960fd45494283819a115434c41bb801e3fba066c64b001203340dd855902060cf4021854920ba31ec7388fdd096e30f48ca8003077a0f043278d9b1c16161c83c41f789c6130a066c64b03ee06ec2a881030a921224004864f0ca2033425b8003232a0ef41e0828303261674336862d174638f46ac8e3b04e610dc0ae9203035a)) (q (ReplayFast.packedGroup 6 0x1e543538735108a1ec4920404b80963bdc075856d034d03ae07581a79e42191c78f40eb9dbe000c6b68525001e3bfa025c1a7009603ac116c56d0ae208b2120d0270c8e40a2116c22d0c8e0f5c7d9422d9f6a088600790a081d708b400a854f01d608842d784c884434534323914a81d70efc00a8631044203ac1b8836b07ea0e9c3ef87dd0d4e1cd440e86010b961994507422d8cc60054110822d23de0904140d02b0c92409a120c0150a9e16cc8f7824104ab3edc3248fb2848300548f78003001e002412085250cda3582120d0812146367c73b84bb054a1a545428e0c845b3ec4001800f1b96149484e4221877e18c4075837106d60fd41d387df0fba1cd48c8881d0c0246142e585c708b2117416486ab0dc61a8c42b404b9eaa012c2b881c7801e40fa025cf55034e0efc2ba85bd002a0cf42a7883b0006003c0048d99207e39b424a824120d218c40e3906d0c9a41bc2db804b04fa022c20e81ba838f11f4139827d00ce012a0d3d05f034e15b40de41a7834e06f689686472255069e7cf800f21221494249419da42a44bc324912a81d700540754117a42a44e2075c3430f921f2c35386b50b05012e82485bd03be122470440238ada485200ac0430046005427b8f92803312dc1df9194802b008c0758023002a140479e40158046069c00a86230c963ebc2a88fac802b012c0118019002a067400081bd022e152c2a4864f0c9619447bc8fc9185a36147e584370d0206bc0fa8dfe837b005400c800b00460aba0cec01500ae006422a85750046045c0ce82af037a088425b804b00461524327864b0ca246547e48f791f960ef41e0843704e631646ff81ad02be28f40298b83063a496c27885f0837b11540d3804b00463e8c25b9195077a0f046fe8f770a96152432786511f7e3f0421b827318b206b40af8a3d00a60c7418282f724b613c4364419d8016005208bc0150032012c098802300160abc12f864f0c9619447e48fcb011f09cc36a40158032008c0e38019004608b40d3801908aa06f408b8015004613f432584b70096052c0118591232a193c1de83c11f9237fc2f182ca802b15d40258023067a39547d184b7232a06741de83c1002a05a41bc80c51bfa10cc3e581ad0f2e014404783aa837b006401181bd038f118c11641bd8032008c157801908aa012c011854902ca192c7d384b7000a39646c291950c9e0ef41e08fc91bfe1a0407b8435035a147a0cec131004639546c09195077a0f042188dfc822f006422a864b0046045c011854b038e3e9c25b8651232a3f2c1e08085039637fa00cc575034e012c0988023067a3ebc1338fb308ba094c00c8f9f08c639440058f67033a3dd43c08dfb07b20a020cec54b0a4e097c2e28dfa8033008c02581a71f5e3ecc00c8d7d04a61174610857502fa37ec12a8e5100163d9c0de8f75033a0ef4140c0231eea3ecc02585490c92191c7db8fb518b210dc13981ad02ba057c51e805302c20c7492d84f1057906f62a5854900d2092416081bc84ab012c01180191afa0b447ba82550d8a3d9a00cc25308ba00640b4828084ab012c129845d004615240b2800504aa35f4323837105de3ed2168c0231842012c28186cb1ece07660028d7c834f069c168804b00460cf41108463045a002c00082af0b7a04c432581d8855f192c7b5422d8c963962110c02309f9071e2c7804a834f16f4011854b0a9230840d38463054639440e38fad001600047b382af1af9071e19e85bd009604c454741a78096008c2a585491f3e1acc3c18fb3038e295c3248f75035a02147db404b8046012c075c4e91dbd012e025802301d6069c2ac866a834f008c025846701d73d542ac8fae8097008c0258f4500461972025c023009618ac3258f550aaa3eb2025c22105a211542de80230a920cf4327864b0ca23e9c23181a701d618c40258fc91cb2002c0008f6b0a4a3612025c4630046152c6068f5f1ec2391c7a6804b068e1f2400587351ed618141fa82f88097008c60684630a9615241de83c7009637d20d3c02304420b443258fa708c6194422a85750b7a152c19e83110bee16740d38fcb1bfe02140d6860a8443008c7aa8fb308ba008c2a486490c8e0d5c7cf83bf230a1f243e586a70f2e1ad47db8fb515ca0fd41b58371044218bc318811f1f61012e116804a86af008c2a48357001600047b38fb50a4a35f21abc4631ca103ae2a580eb1f4e19147e143118a9603ac7d386731f8503ae0758f5285a3115434d422999220a8c84e41d9819a361208bc4631cb103ae60682a31eb5008e0078022819b152406c855c81430b44079407d86da038c3444023814203342a481d900fa045c011903f213e15642aa909b21320efc0018d9f01d6117435e9185232a0fd43e487cb06de0dac35386b509320dc41c38fe90976428c07f909d0c6208862e386550afd03fe28d84a50a1e120a075c0cd03b201f408b8eff004703342a482210ab2101c01180031b9214941ab4023880e08842aa85590012033419e8549077e000c011845d04ce1af48c283f50f960dac8be831104521f1407580ff1b962e14318844115d503fe0b98a5302ba079c0cc81ad048a1f82075cdc702e6294c0ae81e7021a03fc7164023800608842aa8009019a3c6472082291e3a18c46b68229077e15542ac83a1067a15240b98a53048205740f387a707ea) (ReplayFast.packedGroup 6 0x87e7b28fa904e63eac90a82eb1ee5019e327804b002a030400c873108aa019c007860909f63ba48f78ed70b063b92033c04b0d66208400c845504ae1f7406087310f0a12dc325864f0ca200542d28003001205ac8e792151e0a391403382731e6105ae1df81b1145604e40cc84a9026a173410f827b02d5169602580151daa13ec36c8ed68b1b16342d285c5801e3cf22d2c58d001e193c328804b002a3d247a38ed11e7647bc2b692150f863d0c79b87cb036207b4401458d809600542c685a51fce3fa477683bf0ca2193c3e18ff31fe21f2c8f7856d242a45f43cb86b51fda3f8c0d885fc8b4b012c00a85710b4a407436c80091ff2398c90a806704e60c422d2c64b203e005432586510ae2012c36c85ea8b1b3cd402580150ae23cec79e86d90ca2163479b458383da1b4a29bcfb1001e427228fc50f066d13ae0338c2f040a09240b08a61034911a675580091f3d06e6398878508d103063e887e70b05012e02580c10ada06e41d2c64f0683192c83c41b983720304025864f0c960e9422a8341003215b42b8854d09d613f600790b289d73db400580051f52380472d84418cf6361a1d2c0c10ada012c19fc64f0c963cb20dcc04b018215b4061c64f0c9640da060c04b03720cfc06180c1002a194436b9044867f030400a89350186030402585bd002a0cf419f864f0ca21b5c83e82731ec205bc0048e7482df480c0ae84150d5e08341b58119066e2fcc34280250b3205ba19fc5b10cdd030e06081b90096030c00a864b0ca2153c2da90b485e713ac56840c3802a0cf4252854f126a16d417980c30ca20cfc00180091acd0cfe72e80011b110bce2bf895b06460cd45fa9237043105be1b58b850a6e14bc2a2844105f20ed42da84c481872fd420a80c306d62e142da80c58a6e14bc22084c5076903060dc804b0b7a005419e82f3018203141df816f094a13f42ec8ed11e7e35c422a87c306f21f243e587cd0d4e1e5c3fb83a5096a3d2490a91e30a3e0cfc7a1458da42a3d2227ec04b03720bcc06280c104ae1f748c887c309d113ee90a860882df012c0dc82f3018a030476a837d1e69031606085bd002a0cf427d84a509fa147c0b0817502de2e2476e8d7b1f4211541bc80c50f921a9c4228d7b1f4a06dc0008e4e89fb005490a86511f5513ee0608f648683005430240c18b7a005419e80c109f613f42c684a50a3e05d41a080031ad116363258f0089fb13ec060801509fa12942ec858d06830efc25b864b04ae1f743f191910fee0d046b787c70b49163632892151de513f600a92150ca23c1227dc0c1002a3bf425280031ad51296578858c818303041df84550f861f2c3cb87cd0fee0e9425a80190b7a005419e864b1fde129428f81730006364a252c0150bc50306327864b0ca200542a785bd067a0304849851f02e61a82060c193242a129489d8d0d01810bce02584fb09fa0bcc02544fd8096115400c84f88373012c00a81b909fa003c2e2854f0b6216d43288fc68b8b00542e2854f0b6a181e3288f488b8b00542e2854f0b6a19440058e5c8b8b171420a836b06de0dc4236822b0b6a181c304c6511dd5181e00a84550ca20d143e587d10f9a45f439c87f7089e3df40f691730332035c0d687f301451816216879f0c1508ae5fa841504562e6a27ec04b001e1404007804b09fa13a22fccfa523de3ea227ec455003213f22f5cfff0bc7485481c45c38a9e16dc86441b98096192c0dc8ef88b3b16dc0d541b98372003c79941b98372003c02580150ca21b5c7b041b9801e012c22a80191ea5012e02581b90b1f15c42b18587a132112e0078fac85db0e340bf815b0b3e00b42258a3e81a706141c680d305d9076625d83a883730054025858f03b206e42c7804b1f623eb400580051ca2161c6be41b98b1e012c00a81b903b33d547d685d91ecd06e62fb858f009616f42ce8fad037207622cec58f1ea908a611485b12139163e02585c30b1e003c2ce80150bb2427400480031cee161c6cf459d802a003c2ce45d982ea057412281468b3b000c2ce45c38096170c2c745c5802a24d22e1c5f70b7a005400780030b3a06e45b5857f1b3d167668890990b1a371a0cec19d218d1656897864d2259164e13c838d09a5163e0259065002a003c81f858f0b23000c6cc458f871a05fc62840d381a616822c6cb2314a605cc523815d028e08bc17e82870675161e20f80e88b070efc348457f92b605d40a38b53028914fe4ad817503ce261a29ccfcd001e42da0dbc41f041e06dc5904527a342383228fc147028a2c740ae815b050e08bc0f082fd18060732281c2050315134e34e8ab283eb16d40fa44b39eaa07ee0048e6c8387070c5398149048e09740fd81a4854716c415144a5a12e16dc83f4489877e20ea116cfb50c9a3eda025c22d0095119e85084598c8e427a21bc00f08673ed4203c6471f650f5e869864721a10e1e71986471c6103ae0e38f548097012c00a854f0b6216d407584b3229d03ae02580150a9e16d407584c886af19348a84311a052193481542cba0da193483742bda1a6193486a40eb809600542a785b5126a0af4168825505020b2c00a854f0b6a0c4432480eb213d0c46851852505df000c6e842d1801e0952165c0150a9e16d449a82c9a1aa192486842bd9eaa41248378fd7001e40fc075c273240605740f38161154e))) (q (q (ReplayFast.packedGroup 6 0x9cc0ae829d04ce40e47979139096e115454a8003016a02ac6ef8b0d120205ec068429d802a153c10f85a904fb192c3288fca843f192c025827d043e003c854421f84fa00542a7864b0ca2012c0a5903122ba16fc2da91330012000c25b8ec11baa087c8ca83bd078210c471b427d8c96012c7de427b896e0eaa05fc449073d01a60e58069017e0f6436085f2847707ac75a4229a41e44d2112c4950c7606da110c5330a82120c183421fa15212946ea41c58986005a060c1d7016e03da028c5ad018100960eb8061004a01420b7c56d047505461e081af145503060e28b2680cf12dc84b404b818215b4025864d0c9219448a8404b818215b4025857100ce087c8514067809603042b685710c9e14e2025c04b001e03042b8856d0096019c22c8220822f1b4436440678096045c007864f0182158c2b685710ad2153403390831e06429c8588455010a18c40d68225077a2e6c0048e7c8097045c06085630ada15c42b4854d009609540b78fad1eea3ed427a8165026a1df435387871f62479431881e70b02199c0a8416f818215342b681170c9e05bc0d680851ef505be06085690ada012c2b1857104aa193c7e28fbb02ca18c404a83c7001609ea08bc117001e012c06085690ae215b42b18117036205bc0c9854d00ce04c42de833d1fd242641148eff000618c40048d9f1cee10545cd857b077638340ef84e101ea03841f98443128105be327800f0362064c09885bd1e06429c7f890b108aa000c318860b1b4a00241128e1309f639f208bc04b036203042b1856d0ae215a412a800b02de3eb40b281350efe45f408b416f818215c42b6825502de193c77484550c1609ee32780c10ada15340338e5b1c02001422042559eda193c7b3416f9e7a193c7a340c180ce00542a785b5126a03040ce816f043e1934328800f1f69087e00780f0833b0af4328864f21c105be03380c1009606c40b7864d0ca23ed4850800903721ed475c87d1000610546e7836b021a0dc410f8e3282df012c0d88067002a153c2da80c101e205bc851800903721ed475d87d1000610546e8836b021a0dc410f8e3482df019c00a854f0b6a030408180f1009606c43278f31216e115400487b50c163b3c0018e3f021a3782081d03b0c9e0c42078c22d0c9e3f32060c067002a24d406080f10c92194486840f180ce005449a854f0b6a0304078800f1ef903060788067009606c400580c102061924152865103361e4c8d1800f000a04d40b28fad02de105475b416f81d235f2081c0f1001e012c078800b00ce00542a785b50b623bac7db8fc71cba11542c1841502061e62060c0f1002a019c00780c081e3019c00a854f0b6a16c449a833d01e206743288f75210209cc0b7822380123a120cec067002a24d42a785b501e216c419e90851efa09cc0b780091d1903c602581b101e219243288349213d03c60258067002a153c2da81b101e206741a490a31e0a002422a8e7f0c1610543578e150806000c6d3421f878e0d0a0cec19d0ca20d247b3419d86923dba078c067002a153c2da85b1067a030407886511fd20024731827302dd03c600a80670182153c2da85b1067a3fcc004827302de399a060c54f0b6a181c79e40678096163403380c10a9a15a42b8856d0ac603c4848814f801e3e7a078c3bf01e2053c0078fad1eea05941168fb1010a18c40d68095812a04d20a7c00f03623eb42548793022f160c7d840f1877e428484e8eff1ece42643268631214603c484082b7010a47940d681e709521f7441183a90ec6180a078c3bf0006367c31881b1001212a42e58e770f261f744108199074e1c940f383f52312149a060c06701823e7c078800f212103c603380c1002a067406080671f3e3c4c2c6804b0362147423487b50e4a000c6e0810d0baa389a060c0670096005406087850e62087c078800f044606c409a814f033103c610f804b0b1a03043c2806704f6002408b80f1057a095432690a109d63ae2078c58d00ce087c08b827b0012012c00186b31042030439683bf002a153c09885bd067a16bc90a90cf1e1242046d48e8523120bb40788e16822f012c36c8459022d09ee02580151ece1b64111cf75242a08b210fc04b0b1a0304396848900ce11ec23e821f001e002c0028edf1ca235f48c485171bf5087e025858d00ce198c08b848908fa11ec06087850e5a0efc00a821f0006002411182550c9212ec1d487dd23220d0c1b8827b04fa462475b84eb1b3e10d4706427d9dfe13ac720427b802a153c03385bd1d0a420433685ba84ab435485184eb1d75088e2de91ef242a433c7848e85210236a48c482ed1c2e432c318827c843f3dd490a8254822f1acc41080c10e621e141df81b10db2172c09a91d90272066c0cc85cd044609ec150829d054a053c32b8653191e0422033c58d0c9e019c2b8856d022e42540078fa8822f006422a8ee9001e3c0a033c58d0ca2019c3259139002a163403381170c96170a08bc117001e012c08b81b100161634033864f0ca2005476e84550c16087c2c185f91f55087e02587932346001409a81651f42393c6fc85931af5045e00a858d00ce194432581170b1a019c10f864b2191087e00a804b0b1a19443278067043e06c42d2909500121ed40018eaf1e2e371422a810d0c1638aa2d2c58d009606c4033864b0692424a27dc3bd0861) (ReplayFast.packedGroup 6 0x22320e5c12f025222ca0cac5450a6610a419e854107362f5c5b88ce51a6a0dd420088be8227044c1de832b066a07741ec85d70bce17841bc4113867a06b41de85450a760e841f483eb0396175c2f38195022517e6299812f02521514036806f041e108a0cad223074214cc2a2854f0ad6108c5fe80191a2e32cc2478bce822714ec2a2833d07420fac1f485e10bce175c0e581d7035a0ef429983230c0617e403d811323e61092089c33d0a82151408986270ad20e644f781950bfa181c0cd829b002e12ac1d491950fba468c8c881390c0a0d0a303c7990f261f3c8d18343068e04e4302c659177234a20cacc6518ce2edc0ca8c688bf304bc094806f077a151429d833d07420fa41f581d70396180c0d683f5083e2f340f3882718ce17e42fe4603825e04a419a8323042a01b40d68331066a18142fc81870c0518166338c77091e2eda301c5330a8a0e84213833506460854198832b0c0632ec5b0920d177e0ffc0f981631401180e301848f16ea327440b91b30ff5180e5ed8b51177607b440488168bfb0cc4195833506462d849068bd117d117e60d682e68bd717ac6748bc7091e32aa2f5c5e30bcb00345df45e38b762f6c5dd85df83da0fdc41345bb87f2123c41381eb19390de60d68c6b06f20b9e097812d05cd0de6635837924462da419e85410a8a0e6c66c8375151a05840b48b7b19f50de65b48c6b06620cd40c38c8b17d20dc41bc837519f616ec66c416b8aaa05aa2ecc237031d175617d82b88b9b0a5406845cb89ce11920b8c17104b6170e0a3854902b916fe28684828473156c0c08239006116ee2b1859e8b4b15bc139859382ba08c40af458d82ee07f40ad44b5a2da145424d8c2487f715541fd410d896a403c0869106896b12d488c84bb202112d625b84b52035160e2f2853089df156c0a24047888a011c27783ee81b712dc06d457f830205122bdc237149508e611c81448a7f15c425243398672066229cce631d5612ec75d45278b6e1b3a25cc5270a7212dc25c90ec8a7343e425d90e88a4f403480384b5200914962928fe11fae12d47ea4525a0c612ec25c905e80cf019c8518fe909764242033c067097212d47f3406780ce3fca28bc5e113151456139856f0d15144628890872112115c77d45118a22277477f451188ba115484f4503890a120c24c836a8353070412e81a90a960522278c06d0a2a01c207dc4f101f513f62b4841b0fb10a3634191ef23d20a342a9847e858716bc16144fb89be125c282854689eb0f041d444ad86a60d4424b8b1e89530f541a844958ca23b3223cc6511c7911a63278ec8844b15a411240c588760312223c5690929072622381c881b315c406c40698b5601a2069c56301a511662b78524878f15bc1e3439f8ade12b2028c55900a10d762b68680862f15ac18b435b8b6e021213cc56304f1041e577810686b3022c0164345811603e420f806f2342144418141f783ee1b22176c23f17110b8e57785028543104c501425788262e8212ac38d0b4108a62aa82a0843f159406c85510aca03a413c838d02fe14342d0849b090506e62b282e282d706140a340b5882a0dba00cc16b0a0205ac114864b08f202d422a80191f4d02d6114847902d63b7412b87e70e621f748c883bf04aa153410f80b5002a116452881b91dc214fc769421f816a11e4114816b043e09542db8ed705da3dca12ac0b50c9e05ac00a825508aa11a212ac0b508f2193c114816b002a00647d48b77095102d623c822902d602d476d837d1f2108a61cf847902d6087c00a82290c9e13d422a8255096e0d741a2835906b609ec8fa844e84ab3e8c2758fa8845305ac1cf8479043e005422c84a90452004c12a91ef1ed113d67718ee909d716a45bb44a980263d92244c64b1ef111e61cf8015043e16d4325864f02d611e45bb8fc888f305ac32585de88d33ba45bb845980263b521cfc0b502d613da14ec00b1c9905ae008864b02d602d480b416b802202d4325846902d611e400c416b843e11642da816b0a9a02d482b800f073d05ae10f84590b5216d42db854d016a193c325829d08d2122425b801904ae11543ee87e7001e000c8d1881d0e6205aa244c1b12216003c1a4908a88d3087c22c85a90c9602d488e429d816a0a747834459802202d400a864f0c9611645bb912088b3192c00780b5211d11062b79214886305d45b343c784ea08340af439f802a422c25280031b710c1e2d0823f0a850bb61ae87c2854315942bf429d88aa42fc00c90c2843f09f4008821e8453115425b835d07ee0d141d587e306b61fdc227421f8c96194405a9122821b12e488640b5821a02d402580150ca2193c90a854f0b5a457c7e0800f001242b42568ec4816b193c32580b5043e15b486e421f816a194432590df002a192c025920f21b102d605a810d821a193c2b8856d0c9613f2086c64f0ada192c7e440b58c9e194400a854f016a043410f85a90a71087e327804b2156003c7df410d816a00542a7864f0ca2087c2d485ab01e240ec798913b08aa002425b80031d9e46546f083bd0782129471f907d021a03dc0d687b4843f00542a7864f0ca2012c8198f2922be3efc22a85b50452000c25b8dd7001246542528ec3077a0f042188e38816b00542a7864b0ca2087c2d480b51f96003c85a40b58ca200542a7821f0b5216ac040864b067a)) (q (ReplayFast.packedGroup 6 0xe6c0888021027a05741038a9e827b0cd41918257043502160b38335064602142b1813d01ca0d9c8f2839b0826086a09ec0850ac604462db853b06564854010855502ce1504299833506460adc8f286c909061c1433f821b04be092a042c5b70a8214cc1958335054203942b882b706b6120c088827302ba0b9c0f2857115e20cc419a81910b6e485409e808485cf0cc4097812b066a47544f781908543059c19a832323ca086c15b80170a6614ec15084c282cf04bc096816717fa0b9c1d8836300550ec6097812911fa0eb61d68013001e306a1d6cc110022321a173d21505ce059c097812911fa0cc419a812d0052062409e835a85cf059c2db812f05cd059e0b38bf507370adc02d43798086153a19cc5830d91059e0b38007183604bc09488fd001e321a0b3c12f025223f45af800f16ad058e6488651194d01060b180411929058e0b1816718e1027649b88c3013a24f2110c05700a907ce1e9849083d7159440241e1987e12dc66641758706489a03dd2090395015e0ba805700f615bc2a583b082eb05d403d91ef039505d619a83230a6615140ba842317fa086402b807b0ade10120bac05700f615bc0ed833104e6057409e813b02ea153c12581cb0d86078a05cc631067101ee299853b098614cc2a080570906072c0ed81ad025e04ac1958335002e0a6c05c857123f20fa41fa81e1009e0ef403d919b06f102e605c85f900ad02e60ed805715e215042998545017215c424191f9084e07ac8f181ca83d7156c2aa82208173015c0ed813101722bcc0038c1a8173076c02b85410a66121c2a2842515e207ac05c8b7d0c9e2daa05cc1f301722eac4698bfa817307cc05c887313e22f3a0f9c47108ee34720f5cb65178e33bc5fb8cdd017211cc439419591e623bc33488f480f734243238d0480c70ef4515405b8a6614ec0e2405780ae04bc094806d03d601bc30c861f0761015e02b805b19b200345e5405d815e02cc466405b83e6015c2998545084a0c8c03d81eb03b60cac19a805b00ba0ef45ea81e10ab2072c8f7819480bb015c191807b0a66151421281f300b614ec26181ad002e0a6c0cd879923322ecc15d8bce80b7016c1fc800b190d016e0d6806300ba016c413405d80ba0ef45ea842880bb04a4095894b00ba247a031c12f0252229c031889083e7015c0f941eb80ae14cc2a2842317fa07ac0f9c5e5195507ae0ed83ad03ae14cc2a2805708462ff419a8323042a06b4097812b073610040f98ce9193a2f6c5cf83f903d611aa0f9c401066a0c8c10a812f02560cf40f98bbb170207b4235c94b006e229a0f9c33506460854097812b03e6252c4538429806e2e3c0098b948803178c5e3848f19d10eb6195833503c204bc095804f077a14cc2a2805708462ff40d683ad0bd632ba1d6c3ad19d234042dd8bda875b0e6c24785e3178d0e6e645800b1795015e0978129066a0c8c02b837517b1015e0ed832b066a0e6c0f081cb00ae300c2ad920917b6002c64e439b83b6072c02b812f02520cd419183e90ad2085464e800b00da2f6a1bac12f0252107c0374197898e005a02bc057066a0c8c2fb8215025e04a403683751775015e19a83230bee0854299854500ae109c1cd83ad032d0fa62d486fa8763076c19583350df6153c0f0855b18050eb60058c8b192212dc61b439b8a6614ec26141f386620cac19a832303e207cc9064379997e191c6614197825e04a44558196867b0fdc1ff8bc685cf04b4015924d005107764dd819883b7077419a832b17aa076a0e5c5330a76131c0e541dd803a0cd419581dd03b60f942eb85e7067a0b9c5b1433d8a8204bc2a2812d067a00ac014817f24460e6219ecc85066204bc19a812d005600a40c4838d00263322173c01d06560cd40ee81db07ca000c60b401d877a151429d833d003a2d0c0d682e700322dac0018c2085cf00641738c6e82272f1c0048c1a80cb151429d8a6507d101060b4816718c9007619e832b0a8a14ec19a806503c2076c1f585d70bce17a40208379075a005c198832b066a0c8c15c82470dae1b1c0a3801d0226063a1bcc041025e04a400c806f16d600045e7429f8a6614ec262419597be191c5f141138a660c8c5bb829e80b315b42a7404180ca14ec2a2833d07d60ef42a0853b067a11ac19a832b03b62bc40d6812f02521514191812d022627bc1b883430f961ac4014818507322fd403d819508ba0de45c78bbb0082016402d89a486f32fd40058375801e2eba0cacca100162f7a089caf106620cac19a832317de002c0098bab17ea2fda032c11300ca075c0ca41cb802e0cac19182b8832b065400c8c9100162f3a0cac33d180604bc0948195083201ba0cac12f02520cd41918bd8821f32440078c2080cb0cf408981d7180606b41de812f02522bc40328bf500da2f7400c81e7002e0a6c66e8cb316d6299c58a406580ca044c0eb833d1806065408780150a9d0196089833d03ae300c0ca80650ae2056c09e922280cb044c19e81d71806065400a8064832b0cac19183b10b6a0ae400b40658a8a044c0eb806523f6145a032c545067a1504578839b0a660c8c8fd842900ca153c2b2856f08de06541bc8bd316da3384200837503950de62a2833d0a820e6c5dc8631117e29542ff8ae280cb15142998429067a15041cd812f025233a45ba8bdb06ea268c0e588a500ca) (q (ReplayFast.packedGroup 6 0x194478890280f3151419a85430afa01762b18ace806f03bc094812d00ba00da036c0ef00da3272039c0ef025204b448280b3015e2362036c2631a8d01960778129025a240c05980af11ad01760778129025a017201dc5330a82006c241812d003a04bc3bc853b066a0c8c2b8880f051200ec00b84c317ea095c10c403b803614cc2a08483025a007409787790ae20cd44078331032209240ae401b803603bc036801b01de0074097812d0ef2000c5ad401b81de01ec00e85410a6604bc29d812d007601942618017021e006c240877900062daa032c03b00f600740778331025e04a419a812d074216d405d8c091a2201943bc856d17ea2dac36b8bcf0ab603f403c8c6f032205a44434065807601ec00e85b5181201940778335064601cc5bb80bd042a00245e68bce80e70cd4198832306560c3400e85b5181203bc2a0854908fe129c0078c9080cb00742a085330a8a019201dc07b003a1504299854500e616d4604803b00cb47bc382855700ca146a05ec5b5066a0c8c0b382b70be900ee00e807b00e616d4604812f0d52198c1988335025a02f436b855b02221de40c8864b0075044600e8c090a820cc423f80bd06560cd4191830d094e0eb2039c0ef00f614cc09781290a8a14ec19a83230986005c15b8141022615bc2b68215084601cc088801119b1050600e832b0a7647bc16185570a61044e00b801d01de1504299812f025a044c0078c8b003612043bc800316d1044e00b82b7053600740778533025e151409684b702260fd42118779028246f40f3800f000610145af414181de000c5b04113802e0adc5fe8110803709cc00e85410662006c28a86c303d611fa088c0ef096e0024198832b066a0c8c10c8bdb001e2eec1399203061a0cf45e3847115ed01ee195832300f602c415c80bd0a9e068c5e68400817b15bc2b683ac81770074198812f02560cac19a832319ee16244f340ab87ee1cca052c567246d01ee00e85530a820cc423f85490a6604bc191812d053e005c12486850d120cdc24083750ef202aa032c28d0826120201dc3350a8a00742ab855324960cac29d85310a820cc423f855b01de04ac0968c7b1a72350c6948b790c6205a446f89331446288405d80bd028100e623f8686806b158c2a0853306620cd41b284830b4209e40728186803b03bc01c801d17ea000c01a837113de0fe45a84035806a00e400e8bf5015500d60778039007600d41ec801d17ea01941de8335025a17040b080090686003c5d587d117761e1457880a500f500ee032853b0a8a00d408883f2803b00d4032801d0a8a14ec01d8be107e500ee089805501de058c0328035003a15040978545025a00ea089c05518d203bc01c803507b2044c0b08bf902c7000c5b2411380ca2e540778035077a04bc09683ad022632ac0d78a8d00060dc40158b64822704bc09488fd022504fe1238148815710a407740398a8a14ec01c8034814b29a45ef407b81de00245db403980720faa032c03501de04bc09485450a76003c0088003001232146648b6317862bc45fa88fd03b62f841f54055802203ba01dc3fb055100e65f0806500ad00de4d380a711d500d601d803507f22f0a01ac03b006a03bc5fa8011199100d6299853b098600ec097812b02c601ec5e1816700ae01545c98039006a0784667403581de04bc095812d014a00d4464803710e901ee01d8c3f02c603bc07e80390736015a01cc03b025e04ac02a8039172500ee1fc803a80db0044621403b81de00ec00c8bcf17ea004466e403b80da04fc036803b0782311a01dc16301de00ec0b38057006a029401cc03907d100d6095812d006a231a01dc0ef00da109201ac12f025a239401a8870807304bc094812b0072247401a888e807304bc094812b007600e443c406d82c614cc29d817d02ce01ec036829b038901ee097812b00ae01540778003001e04b46578b9716d2322c5788c6b035e0fa4052836680db04bc095816302fa059c02b805501de000c0078545066a01b45c78c8116be0eb41e083b1035e06cc6328c990b5215641fd85ef00f615f2036c12f0256058c0be816700ae0154094806d00de079c1fa80ab0782072c8de84b7173102ae0f380ef000604bc094812d015629ac5b083a70fba46441a183710062054c4db80a511d905f60778009179603bc004800f1776000c5a88bd517022bc45db8bdf02fa2eaa214c003044300245a841cb825e04ac1108b90827f04fc5c341638542072c200812f025223f4077800f02c510960048bb288032fc41fcc00901dd0a86299832b0a760c8c05884c505410d9e1b3886c87d304bc094812b1332244401b8888876303bc094812d11ca02944cc4367825604b4461803711c90ce61958323057202c2173c5a723e502c614f8016815703bc094812d015602c446842a181da0ae20f2c207165507260d78198827f04445ea40ef81de30b209ed1d507dd047e2a88726822300745f040ef8c963082042c8f301522a72010c167066a0c8c8f2845b23ca02141ad81c9056e059c19a83230042086c077825700b503be2a0853306c2047c2414021a42a47941ad82b70b6e0cac29d8207004203bc1398583114503be1258bc1027e097a010d1e5242a008415b835b0b6e47e42a0853306620cac29d847f094e03bc19c4021a3ca0adc04281670b6e0cac29d8563249a) (ReplayFast.packedGroup 6 0x15241b685cd005507965c182c2835713bc2ad8475018e0b642f885f30b4e026a095c563025501be03a806f03560c3451841ab851628e203dc317040e07942d9815b066601ec0d542cf859e06bc0d88dec865706bc0da8e8686471c1458d43118a1a015c23d8422861b11141a84303860a0bdc36442f98d9a142436442f589c2141402b42db89c2141c9154275872a2ba4251802a84db09d41368054859f378c0d98e6e83e70f4c2ab925303e50b360e7836c828322141528140804b03541f28024855f0abc7b342c7811613c2161c57102b500860c2839700410ae6039835482570e0c095407180de0c0c03841f183e22054456924085530a9c7738f8b08aa3eca153c2a71dbe11747c142a788ae114c76c42a3842201d2150c65120a90a7e8208da302d24292020c40900810a4e3ee873d2311059e2b68166851710ec224806e842b192c6d541ff88160eda095c55306da0dac0958553039d048e1b685bf06d504862218016807f1ac401f40db8246048406d4197877a0fd40cb41f58ade0f1c2c9805483c315bc0b881c384e6057c0808b1a831b054c1ab915282a719443279164820304040a9830502e207fc02a82cf031a0ab40a4855b002a05560a191050ca243d20a1c6490c9643e2080c1f5020215240aa8144820307d4182817102860cdc28f832d0a5a129c080847e8287054c18281e103ea1b0c35f82310b4a05740e181428427192c8054153860a05c410981f502a6097402a82310429098e74d864f1d210986323912c84af192c7c942299d3e08863278ea6842b09140a285490b25054e1258153143d084e182817103fe015412e8215060a05c40ff805504ba185c10786210ad6092c0a9858b23f2084a10bc64b2189084e92c8b1d06f2084a10ac617041e18842b587050e16092c1bc850302a6478c8fc9259042700547bf80091d1d07d61828171045e015416e80a7015218fc00f824b04e6054c321832d163a152c36641e1855a0adc02a821502e309a40b841db84b6007a0bbc36f103605da0e8c0550a92029c2f68148839f143400b41cd8aa609e44548a1101d2125c273850d0256015a0e5c55b094900d61cb8035115107163fa87970f5a0eaa0e1c243114506862b8815c829b16d40a6419f863a0ca410c419794220e1445b409f9642083c33f862480f70bd403d409b847e165c59240998132238404d8a288133027c04c88e6832b03dc16d804e831f06c40d78e20831b0b3417b805483170b1c03d4187836a0f1404ac631012905f61aa84750a3505ee405859e82ef46e40878c0a82eb05a435c87c080b7016c1dc406587aa01920b3c47d06dd058e10a8074829b12fc1dc41418f321cac06e413f8ae247e460c850700ad04f62db85b3066d04be0bb817b00a904b62d785d2825710e41c78350825314341a88439002d044e397819a8207040c3288310822316d41b94017802e12b2087c01709f5030600b80c0816f005c05b40f9802e08a2028c01700a103be00b81c2817b005c17c40bb802e07d2059c017054502c600b81d0815f005c62a40a9802e0732053c017039d021600b874e80f7005c57e4079802e2cca039c017031901b600b818a80cb005c598401f802e007a02dc01713a9015e00b854680ab005c19d4041879a0eda01dc01706d213ec1dd403787a611d201ac1b9054e0a2c4c6402189de49642aa80c706a617842cf85a30ac212841498364803b15241b183508037155c53140178036005c02a8cef0c9e337200bc01d006a00dc2ad8021002d00de01a801d0ab600842a78037027d0086010812d003a04bc3bc801b0a8214cc1988545066a0c8c2b885630ad209dc0c7857d0082016c5fa8483043600ea020c01d006a156c198812d025e1de42b883350ac6063c1238146807701ec0324021803615042998483004100de2a6832b0646068415c86d700ad0086130801d006a156c1958323004215c49018017006e0ae40d1854e806f00742ad82b70dae015c09f40178a6614ec00b84c30dae02c2010c0210ad20cc4096801d025e1de419a803b031e0102010c01d006a156c198812d025e1de419a82610076063c0a2801b0a66151429d832308de15f4036807300ca17ec01b8215043600840cf8bf5032d010600e80350ab605142a0853b0a9e0dbc020846516e50106097812b0a8a14ec1d785d7027a015a01dc01d0a8214ec2328174806b04b400e812f0ef2006c2a0853306620cd4241803b030e010401a808501dd00ee01d85330a82006c241812d003a04bc3bc81290a8a0cd447e857101ca47e44078289040e109c2dc802124020a82020c5330a82120c096801d025e1de41988335064609dc0c380a9006b01042a98383006901060208b6d16ba05945af403b8a66150400d8483025a0074097877901de0cc419a8323067200ec13b818700f216bc07c82170426029c0548041044102a60778129025a263a053c3350662061c0778037014e021604280b3015e232a053c14d00822d7a042c0ef025204b446e80a7132501e6198832304ee0074299833508de085403c8c0700ca01ec039806d0bf600da03dc54106620e8c191853308de03bc03d8905148a2a7450285fb0af2349203dc54106620e8c191853308de04a403d899f137e26f42fd86691a8d01ee2a08331074603bc09680a9010a065446d85791a5901960778129025a))))) (q (q (q (ReplayFast.packedGroup 6 0xdac1c281390006368a09cc39b04e604260018ddc81b712dc0d8800f0c9609ec0ee80030fba1f8c0f481ef234620743778139026a476406d8251049e08740848631165221742e483c30dc5071606681f9017e1524041806d051e17dc11e820b06da0dac23683f50c96432425b864f04f6071486e87dd089e0c4439e845123120d3c1f18e18847b01b4244846300da192c11e428f80da02fc10584890c96436c16c823d80123a2a105c3850912192c0018daa819b01b48e780bf0aa614842a480bf04161364607838508da07e40d880cd0a920dac1fa80bf074212dc327865104f6192c7968f2f0fba1f8c3f3881d0fee1cc4227819b08a20a6c1a7816f077a2ca479540cd8c963c5405980cd1e55082e00184e883f302fc2ab820b0cd602fc2ab81f9041608f43258dd4847b02fc2ab806d0a92082c11e832f0c960bf471b864f035e456c0078349215108f632590d8841707e405f85571f5e37241c2823d051e0b64105428f80da02fc2ab90cd0a920e141b58c0f0a1a3ebc8a28083084e0bf471781af001e191c84d8349228d08f605f855708c6082e0048eb283f302fc2ab81f900063eba0fcc0bf0aae192c0018fbc822b08f427840d78a6a1274559842a814706c41298a570f061dfc394919922fa0eac1d3819b01ae0ef43d280a281fb0fd40f840cb861a154c2ab854906de280c1c080fe80db01b405980bf061a154c2ab85490196479415b8b3502de0aac08a850306dd032e036807b0196082c07e864b0ca2377c00290b481fb03f432481f785de3eda065c06d0166082c03d80bf0a920e141b5841b022a032c07e86492146061e0078fb6819701b40598549017e0e141b5841b022a01ec3258651019642d208ac54b23ca0adc31081f70a4d03f60fc8eb680db01b408a864b0ca2032e007800b000a39647e58d85040e4792036c187022a01b42a480bf0aae154c119855b0c96194432790af215242d4859863101fa47941ac8f6b1e02081c092829f1b46032c1ce4207817e15241c282fd06d60a3c1038908830f045403680bf0aa6061c32590a4830f02fc2a98187001e3ee20c3c64b022b01b405f85530b0e0454231806d017e155c2a481871dfe3fa484d8f672122000c6cf838505fa0dac70683f505261daa0c3c11500da061c29b43598702198217ec2fd017d061e0b28463017e155c2a4800f000a3ebc7cf8d7d030e0e1460784d31bf50bf61c2808b040e0d6208ac06d022a03f414aceb70c923aea08ac06d022907e6005909e822b00240058f6681fb02fc2ad91e506b60adc117821b063a0c7c17e8c40811f0a545a3406d811e152c036820303f202fc2ad825f0a3215242ab855304660454134836306f619248a48ebb2282453c7db8f230c6203f412989b286f73ecc0048eb686c7192c3288ecd00123f2a134c35b056e092c13482731146015437687b6811f02fc2ad825f06c6192c328864f2072023c81b4363a04e1924323902b011e40a20eac0bf0a9615241a7836b174a119413f81d486af0c7c0c842338f8a2d541b540cd80863c4411980bf0aa6010c7928f11019a07c21a1c50d0106109a19ec0bf0aa6010c88784631d610cce02184ed202d0a0e021828322290c960048f8285ef193c85e41e18c96440a05fc0bf064a00241ab8343017e002419241c385ee31020a1c79b248103361fa8084817f0d8c1d78143019a070c1d780bf002a078432583f0838705c42a481c283c3183432781e12205033606680bf002a3d3c0018d9682870ebc2ba833281b3154406c40cd817e0054066837b067a00542ac83a321e103360a180bf002a18342de83af0c9e033422c9102828716f41d785490b1a00542a580cd14a605cc106815d02e2040450f824900aa0b743648142875f0ebc00a9087075e00541db40bf875e005405f9087076f192c84440bf875e0054021854b0a3202fc19883b6817f02fc2a483330aea0d8c33680151f0643d40018daf0b1a25dc098855d0c8e050c87b81ab04e60f1c1ae815d0f6a04bc0d681af0dd6386c05b85f0817f192c199857506c600542a4864f220606ac139815f0f6a06b40d78e1d017e01ac30d830f009a0b5c12543b98c9e43fa1dbd0e321720b8c843437b86f6156487e43af875e00541d8c00f1f050ebe00a83ad8c96003c7c543a3802a18f21c7c0150bb502fe1b5836f0376100c24c80be86cf0d9c8744363871e0d8a1cdc54905d50e561758e80864b0054192438f802a010c2464375891a438a1b3c64b21d50d960d881f0867705840c34333802a0ccc26b835706670cec1998363802a010c8714333802a0ccc2a880d906710cee1998551002a010c32590e501b20cea19ac64b06690d5e00a8f828687005426b433d8c96413a19dc0031b6d0ce60018dae866b193c881416f8a9605bc38281f702590cce00a90ef002a192c87d43318c9642ea042c54906d6152c2a4836f077602141db41bb86de06ec0384307860e166a17fc2ff02310cb66f581af1cd909b60fe826d03e904fe26f8ba5027d073e2b8809d981e0e1404181cf06d5020e041881a8133026404e403b882a00ea18bc273096901862ad806082a7192c0a9430d8ad21032155c5af09f906a615581a881a71554069407b8ad601ea16cc41f14050a2e2b28b0a835715b4357409b8d12143c342406181aa0f940eb806101ce026c90f81aa840f) (ReplayFast.packedGroup 6 0x193c7c641c58c8e3ada0ccc64b0c9e43720cac2cf1bca0cac735413383622024099418f8ae21464393418d811606520bec3d303e6049c1aa924908c905de1a985cb06a105be323864f21e9059e323818c82b709fc24f80568273193471941358c9238c2099c1b10265047600580131bd1045e00a91f0822b079c0e440ff87821a6461840fd82c2079c16140db893a0bd2066c2dd0bd23122031c3210229013e026804f035a018a065c3c50ba1007600a83d5237212a406583b5142200745d2837f082a1044179805681970054057854d076605da05fc64f1ce5028e3279042810b09fc24f841700ad011e00a854e80870d6400a836b02ce01cc02b9249076900ce325801920a5005600a8033017e156c1c78f54802b021401980bf0ab6002473680150a32071a00ac033010a02fc2ad80091cda033482f855320ca028c0218047002a152482480cb20d2000c6cc838505fa0dac30983f5078a06cc3b58a991651032e2ad841f0196192483740cd817e156c019804308c607ea051c033002a1832042c043006602fc2ad85490012003c001864b208239c46cd82070c9e057c139907880f7192c83a4043817e156c021803300db41743259058808f02fc019855b002a0c5405f855b0066005431b40338066011c021806d00123e62036c033008e010c325803d80123e4a019c043008e01b405f855b0066155c0c7807b0a9200f488a908d0f6a191c1399116807b010c023806d017e156c0198557031e01ec2a4803d010a1dfc52b908f0f6a09cc04cc64f224100f6021804700f6021401e8388810b011c289403da2fa1ac4021804700da02fc2ad80330aae063c2a4864b1d4a388c847819901c21ed40f3803d04de01dc278407b808e010c007825700f501b6023804300da3c443258f0e80db01b403d80470086095a03dc04700863e62036c047017e155c2ad80430a9601b48629115001e423c03d825f0c9e194489091230b4a4894134406d808e02fc2ab804300da192c888406d808e02fc2ad8043010a01b404c8009006501b6129806d008e010c2e787830e52003c8d38457211902663258e1e810b011c021864b023a4302036c043008e405c3259010808f01b404c8085058a021404c8501008e0264051901f00120cca051c64b0109011e04280990a02021404c84dd010a02640078047013f192c7f7404783f2000c04c839b04e6011c6c986471b29011e1d080bf0a92011a042c09903f201b405f85530a923fe479e90211dde06c40428003001e36440238fe8810b02cc2318085204a03f4731409980da026404f8f750146431c231822281470264036809f1eea07e40018da9014606d470b82fd0445028e0368099013e43447848f75000636a40fc8a570f0600243928e8523120bf470b409f813202fc2a98549019a027c78c8fad0006003c6e380472131027e0fc8099017e154c2ab854b0a92028c1fa836f06d60dc41c280db1f6635f40ba80010c8e3ec40028e511f6a027c7b340db81ae07e4001800f1b3e0e6c32382731b9d035e0018dcc8147033404c80bf0a92036c05181351e3d028e06d80d7013202fc05180031ada0e1416c80091c81028e06b80cd03f206c404c8a570efe45f40cd88850536028c897816f04c1028e06d80d703f2026405f85530ab6028c001800f070a367c00484471ac1036e06b80cd03f206c404c8edf1f663e7c52b87830efe46648be87330756066c7db84ab0536191c0968fb481af033404c81f9017e036c06b8edf1f663e7c0518371070a05d46be40d781b602fc0fc8099019a035c2a4811701fe04d6001800f1b9a427c023c385008e303a08bc1f90a9239047898003001e35b477f82fd040e056c19d8df081ff07e431880cd0362026405f854b14ae1df43bf873522fa1ad4300819b110a172437b829b0da21b2489780a300060e146e840db819a02640fc80bf1e3a44a47d8914b0146000c1c28dca81af0d940048fb0819b07e40d88099017e154c0598463010a0fd40668fad1f6207c472840cd81320334004833c819b07e404c81b1016602141fa80cd08c6152c0048e411d6a295c318877d0efe1cd48be86b50c02066c44285c90dee0a6c08b8eba819b02fc2a9913d229607c41414099817e154c0fc81c50362192c04c80b308c602141fa80cd0aae152400780030012358c73d8385181e0e6c0ea827306020b6c1e8889302a503367dc8fc303e2396204cc1f9019a071432581b1017e154c2a480991f4e3ee43288fcb0c9e3f2406b80db1b0a0e14023836b1ed60fd40b2827b152e04d206dc099017e07e40e2864b1f4e06c43288fcb0c9e3f2406b847d0aa63ee403687c102d21e0c089919900020a6c13d80051cb205bc1fa8f6b095e0e6a06bc549017e0d642a98fb903f20db4607828d06e236140ba8fc28133192c05f854901ae003c04c836f181e000c6ec841f0012358a04cc00301ae07e40e2864b017e152404185530aae02641a5838507020d341b08dd91b4603fc0be858b0735026606b81f9019a07143258099008e193c09c4099a15e0b640048e7a808f07e40d880bf0a92020c2ab839b04e609141138123005614d45d2834f08560124023809881af07e40e2864b017e15240418009001e036c756909300060e6c6e18273070a303c0918ba501ad036e06681f9038a003c32580bf0a92194432780db07ea)) (q (ReplayFast.packedGroup 6 0x33401740db8c9e3592066c01d0032002c057c00f1c95025602d856303f101a6017805b012a0444034409780123dc204ac05700b600bc2da85490ada02bc00c82f6810f1054296840280af015c0fc40698c96002c745405780b600bc2b6856300ae021c0598095000a01a40d782fb0c9e376a04ac0050c9e374a043c005010d01ce2da8ac1098210545cd822b00e60da2043c64f1b5901a63278d5a80af016c2b1856d016600bc2da8087173610541118ac10982081c02b838b06d208ac0348199001e00647c482551bed021e02d856d0a9202cc01780971422021c1de80cd02ca002c0ca809505f611a204acde51d12025474340cd8ac615b4005864f1d7d025e02d85630166025c066800b1d02379c12a8e96819b002c74940698c96193c8ab405b8b6a011c017805b0c9e01a42b3800f1f3501a60078f9680b7016c017814b0bee01a404b80db023203340a68572819b193c2a485b50ac2439c06681ff01d905362da82b706b6077c17482dd176a047633e824a81db03b40a6835109820e4c02b4119812e15240be808481b7016c01780db0ac2192c00790c51c4606bc17d8f9481b7024401740698bee016c017814b00d2026615b835b23ca08bc10d831d063e0caa034c09900d2002c08e82551d4102662b0800b0441016e01785b500b6017c0428097803200ba048c64b0131016e2da805b0032002c7474085801e3dfa034c00b1d05016e2a4883107aa016c53a405f8a9220c48dc8a7500be0212017c1f9059e158c2b4814b0b6a01a419d833d005e2e6c1968302805f00bc0078fb0805f052c2da832d082a088c56084c100e2111404b805701220e2c1b480db005e062418f811902c50cb60058e85065a0bea19ec56308950cee2b4856d0b6a0adc1ad91e5019a08bc5cd821b08c20c74195caf9188101a62a480690b1e16d40578569065616d45cd833380160cbe0078e5086570f6419590f30096450a195c3d906562b04197833305f606c412cc2591f5d0cce0028da8865f1054258432b80163a1417a8eb280d316d40578069001e3e0c18ac04b1f5d0c0e0058eb4840f10542228070836b104426091ea812b06d404a40cd856e0d6c8f280cd040d0bae0058e9e859f003c7c94255835e0bea0fcc5b5008d040e32391148187027c06181030c9e192c0fc8fef0ade40da0fcc0130185040e0098fe90ade0902061c09f0186193c32590370ada405a061c09f202215b4120409f83f2040c08b809f03f2040c0618255053309cc00a815f02ba2ddc04d82030346092c14c83170a5a0cda061c0c3013e040c12a81f9022e154c13982c581361a7c155c27302ba038c0bb4281985e1464102809d00c60a22081c10304ab07e404f82cf0555081e18186c905f211ba0fcc20703f20a04103c0c30556095404f8207058a0b7c11a8315002209cc1758f40862b09cc1759014840f030c15582df04aa027c7fc8273040d0bb613982ea84ab027c06182ab1e6608d40088fd2846b04ac11a420785d6408a061c25505da081c06182ed013e0bcc197900285e716dc17e40c385da3fd47e880c304aa027c139831520060bcc195432f80223ce2179c2f3040d0c56061809f04e60bb47e88255062a0cae1759008862b005491185a9040d0bb600c825483e307f442141b785b206dc0f887b88187030c12ac09f0482401c18a825520220e7c0068e6284ab09048038315013e3f5c17690210cb6045c1cf80150536409473187272056408c3188254862b027c32d8ff9062a40440088f3c862b3f5c36c902306020a02188c35d035602dc07b43018b520bf600a922285db0a0432d82ed05363fe2176c27303723644176800720210bb636c8acf20450b3e00a8440853f0f043494255877e0ffc35988211052171c3558600842705fc12a409f8426027c7f442138b8a0a7c10982ab0cb60bb40fc801505be48548f782cf05fa0b14180864b05ea40d2180c00f1e810bf60098fd2859f3f64809902d1ff640bc16781b103da0fdc1de91ab03ba0d443ca844d06e20d7a176c2ed0252084a176c5c50c960bb217ac1b105f50a7e2e282130256192c009901684270a7c10981f98ca207e214fc28104270a7c17a821285f7059439791aa85eb006414fd007053e004c80842f38b520de214fc2db053d0b3e7fd902f059e404a094cc0f070a0dac00a812885db00146c942df8aae483a16dc5a9008d0b3e0d885de8557030c120429f8096408a14dc01524290a4e1268132851f480c08081e2846b09cc2b78015034216940e78b7703220c9c1438297027a092a04dc56f0d0a026c11a815e802f15b41c2836d010611f400b413d813604f2146c53d07dd04f634282fb0d8604f42ea42838c0219942c04089811200aa07dc2df01f509fe1bf80410a960d42134c52b0a5a1192130c0e1028107a60f48e2f035e419a0f4c1b303d2382212fc2370f21031e1ee80c684af06c4089422b8b6a0104560841506e608ac01d850514ea1524412809684a3158c1c18553060d077e0ef8c490b39093e3cc8725230d025e038809714620c8450440b983da02e2087c5ab006e01040878126847b0f6c1c8849084472e6c2708ac0843b192c32890de8417194472e40f18ca203c2103c651201907ee325849483f3192c81c41f38c963b320f8c59705d907be32390d283d306d40d88e1683ab37443248dcc838f) (q (ReplayFast.packedGroup 6 0x192c0088fca841f19041d441f58362081a0c8c5a504e6026c0ae82970b3207d40c68190840f15bc1a44075841e15ac59084190b6201d458082fe83e3192c6ef41eba1aa38d407f912e825f021c82c408f825e023a091c0031b9d043e0d782608217054c26440eb837e446205fd14d0c9a453a051c56503e1020e1bb8174808f14f434f8393060d00be0178047207e02bc0178224808f00bc2fb806d008e12cc171839f0b6e0b2a017c28b015e17dc036828b008e00bc1798206805f03ac2fb806d005e02fc0918083014502fe07585f700da02fc000810e817f39a411a80be81d717dc023828b0b6e0adc036810b0046028a017c5f7051601b40fc85710ada00ba023c23f0bee03ac162823f03d6413c2fb80eb00da15c402385a9042508fe0f5803281070e142b68c0f01060b941b541eb8bee03ac0f582c50bee07ac07580af087d07ae2fb806d046a08fa091c571070a303c1a18ae6824315c41c181eb101e2064091850d0242290a11fc0950bee01b411a83a4832f16d417e41278ae208d40c7812703fe203c1288819093616fa075c28b01d60a2c8248197209e01b4259906f1fae0a9477b823f20be149409f8e091eaa03f42c8423f8ae20624109c04b20cd065e14584b305163f5c824906f00da084c81f81ed050a1e648cc823f0076417c551819703b108fe0028d98842741bc11a827880df10545738571016a09cc1e381a10a3e038c8b6401d882a00ec00e806e80db021c036408f8052023c02a41e58ae2079411f8976827f13d439d91b08077005401d41278ae20a02087c0091ae500ee1c2809d104a086c01d4037821e049c09f80368077153401d40878022084c7aa8087053e0e7c14742c5815e40fa109c213058a00447a742c5803210ba109c21320d201ec109c21300223d32109c213058a0ff4061842f07ee053432787df0e6a00447af828f002a00d4139856f1eae057c0f38aa324823d842758f58858b084c82f821309f10a7e00680111c8d087e1458224805f054c01780a28427084c14f856f04e6087c2a986d705890a7e109821f006a0a7c32780071b390a7e0038d98843f087c109c3a104250a3e009855e844f0e9404a421f843e193c217421f843e089c2b780150dae00447b04227868241b210fc6a9044e15bc139837902be057404d85ab03ce0584346821f0ca241a482490671fae18c455385810d4a1e4a113c65120d9084e11384f90426089c017828b8c96194483d427b8ca2413213cc64d20d9089e82f8213005e0896837864920d5087e3249070842710fc81f4207803240f20fec009040d06e62db82e2836f386c0f48e2e822b08940db40d981b2087a07fc3c10ae203fa06cc279037219e406c40f7802a073a026c08b03ae039c07b804d07ce497a07fc0ff0d2605843cc81150585050e05b818c81d3050c13d403184f20e340748031037105fe14f8e2e80d715c4035406383fa018c161403182fe0a2c113803081b3036410941898b560dca07ec571011606ec5ce83f5058e079c551406b878203fc07e8188806301ac018427f8b2606841ab8a3c81a3023c06840c786fe031a12ac1470bb20522127c1470af60522118ce9d0c923a62117c3f50e6508b6139828e80fb15b403e41e98ae21b620c9c19303d1018e1188062808715b4021406f802a01ba115c0150599088e078822c81df005407741b78ae206da0b3c66302cd04fe2b8813e844300548f140f589ca03d210dc3cd04fd04861c185530242213a109c5630425081e4208d7683ff103c40d41b5901a113a057c0af002a017c0da8019001e3d3c0098f51002e021a0dac05f001e3d52057c0051872017e007801300be06d40578f931f5a00549048fb103fe3dd417a82fb000a3ebc0d681af1afa37ec188843283ff008c219405f801e004c02f864b0c9e13dc0118fc880bf004c0da81ff00be192c3278f99002a081c00292090436360c6c382f50132360210dc015002e3f22103c015000a35d400b8f7a8403005490441ff803200547c2864f000a3e547dd80171afd077e325864f1f91072621e8434838b004c16741b5836a003c0098f9302563e0c7c9805d062906d6009800f00be04ac27b41958026441a0c4c1af049e07220b7c16f21ed05f61ef8dcc82c746d436941038206445a057c013015d008e00a8022815f02bc005832f002a058c0078e4d2412395a0b1c1630032003c0be8e4905ea193c72d8e4d1c96026472a417d802a193c90a8e4d0ada396a0b1c00f1ca502be00980ae829b0fdc13d40af801605340b1812b015d058e0078e4c829b00640a68e9f0096158c5678eb2829b006401e804b00ba00247d7412d8e0a16bc09681198d92138c29840ed8c9e192c89b40cd838a3ae205dc64f0c963b2a04cc56d05bd01a62b686d6805f004c034802f013202ec82c8073209d02ee0348099005e02ec0398200817700bc0078f50813300bc00c90590b6a0dcc2b68095a0da191c83540878c9e3d7a038c64f20ed01a6017800b001e391a02fc01909ad016e2ab817c8093002c0028d60805f004c2da805b005e06d4034805f173610541ad804900e101a602d802f0296017c2da833b06e5017e02d802f0166052c04c40578c9e396a017c05b00ae02ec059802f0b6a01a404a80cd06e62e6c02f808707b2006407680051b6903b60028db105ea36ca066c05b00ae) (ReplayFast.packedGroup 6 0x1060208071010e443c88a910700860b7c2b78178810f002427b4071807a01c42b7809080e30a6c10b4041846a01040048432808300240ef4037806e15940fc4037808200dc0cb8374806f0b7c01b856f02060b7c2b78037012101062da8071008207e42b78091020501c62ae922316ee0244871406f800e361a000c001001235e2021d1132222010c1b240638ae209fc90140418ae200542da8041017a1044115815b0571010e3568e9e806712ec087401b803600cc2d482fd008500ce00d8043037204542b8811100e2018c1e3803303220bf42d282730156480c0d0824b03ce0584126828705aa04dc02a878305ae01bc89390f102fe2a1c349406f8096058c85c403380e200cc00c86388067010c00d807103720064198801b0086018c019801516ee09cc05592030342092c0f38161052500ce038803280c701c400d80430ae204440dc806f010e0234866912721e203fc0db8faf00c6000c6e4808b0c6a2e7404781bb086a06341fa8371077a20e2046c06f00e2010c025816e810f01bc0218115032101be038806f00320ee2037c04300e2006c0dc801905ee010c0378071010e193c0f481e0810f006c0218571022203b2037c043022a01ba038c043046a01c4021801b03720f5c021811500e2021c07b809f012a096402180f702fa15c428e872500063b7c79e8fad01961f046fd877f22fa1b4c0f382c305120ca411b808d061d027e04a80710036010c08a82350ae2044489391290372431c07b912d1b82021c892863102ea05a43e083710efa2b9c353873507ea0a0a04ac071008608d404a4071808608d4021812b002a073c00d81b900e215c4088809f00c60a240f380a1016a028c0cc40b58c9e375c0018fbe814712dc0d886d303ba1e641fa91990ff247e415d846d036902863278fa900063712043c57103fe028c1c1880f103209442a9884d02f501c60218115046a01be01780708087010c10291e50035010e021806f0036021c00a84eb0205021e021801b00de00542758011086501be0378031003501be021806f037d01d600890c080df010c0379111025e06c4103810280df010c097806b00223ebc0fa8fb480d70044203405381f6028407a86cc8087006c0298015008613ac048404380a6085c00a80530086006c035856f04e62ddc055815d02be092c0b081e7049a04cc26d406b8122014e00d801523fa014c32580111ef1014e00a801b00a613ac03a40538086006c03780870186192c029801100d502ae2b7827302be0574156813d052e09b2035c1f51f79014e3278053002206c47d48fc51f7601ac1fb86310fbe1f743f391990e6a2074398851d0c0217240cd854d0d2d021e00a801b0b6a2ddc03ac01103bd01be00c80430c9e192c03790fd03ea440a037c64b006a15da035cfa9029a3f12029c0111f7d010e00d8043002a00bc8fe905a8087006c0438c59074900c62b58220803b2ca454c8a1c8037010c00d81070062063c093801d21f2012c8a440318086006c109801d873e059c245401b8086007408a801b1eea0af40d583c704e60cdc0d0916d052e078c00180311b51006e00e801b008604540c8806f018601d4055805300d606ac1e38273066e480c0d0916d03ce0a5c55381e301c6000c3cc803115ce46641178dc080d7165407f813901fa1934091405381560074021801b022a064403780c300ea012c04085711dbe3e7c7d7806b097619346fd8fb503560f1c1398337240606848b6868b052e126c13680531f660aa413382d704a629fa055c01d0086006c08a819100de030c03a804b03d63edc8a482ef00c615c40458b9d0376023c20e8143071603940688ab280eb43e48748f0d0972043c70d80fd00e901be00d8043003a04542b88189082a02d457381bb018a01bc281852b0a0a0ed41f9808b00ea012c12c407586723e0a00ec043037e007403a87b902c22c842b58015049209cc2a785a704ad007602182c9008604bc00d801d018602ac88c90e3220e04347c982a502a2193470f91170ade09cc103815f035a079c5538799000646646dd864103b102ae26781930ade09cc0af81e705e22a9c3cc9199015609e20c9c22305e10076021812f002a0a0400e864d222e2ddc10385ab0362444200ec015047e15bc1398b770f6a16ac0d884d48037006c00e823503390076021801b003a04ac00a81cf0ae208d403180c30512079c0fb8aa70f3246640c98aa303b20fd41de8ae723f20d541c082690905064e2498f9e832300bc834401b832606442b58b210f72092413981610036067412bc4850086030c14082a5050a095c7d7801122210a1604090591eaa14948368477157d0a0602182128323010c0c881bfa18200447ba4191808604bc0c980c304260a04787810d021e387c0df911101aa0f943268191222d0a06111856f04e6057c0f38aa70f32466413c80ab099d09e60088f9e844700443268fb48327010c164804300ea04bc02d8213032644440dfc1b1040e06fa0c9c04300b601d40978213002a193411181b10326451c1ea84a9032315bc0c842238022081c7da421385e2446205bc56b0035010e021801902a902c6017905080a702dc0588052808719441098235002a073c111864f0006378200ec57103fe105405a801d15ce010c24c896e8427194410982618c96448a109c651042508fe00882228427)))) (q (q (ReplayFast.packedGroup 6 0x192c1b380e501e5007605a808723de0114051809b01ee02f40a481ad015203d400e40f7813601140028214813702d404391ef008a028c07580bd029202a404d80f581ca03c600c83ac81d7011404fc00501e101160a78087008a003c7ba4045816a028c0228149017a02a48f7809f01f5028e15982710495027e05a804523de093c0754045829609540a3832704d60a5c12580450a9e15b40644087816a097412d80f5010e03dc04f80a301da02d412e825b01ea03dc04f82b3011e028c043819901d3193c325903722ae456c8b0800b03da02ec074808b07ea28648d0408f8b5e023a00ec64b1c32436c86c90d7218a0f1400e40f7810e03dc07680f7010e03d432780c701ca0cfc325903722b60df488140f781ea096c12e80b5014601540c0857f0cbe02b2079c0132211026e32580131c46447c88d809b2239031e0098090810f096c05a80f504ba021c04f80a3016f02dc00980c70c8e45140259114818f451c0259116816f03dc0b780c7016d028e15982710e122c6c2a68860810f021c07a825d01e6028c78490c7219a432c70b8ff9219e0f14070863100264304072852307da25d2051c25d01e6021c07a824d01fa028c87480e5032903f607580fb9e363c6478e809b1be103ae009800f0a4637ec07580e101f603947d88fb31f5e3eb413382a7063503ee88991110136443a043c25b04ba02d404380b5241203de009810281eb001407880ca80fb004c03e8dbe810f04b4121808681e3003c26640eba042408c04d90248147196c89591271e26028c71340e5870a2844412817709ce0a32071c247048a0c22042c0190109036e0098a2481b32cdc61240d18ab6086c1c2803b104a05dc13a84a30472024a065c00509a103260098a26810b004c04240b585a2006405a8154818b022c18740bd84b6060a05bc09d070a20942b4817704d210f424b842706d102d605b80b50ab602e400b810a81731944002800f1b1102de009806d016b004c2ad810b0412005c00281d4805b156c01640b18c9611e2055c55900aa029c2bf40a388ba10b2050c21108421c3c314409f80aa02a42bf409b83660f1405c402d804200b2014c18507f605ac58e80290cbe0a44064402d830a0fec1cb8b1d0cbe00b2014c145163a197c014409780260baa04ad10323de4402047c70d010502362db82b50e12020a043c5670645020e08c86ce80fb00143278dba80f707b411d40658b6a0192038c013001e0a72006c651001901be8f8810a80db19441304063843a0b2202bd13d0c924502022c54d027900f60b8822c806340fc00dc01b000100363259158800f0c640038001001640fa003c29f079e0a2c017820100f500060068001000e08d40368007000231641458030801b00340008e6d001a0004294400d8002003401e8019016100f662c8019054100c60008224801b00041d24007844e0006003800d1ca20044006800700623aec0378eab00023a7c2b8803d04e60bf400a92031cc6012c0f3853901023acc2d387271d6a018c51e8e8503ca0b4c18282a515460114563403d800e003475c807100630034003803100223a7a018c00700de0034755800105e63a140f483011d6500360068007007a001c02b806f000200c404180091f6a0bf408b85a700f9020e17e85a70096449a018c031000e01bc00080091f3e020c13982fd1f6e3ec49018f3d00960ffc0f38aa31f5e16b47ba4083800e015c0048fb48063001c01e8057000e01bc000800905e600c47cf82db00fb3dd40f48fae80df001c03783cb00de001c00082fd0b56012c759406f801a0024003800100ae3e4c00a8fb500962ddc2d58fae80af001c0048406806315c42b79116800f0064000c007000200c40088e4a808f04d471a40418ca207c201ad1470c9a4522018c00d0001001e0038001001a0f22003c001000e01042b58035006209cc160815f06f2185c58d4041800e00d40008041008e15bc13985a50582057c10c830516350106003803500020104023c00d0c9e004472d40078002011c02b8c59001a01bc0038d5c806300c40a94047808e000402b800d0106018c03e8011041501f62b782df002201f472b4083800e357a03ece531caa020c6ae406f8ca2000c6b3404780ae15bc1398041022e047c14d8553008e0aac04d40578002193c008806e808315bc08b829b0531000600080411d1e08a474f80570ca23aa202bc56f05be0a6c75181f51d050106000804104620004020823500ae3ae4038c64d1d75015e11a80438c9e194476740418082010c2b882fd04e616a42db83951d29010e13180418082394407b80031ac1010611a805701ee08d400180da806f192c3278ddc8003000402080370086438c0758117016e43040fa91108087010c01bc041006e0bf413992030342185c30c916d01c6280a031c2730b4a0414922819f03860862021c001008501060208001007a010e32880091f39010602080d9006e08d40fe40418ae2000401b8273240601040318a3d05820c140f1404184e6068490182fd0ae2080c0d1824b050e078c28f807c806f00042648001001203c2000c031006e000402080091efd01062b2805d00820c940048f8705da071a020c0970aca0a6a000c035000208d40904037806e01041ba8325008600247c48f811f0a0ffc1b283011f0d010e021801508820cc2021c2f305ed) (ReplayFast.packedGroup 6 0x12c84d85a90b560304851806700523834152813e8013005400380031b3e005c843804b213616a42d590a3005200cc0068e0c8003005400d8171005a00dc7da8039028a051c1228159003e083400480008073006c0b98122806f006c00a86471f6601ac88a853f01ad00b60168273006d00867ba807521a20014840801b01f200f40f740058072001400e8015005e4124825802104f500e6002805f00c500d60018d9f0022423477f8035210e14441a387cb0fa21ac439c9187234e06b41268015029100d62ad801708cd0066325800ba13e002c00c90888017002c6d180031ed5002e00a909f001600447b5400ba11e005c005402980524242003c009001e0c4a000c001000e00d4016c1710ade09cc2e1824b002a062c0a44007800e00e4139802c80730004003802d006f10c42b783170202057a016c02d061500d6066802d8c96001e75b802d006a001c00e8e7b039615bc05d40078036001c01c8e7a806b358c0018e58805b3a6400c8eb6804300848f1402b80420a6a014c64b2125002e325800a804315ac2b38029003a0082014c0290ace089c2b38024805315ac2b380218042159c2b5864b0c8e4282010d0b30c9e427a005c64f2165001600280190666001400c802d0016001401087230069008600580210196017c00e80c3029e061c006c08b09760a94015400b800a0064002802d0042002c01481af001a062401ac04b006d00a602f80468017008402f801d0016030c0078edf1f3e00cc7db400d80be15b42b18569097a0bec05f400b801e37ea002c021005a00140068029006a00fc094856d00be002c0214035802a00d41c281c9104900d602f80b8801b00b40108005007e003402f8651001e3e3a006c035035e073400683850ad20c341158a02806b017c058400d8c96194402f800d05f6458a002c02d0042017c0658053007600141d88385025203542b6805f006a0bd405f403b80be055400281cd007601040058eb0808301ec0b28045009900ee0e6805f003a00ec06180490082013c8a08f1900664492024c1af002a38d400b81388083059402f82fb02260a948a74005800a01041a285690252015a002c0050091015e0058e908093017c0ea404180920102029c155039a015a027ce1b039a38b2020c05f0016010201fc005007d01360058dea807f017c01f404980be0b64024838502a9012605980051b8202cc02f801d1aae35b46e88033018501160d787a8808307ec14a403f8082075201cc05f00720074003805f0ca20a5201cc1f31d7500b60108013059e017c036402b809e037c06e81410dde06b43f1820e8043008400e80ae8053017c0aa402580be042a010c21f003b0074028802101e202d400e80250ab2003c0e28fb300d21612012c01d004202d4012805d005201940e24025803a009401080b5029600ac016803900ca007402683328073156405e80e704ba02ac2d48709009a01fc08d80e2805b0084012801d016a00b403280b5003a009421b802d8ab202f42d48053008a0acc13887090d9e1b2437484c30a5a141401c402b803a1564173802b01ce075c12e80c500e100ae00e80b50ab20b9c2d48053008a0c84159870d0d9e1b2437484c30a5e14b42858507073202241518092805316a422f40258042032c00c8a3a8043007402d80290042003c0ef4021805202d400e82df0b5215640a5802500c2032c01080bd0ae628444128385077a0f8422882690b96128c015823900ee074415984c30d9a17a45c6824d04820e1c0d391a701c200fc3a84025816a00742d4855905ce00b40128053008a0acc38686cf0d924924261826906aa17740508096808b156405e80ab014e0ab412e86eb05c100b600e855905ce0322014c0b5003a00b404c807d005100b62d4845f0ab202f411e802d04ba0364122824701561c2460a8687249201e2016cb8d0146029a014c01d016a0264064401d816a00742da802d056e07e402280cf010600a40248b13185101262da804503f20adc04380830052481459c864309fd00b6024802d010a019600c833480930214024802d001e0c540b74049838a0214063402d810a023400e80b50296156c03286d7009200b406885728093007405a808501b601cc024800b0175012605a801d01b601cc0244085803a02d404a809b011e021204dc01d016a071404ac01500d1023e0478095003a02d403280d10026003c27b4095803a02d4047806501a20712047c015011e007405a806900f9023e00a801d016a01a4064408d802a023405a808f0bee193c32580190129023e046801d0ab6029405980c6811b007405981c4803b02d400e85b7008a0adc041808d010e023c237826505f1023e05a801d00520a6a043c0870535023618291e4810f16dc15b8045010618748f24045838230d2014c2b70b6e06a41ad91e5010602340ed811c803b00740228555017a06140698071057e00a203ec013000a13ca022c09f003a155406580d3030a02f405680290116025a01bc00f1f5d007600a8037003a06641eb4037806e007407681bc806f021c00e814b008a00dc05e8149028e023c05480e9016d00de00e80cb006e000c0ef4045816a021c00e814b00fa02f40a48147008a023e506825f063a09dc125407d816a482400e800500f9011605481d30566023a00ec01d016a021c02280a301d602f40a480a90032)) (q (ReplayFast.packedGroup 3 0x7402880292136001c0778e0d078a00d2003c003000d006e0058003001e001400d8467000642740188001002a008c02c856d00ce02042d6909b0096421c095809d213208cc09284cb004d006e001800f000a0044846400d800a000c2e28fe880170004004c015005601ba002c64b0006003c00540038002006c0ab817103520154158826f040605b4125813b03490006001801b005a00140ef8000800b00043278003000a006c00a853f005a00043258108800b000c00d802d000200440484003800a0064000c001000a119c00280011dfe3d9c7f48021002a001c00180111b3e423402c81ab002e0d7400490870062) (q (ReplayFast.packedGroup 2 0x3e4c02c856d0b7216b47cf80811f5e12ec0258f830256005c7d68233024a0594013400f80260022006c007004a00260028003055d001e004801d000600640034009800a000401780091eb5001e00280031ece00747aa4005801e001400080070b72000c00a8011211a01642334007801a001400180010036) (ReplayFast.packedGroup 1 0x280070012017c13e800b000e002402f8131000a000c00080151e7a3edc7d8800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35308 : (runProg 6 (evenMask 217) (s35308,get4 s35308 0) p35308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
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
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h57 h73 h89 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s35308 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3724,(R Z7433 u77 77),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1184,Z5332,Z1184,Z1184⟩,⟨Z1996,(R Z6216 u74 74),Z1996,Z1996⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6930 u75 75),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z372,Z4763,(R Z7571 u105 105),Z372⟩,⟨(R u32 Z1430 32),Z5642,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6402,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3045,Z7108,Z3045,Z3045⟩⟩,⟨⟨Z737,Z5037,(R Z7763 u122 122),Z737⟩,⟨(R u96 Z1605 96),Z5828,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6614,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3234,(R (R Z7224 u74 74) u122 122),Z3234,Z3234⟩⟩,⟨⟨Z1027,Z5183,Z1027,Z1027⟩,⟨Z1846,Z6030,Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6774 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3493,(R Z7354 u75 75),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3816,(R (R Z7468 u77 77) u105 105),Z161⟩,⟨(R u32 Z1209 32),Z5412,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R (R Z6266 u75 75) u105 105),Z2023,Z2023⟩,⟨Z2833,Z7004,Z2833,Z2833⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4811,(R Z7616 u105 105),(R (R Z483 u2 2) u9 9)⟩,⟨Z1480,Z5698,Z1480,Z1480⟩,⟨(R u112 Z2280 112),(R Z6438 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3100 u122 122),Z7139,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5066,(R Z7794 u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5855,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z6652 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7276 u74 74) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1077,Z5224,Z1077,Z1077⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨Z2678,Z6813,Z2678,Z2678⟩,⟨Z3533,(R Z7371 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3859,(R Z7498 u122 122),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6312 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2890,(R (R Z7046 u74 74) u105 105),Z2890,Z2890⟩⟩,⟨⟨Z586,Z4904,(R Z7653 u105 105),Z586⟩,⟨(R u32 Z1523 32),Z5739,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,(R Z6484 u122 122),Z2335,Z2335⟩,⟨Z3141,(R Z7164 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z927,Z5098,(R Z7822 u105 105),Z927⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5895 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6688,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3378,(R (R Z7302 u75 75) u77 77),Z3378,Z3378⟩⟩,⟨⟨Z1126,Z5258,Z1126,Z1126⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,⟨Z2749,(R Z6856 u105 105),Z2749,Z2749⟩,⟨Z3618,(R Z7391 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z310,Z3881,(R Z7543 u122 122),Z310⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6346 u77 77),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z2965,(R Z7070 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z676,Z4953,Z7687,Z676⟩,⟨Z1570,Z5778,Z1570,Z1570⟩,⟨(R u112 Z2376 112),Z6578,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3180,(R (R Z7182 u74 74) u75 75),Z3180,Z3180⟩⟩,⟨⟨Z989,Z5140,(R Z7849 u122 122),Z989⟩,⟨Z1796,Z5982,Z1796,Z1796⟩,⟨(R u113 Z2603 113),(R Z6741 u105 105),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3439,(R Z7319 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z1145,Z5287,Z1145,Z1145⟩,⟨Z1967,(R Z6160 u122 122),Z1967,Z1967⟩,⟨Z2776,Z6883,Z2776,Z2776⟩,⟨Z3665,(R Z7410 u77 77),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3756,(R Z7448 u77 77),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1188,Z5363,Z1188,Z1188⟩,⟨Z2004,(R Z6226 u74 74),Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6952 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z379,Z4769,(R Z7594 u122 122),Z379⟩,⟨(R u96 Z1444 96),Z5658,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6416,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3049 u121 121),Z7114,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z741,Z5053,(R Z7773 u122 122),Z741⟩,⟨Z1624,Z5833,Z1624,Z1624⟩,⟨(R u112 Z2430 112),Z6622,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3250,(R (R Z7231 u74 74) u105 105),Z3250,Z3250⟩⟩,⟨⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z1852,(R Z6044 u77 77),Z1852,Z1852⟩,⟨Z2664,(R Z6778 u75 75),Z2664,Z2664⟩,⟨Z3509,(R Z7358 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3824,(R (R Z7472 u77 77) u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5436,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,(R Z6276 u75 75),Z2028,Z2028⟩,⟨Z2837,(R Z7013 u122 122),Z2837,Z2837⟩⟩,⟨⟨Z519,Z4820,(R Z7624 u122 122),Z519⟩,⟨(R Z1489 u25 25),Z5712,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2287 112),Z6448,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7144,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R Z7799 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5861,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z6662 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7285 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5230,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6100,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z6822 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3566,(R Z7375 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z289,Z3863,(R Z7505 u105 105),Z289⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5537,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u112 Z2074 112),(R Z6320 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7056 u75 75),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4916,(R Z7664 u122 122),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1534 32),Z5744,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6534,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨(R Z3153 u121 121),Z7168,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5104,(R Z7826 u105 105),(R (R Z934 u66 66) u81 81)⟩,⟨Z1749,(R Z5943 u122 122),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6696,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3394,(R (R Z7306 u75 75) u77 77),Z3394,Z3394⟩⟩,⟨⟨Z1130,Z5262,Z1130,Z1130⟩,⟨Z1948,Z6136,Z1948,Z1948⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6864 u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3633,(R (R Z7395 u75 75) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z335,Z3886,(R Z7548 u105 105),Z335⟩,⟨(R u89 Z1388 89),Z5576,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6366,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3005,Z7082,Z3005,Z3005⟩⟩,⟨⟨Z680,Z4961,(R Z7741 u105 105),Z680⟩,⟨(R u32 Z1576 32),Z5795,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3192,(R (R Z7186 u74 74) u75 75),Z3192,Z3192⟩⟩,⟨⟨Z1005,Z5144,Z1005,Z1005⟩,⟨(R (R Z1813 u67 67) u97 97),Z5998,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),(R (R Z6749 u74 74) u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,(R Z7328 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1152,Z5293,Z1152,Z1152⟩,⟨Z1971,Z6168,Z1971,Z1971⟩,⟨Z2780,Z6892,Z2780,Z2780⟩,⟨Z3672,(R (R Z7416 u77 77) u105 105),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3761,(R (R Z7454 u77 77) u105 105),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1194,Z5372,Z1194,Z1194⟩,⟨Z2014,(R Z6242 u75 75),Z2014,Z2014⟩,⟨Z2822,(R Z6968 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z385,Z4776,(R Z7605 u105 105),Z385⟩,⟨(R u96 Z1451 96),Z5686,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6422 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R Z7130 u105 105),Z3055,Z3055⟩⟩,⟨⟨Z748,Z5058,(R Z7777 u105 105),Z748⟩,⟨(R u32 Z1631 32),Z5843,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2434 112),(R Z6630 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3259,(R (R Z7262 u74 74) u122 122),Z3259,Z3259⟩⟩,⟨⟨Z1041,Z5197,Z1041,Z1041⟩,⟨Z1857,Z6054,Z1857,Z1857⟩,⟨Z2670,(R (R Z6786 u77 77) u105 105),Z2670,Z2670⟩,⟨Z3515,(R Z7362 u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3829,(R (R Z7480 u77 77) u122 122),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z5462,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6288 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,(R (R Z7019 u105 105) u122 122),Z2841,Z2841⟩⟩,⟨⟨(R u3 Z529 3),Z4854,Z7628,(R u3 Z529 3)⟩,⟨(R u89 Z1503 89),Z5724,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2310,Z6464,Z2310,Z2310⟩,⟨(R u57 Z3112 57),(R Z7152 u105 105),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z5083,(R Z7805 u122 122),Z883⟩,⟨(R u96 Z1653 96),Z5865,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6670,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3328,(R Z7292 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1102,Z5242,Z1102,Z1102⟩,⟨Z1905,(R Z6108 u75 75),Z1905,Z1905⟩,⟨(R u113 Z2719 113),Z6842,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3591,(R (R Z7379 u75 75) u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3873,Z7527,(R (R Z296 u66 66) u69 69)⟩,⟨Z1324,Z5543,Z1324,Z1324⟩,⟨Z2136,(R Z6328 u77 77),Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7061 u75 75) u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4928,(R (R Z7670 u105 105) u122 122),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5749,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R Z6544 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3158,(R (R (R Z7173 u74 74) u75 75) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5114,(R (R Z7830 u105 105) u122 122),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5958,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2549 113),(R Z6706 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3415,(R Z7311 u75 75),Z3415,Z3415⟩⟩,⟨⟨Z1137,Z5266,Z1137,Z1137⟩,⟨Z1955,(R Z6144 u105 105),Z1955,Z1955⟩,⟨Z2764,(R Z6868 u105 105),Z2764,Z2764⟩,⟨Z3641,(R Z7401 u77 77),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4742,(R Z7554 u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1399 89),Z5585,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨Z3030,(R Z7092 u122 122),Z3030,Z3030⟩⟩,⟨⟨Z717,Z4998,(R Z7749 u105 105),Z717⟩,⟨(R u32 Z1581 32),Z5813,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6596,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3207 u122 122),(R (R (R Z7199 u74 74) u77 77) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z1017,Z5152,Z1017,Z1017⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z6764 u75 75) u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,(R Z7333 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z1164,Z5302,Z1164,Z1164⟩,⟨Z1975,(R Z6184 u74 74),Z1975,Z1975⟩,⟨Z2784,(R (R Z6910 u74 74) u105 105),Z2784,Z2784⟩,⟨Z3680,(R Z7421 u77 77),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3793,(R Z7459 u77 77),(R u3 Z150 3)⟩,⟨Z1198,Z5404,Z1198,Z1198⟩,⟨Z2019,(R Z6256 u75 75),Z2019,Z2019⟩,⟨Z2829,(R Z6979 u122 122),Z2829,Z2829⟩⟩,⟨⟨Z471,Z4782,(R Z7612 u105 105),Z471⟩,⟨(R u96 Z1458 96),Z5693,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6430,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,(R Z7134 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5062,(R Z7781 u105 105),(R (R Z773 u75 75) u77 77)⟩,⟨(R u32 Z1640 32),Z5848,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R Z6640 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3264,(R (R Z7272 u74 74) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5213,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1865,(R Z6074 u105 105),Z1865,Z1865⟩,⟨Z2674,(R Z6799 u105 105),Z2674,Z2674⟩,⟨Z3524,(R (R Z7367 u75 75) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z263,Z3837,(R (R Z7487 u77 77) u122 122),Z263⟩,⟨(R u96 Z1241 96),Z5480,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6300 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,Z7029,Z2866,Z2866⟩⟩,⟨⟨Z567,Z4878,(R Z7645 u105 105),Z567⟩,⟨(R Z1516 u77 77),Z5730,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2314,Z6476,Z2314,Z2314⟩,⟨Z3121,(R Z7156 u105 105),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5091,(R Z7816 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5872,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z6678 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3337,(R (R Z7297 u75 75) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R (R Z1922 u69 69) u97 97),Z6116,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),Z6848,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3614,(R (R Z7385 u75 75) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3877,(R Z7532 u105 105),(R u3 Z305 3)⟩,⟨Z1333,Z5558,Z1333,Z1333⟩,⟨Z2154,(R Z6336 u77 77),Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R (R Z7065 u75 75) u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z634,Z4936,(R Z7679 u122 122),Z634⟩,⟨(R u96 Z1558 96),Z5764,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6570,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3166,(R (R Z7178 u74 74) u75 75),Z3166,Z3166⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5133,(R Z7841 u122 122),(R (R Z983 u67 67) u81 81)⟩,⟨(R u3 Z1772 3),(R Z5968 u75 75),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2555 113),(R Z6728 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R Z7315 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z1141,Z5280,Z1141,Z1141⟩,⟨Z1960,Z6152,Z1960,Z1960⟩,⟨Z2771,(R Z6878 u122 122),Z2771,Z2771⟩,⟨Z3658,(R Z7405 u77 77),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z354,Z4751,(R Z7564 u122 122),Z354⟩,⟨(R u32 Z1419 32),Z5603,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z6388,Z2212,Z2212⟩,⟨Z3035,Z7102,Z3035,Z3035⟩⟩,⟨⟨(R Z721 u77 77),Z5025,(R Z7753 u105 105),(R Z721 u77 77)⟩,⟨(R u96 Z1601 96),Z5824,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6604 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3222,(R (R Z7212 u74 74) u122 122),Z3222,Z3222⟩⟩,⟨⟨Z1022,Z5167,Z1022,Z1022⟩,⟨Z1834,(R Z6018 u122 122),Z1834,Z1834⟩,⟨Z2646,(R Z6770 u75 75),Z2646,Z2646⟩,⟨Z3465,(R (R Z7340 u75 75) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z1175,Z5306,Z1175,Z1175⟩,⟨Z1990,(R Z6200 u74 74),Z1990,Z1990⟩,⟨Z2795,(R Z6924 u75 75),Z2795,Z2795⟩,⟨Z3704,(R (R Z7427 u77 77) u105 105),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3733,(R Z7444 u77 77),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1185,Z5334,Z1185,Z1185⟩,⟨Z1997,(R Z6220 u74 74),Z1997,Z1997⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6934 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4766,Z7576,Z374⟩,⟨(R u32 Z1431 32),Z5643,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6404,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R Z3046 u121 121),Z7109,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z738,Z5043,(R Z7766 u122 122),Z738⟩,⟨(R u96 Z1606 96),Z5829,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6616,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3235,(R Z7225 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z1029,Z5184,Z1029,Z1029⟩,⟨Z1847,(R Z6036 u74 74),Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6775 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3495,(R (R Z7355 u75 75) u105 105),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3818,(R (R Z7469 u77 77) u105 105),Z185⟩,⟨(R u32 Z1210 32),Z5413,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R (R Z6268 u75 75) u105 105),Z2024,Z2024⟩,⟨Z2834,(R Z7006 u122 122),Z2834,Z2834⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4812,(R Z7617 u105 105),(R (R Z484 u2 2) u9 9)⟩,⟨Z1482,Z5704,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R Z6440 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3101 u122 122),Z7140,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R Z7795 u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),Z6656,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7277 u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1083,Z5225,Z1083,Z1083⟩,⟨Z1873,(R Z6090 u122 122),Z1873,Z1873⟩,⟨Z2679,(R Z6815 u122 122),Z2679,Z2679⟩,⟨Z3534,(R Z7372 u75 75),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3860,Z7499,(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z5508,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),(R Z6314 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2891,(R (R Z7050 u74 74) u122 122),Z2891,Z2891⟩⟩,⟨⟨Z588,Z4906,Z7655,Z588⟩,⟨(R u32 Z1531 32),Z5741,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6486,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3146,Z7165,Z3146,Z3146⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5100,(R Z7823 u105 105),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5930,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6690 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3380,(R (R Z7303 u75 75) u77 77),Z3380,Z3380⟩⟩,⟨⟨Z1127,Z5259,Z1127,Z1127⟩,⟨Z1932,Z6130,Z1932,Z1932⟩,⟨Z2750,(R Z6860 u122 122),Z2750,Z2750⟩,⟨Z3619,(R (R Z7392 u75 75) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3883,Z7545,(R u3 Z317 3)⟩,⟨Z1380,Z5565,Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6348 u77 77),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z2999,(R (R Z7075 u77 77) u105 105),Z2999,Z2999⟩⟩,⟨⟨Z677,Z4955,(R Z7734 u105 105),Z677⟩,⟨(R u32 Z1573 32),Z5785,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6580,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3181,(R (R Z7183 u74 74) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z992,Z5141,(R Z7850 u122 122),Z992⟩,⟨Z1797,Z5990,Z1797,Z1797⟩,⟨(R u113 Z2604 113),(R Z6745 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3446,(R Z7322 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1146,Z5288,Z1146,Z1146⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨Z2777,Z6887,Z2777,Z2777⟩,⟨Z3666,(R Z7411 u77 77),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3758,(R (R Z7450 u77 77) u122 122),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1190,Z5368,Z1190,Z1190⟩,⟨Z2007,(R Z6228 u74 74),Z2007,Z2007⟩,⟨Z2817,(R Z6956 u122 122),Z2817,Z2817⟩⟩,⟨⟨Z380,Z4773,Z7597,Z380⟩,⟨(R u96 Z1445 96),Z5671,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6418,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3051 u121 121),(R Z7115 u122 122),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z742,Z5055,Z7774,Z742⟩,⟨(R u32 Z1627 32),Z5837,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),Z6624,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3251,(R (R Z7235 u74 74) u122 122),Z3251,Z3251⟩⟩,⟨⟨Z1038,Z5191,Z1038,Z1038⟩,⟨Z1853,Z6046,Z1853,Z1853⟩,⟨Z2666,(R Z6779 u77 77),Z2666,Z2666⟩,⟨Z3510,(R (R Z7359 u75 75) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3825,(R (R Z7473 u77 77) u105 105),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6280 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2838,Z7014,Z2838,Z2838⟩⟩,⟨⟨(R u3 Z520 3),Z4821,Z7625,(R u3 Z520 3)⟩,⟨(R u89 Z1497 89),Z5716,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2295,Z6458,Z2295,Z2295⟩,⟨(R u57 Z3106 57),(R Z7145 u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R (R Z7800 u105 105) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5862,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z6664 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3318,(R (R Z7287 u74 74) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5231,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6102 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z6826 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R Z7376 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z293,Z3864,Z7508,Z293⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5538,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z6322 u77 77) u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7058 u75 75),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4921,(R Z7667 u105 105),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z5745,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6536,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R Z3154 u121 121),(R Z7170 u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z936,Z5107,(R (R Z7827 u105 105) u122 122),Z936⟩,⟨Z1750,Z5951,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6698,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R Z7307 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1131,Z5263,Z1131,Z1131⟩,⟨Z1950,Z6138,Z1950,Z1950⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6865 u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3635,(R (R Z7396 u75 75) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z336,Z4733,(R (R Z7549 u105 105) u122 122),Z336⟩,⟨(R u89 Z1390 89),Z5577,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6370,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3006,Z7083,Z3006,Z3006⟩⟩,⟨⟨Z694,Z4973,(R Z7745 u122 122),Z694⟩,⟨(R u32 Z1577 32),Z5798,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6588,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3193,(R (R Z7187 u74 74) u75 75),Z3193,Z3193⟩⟩,⟨⟨Z1014,Z5145,Z1014,Z1014⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6002 u105 105),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),(R Z6756 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,(R (R Z7329 u75 75) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z1160,Z5294,Z1160,Z1160⟩,⟨Z1972,(R (R Z6172 u74 74) u75 75),Z1972,Z1972⟩,⟨Z2781,(R Z6894 u105 105),Z2781,Z2781⟩,⟨Z3675,(R Z7418 u77 77),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3762,(R Z7455 u77 77),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1195,Z5376,Z1195,Z1195⟩,⟨Z2015,(R Z6244 u75 75),Z2015,Z2015⟩,⟨Z2823,Z6969,Z2823,Z2823⟩⟩,⟨⟨Z403,Z4778,(R Z7609 u122 122),Z403⟩,⟨(R u96 Z1452 96),Z5687,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R Z6424 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,Z7131,Z3056,Z3056⟩⟩,⟨⟨Z749,Z5059,(R Z7778 u105 105),Z749⟩,⟨(R u32 Z1632 32),Z5844,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R Z6632 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3260,(R (R Z7265 u74 74) u105 105),Z3260,Z3260⟩⟩,⟨⟨Z1042,Z5202,Z1042,Z1042⟩,⟨Z1858,Z6062,Z1858,Z1858⟩,⟨Z2671,(R (R Z6790 u77 77) u122 122),Z2671,Z2671⟩,⟨Z3517,(R (R Z7363 u75 75) u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7481 u77 77),Z247⟩,⟨(R u96 Z1235 96),Z5476,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R Z6290 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2862,(R Z7020 u105 105),Z2862,Z2862⟩⟩,⟨⟨Z531,Z4860,(R Z7630 u122 122),Z531⟩,⟨(R u89 Z1505 89),Z5726,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2311,(R Z6466 u105 105),Z2311,Z2311⟩,⟨Z3115,(R Z7153 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5084,(R Z7809 u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5869,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6672,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3331,(R (R Z7293 u75 75) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z1105,Z5243,Z1105,Z1105⟩,⟨Z1911,(R Z6110 u77 77),Z1911,Z1911⟩,⟨(R u113 Z2720 113),Z6843,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3595,(R (R (R Z7380 u75 75) u105 105) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R Z7528 u122 122),(R (R Z298 u66 66) u69 69)⟩,⟨Z1327,Z5545,Z1327,Z1327⟩,⟨Z2144,(R Z6330 u77 77),Z2144,Z2144⟩,⟨(R u57 (R Z2916 u25 25) 57),(R Z7062 u75 75),(R u57 (R Z2916 u25 25) 57),(R u57 (R Z2916 u25 25) 57)⟩⟩,⟨⟨Z621,Z4931,(R Z7671 u105 105),Z621⟩,⟨(R u96 Z1549 96),Z5750,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6552,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3163,(R (R Z7174 u74 74) u75 75),Z3163,Z3163⟩⟩,⟨⟨Z967,Z5116,(R (R Z7831 u105 105) u122 122),Z967⟩,⟨(R (R Z1762 u66 66) u97 97),Z5960,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2551 113),(R Z6708 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7312 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z1138,Z5267,Z1138,Z1138⟩,⟨Z1956,Z6146,Z1956,Z1956⟩,⟨Z2768,Z6872,Z2768,Z2768⟩,⟨Z3644,(R Z7402 u77 77),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4745,(R Z7558 u122 122),(R Z350 u69 69)⟩,⟨(R u89 Z1401 89),Z5586,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2205,Z6380,Z2205,Z2205⟩,⟨Z3031,Z7093,Z3031,Z3031⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4999,(R Z7750 u105 105),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1582 32),Z5815,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6598,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3208,(R (R Z7201 u74 74) u77 77),Z3208,Z3208⟩⟩,⟨⟨Z1018,Z5160,Z1018,Z1018⟩,⟨Z1821,Z6012,Z1821,Z1821⟩,⟨Z2626,(R Z6765 u75 75),Z2626,Z2626⟩,⟨Z3460,(R Z7335 u75 75),Z3460,Z3460⟩⟩,⟨⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z1976,(R Z6188 u74 74),Z1976,Z1976⟩,⟨Z2785,(R (R Z6914 u74 74) u122 122),Z2785,Z2785⟩,⟨Z3684,(R Z7422 u77 77),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3794,(R Z7460 u77 77),Z158⟩,⟨Z1199,Z5405,Z1199,Z1199⟩,⟨Z2020,(R Z6258 u75 75),Z2020,Z2020⟩,⟨Z2830,(R Z6994 u105 105),Z2830,Z2830⟩⟩,⟨⟨Z472,Z4802,(R Z7613 u105 105),Z472⟩,⟨Z1466,Z5694,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6432,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z7135,Z3077,Z3077⟩⟩,⟨⟨(R Z774 u77 77),Z5063,(R Z7784 u122 122),(R Z774 u77 77)⟩,⟨(R u32 Z1642 32),Z5849,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R (R Z6644 u105 105) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7273 u74 74) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5217,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1866,(R Z6076 u105 105),Z1866,Z1866⟩,⟨Z2675,(R Z6803 u122 122),Z2675,Z2675⟩,⟨Z3525,(R Z7368 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z267,Z3841,(R Z7488 u77 77),Z267⟩,⟨(R u96 Z1242 96),Z5482,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6302 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2867,(R Z7034 u122 122),Z2867,Z2867⟩⟩,⟨⟨Z573,Z4887,(R Z7649 u122 122),Z573⟩,⟨(R u32 Z1520 32),Z5731,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z6478,Z2315,Z2315⟩,⟨(R u57 Z3124 57),(R Z7157 u105 105),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z920,Z5093,Z7817,Z920⟩,⟨(R u96 Z1658 96),Z5875,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z6680 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3339,(R (R Z7299 u75 75) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z1122,Z5254,Z1122,Z1122⟩,⟨(R (R Z1923 u69 69) u97 97),Z6118,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2731,(R Z6849 u105 105),Z2731,Z2731⟩,⟨Z3615,(R Z7386 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3878,Z7535,(R u3 Z306 3)⟩,⟨(R u89 Z1335 89),Z5560,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2155,(R (R Z6338 u77 77) u122 122),Z2155,Z2155⟩,⟨Z2958,(R Z7066 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4940,(R Z7682 u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5767,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6572,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3167,(R (R Z7179 u74 74) u75 75),Z3167,Z3167⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5137,(R Z7846 u122 122),(R (R Z985 u67 67) u81 81)⟩,⟨(R u3 Z1774 3),(R Z5970 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2558 113),Z6729,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R Z7316 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z1142,Z5281,Z1142,Z1142⟩,⟨Z1962,Z6154,Z1962,Z1962⟩,⟨Z2773,Z6879,Z2773,Z2773⟩,⟨Z3660,(R Z7407 u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z359,Z4753,(R Z7565 u122 122),Z359⟩,⟨(R u32 Z1424 32),Z5624,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,(R Z6390 u122 122),Z2223,Z2223⟩,⟨Z3042,(R Z7104 u122 122),Z3042,Z3042⟩⟩,⟨⟨(R Z723 u74 74),Z5028,(R Z7756 u122 122),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5825,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6606,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3226,(R Z7217 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z1843,(R Z6020 u122 122),Z1843,Z1843⟩,⟨Z2647,(R Z6771 u75 75),Z2647,Z2647⟩,⟨Z3488,(R Z7341 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1177,Z5308,Z1177,Z1177⟩,⟨Z1991,(R (R Z6206 u74 74) u105 105),Z1991,Z1991⟩,⟨Z2796,(R (R Z6925 u75 75) u105 105),Z2796,Z2796⟩,⟨Z3708,(R Z7428 u77 77),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3735,(R Z7445 u77 77),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1186,Z5357,Z1186,Z1186⟩,⟨Z1999,(R (R Z6222 u74 74) u122 122),Z1999,Z1999⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6939 u77 77) u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4767,Z7577,Z377⟩,⟨(R u32 Z1432 32),Z5649,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6410,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3047 u121 121),(R Z7111 u105 105),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z739,Z5046,(R Z7767 u122 122),Z739⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R Z6618 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3248,(R Z7226 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z1031,Z5185,Z1031,Z1031⟩,⟨Z1848,(R Z6040 u75 75),Z1848,Z1848⟩,⟨Z2660,(R (R Z6776 u75 75) u122 122),Z2660,Z2660⟩,⟨Z3496,(R Z7356 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3820,(R (R Z7470 u77 77) u105 105),Z186⟩,⟨(R u32 Z1215 32),Z5414,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6272 u75 75),Z2025,Z2025⟩,⟨Z2835,Z7007,Z2835,Z2835⟩⟩,⟨⟨(R u3 Z517 3),Z4816,(R Z7620 u122 122),(R u3 Z517 3)⟩,⟨Z1486,Z5706,Z1486,Z1486⟩,⟨(R u112 Z2285 112),Z6444,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,(R Z7142 u122 122),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R Z7797 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5857,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6658,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7280 u74 74) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5228,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6092 u122 122),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,Z6816,Z2680,Z2680⟩,⟨Z3540,(R Z7373 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z287,Z3861,Z7500,Z287⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5526,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u112 Z2071 112),(R Z6316 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2892,(R Z7052 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z590,Z4910,(R Z7657 u122 122),Z590⟩,⟨(R u32 Z1532 32),Z5742,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6488,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3147,Z7166,Z3147,Z3147⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5101,(R (R Z7824 u105 105) u122 122),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5934,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6692 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3392,(R (R (R Z7304 u75 75) u77 77) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z1128,Z5260,Z1128,Z1128⟩,⟨Z1934,Z6132,Z1934,Z1934⟩,⟨Z2754,Z6861,Z2754,Z2754⟩,⟨Z3620,(R Z7393 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z320,Z3884,(R Z7546 u105 105),Z320⟩,⟨(R Z1381 u25 25),Z5573,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6350,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨(R u57 Z3000 57),(R (R Z7079 u77 77) u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z678,Z4957,(R Z7738 u122 122),Z678⟩,⟨(R u32 Z1574 32),Z5787,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6582,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3182,(R (R Z7184 u74 74) u75 75),Z3182,Z3182⟩⟩,⟨⟨Z993,Z5142,(R Z7852 u122 122),Z993⟩,⟨Z1808,Z5994,Z1808,Z1808⟩,⟨(R u113 Z2605 113),Z6746,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3447,(R Z7324 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z1147,Z5290,Z1147,Z1147⟩,⟨Z1969,Z6164,Z1969,Z1969⟩,⟨Z2778,Z6889,Z2778,Z2778⟩,⟨Z3668,(R Z7414 u77 77),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3759,(R Z7452 u77 77),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1191,Z5369,Z1191,Z1191⟩,⟨Z2009,(R Z6238 u75 75),Z2009,Z2009⟩,⟨Z2820,(R Z6964 u105 105),Z2820,Z2820⟩⟩,⟨⟨Z382,Z4774,(R Z7598 u105 105),Z382⟩,⟨(R u96 Z1446 96),Z5679,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6420,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7117,Z3052,Z3052⟩⟩,⟨⟨Z743,Z5056,Z7775,Z743⟩,⟨(R u32 Z1628 32),Z5838,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z6626,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3252,(R (R Z7250 u74 74) u105 105),Z3252,Z3252⟩⟩,⟨⟨Z1039,Z5192,Z1039,Z1039⟩,⟨Z1854,Z6048,Z1854,Z1854⟩,⟨Z2668,(R Z6780 u77 77),Z2668,Z2668⟩,⟨Z3512,(R Z7360 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3827,(R Z7474 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5455,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R (R Z6282 u75 75) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,(R Z7016 u105 105),Z2839,Z2839⟩⟩,⟨⟨(R u3 Z521 3),Z4848,Z7626,(R u3 Z521 3)⟩,⟨(R u89 Z1499 89),Z5720,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2305,Z6460,Z2305,Z2305⟩,⟨Z3108,(R Z7149 u122 122),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R Z7801 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5863,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6666,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,(R (R Z7290 u74 74) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z1095,Z5233,Z1095,Z1095⟩,⟨Z1899,(R Z6104 u74 74),Z1899,Z1899⟩,⟨(R u113 Z2714 113),Z6827,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3577,(R (R Z7377 u75 75) u105 105),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3866,Z7511,(R (R Z294 u66 66) u69 69)⟩,⟨Z1307,Z5540,Z1307,Z1307⟩,⟨(R u57 Z2095 57),(R (R Z6324 u77 77) u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7059 u75 75),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4923,(R Z7668 u105 105),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1546 96),Z5746,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6538,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3156 u121 121),(R Z7171 u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z941,Z5110,(R Z7828 u105 105),Z941⟩,⟨Z1752,Z5954,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6700,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3397,(R Z7308 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z1133,Z5264,Z1133,Z1133⟩,⟨Z1951,Z6140,Z1951,Z1951⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6866 u105 105) u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3637,(R Z7397 u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4736,(R Z7550 u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨Z1395,Z5580,Z1395,Z1395⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,⟨Z3009,(R Z7088 u105 105),Z3009,Z3009⟩⟩,⟨⟨Z695,Z4993,Z7747,Z695⟩,⟨(R u32 Z1578 32),Z5801,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z6592 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3194,(R (R Z7189 u74 74) u77 77),Z3194,Z3194⟩⟩,⟨⟨Z1015,Z5146,Z1015,Z1015⟩,⟨(R (R Z1815 u67 67) u97 97),Z6006,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z6757 u74 74) u105 105),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3454,(R Z7330 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z1161,Z5298,Z1161,Z1161⟩,⟨Z1973,(R (R Z6174 u74 74) u77 77),Z1973,Z1973⟩,⟨Z2782,Z6896,Z2782,Z2782⟩,⟨Z3677,(R Z7419 u77 77),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,(R Z7456 u77 77),Z141⟩,⟨Z1196,Z5389,Z1196,Z1196⟩,⟨Z2016,(R Z6248 u75 75),Z2016,Z2016⟩,⟨Z2827,Z6970,Z2827,Z2827⟩⟩,⟨⟨Z404,Z4779,Z7610,Z404⟩,⟨(R u96 Z1456 96),Z5688,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6426,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3067,Z7132,Z3067,Z3067⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5060,(R (R Z7779 u105 105) u122 122),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1633 32),Z5846,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R Z6636 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3261,(R (R Z7269 u74 74) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z1044,Z5203,Z1044,Z1044⟩,⟨Z1859,Z6066,Z1859,Z1859⟩,⟨Z2672,(R Z6791 u77 77),Z2672,Z2672⟩,⟨Z3519,(R Z7364 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z261,Z3831,(R (R Z7483 u77 77) u122 122),Z261⟩,⟨(R u96 Z1236 96),Z5477,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6292 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,(R Z7021 u105 105),Z2864,Z2864⟩⟩,⟨⟨(R u3 Z532 3),Z4863,(R Z7631 u122 122),(R u3 Z532 3)⟩,⟨Z1507,Z5727,Z1507,Z1507⟩,⟨Z2312,(R Z6468 u105 105),Z2312,Z2312⟩,⟨(R u57 Z3117 57),(R Z7154 u105 105),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5087,Z7810,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5870,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6674,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3333,(R (R Z7294 u75 75) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6112 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z6844,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3596,(R (R Z7381 u75 75) u105 105),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3875,Z7530,(R Z299 u66 66)⟩,⟨(R Z1329 u25 25),Z5547,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2145,(R Z6332 u77 77),Z2145,Z2145⟩,⟨(R u57 Z2947 57),(R Z7063 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z622,Z4932,(R Z7672 u105 105),Z622⟩,⟨(R u96 Z1556 96),Z5751,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6556,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3164,(R (R Z7175 u74 74) u75 75),Z3164,Z3164⟩⟩,⟨⟨Z969,Z5120,(R Z7832 u105 105),Z969⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5964 u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2552 113),Z6712,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,(R (R Z7313 u75 75) u105 105),Z3418,Z3418⟩⟩,⟨⟨Z1139,Z5269,Z1139,Z1139⟩,⟨Z1957,Z6148,Z1957,Z1957⟩,⟨Z2769,(R Z6875 u122 122),Z2769,Z2769⟩,⟨Z3654,(R Z7403 u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4746,(R Z7561 u122 122),(R (R Z352 u67 67) u69 69)⟩,⟨Z1404,Z5593,Z1404,Z1404⟩,⟨Z2208,Z6384,Z2208,Z2208⟩,⟨Z3032,Z7094,Z3032,Z3032⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5001,(R (R Z7751 u105 105) u122 122),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1599 96),Z5816,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6600,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3210 u122 122),(R Z7205 u74 74),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z1019,Z5161,Z1019,Z1019⟩,⟨Z1822,Z6014,Z1822,Z1822⟩,⟨Z2628,(R Z6767 u75 75),Z2628,Z2628⟩,⟨Z3462,(R (R Z7336 u75 75) u105 105),Z3462,Z3462⟩⟩,⟨⟨Z1168,Z5304,Z1168,Z1168⟩,⟨Z1977,(R Z6196 u74 74),Z1977,Z1977⟩,⟨Z2786,(R Z6918 u75 75),Z2786,Z2786⟩,⟨Z3701,(R Z7424 u77 77),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3810,(R (R Z7461 u77 77) u105 105),Z159⟩,⟨Z1200,Z5407,Z1200,Z1200⟩,⟨Z2021,(R Z6260 u75 75),Z2021,Z2021⟩,⟨Z2831,(R Z6998 u122 122),Z2831,Z2831⟩⟩,⟨⟨Z475,Z4804,(R Z7614 u105 105),Z475⟩,⟨Z1474,Z5695,Z1474,Z1474⟩,⟨(R u112 Z2275 112),Z6434,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z7136,Z3078,Z3078⟩⟩,⟨⟨(R Z775 u75 75),Z5064,(R Z7788 u122 122),(R Z775 u75 75)⟩,⟨(R u96 Z1643 96),Z5852,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z6646 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7274 u74 74) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5220,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1869,Z6084,Z1869,Z1869⟩,⟨Z2676,Z6804,Z2676,Z2676⟩,⟨Z3528,(R Z7369 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3854,Z7491,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5483,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z6304 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2887,(R Z7035 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z574,Z4900,Z7650,Z574⟩,⟨(R u32 Z1521 32),Z5733,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z6480,Z2319,Z2319⟩,⟨Z3133,(R Z7160 u122 122),Z3133,Z3133⟩⟩,⟨⟨Z922,Z5095,(R (R Z7820 u105 105) u122 122),Z922⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z6684,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3372,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3372,Z3372⟩⟩,⟨⟨Z1124,Z5255,Z1124,Z1124⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z2734,(R Z6853 u122 122),Z2734,Z2734⟩,⟨Z3616,(R (R Z7389 u75 75) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z308,Z3879,(R Z7536 u122 122),Z308⟩,⟨(R u89 Z1338 89),Z5561,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,(R (R Z6340 u77 77) u122 122),Z2156,Z2156⟩,⟨Z2959,(R Z7067 u75 75),Z2959,Z2959⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4946,(R Z7685 u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z6574 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3175,(R (R Z7180 u74 74) u75 75),Z3175,Z3175⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5138,(R Z7847 u122 122),(R (R Z986 u67 67) u81 81)⟩,⟨(R u3 Z1783 3),Z5974,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2574 u122 122),(R Z6732 u75 75),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3436,(R (R Z7317 u75 75) u122 122),Z3436,Z3436⟩⟩,⟨⟨Z1143,Z5284,Z1143,Z1143⟩,⟨Z1963,Z6156,Z1963,Z1963⟩,⟨Z2774,(R Z6881 u122 122),Z2774,Z2774⟩,⟨Z3661,(R (R Z7408 u77 77) u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z365,Z4757,Z7566,Z365⟩,⟨(R u32 Z1425 32),Z5632,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,(R Z6392 u122 122),Z2232,Z2232⟩,⟨Z3043,Z7105,Z3043,Z3043⟩⟩,⟨⟨Z735,Z5030,(R Z7760 u122 122),Z735⟩,⟨(R u96 Z1603 96),Z5826,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6608,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3232,(R Z7219 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z1024,Z5174,Z1024,Z1024⟩,⟨Z1844,Z6022,Z1844,Z1844⟩,⟨Z2648,(R (R Z6772 u75 75) u105 105),Z2648,Z2648⟩,⟨Z3489,(R Z7342 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1180,Z5309,Z1180,Z1180⟩,⟨Z1992,(R (R Z6208 u74 74) u105 105),Z1992,Z1992⟩,⟨Z2797,(R Z6927 u75 75),Z2797,Z2797⟩,⟨Z3716,(R Z7430 u77 77),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3741,(R (R Z7446 u77 77) u105 105),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1187,Z5362,Z1187,Z1187⟩,⟨Z2002,(R (R Z6224 u74 74) u122 122),Z2002,Z2002⟩,⟨(R Z2811 u53 53),(R (R Z6943 u77 77) u122 122),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z378,Z4768,(R Z7590 u105 105),Z378⟩,⟨(R u96 Z1440 96),Z5652,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u75 75),Z6414,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3048 u121 121),Z7113,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z740,Z5047,(R Z7769 u105 105),Z740⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R Z6620 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3249,(R Z7229 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1036,Z5186,Z1036,Z1036⟩,⟨Z1851,(R Z6042 u77 77),Z1851,Z1851⟩,⟨Z2661,(R Z6777 u75 75),Z2661,Z2661⟩,⟨Z3500,(R Z7357 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3823,(R (R (R Z7471 u77 77) u105 105) u122 122),Z187⟩,⟨(R u32 Z1216 32),Z5417,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,(R Z6274 u75 75),Z2027,Z2027⟩,⟨Z2836,(R Z7009 u105 105),Z2836,Z2836⟩⟩,⟨⟨Z518,Z4818,Z7621,Z518⟩,⟨(R Z1488 u25 25),Z5707,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2286 112),Z6446,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3104 u122 122),Z7143,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R Z7798 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5859,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),Z6660,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7284 u74 74) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5229,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6098,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6817,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,(R (R Z7374 u75 75) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z288,Z3862,Z7504,Z288⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5529,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u112 Z2073 112),(R Z6318 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7054 u75 75),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z591,Z4912,(R Z7660 u105 105),Z591⟩,⟨(R u32 Z1533 32),Z5743,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u77 77),Z6492,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3152 u121 121),(R Z7167 u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5103,(R Z7825 u105 105),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5942 u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6694,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3393,(R (R Z7305 u75 75) u77 77),Z3393,Z3393⟩⟩,⟨⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z1943,Z6134,Z1943,Z1943⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6863 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3632,(R Z7394 u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z334,Z3885,(R Z7547 u105 105),Z334⟩,⟨(R Z1383 u25 25),Z5574,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6354,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨(R u57 Z3003 57),(R Z7081 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z679,Z4959,Z7739,Z679⟩,⟨(R u32 Z1575 32),Z5788,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6584,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3184,(R (R (R Z7185 u74 74) u75 75) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z999,Z5143,Z999,Z999⟩,⟨(R Z1812 u97 97),Z5996,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2612 113),Z6747,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3449,(R (R Z7325 u75 75) u105 105),Z3449,Z3449⟩⟩,⟨⟨Z1148,Z5292,Z1148,Z1148⟩,⟨Z1970,Z6166,Z1970,Z1970⟩,⟨Z2779,Z6891,Z2779,Z2779⟩,⟨Z3670,(R Z7415 u77 77),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3760,(R Z7453 u77 77),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1193,Z5370,Z1193,Z1193⟩,⟨Z2010,(R Z6240 u75 75),Z2010,Z2010⟩,⟨Z2821,Z6966,Z2821,Z2821⟩⟩,⟨⟨Z383,Z4775,(R Z7602 u122 122),Z383⟩,⟨(R u96 Z1450 96),Z5681,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6421 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z7128,Z3054,Z3054⟩⟩,⟨⟨Z747,Z5057,(R Z7776 u105 105),Z747⟩,⟨(R u32 Z1629 32),Z5840,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),Z6628,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3257,(R (R Z7258 u74 74) u105 105),Z3257,Z3257⟩⟩,⟨⟨Z1040,Z5196,Z1040,Z1040⟩,⟨Z1856,Z6050,Z1856,Z1856⟩,⟨Z2669,(R Z6781 u77 77),Z2669,Z2669⟩,⟨Z3514,(R Z7361 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3828,(R Z7475 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5459,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R (R Z6284 u75 75) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R Z7017 u105 105),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4852,(R Z7627 u122 122),Z522⟩,⟨Z1501,Z5723,Z1501,Z1501⟩,⟨Z2308,Z6462,Z2308,Z2308⟩,⟨Z3109,Z7150,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5077,(R Z7802 u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5864,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6668,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3322,(R (R Z7291 u74 74) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z1101,Z5236,Z1101,Z1101⟩,⟨Z1900,(R Z6106 u75 75),Z1900,Z1900⟩,⟨(R u113 Z2718 113),(R Z6841 u105 105),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3589,(R (R Z7378 u75 75) u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3868,(R Z7524 u105 105),(R (R Z295 u66 66) u69 69)⟩,⟨Z1321,Z5541,Z1321,Z1321⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6326 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7060 u75 75),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4926,(R Z7669 u105 105),(R Z616 u75 75)⟩,⟨(R u96 Z1547 96),Z5748,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z6542 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3157 u121 121),Z7172,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u3 Z942 3),Z5111,(R Z7829 u105 105),(R u3 Z942 3)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5956,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z6704 u122 122),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3399,(R Z7310 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z1134,Z5265,Z1134,Z1134⟩,⟨Z1954,(R Z6142 u105 105),Z1954,Z1954⟩,⟨Z2763,(R Z6867 u105 105),Z2763,Z2763⟩,⟨Z3639,(R Z7399 u77 77),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4740,(R Z7551 u105 105),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1397 89),Z5583,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2203,(R Z6374 u105 105),Z2203,Z2203⟩,⟨Z3018,Z7090,Z3018,Z3018⟩⟩,⟨⟨Z697,Z4996,(R Z7748 u105 105),Z697⟩,⟨(R u32 Z1580 32),Z5810,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z6594,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3206 u122 122),(R (R (R Z7195 u74 74) u77 77) u105 105),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z1016,Z5147,Z1016,Z1016⟩,⟨(R (R Z1817 u67 67) u97 97),Z6008,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z6761 u74 74) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3455,(R Z7331 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z1163,Z5299,Z1163,Z1163⟩,⟨Z1974,(R Z6182 u74 74),Z1974,Z1974⟩,⟨Z2783,(R Z6898 u122 122),Z2783,Z2783⟩,⟨Z3679,(R (R Z7420 u77 77) u122 122),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3764,(R (R Z7458 u77 77) u122 122),(R u3 Z146 3)⟩,⟨Z1197,Z5391,Z1197,Z1197⟩,⟨Z2018,(R Z6254 u75 75),Z2018,Z2018⟩,⟨Z2828,(R Z6975 u105 105),Z2828,Z2828⟩⟩,⟨⟨Z405,Z4780,Z7611,Z405⟩,⟨(R u96 Z1457 96),Z5692,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3074,Z7133,Z3074,Z3074⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5061,(R Z7780 u105 105),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1636 32),Z5847,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R Z6638 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3262,(R Z7270 u74 74),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5211,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1860,Z6070,Z1860,Z1860⟩,⟨Z2673,Z6796,Z2673,Z2673⟩,⟨Z3521,(R Z7366 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z262,Z3832,(R (R Z7486 u77 77) u122 122),Z262⟩,⟨(R u96 Z1238 96),Z5479,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6298 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,(R Z7028 u122 122),Z2865,Z2865⟩⟩,⟨⟨Z565,Z4875,Z7632,Z565⟩,⟨(R u89 Z1510 89),Z5728,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2313,Z6472,Z2313,Z2313⟩,⟨(R u57 Z3118 57),(R (R Z7155 u105 105) u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5089,(R Z7815 u122 122),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5871,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6676,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3335,(R (R Z7295 u75 75) u77 77),Z3335,Z3335⟩⟩,⟨⟨Z1119,Z5249,Z1119,Z1119⟩,⟨(R (R Z1920 u69 69) u97 97),Z6114,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R Z6845 u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3613,(R (R Z7382 u75 75) u105 105),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z300,Z3876,Z7531,Z300⟩,⟨(R Z1330 u25 25),Z5554,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2146,(R Z6334 u77 77),Z2146,Z2146⟩,⟨(R u57 Z2953 57),(R Z7064 u75 75),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z628,Z4933,(R Z7675 u122 122),Z628⟩,⟨(R u96 Z1557 96),Z5760,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6560 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3165,(R (R Z7176 u74 74) u75 75),Z3165,Z3165⟩⟩,⟨⟨Z971,Z5127,(R Z7840 u122 122),Z971⟩,⟨Z1765,(R Z5966 u75 75),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6724 u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3420,(R Z7314 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z1140,Z5272,Z1140,Z1140⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨Z2770,Z6876,Z2770,Z2770⟩,⟨Z3656,(R (R Z7404 u77 77) u105 105),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z353,Z4749,Z7562,Z353⟩,⟨(R Z1411 u75 75),Z5597,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3034,(R Z7100 u105 105),Z3034,Z3034⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5007,(R Z7752 u105 105),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1600 96),Z5823,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z6602 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3211,(R (R Z7208 u74 74) u105 105),Z3211,Z3211⟩⟩,⟨⟨Z1021,Z5164,Z1021,Z1021⟩,⟨Z1828,Z6016,Z1828,Z1828⟩,⟨Z2645,(R Z6769 u75 75),Z2645,Z2645⟩,⟨Z3464,(R Z7338 u75 75),Z3464,Z3464⟩⟩,⟨⟨Z1169,Z5305,Z1169,Z1169⟩,⟨Z1989,(R Z6198 u74 74),Z1989,Z1989⟩,⟨Z2787,(R Z6922 u75 75),Z2787,Z2787⟩,⟨Z3703,(R Z7425 u77 77),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3813,(R (R Z7465 u77 77) u122 122),Z160⟩,⟨(R u32 Z1206 32),Z5408,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R Z6264 u75 75),Z2022,Z2022⟩,⟨Z2832,(R Z7002 u105 105),Z2832,Z2832⟩⟩,⟨⟨Z478,Z4808,(R (R Z7615 u105 105) u122 122),Z478⟩,⟨Z1476,Z5697,Z1476,Z1476⟩,⟨(R u112 Z2279 112),Z6436,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3086,(R Z7138 u105 105),Z3086,Z3086⟩⟩,⟨⟨Z777,Z5065,(R Z7791 u122 122),Z777⟩,⟨(R u96 Z1644 96),Z5853,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z6648 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7275 u74 74) u105 105) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1070,Z5223,Z1070,Z1070⟩,⟨Z1870,Z6086,Z1870,Z1870⟩,⟨Z2677,(R Z6811 u105 105),Z2677,Z2677⟩,⟨Z3531,(R (R Z7370 u75 75) u105 105),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3858,(R Z7494 u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5484,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6310 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2888,Z7036,Z2888,Z2888⟩⟩,⟨⟨Z580,Z4903,Z7652,Z580⟩,⟨(R u32 Z1522 32),Z5738,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,(R Z6482 u122 122),Z2329,Z2329⟩,⟨Z3135,Z7161,Z3135,Z3135⟩⟩,⟨⟨Z924,Z5097,(R Z7821 u105 105),Z924⟩,⟨Z1723,Z5883,Z1723,Z1723⟩,⟨(R u112 Z2482 112),Z6686,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3375,(R (R Z7301 u75 75) u77 77),Z3375,Z3375⟩⟩,⟨⟨Z1125,Z5257,Z1125,Z1125⟩,⟨Z1930,Z6122,Z1930,Z1930⟩,⟨Z2748,Z6854,Z2748,Z2748⟩,⟨Z3617,(R Z7390 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z309,Z3880,(R Z7539 u105 105),Z309⟩,⟨(R (R Z1359 u74 74) u122 122),Z5563,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2162,(R Z6344 u77 77),Z2162,Z2162⟩,⟨Z2962,(R Z7068 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z671,Z4948,(R Z7686 u122 122),Z671⟩,⟨(R u96 Z1561 96),Z5776,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z6576 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3176,(R (R (R Z7181 u74 74) u75 75) u105 105),Z3176,Z3176⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5139,Z7848,(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5978,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2602 113),Z6736,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3437,(R Z7318 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1144,Z5286,Z1144,Z1144⟩,⟨Z1966,(R Z6158 u122 122),Z1966,Z1966⟩,⟨Z2775,(R Z6882 u122 122),Z2775,Z2775⟩,⟨Z3663,(R Z7409 u77 77),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z366,Z4762,Z7570,Z366⟩,⟨(R u32 Z1426 32),Z5633,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u105 105),Z6396,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3044,Z7106,Z3044,Z3044⟩⟩,⟨⟨Z736,Z5036,Z7761,Z736⟩,⟨(R u96 Z1604 96),Z5827,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6612,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3233,(R (R Z7220 u74 74) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z1025,Z5178,Z1025,Z1025⟩,⟨Z1845,Z6026,Z1845,Z1845⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6773 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3491,(R Z7353 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z1181,Z5312,Z1181,Z1181⟩,⟨Z1993,(R Z6212 u74 74),Z1993,Z1993⟩,⟨Z2807,(R (R Z6929 u75 75) u122 122),Z2807,Z2807⟩,⟨Z3719,(R (R Z7431 u77 77) u122 122),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35308 ok35308)
