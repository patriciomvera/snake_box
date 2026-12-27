import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s25699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 13556842570) (lf 57349)) (node (lf 8707655931444491223180) (lf 6715326497336932417564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61028197556295) (lf 7822257255745224917044) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 765688905285713932) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112161730035853) (lf 5829855753602429288464) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 74773770280968) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 909805195557945358) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859676187) (lf 7896017190651223769104) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 9298140884738121613342) (lf 16845889723) (lf 16845889723)) (node (lf 14832853149) (lf 891802890870751265) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 765702099425329174) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 100617059377319) (lf 7895963151853741735960) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 9371927866530652176424) (lf 2105533) (lf 2105533)) (node (lf 8121098345) (lf 76974940848136) (lf 8121098345) (lf 8121098345)) (node (lf 3440925) (lf 108862657576996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 16778215528) (lf 4764852231)) (node (lf 97318524510351) (lf 7527028272577902870556) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532717199) (lf 8043618185729653817398) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 134149814779916) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354318991) (lf 6346382602065745772560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772698647) (lf 6346436652957855711262) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 765700456868823054) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 6979534868) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51131384569883) (lf 8043699229632225706000) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107357) (lf 7527055300772736909352) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 1062940782329954342) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 671766) (lf 3162371) (lf 3162371))) (node (node (lf 97318121824421) (lf 7527055291976643887128) (lf 97318121824421) (lf 97318121824421)) (node (lf 126457663258823) (lf 8043591158634331406380) (lf 126457663258823) (lf 126457663258823)) (node (lf 16846250187) (lf 891787497707847688) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 8781559996377811468324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 111057654399050) (lf 110512261243017)) (node (lf 8781505959783715651726) (lf 7379481341585722294300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 9298140900131284402234) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 765690004797308942) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252833928) (lf 6420223621556246741008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 8043564129339985739806) (lf 1515577) (lf 1515577)) (node (lf 67626206978075) (lf 93469293232148) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084829) (lf 93465468026900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614550798350) (lf 7526974227183351070744) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 7896026211044618059816) (lf 8523341879) (lf 8523341879)) (node (lf 761889) (lf 1318994) (lf 761889) (lf 761889)) (node (lf 3547567) (lf 130849266532374) (lf 3547567) (lf 3547567))) (node (node (lf 102816082665643) (lf 7600878297068635340824) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486230763086635018) (lf 9371864818334892130348) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104396091565) (lf 765686710423339016) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359035) (lf 129753513033766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3342715) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9297978754052024352796) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 10805583892) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775440055) (lf 7305658328797149446158) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 7600833256674315042832) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 8043618172535514284062) (lf 16711622837) (lf 16711622837)) (node (lf 137453719216330) (lf 10805379094) (lf 137453719216330) (lf 137453719216330)) (node (lf 9445872513900345131196) (lf 1107994367903711252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 7600770210677578252312) (lf 29140078370853) (lf 29140078370853)) (node (lf 516153) (lf 7896125290236420390952) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 1062958374515998790) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 16375513114) (lf 3277079) (lf 3277079))) (node (node (lf 97318390292645) (lf 8855364980474223640600) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 9297996778346138517550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090831) (lf 6272532573176966791180) (lf 132507192090831) (lf 132507192090831)) (node (lf 3342663) (lf 909820590197129258) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 135253487173706) (lf 872488965)) (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 7600959377255090946100) (lf 61029271330831) (lf 61029271330831)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 6641512492847125954576) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608667668) (lf 9371864809538799108124) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804653068487) (lf 88520081457164) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315284664) (lf 1062927584633618446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738740763) (lf 7822239221555506102288) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 6715389554328785485864) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 1125990077601628196) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 90166933094422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100067236446375) (lf 6420241640352802766872) (lf 100067236446375) (lf 100067236446375)) (node (lf 1450145) (lf 6641611587432091074604) (lf 1450145) (lf 1450145)) (node (lf 7047028777) (lf 6051171642093026263048) (lf 7047028777) (lf 7047028777)) (node (lf 3440927) (lf 129753378816036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3539297) (lf 134156391448686) (lf 1122313)) (node (lf 105015105904807) (lf 8043537106642709839900) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 7896161326730020814902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056435) (lf 9224281840953506480140) (lf 2056435) (lf 2056435))) (node (node (lf 9346855575561) (lf 7379400270195359711248) (lf 9346855575561) (lf 9346855575561)) (node (lf 65425170161703) (lf 6862945487022662680606) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 909815644944941070) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 90165456699412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103364831715468) (lf 8043708236831480463376) (lf 103364831715468) (lf 103364831715468)) (node (lf 16980091061) (lf 8043564134837543878696) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 891806195512819754) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 16375513110) (lf 3227907) (lf 3227907))) (node (node (lf 97318121808009) (lf 8043564126041450856472) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166964745) (lf 7822239236948668891180) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 74773770223624) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 1125990074984054820) (lf 3375405) (lf 3375405)))) (node (node (node (lf 109962438312073) (lf 3408249) (lf 134148204068946) (lf 109962438312073)) (node (lf 3288719405) (lf 9297942725255005323292) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 8855392028460266979400) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1071934784021905422) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 7600815242275805528080) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 8043591150937750011934) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 108862456250388) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 13288128532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122058542678175) (lf 8043483061248158040088) (lf 122058542678175) (lf 122058542678175)) (node (lf 96114251522628260181950494) (lf 7600896320263237877800) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1827037) (lf 2105448) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 90165456699418) (lf 3178765) (lf 3178765))) (node (node (lf 128654538801323) (lf 7379535382582227583000) (lf 128654538801323) (lf 128654538801323)) (node (lf 129206509478091) (lf 9371873825534146887724) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135039063399415980) (lf 9127657480) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375425) (lf 137450094542886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 725156514947497992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 7453250295785603809294) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044239291965446) (lf 9371720687753653223440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 134151224066070) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 1107996566926999572) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 8855148807692109463576) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 7896134297435675148328) (lf 466993) (lf 466993)) (node (lf 958569) (lf 111061479604298) (lf 958569) (lf 958569)) (node (lf 3408153) (lf 108857154650138) (lf 3408153) (lf 3408153))) (node (node (lf 130303739125925) (lf 8855392002071987912728) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629963) (lf 7822320302841473335342) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203907735759) (lf 8781289767206029213708) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244363) (lf 93465468354602) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 2483134469) (lf 3359063) (lf 15972810834) (lf 2483134469)) (node (lf 25841409253391) (lf 8855148809891132719132) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 7822338320538517733428) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279994892218925104) (lf 93467883945996) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863667727) (lf 7600743184681767469072) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 9371873816738053865500) (lf 16443187381) (lf 16443187381)) (node (lf 135254427492550) (lf 10805673996) (lf 135254427492550) (lf 135254427492550)) (node (lf 2056315) (lf 180244) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426366930954) (lf 8043618164838932889616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 7600833269868454576168) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 11140382753) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 11140382742) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 7527046284777389129752) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 7600842279266732589100) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 639585920856735752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 137449960325156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 137455329034356) (lf 40133315338245)) (node (lf 131404458746027) (lf 7379472334386467536924) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465225) (lf 7822338323837052616762) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 738668406630416398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398537) (lf 9371648630159615164432) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 7895963155152276619294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 1071945231530573838) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134042) (lf 765703198936973332) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 990895282853224588) (lf 8043744265628499492880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298010295745849426076) (lf 7527082322370501181480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14966972575) (lf 1062942981353209898) (lf 14966972575) (lf 14966972575)) (node (lf 3293443) (lf 108857154650134) (lf 3293443) (lf 3293443))) (node (node (lf 828759099802157192) (lf 7379508360984463310872) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502125705) (lf 7896044227642150830124) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 738665111182671880) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506477) (lf 8781713118765142343716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 1099009158747635816) (lf 2885787659)) (node (lf 3288702993) (lf 7527082315773431414812) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 9371900864724097204300) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 891790796242763790) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10182981046451145187332) (lf 9297915697060171284496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8120639529) (lf 7896026205547059920926) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961290) (lf 90170758299670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 15838576660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 6198817661073102192664) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 7600959370658021179432) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 16375619700) (lf 1810649) (lf 1810649)) (node (lf 3293455) (lf 11140382746) (lf 3293455) (lf 3293455))) (node (node (lf 24741897609229) (lf 7600959361861928157208) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491853515) (lf 7379508373079091216430) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 11409178666) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499317) (lf 9150422815860589019164) (lf 1499317) (lf 1499317)) (node (lf 14765719765) (lf 738665108095639560) (lf 14765719765) (lf 14765719765)) (node (lf 9372063017957968363702) (lf 111060204470286) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252200188107210760) (lf 7600842263873569800208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924883483) (lf 8043699237328807100446) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 1318938) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 137447141425172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12081004709) (lf 6346436649659320827928) (lf 12081004709) (lf 12081004709)) (node (lf 1564861) (lf 9371873823335123632168) (lf 1564861) (lf 1564861)) (node (lf 958501) (lf 1071967772794011722) (lf 958501) (lf 958501)) (node (lf 3522841) (lf 6979993626) (lf 3522841) (lf 3522841))) (node (node (lf 130304007577765) (lf 9371927857734559154200) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298815690) (lf 9371873826633658515502) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485231) (lf 891789696731086860) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375437) (lf 13288226886) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 2617319431) (lf 3391835) (lf 15838576744) (lf 2617319431)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 8043708256622689763380) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107209818288) (lf 9395912716) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113811198713999) (lf 9297843639466133225488) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 9150566931048665137180) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 1125988426924900364) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 130849265860628) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 8855337954478412857360) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107757) (lf 9371720700947792756776) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 909818394999078950) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 1071950177184858134) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241161) (lf 6641611576436974796824) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757849094) (lf 7379508371979579588652) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15906726059) (lf 747672307484491784) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 8781541981979301953572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 9224281872839343685702) (lf 40134926016521)) (node (lf 131404458745999) (lf 9297933718055750565916) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 8043735281518988918842) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 78070828662798) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 7822131135164449013776) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454263) (lf 8043555122140730982430) (lf 16577454263) (lf 16577454263)) (node (lf 14564270233) (lf 10804707348) (lf 14564270233) (lf 14564270233)) (node (lf 9298289549712696230074) (lf 1125991174495322132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52228882915351) (lf 6420169582758764707864) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 9371756729744811786280) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 13288128545) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 1071967769371164694) (lf 3416479) (lf 3416479))) (node (node (lf 1342104577880981547) (lf 8043591147639215128600) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819656) (lf 7822320301741961707564) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429788193594314162220) (lf 91268592222216) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3391797) (lf 108862791794726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 7583703057) (lf 9371756723147742019612) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 9371909873022863589454) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672231) (lf 90169483231246) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836387863) (lf 6715389541134645952528) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 1056790) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067180253) (lf 16778215444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319069) (lf 6715326495137909162008) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 16778535034) (lf 1777825) (lf 1777825)) (node (lf 3522833) (lf 671770) (lf 3522833) (lf 3522833))) (node (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 8043591159733843034158) (lf 59929625469003) (lf 59929625469003)) (node (lf 1648386740367253550) (lf 8707754990291166740488) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3211591) (lf 134151828045866) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 1990839) (lf 7822320292945868685340) (lf 1990839) (lf 1990839)) (node (lf 48934106488855) (lf 10805641224) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 130851414065166) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118757994471560) (lf 6715425569931664982032) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107371) (lf 8043735266125826129950) (lf 12685107371) (lf 12685107371)) (node (lf 8389369885) (lf 765702099425329185) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 1108016358136594452) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1324087980348211239) (lf 7379454317788934766616) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 9371900844932887904296) (lf 2105535) (lf 2105535)) (node (lf 16577781959) (lf 137449758998632) (lf 16577781959) (lf 16577781959)) (node (lf 3293467) (lf 93469494558756) (lf 3293467) (lf 3293467))) (node (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9372080992216517935150) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 1107962482066096140) (lf 131407143362735) (lf 131407143362735)) (node (lf 3359055) (lf 134153707094086) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 129755928952906) (lf 90117)) (node (lf 8707709976289488486540) (lf 6862900449926877265948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43435743043599) (lf 8043618184630142189620) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762365821102) (lf 9395453964) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828892453732493) (lf 6198790635077291409424) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864357) (lf 7600977378459460927516) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 725157614727577612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 909805197034340366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029725442059) (lf 8043591143241168617488) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001528610987) (lf 9371927861033094037534) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 90166933094433) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 11006148630) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127005338443943) (lf 8855193843688383250456) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515697) (lf 9298239969427482083368) (lf 1515697) (lf 1515697)) (node (lf 7584161865) (lf 630578721601978376) (lf 7584161865) (lf 7584161865)) (node (lf 3473693) (lf 111061680865316) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 134156257230956) (lf 2617434119)) (node (lf 131403519221931) (lf 7600815248872875294748) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439662223) (lf 7822320307239519846454) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007283) (lf 135249326424076) (lf 2007283) (lf 2007283))) (node (node (lf 927837191354318991) (lf 6420169578360718196752) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424767508519) (lf 6420223629252828135454) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 10805690382) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140459) (lf 137447140966420) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736280084) (lf 9371864802941729341456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 1071947981584711718) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 851990) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 7600842268271616311320) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200129735) (lf 9371756731943835041836) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846250155) (lf 909801896485765128) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 9076707901557701165092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92369178460297) (lf 3277175) (lf 1071967769371410506) (lf 92369178460297)) (node (lf 8781505959783715618958) (lf 7527055294175667142684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 9371927876426256826426) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 9529638926) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944596496389) (lf 6641584550441164013584) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 9371729702649489375262) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905947) (lf 141298653020180) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084797) (lf 1062942977795899412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550765582) (lf 7600761203478323494936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9297978760649094119464) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 852001) (lf 1056857) (lf 1056857)) (node (lf 3383707) (lf 11006148634) (lf 3383707) (lf 3383707))) (node (node (lf 129205167055019) (lf 7822239225953552613400) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486237360156401674) (lf 7822347323339725979692) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507057627309) (lf 108860778528776) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391803) (lf 130853024677926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 15944059559947) (lf 3375485) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686313) (lf 7379535384781250838556) (lf 11879686313) (lf 11879686313)) (node (lf 51132995624981) (lf 90170759061540) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775308983) (lf 7453232281387094294542) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256632915856673923078) (lf 7822194185559232315408) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416524441) (lf 8855274911780210950174) (lf 12416524441) (lf 12416524441)) (node (lf 137453853434058) (lf 17247830038) (lf 137453853434058) (lf 137453853434058)) (node (lf 9445872513900345000124) (lf 111056177938452) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3020234789) (lf 7822131139562495524888) (lf 3020234789) (lf 3020234789)) (node (lf 516145) (lf 8043699242826365239336) (lf 516145) (lf 516145)) (node (lf 1990891) (lf 1071965573770756166) (lf 1990891) (lf 1990891)) (node (lf 3293463) (lf 16509747226) (lf 3293463) (lf 3293463))) (node (node (lf 97318390292621) (lf 9298086838244058185752) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285802504204) (lf 9371783754641110941742) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203907735783) (lf 78074720927756) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424585) (lf 8781559999676346351658) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 137452510462026) (lf 1409359877)) (node (lf 26941189349415) (lf 7822131141761518780444) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 7822320306140008218676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 7453223273088327909388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789811215) (lf 6715299469142098378768) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 7896134290838605381660) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108007568621101254) (lf 738667307118895116) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812229816) (lf 1071934784022577166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738707979) (lf 7896026197850478526480) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124077) (lf 6862963506918730334248) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1157562554194542628) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 1062939679260966934) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 126455515512999) (lf 6641602569237720039448) (lf 126455515512999) (lf 126455515512999)) (node (lf 2105521) (lf 6862972516317008347180) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 78074452492296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 130852890460196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 135255903092846) (lf 13745036271623)) (node (lf 96218744414351) (lf 9297915703657241051164) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 8043681238323460374586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 76972793937932) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 7600761199080276983824) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 7379454321087469649950) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 88520216166414) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857147) (lf 90166933094420) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 120957017759884) (lf 7896161305839299887120) (lf 120957017759884) (lf 120957017759884)) (node (lf 12684992669) (lf 9371729708147047514152) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 909820594022334506) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 16509747222) (lf 3252619) (lf 3252619))) (node (node (lf 101716168319113) (lf 8855220865286147522584) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 7527109346167288709164) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533805) (lf 1098953083653931016) (lf 8389533805) (lf 8389533805)) (node (lf 3391789) (lf 1062939679261524004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652559497) (lf 3424633) (lf 135247849914450) (lf 900812294652559497)) (node (lf 3288719401) (lf 9371729701549977747484) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 9298113886230101524552) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 738668406630465550) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139004465157) (lf 7822176171160722800656) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 6863008537417445982238) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 111061479538708) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 13556596756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609742) (lf 8855139800492854706200) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325111) (lf 7822257249148155150376) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 15839010924) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 1062939679260966938) (lf 3244301) (lf 3244301))) (node (node (lf 128655344107691) (lf 7600896311467144855576) (lf 128655344107691) (lf 128655344107691)) (node (lf 1053962173398221003) (lf 9371900847131911159852) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080994218401956012) (lf 129751499767816) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3408193) (lf 91266445099046) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 7896044218846057807900) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879316) (lf 725157614459142152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323383) (lf 765690008958222350) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13745439023113) (lf 6641611572038928285712) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064422427) (lf 7896107270340352737310) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369947) (lf 135250735710230) (lf 8389369947) (lf 8389369947)) (node (lf 69827243729007) (lf 6979993620) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 98967590600869) (lf 9150296712871999160344) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056825) (lf 8043708250025619996712) (lf 1056825) (lf 1056825)) (node (lf 860197) (lf 111059332120650) (lf 860197) (lf 860197)) (node (lf 3424537) (lf 108858631045146) (lf 3424537) (lf 3424537))) (node (node (lf 103915460059277) (lf 9371900836136794882072) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 8855337970971087274030) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 76967290503180) (lf 140203907735727) (lf 140203907735727)) (node (lf 3260747) (lf 1071950177185366058) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 2483200005) (lf 3424599) (lf 16375513170) (lf 2483200005)) (node (lf 61026049810471) (lf 9150296715071022415900) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 8043699249423435006004) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107185) (lf 7453250294686092181516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81604190059559036492267526) (lf 7822104113566684741648) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058213) (lf 8043735265026314502172) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 891801246301208588) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979483) (lf 111055640641556) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404369013426501148682) (lf 7600959357463881646096) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074909) (lf 7822194198753371848744) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 11141390374) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 11408850966) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 7600833261072361553944) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757857351) (lf 7822203208151649861676) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040960235) (lf 8707502788712033533960) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 7453376408669798318116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666164741) (lf 3309935) (lf 137455463252086) (lf 22541666164741)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965263) (lf 8043699252721969889338) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 765690004797292558) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 6346391609265000529936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 8043537107742221467678) (lf 16577405111) (lf 16577405111)) (node (lf 16711885013) (lf 1098966829294845966) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 11140382740) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7600869298665473605672) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1071950180607967274) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 108858631045142) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 118761216090310) (lf 8043618180232095678508) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129722466349) (lf 8781388844198808289288) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 9076861023945032040484) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 7600869292068403839004) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 7896161339924160348238) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 909805195020681230) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10182981059645553156100) (lf 9371702673355143708688) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639513) (lf 8043600158137004769310) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 91270269943830) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 15972810772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270361) (lf 6346391613663047041048) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 17248977012) (lf 1810641) (lf 1810641)) (node (lf 3440913) (lf 11408850970) (lf 3440913) (lf 3440913))) (node (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 128657491869899) (lf 7527082325669036064814) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574799) (lf 137448081276936) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522881) (lf 11409358890) (lf 3522881) (lf 3522881)))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532085) (lf 9297996768450533867548) (lf 1532085) (lf 1532085)) (node (lf 16376332501) (lf 747672307484598280) (lf 16376332501) (lf 16376332501)) (node (lf 9372063017957968232630) (lf 9530130446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 84628054252200188107194376) (lf 7822203192758487072784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091626) (lf 7822347315643144585246) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241820701) (lf 108862456250394) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 130849266532372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 6420223625954293252120) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 7896161319033439420456) (lf 1564857) (lf 1564857)) (node (lf 16577847527) (lf 135250735710290) (lf 16577847527) (lf 16577847527)) (node (lf 3195163) (lf 129749620506650) (lf 3195163) (lf 3195163))) (node (node (lf 130304007577741) (lf 9298239960631389061144) (lf 130304007577741) (lf 130304007577741)) (node (lf 990906280989769868) (lf 7896161322331974303790) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411798191) (lf 909804095509004300) (lf 131407411798191) (lf 131407411798191)) (node (lf 3391821) (lf 13288407110) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 4764803079) (lf 3318163) (lf 15972810856) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 6641584557038233780252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 9371873829932193398836) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731607728) (lf 9396092940) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95668115996815) (lf 9371630615761105649680) (lf 95668115996815) (lf 95668115996815)) (node (lf 134702859460773) (lf 9298140883638609985564) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401673) (lf 88520215658510) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104218) (lf 135247849242644) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51129237069845) (lf 9298059812248247402512) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107741) (lf 6641611585233067819048) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 91270270304294) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 1107978974740693014) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 6715398552731947221016) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 7527082324569524437036) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 9126969352) (lf 16846282987) (lf 16846282987)) (node (lf 3424553) (lf 9076689887159191650340) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 108858631143494) (lf 40134926082057)) (node (lf 7010555477762724118670) (lf 9371720694350722990108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 8043744288718243676218) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 78072305057806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015049) (lf 7895918111459421437968) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577388711) (lf 6862972508620426952734) (lf 16577388711) (lf 16577388711)) (node (lf 16711884953) (lf 90170758299668) (lf 16711884953) (lf 16711884953)) (node (lf 9372076526007534436538) (lf 11408850964) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 34636696870927) (lf 6715317487938654404632) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 1056863) (lf 13288874054) (lf 1056863) (lf 1056863)) (node (lf 3449251) (lf 1098989367538040854) (lf 3449251) (lf 3449251))) (node (node (lf 1342097980676988938) (lf 9371756720948718764056) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 118761216090248) (lf 9371846803936382615596) (lf 118761216090248) (lf 118761216090248)) (node (lf 139104396091627) (lf 747672310437429256) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 111061815083046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885902347) (lf 3244411) (lf 2885902347) (lf 2885902347)) (node (lf 11879702701) (lf 6863008536317934354460) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 9371927890719907987540) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 7305649321597894688782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238247673863) (lf 6862963493724590800912) (lf 30238247673863) (lf 30238247673863)) (node (lf 16711622839) (lf 7600896314765679738910) (lf 16711622839) (lf 16711622839)) (node (lf 122060556427466) (lf 108862456250390) (lf 122060556427466) (lf 122060556427466)) (node (lf 139105067180221) (lf 108857154650132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 909835987185123398) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 851994) (lf 3178773) (lf 3178773))) (node (node (lf 90671650296583557193433100) (lf 9371846792941266337816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 9371756733043346669614) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648379043718479918) (lf 74773770682376) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3227975) (lf 135251339690026) (lf 3227975) (lf 3227975)))) (node (node (node (lf 94568470151309) (lf 3506559) (lf 94568470151309) (lf 94568470151309)) (node (lf 1990843) (lf 7896107269240841109532) (lf 1990843) (lf 1990843)) (node (lf 65426781003847) (lf 891801246032773128) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118759605141657) (lf 7379508356586416799760) (lf 118759605141657) (lf 118759605141657)) (node (lf 16845873339) (lf 8043744273325080887326) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 11006148641) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 1126035154961088532) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1324083581899038726) (lf 7527028270378879615000) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1548473) (lf 8855401018067335692328) (lf 1548473) (lf 1548473)) (node (lf 16577781927) (lf 1126029660020228204) (lf 16577781927) (lf 16577781927)) (node (lf 3326235) (lf 7305676355290286866468) (lf 3326235) (lf 3326235))) (node (node (lf 130304812884109) (lf 6346391615862070296604) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 7822239241346715402292) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 738667307118805004) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457359) (lf 135253218738246) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 130855440597066) (lf 90119)) (node (lf 8707709974640019669132) (lf 7379409283991684235292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 9371783757939645825076) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762097385646) (lf 909804095509053452) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171471) (lf 6346364587667236257808) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 7822338307344378200092) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 88520081440780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 78072305565710) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50031738724379) (lf 9371756716550672252944) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856939) (lf 6420241649148895789096) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 90170758856740) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 891802890870751254) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875314855) (lf 9297915701458217795608) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515681) (lf 9372026945722454507560) (lf 1515681) (lf 1515681)) (node (lf 7584161833) (lf 639585915219591176) (lf 7584161833) (lf 7584161833)) (node (lf 3490077) (lf 11006525476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 135255768875116) (lf 4764917767)) (node (lf 97318524477583) (lf 7822176177757792567324) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 7896107283534492270646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846348531) (lf 137448349712396) (lf 16846348531) (lf 16846348531))) (node (node (lf 113261375897743) (lf 6641530507245635469328) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424767508503) (lf 6641584558137745408030) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973286937) (lf 17248141326) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140411) (lf 747687700647411732) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280076) (lf 7822347307946563190800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 7822203205952626606120) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 15838576662) (lf 3195139) (lf 3195139))) (node (node (lf 92919941079177) (lf 7822203197156533583896) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200178887) (lf 6863008545114027376684) (lf 126458200178887) (lf 126458200178887)) (node (lf 15772246187) (lf 74772293795848) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 9224281854147646013476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 109961364504713) (lf 3309943) (lf 129749620686930) (lf 109961364504713)) (node (lf 8781505959233624260750) (lf 7600842270470639566876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 9371864833728054919240) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 891790796242731022) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 29139004497941) (lf 7379454313390888255504) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655849) (lf 6862999530218191224862) (lf 3825655849) (lf 3825655849)) (node (lf 52232909840411) (lf 1318932) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732019261) (lf 1071950177184858132) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 104464343359630) (lf 7822122132363240767512) (lf 104464343359630) (lf 104464343359630)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 729121) (lf 1319016) (lf 729121) (lf 729121)) (node (lf 3211529) (lf 891802890870751258) (lf 3211529) (lf 3211529))) (node (node (lf 102266259734699) (lf 7896026202248525037592) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486237360290619402) (lf 7896134299634698403884) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104127393965) (lf 111059801817096) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211583) (lf 134151559610406) (lf 3211583) (lf 3211583)))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686289) (lf 7527109337371195686940) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 91270270689318) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 8781397854696597929998) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777031044749778950) (lf 7895981161854204739600) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711622825) (lf 9150422816960100646942) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 129753177489430) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 111057654333460) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751766533) (lf 7895918115857467949080) (lf 2751766533) (lf 2751766533)) (node (lf 1056831) (lf 9371864816135868874792) (lf 1056831) (lf 1056831)) (node (lf 16242262246) (lf 1107994370789785670) (lf 16242262246) (lf 16242262246)) (node (lf 3326231) (lf 16778215450) (lf 3326231) (lf 3326231))) (node (node (lf 103915460059301) (lf 9371873814539030609944) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 7527172397661583638574) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058063) (lf 7305550241306580729868) (lf 132507192058063) (lf 132507192058063)) (node (lf 3490121) (lf 9076707904856236048426) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 852050) (lf 2483101701)) (node (lf 26941189349391) (lf 7895918118056491204636) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 9371846808334429126708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 9076536751577721241612) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43433863553039) (lf 7379382255796850196496) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 8043708243428550230044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122060287959238) (lf 747686058225090572) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153058410315055288) (lf 1107963581578412046) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404224882845128286218) (lf 7527109330774125920272) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 7379472340983537303592) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 765703206922960934) (lf 16980353181) (lf 16980353181)) (node (lf 9445881518900173848766) (lf 1098968476816801814) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 126456052383911) (lf 6715389545532692463640) (lf 126456052383911) (lf 126456052383911)) (node (lf 9445588753034933305504) (lf 7379481350381815316524) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642281) (lf 7305550239107557474312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 134151425392676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 137454926381166) (lf 13745036271621)) (node (lf 131403384971431) (lf 6641602571436743295004) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 8855337977568157040698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 9224443970540092112908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898505) (lf 7822122127965194256400) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544570728486) (lf 7527028273677414498334) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885015) (lf 88520216346638) (lf 16711885015) (lf 16711885015)) (node (lf 140204578791611) (lf 1071946878649925652) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120958896832669) (lf 9298113855443775946768) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091053) (lf 6715425583125804515368) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 93469293559850) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 16778215446) (lf 3260675) (lf 3260675))) (node (node (lf 828759099802173604) (lf 9371729699350954491928) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12101460473106039095304) (lf 7600896322462261133356) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194637) (lf 90169080578056) (lf 7584194637) (lf 7584194637)) (node (lf 3440941) (lf 1071946878650482724) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1108019656671526994) (lf 1006739467)) (node (lf 3288719377) (lf 6862999529118679597084) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 9371900862525073948744) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 765690004797341710) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46731190509573) (lf 7895963147455695224848) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639541) (lf 7379517371482252951582) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 130852689133588) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 671764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 9297861658262689251352) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8043618178033072422952) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 15973228654) (lf 1827025) (lf 1827025)) (node (lf 3211535) (lf 1107975676205760538) (lf 3211535) (lf 3211535))) (node (node (lf 128655344124075) (lf 8043618169236979400728) (lf 128655344124075) (lf 128655344124075)) (node (lf 119860593524939) (lf 9371909854331165917228) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135037413930401964) (lf 130851011411976) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3440961) (lf 108863060230186) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 8043618171436002656284) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230484) (lf 88519813005320) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310192311) (lf 9076563774274997141518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301641) (lf 7379481334988652527632) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232283) (lf 8043681222930297585694) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 137449758998550) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663455) (lf 130849266352148) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11544101029) (lf 9297870665461944008728) (lf 11544101029) (lf 11544101029)) (node (lf 1056817) (lf 8855364989270316662824) (lf 1056817) (lf 1056817)) (node (lf 958573) (lf 111061479784522) (lf 958573) (lf 958573)) (node (lf 3473689) (lf 1098987168514752538) (lf 3473689) (lf 3473689))) (node (node (lf 130303739125901) (lf 8855401009271242670104) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 7822347324439237607470) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507191861423) (lf 765688905285664780) (lf 132507191861423) (lf 132507191861423)) (node (lf 3293515) (lf 9076870034442821681194) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1006706695) (lf 3539287) (lf 16509747282) (lf 1006706695)) (node (lf 61026049810447) (lf 9297870667660967264284) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 9371864822732938641460) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 108861046964236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723237347941498886) (lf 7895891089861657165840) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16443220149) (lf 8043744272225569259548) (lf 16443220149) (lf 16443220149)) (node (lf 135254830145734) (lf 1062926485121409036) (lf 135254830145734) (lf 135254830145734)) (node (lf 69827377979451) (lf 5503107092) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 7822320286348798918672) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 7895981175048344272936) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 11141128230) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 909820588183601174) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 7822194189957278826520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468216364308684806) (lf 9371729710346070769708) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16846266603) (lf 74768267247624) (lf 16846266603) (lf 16846266603)) (node (lf 3260711) (lf 891802891676336164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 909835981883523142) (lf 22541666230281)) (node (lf 105015105872015) (lf 7822194192156302082076) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 7822347331036307374138) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 9529622542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 6862963501421172195358) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501002938) (lf 91264968343572) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 17044242358287) (lf 6198808653873847435288) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 7822230227550390878248) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1098971778372239402) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 111056177938454) (lf 3326211) (lf 3326211))) (node (node (lf 32438747504683) (lf 7600869289869380583448) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362699792520) (lf 7527172396562072010796) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315497005) (lf 9076536749378697986056) (lf 7315497005) (lf 7315497005)) (node (lf 3506479) (lf 9224434976534976888868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 7822230220953321111580) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 8043735292514105196622) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 78070828711950) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 17044108140551) (lf 6420241635954756255760) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416639157) (lf 9371765731446508404766) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357895706) (lf 93469293232150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 16375513108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270353) (lf 6420178589958019465240) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 16509747233) (lf 1810593) (lf 1810593)) (node (lf 3457297) (lf 13288128538) (lf 3457297) (lf 3457297))) (node (node (lf 33538124898317) (lf 7896107267041817853976) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 7600869301964008489006) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 891787498513547272) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 129753781469226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1990837) (lf 9371783744745506291740) (lf 1990837) (lf 1990837)) (node (lf 16376365269) (lf 747686057956655112) (lf 16376365269) (lf 16376365269)) (node (lf 9150697582724241866934) (lf 9530310670) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119309428007049) (lf 7895990169053459496976) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104751533025091610) (lf 8043708244528061857822) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369933) (lf 747687700647411745) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 135247849914388) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 8043735271623384268840) (lf 1564849) (lf 1564849)) (node (lf 16040911047) (lf 130852689133672) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 91270471270436) (lf 3244315) (lf 3244315))) (node (node (lf 103915460010125) (lf 9372026936926361485336) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 9371900848231422787630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 76971317035020) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457357) (lf 129755660517446) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1543626759) (lf 3375457) (lf 16375513192) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 6862945485923151052828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491851) (lf 9371900851529957670964) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011597390000) (lf 129751768203276) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113260302041231) (lf 5829873768000938803216) (lf 113260302041231) (lf 113260302041231)) (node (lf 1098981675520925860) (lf 9371927859933582409756) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 88520215674894) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104186) (lf 90162369609748) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 33537051025421) (lf 9371846788543219826704) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 6715398561528040243240) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 91266444738593) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 13288128534) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678582280) (lf 6862972505321892069400) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 7600869300864496861228) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 74773770174472) (lf 16040943819) (lf 16040943819)) (node (lf 3457321) (lf 9224263839749136498724) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 1126008766681727046) (lf 79791760605869319544422404)) (node (lf 8781505959783715651750) (lf 6641611578635998052380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 8855419042361449857082) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 738668406630432782) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 8043492064049366286352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 7379481342685233922078) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 141298250317844) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 891806189405683732) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 6862891440528599253016) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 7527091329569755938856) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 13288611910) (lf 761945) (lf 761945)) (node (lf 3482023) (lf 1107996566926999574) (lf 3482023) (lf 3482023))) (node (node (lf 1342104577746755594) (lf 7379517368183718068248) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1663051) (lf 7600977387255553949740) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 747672311913824264) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359031) (lf 11140743206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033385995) (lf 3277179) (lf 5033385995) (lf 5033385995)) (node (lf 11879702697) (lf 7896026204447548293148) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 9371927891819419615318) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 7453223274187839537166) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830433718279) (lf 7379472327789397770256) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416622761) (lf 7822257243650597011486) (lf 12416622761) (lf 12416622761)) (node (lf 137453853442267) (lf 111061479538710) (lf 137453853442267) (lf 137453853442267)) (node (lf 139104664527069) (lf 108858631045140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319057) (lf 7379409281792660979736) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 7600977385056530694184) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 108862456348742) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277077) (lf 15838576666) (lf 3277077) (lf 3277077))) (node (node (lf 90673421238059478307651596) (lf 7896134288639582126104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285802504266) (lf 7822239238048180518958) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1648386740299874350) (lf 1062924286098735112) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3260743) (lf 137450362978346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112160656195725) (lf 3539327) (lf 112160656195725) (lf 112160656195725)) (node (lf 133053390700724) (lf 8043681221830785957916) (lf 133053390700724) (lf 133053390700724)) (node (lf 47834326425623) (lf 909815644542287880) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 135249460641806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 7527082309176361648144) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001394393259) (lf 8855419026968287068190) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853197) (lf 11007172644) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 213014) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1324087979945549830) (lf 7600815246673852039192) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1548465) (lf 9298122875837170237480) (lf 1548465) (lf 1548465)) (node (lf 15503777959) (lf 1126030759531855982) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 7453250307880231714852) (lf 3375389) (lf 3375389))) (node (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806795) (lf 7527109350565335220276) (lf 61028331806795) (lf 61028331806795)) (node (lf 9372026984762366017742) (lf 9395421196) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3539279) (lf 137452242026566) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 141837671120900) (lf 3293523) (lf 134153975529546) (lf 141837671120900)) (node (lf 8707709976289488437388) (lf 7526983236581629083676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 7527172400960118521908) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372022478413690945710) (lf 76971317084172) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 25839664226311) (lf 6420151563962208682000) (lf 25839664226311) (lf 25839664226311)) (node (lf 64325524299813) (lf 8043699236229295472668) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415303) (lf 76974471151628) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 1107963581578231822) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50029859659787) (lf 7379517363785671557136) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261226) (lf 6641602578033813061672) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832803997) (lf 1062939679260966945) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 909817289648668694) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 9371702677753190219800) (lf 127005875364007) (lf 127005875364007)) (node (lf 2105529) (lf 9372080988917983051816) (lf 2105529) (lf 2105529)) (node (lf 8121032777) (lf 639585915353808904) (lf 8121032777) (lf 8121032777)) (node (lf 3359007) (lf 11006705700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 137454792163436) (lf 4765048839)) (node (lf 131403519221927) (lf 7895963154052764991516) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 9371873831031705026614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023667) (lf 8707773006888699510796) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 6715371534432717832222) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 891801246435426318) (lf 8120901657) (lf 8120901657)) (node (lf 139105067163835) (lf 11006148628) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 85837127663781805736230924) (lf 7896134284241535614992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 7895990182247599030312) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 11409825834) (lf 17114587355) (lf 17114587355)) (node (lf 3219847) (lf 15972810774) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 7895990173451506008088) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7600878308063751618604) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 9127018504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 1071946878650302500) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109962438246537) (lf 3375481) (lf 130849266532434) (lf 109962438246537)) (node (lf 1450033) (lf 8043564128240474112028) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 9371873840927309676616) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 909805195020648462) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46731190542357) (lf 7527028265980833103888) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 7600869293167915466782) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195803) (lf 2105364) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366109) (lf 1098971775351734292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122056529404046) (lf 7895909108658213191704) (lf 122056529404046) (lf 122056529404046)) (node (lf 8523341855) (lf 7527109343968265453608) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 1056872) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326217) (lf 909817289648668698) (lf 3326217) (lf 3326217))) (node (node (lf 1053944579064430763) (lf 9371765728147973521432) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 8043708252224643252268) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399416012) (lf 9127477256) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686381) (lf 7600896313666168111132) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 137449759055994) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310421687) (lf 93468018163726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044238889312262) (lf 8043555114444149587984) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 130852689133590) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 1071967769371164692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3020201989) (lf 8043492068447412797464) (lf 3020201989) (lf 3020201989)) (node (lf 1056829) (lf 7822347321140702724136) (lf 1056829) (lf 1056829)) (node (lf 893033) (lf 1126008769299300422) (lf 893033) (lf 893033)) (node (lf 3375385) (lf 909835981346619418) (lf 3375385) (lf 3375385))) (node (node (lf 95119232770189) (lf 8043735262827291246616) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 7600959373956556062766) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 7453124193896525578252) (lf 132507192058031) (lf 132507192058031)) (node (lf 3195211) (lf 9224281857446180896810) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1409392645) (lf 3539285) (lf 15838576722) (lf 1409392645)) (node (lf 34637770743847) (lf 8043492070646436053020) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 7600977391653600460852) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991730552880) (lf 91268860657676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43432789794827) (lf 7526956208386795044880) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622757) (lf 9298086840443081441308) (lf 12416622757) (lf 12416622757)) (node (lf 135254830153943) (lf 765700456734605324) (lf 135254830153943) (lf 135254830153943)) (node (lf 1153058410180837560) (lf 90162369576980) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10404368998033204142090) (lf 7600896307069098344464) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107771) (lf 7527046293573482151976) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 1157518573862993958) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 1107975676205760534) (lf 2105473) (lf 2105473))) (node (node (lf 126456052433063) (lf 7379472332187444281368) (lf 126456052433063) (lf 126456052433063)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 639585919380340744) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 135250937036836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293829) (lf 3244399) (lf 135256305746036) (lf 22541129293829)) (node (lf 105015105904783) (lf 6862963500321660567580) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 7600977394952135344186) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9224479999337111142412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 8043483056850111528976) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570728470) (lf 7822176178857304195102) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384921) (lf 1062938032275816462) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 1107975676205760532) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 990895282853224588) (lf 9371900831738748370960) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 7379508369780556333096) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 93469293740074) (lf 17114587343) (lf 17114587343)) (node (lf 3285391) (lf 909835981346619414) (lf 3285391) (lf 3285391))) (node (node (lf 828759099802173576) (lf 6715425574329711493144) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12101532535098593320968) (lf 7822257251347178405932) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930637) (lf 7305649318299359805448) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 1107975676206317604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1071986461069115496) (lf 1812045835)) (node (lf 3288703017) (lf 7379508363183486566428) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 8043735291414593568844) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 9529671694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 8043537100045640073232) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 7822239229252087496734) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 137449758998548) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 851988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 9371648634557661675544) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 7527172394363048755240) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 16375881844) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 1125990074983677978) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 7527172385566955733016) (lf 1417261) (lf 1417261)) (node (lf 128656686547147) (lf 9371927868729675431980) (lf 128656686547147) (lf 128656686547147)) (node (lf 1135039063399170220) (lf 134149546344456) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473729) (lf 111062083518506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550856885) (lf 8855274910680699322396) (lf 12550856885) (lf 12550856885)) (node (lf 134155184308437) (lf 88519813021704) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372063017957968363734) (lf 108861181181966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 84628054252200188107210772) (lf 7527055287578597376016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 7600977379558972555294) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820749) (lf 93469293232154) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663423) (lf 135247849734164) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12080971941) (lf 9371657641756916432920) (lf 12080971941) (lf 12080971941)) (node (lf 96718788214909369626001440) (lf 9298086847040151207976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 892965) (lf 1062960573539254346) (lf 892965) (lf 892965)) (node (lf 3490073) (lf 1126008766681628698) (lf 3490073) (lf 3490073))) (node (node (lf 97318390243469) (lf 9371909843336049639448) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 8043708253324154880046) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773485263) (lf 9395404812) (lf 140203773485263) (lf 140203773485263)) (node (lf 3342667) (lf 111063962566726) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1543577607) (lf 3359067) (lf 16778215506) (lf 1543577607)) (node (lf 34637770711055) (lf 9371657643955939688476) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 7822347327737772490804) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731837136) (lf 111060070252556) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 81605370723245044522893318) (lf 8043465042451602014224) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443154597) (lf 8855419025868775440412) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 1071945231396356108) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 6979502100) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 7896107262643771342864) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 8043555127638289121320) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 891803996489564198) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 93465468026902) (lf 1056881) (lf 1056881))) (node (node (lf 31338833174537) (lf 9371720692151699734552) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762355195910) (lf 6862999537914772619308) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906726091) (lf 738665108095533064) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 8707755005684329529380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 9076707920249398837318) (lf 40133852274697)) (node (lf 131403384938639) (lf 8043555121041219354652) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 8043708259921224646714) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 909805195020632078) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 7526983229984559317008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 7527046288075924013086) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 1125988427059118094) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034554964132026) (lf 91266444738580) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636696870935) (lf 6346382606463792283672) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 7896017203845363302440) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 1125993376136511530) (lf 778329) (lf 778329)) (node (lf 3350935) (lf 111057654333462) (lf 3350935) (lf 3350935))) (node (node (lf 10994520702001000833034) (lf 7822230218754297856024) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 118760746303624) (lf 7600959372857044434988) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792233005) (lf 9224110701968642834440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522863) (lf 93469628776486) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885804043) (lf 3195259) (lf 2885804043) (lf 2885804043)) (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 9371900865823608832078) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538391) (lf 1071934784021938190) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650343447) (lf 6641602564839673528336) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 7379535385880762466334) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 1318934) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 16509747220) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319071) (lf 6641539518842936737816) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 8855337967672552390696) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 16510099574) (lf 1777873) (lf 1777873)) (node (lf 3490065) (lf 13556596762) (lf 3490065) (lf 3490065))) (node (node (lf 59926403964941) (lf 8855337958876459368472) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162635) (lf 7822230230848925761582) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438094895) (lf 891787499989942280) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162439) (lf 130853293113386) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532087) (lf 7600959364060951412764) (lf 1532087) (lf 1532087)) (node (lf 1761367) (lf 765700456466169864) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 129751902421006) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 101165808427144) (lf 8043564121643404345360) (lf 101165808427144) (lf 101165808427144)) (node (lf 94905178124558541550600218) (lf 7896161313535881281566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 747687708901818404) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 1071986461069115412) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10846928735012546469894) (lf 6715371531134182948888) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564833) (lf 9298113868637915480104) (lf 1564833) (lf 1564833)) (node (lf 16040911015) (lf 135250735710312) (lf 16040911015) (lf 16040911015)) (node (lf 3277083) (lf 747687703600218148) (lf 3277083) (lf 3277083))) (node (node (lf 130304812884133) (lf 9372080980121890029592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815628) (lf 9372026949020989390894) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773452463) (lf 1071933684510261260) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490125) (lf 130855172161606) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 2617368583) (lf 3408225) (lf 16509747304) (lf 2617368583)) (node (lf 97318524510375) (lf 7379454319987958022172) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439694991) (lf 9371927873127721943092) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 130851279847436) (lf 16577896691) (lf 16577896691))) (node (node (lf 113261375783055) (lf 6198808649475800924176) (lf 113261375783055) (lf 113261375783055)) (node (lf 1499191) (lf 9372080982320913285148) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 747686058359308302) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 213012) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237069837) (lf 7600977371862391160848) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 7379481348182792060968) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 91270270484518) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 13556596758) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678565896) (lf 7379481339386699038744) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117661570236615) (lf 7822230229749414133804) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040943787) (lf 9126985736) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 909817290185850916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261177481) (lf 3211639) (lf 1107994367903989830) (lf 110512261177481)) (node (lf 8781442908838841073806) (lf 6862972507520915324956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 9150566947541339553850) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 747675606019391502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 6346436645261274316816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 7822203200455068467230) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51133398212635) (lf 91270269943828) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 93463991631892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52231030431771) (lf 7379400274593406222360) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 7822239234749645635624) (lf 4228309023) (lf 4228309023)) (node (lf 1056861) (lf 13557309514) (lf 1056861) (lf 1056861)) (node (lf 3514795) (lf 6979993622) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880973322) (lf 7527091320773662916632) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 50033081294923) (lf 7822338316140471222316) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091597) (lf 93467615510536) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 11140923430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3309947) (lf 5033517067) (lf 5033517067)) (node (lf 11879702673) (lf 8043600157037493141532) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 88520216551438) (lf 1744981) (lf 1744981)) (node (lf 136905775440087) (lf 91268994875406) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447000599) (lf 7527046280379342618640) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 7896044219945569435678) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051466) (lf 10805198870) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 139104664527037) (lf 1071965570347876372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 7822338313941447966760) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925351) (lf 108862456528966) (lf 1925351) (lf 1925351)) (node (lf 3211543) (lf 15972810778) (lf 3211543) (lf 3211543))) (node (node (lf 90673421238059478307602444) (lf 8043708241229526974488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249052440094493458444) (lf 8043618181331607306286) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735787) (lf 1071931485487693832) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293511) (lf 8707755008982864412714) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112161729937549) (lf 5756068777307456864272) (lf 112161729937549) (lf 112161729937549)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 88519813513224) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 137448483930126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673631771) (lf 7822230214356251344912) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325099) (lf 9150566932148176764958) (lf 12819325099) (lf 12819325099)) (node (lf 16980353243) (lf 17248321572) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824415) (lf 108856348983318) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324087980348203014) (lf 7822176175558769311768) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1548449) (lf 9371909852132142661672) (lf 1548449) (lf 1548449)) (node (lf 1108016365720617126) (lf 630578716099051528) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 8781415881189735350308) (lf 3391773) (lf 3391773))) (node (node (lf 8707709976289488486564) (lf 6641539521041959993372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104534087) (lf 7600896326860307644468) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762366017710) (lf 891789696731103244) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3162451) (lf 13556662346) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p25699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b40aa80a7054e086410b808d0812120c3b0800b0012000c00090db078a0c343f387eb0e4e1cbc3af885d01ca038c150877d21d61d0c34d88710e22146c37b4761805a055400183c50016002400180010fce1fac393872f0ebe1ddc3c144838996120a391c6290b3614d62b985648907029c005800d00f6120c29a469d8df215cc33c45b98b461a7229ac00b1d75102610481150016003486b840900f601f40e783d50a6a1e3c75d81e71f1e3e047c58f830c4e15e42ce85648a6b002c004800300021f5c3ec87dd0e461c9c397882b0ee61d8408980e3061a0a8429a90eb0e2e16e23c7c00107291e0e08980e3061a0bcc3be873790e61f02268c0010556434a204c1150016003420484cd00f63f44241c1e71d5111e62ce83d2881313b425e811500160024006800108120e543f087370eca0394071851108fa11e42688367102e21cc3be440980f610240f387830b4a3e0424183d28f073e847d2859f0d3b0c140e644099f9a1a743c784090f051e3e7f18fe51fce189c29dc59b0ac9120e20c8f8a881310647eb42a7805e04d4001800121de1024017802d026a42ec155829f190e0454053800d00020a9c86b84050806133c0bd87950e5e1d84072847700f6120c0f381ed1f2e3ecc7d88fb50c4e15e43f844838a761a747ee8fd709063f6a29dcf7b03f23f7a153c02f00020a9c41587230f1d120e31387f0854f0fe4241831b06ce1024082800d0012002c0aa80ab190e00bc01681352176438c1558115014e00041538405077e100c26584cf0b7218242b3817b0f2a1cbc3b080e508ee14ea3f8c6f90cf114ee03d853b03ce1fc43fc8f990ae63e6a3fcc5751f591fc61d28f948a7714ec75e869d8aea15e47f6453b9fba3f5c8628fda854f13b4006800900160554055802f005a42ec87182a705560454000817b07f212f401680ab015a05540538009001a00043c887950e4e1cbc42b876101ca11dc86c853b00f601f41ea85b90c16174c34e87f103ce1fe42af83d31f4615e47c947f9874a3fca3f8cfe10f070f4c2d08fdc8a77144c20587f90e861fc441a90f10b72159c3074483881213b40068009001605540558c87005e00b409a90bb21c60a9c150811521d61df409387430efe1e0c40887390e7a1f2c3fa90d1005e04d4001800121de1c5c2a1853b005e00b409a90bb055602b40538009001a000487890f30e4620ac2dc90d70906430407244838806132c24150f380021e3e3c7817aa1e30efc1ef4409805e04d40018001081243be04b90e18e9e1cac3c9817aa1af01ec03e90e103ce07b47c44409805e04d4001800108120c3486b50c58df2166c2fe4409990e00bc09a80030002435c004800b02aa02ac017802d21761df43a1887110221f0415082a721d60aac00082f321de1024203817b0f221e54393872f1002215c3b0869b01ca1c441b787cb0e721dfc093853d09e64312877d0bb054e0aac00090ed0d3641f442b50ed8e22147c37b50d7a1ae044a85ec7110ded1df63be87c9217943ae38984f906de049c3e590e990ce1dfa873c7170c1e43961b7883710721f3a871c31703b61eac3d787390e7a1f2c3c190bda17a4342870cfd503f20fb47be50df83f205c286dc00302261ddc39787eb078914d60058009055643443e487cb0e861ce43e0881110e21dfc09385350a7a13b427984f90dee000c00090db072a437c17981130ee61dd4393872b0ebe200c86280e4a1bf000486f848301ca1d7c39388570d35437e22d869b21bb200c42dc84110b5436e00187d90e4e1dcc42b81130d360bca23cc47d08f213442a3881710e6207286cc519080e11f420184790a8e20743a1881710e2134437b869ca1af41f43b950d583ce01ea869c0e30ec21cbc3ca817ca1a30a84153836ea19f189c2b250cd90e62042865c8730ff1430e83a907a990f321c0178211218543263cf81baa187000c00090c70375321e017802d026a084485d82a7054204540558155001600240e783172186049c3bf87390f960dbc64380a700f5431e83e879ea18704d40168001005e084485d82ab05420a9c86180e5062e002c00481550156073c08a80a702f61e443938801218e11f403d8df4a18f13b429f836f0f921d0c40884f30a7a14d4862c45b0905430e108802f000243063b0872f0f2a05ea85fc7b90f761ce439d87cb0f020dbc85ec53f024d42ee000817701c642e63ca90b790621d8285ac4cd21351f7e40d87dea1670f1483a81bea163015c10881bea15f003c848800720fe1dd2856c7370f4d42ae3d290a9800e1cc63998730a14f0f1483a9062a0d741ac1ca50a58e6e1e62851c7990732428639b87e0a13f21643a6509da12a0e6284dc47b21330e6484bc45d212b1f64849c85910011fa642087e890ab18a42b2475b90aa1d6a848c1170221201e40d8806a11f20c4402508d804e05f2845c2130375422600f821902fd421e08b800f01a51d2642a8748a10b07b41f950838786420600387e920ff2104394507da0b205ea83dc05f078541e638e871b052e190a83bd073078941d63d2907390361fb2838c05d078941be200906d878a0e64835d05f0fcd41a605c809ea0cf004c02e81d907b6419608b8074a0c7016c0df50618f4a06fa82fc8590fb11e8642087a0a0bb05fc82dc79f20b321643c8505780b6084c0df5055804e05fa829c57b0ce1) (q (ReplayFast.packedGroup 6 0xb5c172895712b225ac38a80fd021a1dcc393875f01ca04b427285010a0e259c4b1851108cd03f619a81da81f30e1401480f881c706dc09a8031005a00bc05580ad00160024006802901ee0514499895112ba0564071837106ea0de407e812d0a0e142c286896312be25b4753816912a60c6427785b312d2113c30e85a9154101e60ac850b00f204ba07ec0e306e204d401680290012002c0aa80ad015606dc07b8145126605644ab812d09ca1404283850b0a1a259c4b1895f12da03f438986310e721a5c366886910d61cec39e880d0fea11ac26583de88cf126422a854708ce1d0e40f873f90ce202a39cc333000600044ad810d06960d443b9895912de1c9c16187110ebe0dbc07287d10932146c1b3c73f104a151a07ec4ef01c60ccc0a2802900120554056802d006204d40db80f7000600041b3830912b604341a58351069a1dcc4ac896f01fa1c9c046875f01ca126428d864f0a8e207440f87430e7221c43f986f307be133c86d40e3826a00b4014800d001202b4055802f036e03dc0a2893302b225440718327025a142c2868aa512be25b44a98319154516ce27785b315412a96193826302d233fa071c029001a00240aa80ad015600bc0168135036e03dc0a289511266255c0718aa502b204b41c6850b0a1a098c4af896d12a60c545514aa586fa0cac6f94aa389ea16dc550c1df07c61ec43fbc8270fed1eee161864f06de42f43dcc7c90e1f21cc43840e38016003400180010e1e1c6438d871d12de25b44b583150c5e0b3414687b90e721f2c1b7833b068204340718773051321643af4145805200b401880f7010a055c0a2814706b2152c2a685310512267c04689d08f5b3ea42658fa4851300a41dd41db86120b0c1b781db05111d3643387b8842f0a341b781db8f72219c3e541b7826a00b401780ab02aa02140058009001a06dc348821705820dcc1bd89cb1542254416e82d712ae25641898cc30e9a0c1c0d982890f7642fc39d833d0f5a25540ed81c112a52a861bd837305820b7c17182d9198e2aa45538aa5060e0c4c0d982890f7642fc39d833d0f5a2a8c0ed81c11541085e0058009042e37ba643c4b70d19205e089879190061dd64208774842f00a40168791026a00bc0db80f712a2085c40b8375190e06c405381350f2203dc4a8811502d201ea643c029005a00bc4a88375036200b44ab8313066604540558155014e002c004800d21aa3aec178895b069625641618c86902f00a40168791005e0454053800b001a205c7168ea699ff33fc67e838c9c5b254408a90d5052638b240bc02d005e2544053800b001a3a9c86a817104c607d440b4e2d8d220c1c40b895b03420bc475848178d22205c18382f112b503e61718aab097203e20dbc1b7001638a60048dee9bf308a40e64df7860218a415b827c9beb16542e64df382e206c26f8c29302e1342e131832502d207f2661c313198534266848d0b071937b60b481b08f03049c14687811a1f21343dd4d0d8c4a15924d4c5a30ac91e460428157028a1e4408289a8998f0c3416082df05c60b645528aa719870cd4643d0bf05112af62ca89df8afa159207bc15b01ed26a61bb8085028e0d642a585290a621f5c4d4808d13bd272e0ab814490bf16542b2479186ee02140a3834f06b2152c29887d7139602344ce474d95520b8c4ad47338a121b9a397cd0d1a1e0e3207ecabd01fa25520dbc115014e002c00681b700f6079c75341b7842e045409a802d014e002c3a6807b00fa1cbc0db86270c52217a397c00b001a3a9a0dbc3d5039e04d4016800b000600040fc81b707861f9c3f587ed0e4e1cbc399875f0eee1e940718113053e0ba413e829702d21e440dd820903123aca3c8cec30ada3b1a0dbc1cf026a002c00180010f223aec0db82e91db2321c14f80e30ebe1c9c8644c8783de07e40fa827d052e0a3c0b48ecb198e3acc66283eb0b420e34373818906b61aca42fc0011df63bc423f80e510af1174415d0930ebd06de0018113036e20463bb88310f451d3610b8115014e002c082874d0412023403d807d039e0f5440887910ac218a413c818f1d71204626588111d7d1e467658ebb1db23acc10a85a10f223b4a40bccc119860e32408c0030ff30f0483a81bc8f2315dc2b2474d820a085c08a8135014e002c03d807d039e0f543a684cb1d6a3bc43c884051dda1fc62cd857710a91d3625e81350016000c0008ebb1d963b640db85a10f3e0f4c39383f90e9a025a07ec15b097203f23ebc15b01f91f062018ff08f27055c1a781448f23000c000809707821e3e3a688590fcd1e0e84987908efb1fa440147619036217a268c097054f10243ed4217842e00bc016813509a2321c0058009054e37b4018802f0016002400180011bea37e431387610aca167c2d28df71be6086420283c502f641643f347618016002400085791be211f484b83968e5715d42b246f78b3e159229ac59f0a690a9e10b800b00120a9c2668df48d371e4c204c8410e9d0a9e25e8217190e002c00482a7099637d2153c009005e00b409a84d108121a6c70882a7041216e234dce2d1c5238bc241c59d0c4e14d2153c135054e00bc001800121dd0a9e0058009054d1026017800b0012000c000821902f61e4c395874f012e0a9e1fc8df31c220a862d283d2842f00bc016813509a2321c08a80310156) (ReplayFast.packedGroup 6 0x310e4338fc09473073c0b84651907e19424e5c59b0aea19da433c5671f7d216618f8202909b0d9c43d46318c6210ea41cc02110712106265845c9073100c1cc48318c1a20a641b87d0904f194c22e86e9097a1aea3ddc3410f7503e60a880f88c6b10f431a478186261e02411c713139520860a890ea8eff009483c472789461dfa091c1510245141e3938506903f128c75f43ad886e0eb240ec1531985206e2778df28fcb1c4c71747d58e2a28e2340c7150d0119fe38a867e824b054409246f38e221bca37ac7110de91bc638886f08cfb1c5433e46cb8e261b2a05bc155016d02ce0aa80b281e7054c07940ef82a603ba078c15301e11b3638986cc8da31c4c36846c98e261b22367c7130d9d183638b860c8f6f1f543db47c7904e1f923c5c8270f151c963e387248ef71f1c3bd47658f8e1d923a3c7c70e8d1de640d87788ec7206c3b147fb90721fea3fac8390fe91ebe41c87ae90272134409480d909a20323f1c84d0fc51efe42687be9033219c40c47f390ce1fca3e1c8670f851dde41887768ebb20c43ae474b90821d2a1a4c85906911d1642c87448a8f20a42a347d19046151a3e7c8210a8d1f1640f85468e6b20742a3436f8fa20dba390c7cf06dd0d263e28348800f1c8400347258e6a001a21dc725000d05060a78140816b055405a4143829e050a12bc43b04ad1c6638c8eb48e3b1c74643471b8e363ac2550c15d1d791f4e0ad8c428ce70c7c339478582aa1e12399c717154104be0ac812e8e3f1c6c39940c182ba030205fc15d017d02f60ae80bc82570564095412982b204a20a4c1570291186e38f861a8c331c7c30c46178e3e185a07dc15b01f51b9e38d86e68d1f1c74347470d8e321c32346c71d0d191a2e38e868a8d131c7434446878e3a1a1a0a5c15702951c2e38c870a8e131c6438447078e321c1a382c7190e091b9638d86e48dc71c6c37146e18e361b821dbc15d076d1f36280832680f30cac03c419d833a0dbc3e6879b909a1e6a0a2c36f0a8e05143e947c98f920dba853c36f0faa1f4a850c575084a0e92761c0b900fd001623d84c91d860014849c3c520db1df422e4ec388f6132484c42458ad6159c7c4423f847e0dd4122487380aa3b0a3d9c8730f651e6601387988fdb08ac0524761804241b2350c6a10ec21fb2848c59903da072a396c72d000d4206115818ea0ff133422d475190361d4283cc481073141d6266845c95a309ec2b2490b95a2022c48547298e52001a7f6c67b0ca1210e418884290bb20c442e486190c21a82417c3990bb61f6c420882e9fcf42041e24fe58996426a7f1c04f21213f7e02e84cf07891cc600387310f2d3bee0138efa9f6307440de4fad80be429a7d4c47d1f4700947c94fa18d42437422e4f9789023e4a3d3c7a70d421f1c4304f9387321f6600387d910b21c92318c8590c61177637585dc905b21644164efba14605fa3fcc05f0ff13bc60d2816c923f430c0de48ef91de247c04888b691ef3b1c45e809111ed3b1e045808d15813b0e09a801d0e9f025c003907f0e9d3afe0a880c7059e03ca31ac03704a201a45a246118c6a159212bc71704ae163c3084ebd84ca02f275cd07310653ad6293870c8373416c0dc43b788a609b405f43b5876a155c1db4eb1865e1b92754c44909fa1572307c7170c1d04c60ac81308ce707043394e2f86361b3a716c38306e615f42ba82429be710dc1f14aa98a8e2aa40a143ad893e0eb2661c49d01b203ba093c151062e01a409347558a8e1d540774c43895e03ea3ccc79902f90b4611581cc833f0b440cf477f818e13cc3bf4757904e1d5a3c2c259087e02ca091c4f906361b44091886d104e1e1253ac61f0ac91e363c68a9d14ea042450b478d99862ba40808c428e831d043c64cc7a1ca1842661c10501fe2c0a65ec2f1037922c665e88b100e223a265ec06b00da28ea39dc73b101a11b23cec8390f391dfe0a9877e8ed721343b54cbb8f9a0dba056c0ad06dd2d160a980f3016e2c763b5884d0ea51ef643987bc8edf209c3b74a398c5e28e2554c78710391d563b5884d10411cf639e87548f0f21cc3c3496f92de20323bfc0f30efe049a41fc859107d2a960d2816e8eb31d043ac478182a21e02551c28d0e9a1da23bfc77f10ce1da241bc73d106d2a8612c843f0c2128e618a86d093970c6c27c86810da22124432c86710c925be42688688ee31d043b8496b82d206b2302c30704f9180e302855f0c05257e02c83c092b3188c83c495788ba2016003880510621cb24aac5730bf9254e2ba83a490e31e8440147998f3242841cb484b8992116a097c501025d2096412830f061628e2412ca2f063229ca07cc0f9024d1d0e2a3874308d91f2e2a387cb0de5202e2a390bd0f971c3c40e4327864e04b23dcc25d030206ba3d5c1db21d91dce438887310c51d7e190812d82b204b239cc15906420d2c1c64727811a022c4aa46778c421592339c25b040518c63ec83968c3b1c7c30e45b3997a32ec1c6450792c202244d140318062002c74f446b8f960dba233c60b0bb50f7e07089c083b71ee41b7414782ae051a0dbc6730ac219da0a2c741105103f639d884a81f3151c3bf8867103d038e5a28345163902b63e580ab90ce1eaa018c031005a00bc05580ad02aa0214005800d0006000409a81b701c60dcc1bd8385139603e4499895105ba))) (q (ReplayFast.packedGroup 6 0x462e2cc81e506fa05c4194918aa35b0c740b851ab89921172717c52f1c5d46a60d38188a34f15f40c751a581d600f2849c4c92125466e115859f0aee466c16851a388f63ac28d0c1cd063e0722754c4ab1d510bf617e81caa33f07b403f519d8b4a15f40e6919b831607241a582d7229d1e3e0e6914f0391025e20283c50f1e025a8ccc5310a66181a8cbc5a50395453e131831f071933ce0c581890abe31be1a581cc924f3344637890b82ba056c0d2804291eb05740ab83978456026a0c3c80908b1023e02b87248067057449381571176024447a919501ae242c0478135002a0e141bb82bf0302061c8a783a5006600ec39287e1072e33ca8cac15d02ae056c4ee8895011625928c9c5c90b960ca428486e2a32311142f682610c35463e2be83a0a31b157c8c5c5cd0b92112e225861aa31308b40e651878a5a051a8c2c0e907321d943f0466f8ae61be43375183869e14a40a450e5a0b2417c01390e50c9a05f28c0c29704f945fe05c8ec300fa0cae195812ca2fb03048bdc25f039145e62d083d084a716c4129512b895a1a322a2c53d0a86151434a833b225545de172868e859b0b34317867c84a7094c30651758a560d5a051c0a30a5a45ce1aa814886af0d5c33687088faf12ec17387d6a2e309b4060516f8c460a5413e516d897603ea8b5c6770dcd45a625d868e943725d459a80c7143518de31b83290aca166c372510b83920d340e5437986f2442a36bc3790dad3aa61bc8ea88e730de439c455d86f215721c6c3790719459e0108394a2cb12f41fc83d2a2c70f541fc83cea2c345345804be3820229ca5f0cbe117c61a4c5ef515f88360f4a8aec1d71d7d1f2e29083470f95456e1a386f4a2b3283406b89469277280406c893aa2af18944d44ab98e1e1bd255ac9fb1572041455a5155811602241c0485b817201122dbc85b0f4206f42db869ea2a70bc40df5151861e05123ccc48105561e628a7cab116d2022c466514d988203fc54d4fad899e0bc47d6514b81fa1f3a8a4c0570129451e0998209014945163758fa0a1eb084c41750b38ea2025a835d0f5012d3ad656f8acb01be256a574c69315d1354e01b8b4492bf100c010906b12bd352602e8eb499ff079c0b6495982d207fa35bc19502f50de61bc8d488717017c859438180be0e021c3c5930ac90e0635b83c086f315a41c5838707020de42b58d5312b233fa8a1c135012d450620d91068f4f1e9c0df513f8432007c0bd513d8b32159289dc59903da072289cc8650f8941de83b87a4a26f017c1e051358e1e42f2899c07707e537ce2648df28e8f1d1c3f050638f42418a898c83710f144be0d2818aa25b165433b51078b2e0fb41e747fb8ff621e275fc051037538be2fd870c9b430b6c346436982aa1f443e7873d0ed602d41b480f2994b08fc120825d0319010602082e30fad20fe6518ca50ab91fae00c80231b3d176612f80c08b5b00640118da0832f09c40b54179832e017c2b381791f7e3d6c2d68eb1108238bc2008801100616d47f9883f0f4206ec2be910704123afa2d6c567225905e688e8567032e41e402f82131eb6132c3f583c30b5a16d40dd879f0f4a444c82c882d100e06442ec845d0c9e05e23f5c7eb211e1174896c47f1e45338e6718ce1071944ae366886508d544a685581bca24f045c03a874b0e51449604680b4a183005c86050d9839e4362891ca39037944861318202a2371cb43bb810ea2330524052510b864a096c1c650c58aea0e820cbd111221644648628197223a159c013847b20f2444c0c8817b0f2e201c88d511fa15606ea88cd119223b15b42b3901ca23721047ad51199396159c7f951178896187288ac3db1c1d43162d490c51885210e4218794a2270a5c0b746ff81fa1a020cbc6ff032e44462b3900c87530a7c0be420b804605f20cbc2090b52017c8628c430422082c2b38d471a863fcc73a847b004e3d6c265909b1c5e21041fc83ff07b616d440088031c36417c82c87a120d243940de8dc905d60ea40cb50ef88fe0aac877510f888a0e82864c019219144361a281db83b61bd237fc6ff2215442616e81ae8dff16a4862857518860844104910b0c9244242cd842507420e9430384ab0dfe123a885c567203544262b38e748d6f1adc3f7510787f2175c1d284770ca54416200877ea20736b40058ea6a2030b6c34550ff841205fa87ec0131d6537ce6f9845ca1f7005c005872ca1f30f143be845aa1ef119422c4eb189963ac287ac7510f4943ce4028458a1e3159c7c350ef804603a2875c2ab004605fa35bd0ad03751ad616981448ac71adc2b186b4a0bb08540dd48278f160dba1ecc3f9026602921ebc843104d0aa6108801f02fd0a8e82e81ba832f00641ec83d7054605fc0be820f032e0512151c2a905460512872c027072d438e314859b0e55437610881baa1b70eac1cb50d9832205b2862c5672189435e14f819103194316862901aa1a703ac005801701ce42dc39650d18fde0f02864c00b0e494316862856d203943162cd85770ced1b5e310859b0d761ae438086d70719430e286832f0261430600590a8a17f00941cb50798ace41e2782c47b08fe3c1285dccfb028941e62b78f869d7f0a7c0c74ebd88ee0fe41d24eb589960e841d183f908ee3ac61e2877d108138be26588411be71df483d4cc3846e062a643c209031d) (q (ReplayFast.packedGroup 6 0x2f8c41e854f06ee1c2c2e887090c92256c1b24a7182ae0564572810114e12f8e0ab815917c5256e0ae8159127a04041a188a7147e10fc2f58a6e927b05740ab88b5087e10d457185e915b520f60ab815902b624f4080895a86cb0d8c1b08365098e13040ab814d02b2156c1c484a706ce214441d861d0cfa1afc3068ae3020229ba177c6910a9e0ddc076870b0ba21c24324855506fe1b940ae8157029a156c1c4815b0c3a3bec1778ae1122231044e68c3f187a1c4c18d82d3094e096421f883d0eb21dc4853813b026e35863c2811701dd0bbe0ae8157029a0bb4177884d01fe2bfc58088bd1ac22bf277dc15d029a05640ad8a6d15362a644578949152e0bb41778d618e260b4c2538259087e429c41ec853107a19f435f860c9a432a6407f8afe92cf03fc27c8b00909b055c0ac815b12ce03fc4a448278e2a0b4c253914b0cfd03b62aa837f0d221b940ae815702b2156c1c4878d2486490448880ed104e09645f0482782b229b42aa837f0d221b9462084f90636055c5708521068e1c440a6855b0712209c853887d217a19244268be18c3a30f2426c14d02b627340ae89110ab20e1421f8145094e1a3461f482782ae2b84290834702b627340ae89110e2215641c2814d058e0b4c1658c21187e300c0ce8c3d087e1a3491986490cc630e485e8c3b093221320cec55b07121872076c55506fe1a44372815702b21e34921924114da310427c831b15c214841a3815b139a057448887110a9e05342ad83890ba2186461e85d504b210fc2e98be1186e209c0ce84270856021469087d10e6a051439e8787016a03b40a14d21893a129461d839b1855209e0ad89cd02ba24440ab8ae1029a0e241bb823d048202144138c2103022d3401a82cf195f02d439e8720833b15541bf86910dca490c920855b0712174430c8c3d0ba6057448882590baa1bac0ab8ae102b229b462084f9063614841a3815b139a1c440a68377195e18ac690824302e606745a681811842035c16387c90f7a0ac20cec259006a0b3c853819d10de182c3684d218ba20574488855b0712186461e825902b229b418d815b139a055c570814d010a482c6904caf8aaa0dfc34886e52486490461b815d1222156c1c48619187a09640ab8ae102b229b4620831b0a420d1c0ad89cd0e22153c0a68caf085a0214690c22b104e16ac6b08d211df60364672482781ae0b1c4138142995f106c92286bf195e04d46725245996604d4674524382ae056434c869522c149060ab81590d262f8e5f18ae6a47f166c2bb90cea47b11ec87b523b86b617dc121857b0e19437612d8206917722ec7474d1d9a3a3e32195c501065534762328ea69903015c86e4c739a3a32040ca8c729a3b064c0cd8d1ca47308ac0c55237842a176a250c4a10c5a19f291ac5a5079d48ce170863d0d1d48c613280c0a18b167c11981cc92a7254c75490c4a45f016c392522d804e1c92758c05d1d6148ae1d18443074941ae83581be902f41d42668816a453165431086d30d71489e2f284450c3548963f783c4a4470a5c3118646a44308bc110838ca43f152c2a683bb073d48762af83cf0bf2073290dc6210b461b4c35c86b313520d6c2fb8718a4330acc148827c907f15542a7883f09b5485e2ad855507e247fa41fc83f078e47fc648804f19e1484e1d38c68a3fb11fc8a249558df2255241fd2111a8a47f441f804d192147f68fe815d02b2441c86a8244a3fb484c883921700ae47f290bccad0ace32ba909d213191e015c641521588f611f4675521380a20134650521182ba055c04e4aab92f20364555520f8ab2156c0ad920d87660112905c15d02ae482620d809ca40f0e9c0225205a1aa33f42b78d4aa40705740ac807aa403480402f8059194148066958057195120fe2ac854f0ab6155441f51ff82ba056403e51fd9a62159c6974d6f9ade159c6b651fb8ed632ea0a0c521068e05028fcc31b0d9947de0cc8d0498d305740ad8191006a012c63451f587f202728f9c2d90319472e22391ca85bb0b7416a818ca35b157c0d5838d1d3b07948d681ca917738c409a8e9c840b22ec06b8894840308041be8204a3e300842018f92a3df012402184ab08a215728f6c259087e183a8f5c2d3094e03c424acb1d0169124624a854b092147a604483430285479e21c84ef0f9d1ee616b87b8a3cb0b4c33e44878cf219c4243868ea3c709d40b841f183ee07c41c641ef83de07d41c651e18afa08d404d8355031d46de20d83cea21f46dc887861aa3bf15f48c783a509560eea8eec261232246dc8c74cc38aee330a8edc57b1a1947662ce8421079d475e23e8458a3ab143409650b3a16620ca8e9d18f074a12ac24751d18dc21b9c2a484ff0e1a1aea0a5c35d0a66052a8e7c4ff0dc94736114838c99ff079c0e481cb221633fa8e5c25f013202f2357c5270d5e1c228e4c5a506b60d440e64c6f8b4a0d4c6374e2f86b638ba8e3c5630d76188437345fd8bfa181c8e2c2610c3946fe2d283cf05420e841d28ea98a463aa28dcc1e90b9933fe0f38cff237246fc0b850f9899243e28e0d1390d9946f60e581c902da05c48de831d238146fe18e91bea387167c0e451c1869a46fe12e838ca37b05c416e816ca37706ac0b751b983ce33fc16e8170a36f113c30d51b5834a46ba8d9c577046e063a8d8c341028946be0b6832502dd) (ReplayFast.packedGroup 6 0xd86076846f06ca067c0ae8911016206741b0843f187911be0ab8ae102b20d1c19f878d0d8e30821b2c15901da29b40ab8ae106fe1554189831b180620548a6436182b627340ac8a6d02ae2b842ac814d06de11ac3b7886522ee0bcc61c84f30946031c0a2813901dd0bce3158639229a13e4366419f82ba244412c819d187903b6058815d02ae05340ac884d01da03fc18688bd033e14dc2a1853d094612742538af915f62bfc10382550f1a0bcc1b0846f214d0d862ac8157059e0b2c5598ac90c7a45da179c559070a055c43e886f0de61924345862b0c720d9212ac559070a196c346420782ae056419a833b15a61b1c3c6419f82ae03b407f815d117a0c3442680b1070a05340ac837f05e62acc01a8255059e0d843c6853915fa1c5c21f85ed066a2b4c3638aff0b1a081c5a280b7018a1d4c56480fd0f361a040cf862b02be0a72103c2cf04aa00d40ab815906fe0e240308069022e2ad407982070eda057c3ce819e8bdb0b3c12a803506de12143ab867e8a7305740ab88bd029a156c1c486190bd2147457a80a1158210d4763833718be32ba1b0c84d059e05740ab80ff117a095401a830d029a156c1c4871106761214853836f022e21f43ab80b70a7210fc37a8afd0ba21862179c15701da03fc0ae88bd109a02c40a6815906fe15542f682f306c20b1c16982cb15a62bfc564819d15fa10fc363878d102619243318afb0a361bcc43d836712ce205631d86e6902715641c2868c8d8f15641c2865d0d190bce07680ff02ae02c40ac82f3066e0cd419d8ac115a61e340c0851d15fa128458086c50be21b1c378c54f06ee1c2431486b88d8f1be42d5c5ab1af51b162a7838906ee1b12250c54f06fe15541bb86e50dce1a8c250870d0cd619da362c70d0e1608f4312862f8b461ae228ec55b071217ac30c42f381da03fc0ae8157117a0bcc237c2590a390bce07680ff0bda055c18680b10ab20534853886f08de2b241798aff22ee18ac31d896706cb1b3458042f381da03fc0ab814d0bda0c340ce8afd0f921cdc853886f10a60dfc2aa82f30dce18ac1b2446f829a03b407f85ed061a32ec3b5884d018a11bc07942f381da0c3407f80b102ae05641bf838912ce2c043f286cd0c5e16c45648ab502d207fc0d982f28cff045c05b45ed82ae1c5c28ec19d15f911be076815701fe21340ae88bd006e2bb401485590ab60eea146c06107ed03b6426838502ba055c0a6815906fe15541c48a0f115e0ce40768a9b0dce18ac237863b0c72295c5498309059603242518c61090a28a40ce8a9704b232ec3b58d0f01e60a34014815f0361121601a825523f603ca237c55506fe05640768a9b0dca1b9c310862b02ae283c19c815d115e21342ad838915320b4c253861d152e096421f84850d4611bc1858309146e295c2b2851d145200d42c68681109e0a5c39e820700c202da28ec38506fe0e240b481ff035a060c0e6446f82b205744578259094e0b4c38a862b029a11ba250c5f70ced12160ac815d115e0e242ad80ed1536213454c82d3094e187454b82590e2a15541bf86e50dce18843158157141e0ce40a686bb0b46166c17782eb08df429c42983658b021a02177cd331a5e182c69840ed82ae05645078339109a0c3c0768a990d7a0b4c25382ef0ac61c4c0ac815d115e153c0a6855b07120ddc30e8a9704b210fc853885306ca19fc87386490ba21c321b2c1590712156c30e8581152d0bbe389815902ba22bc0ab8a0f0162153c0a6855b07120ddc6bd82ef0e121e3429083650c3a2a5c12c860b03b50d960ab8159141e1484389815d115e05341b28a9704b210fc853814510a61b1c340436582ae056450785210e260574457814d0ab60e2430c85d10dea21dc43d887d01fa429c340824d0d8e291c1b385ed086a2a32177c6490e2605640ae88af0ab205342ad85550712187454b8259214e214c33e84a10c5611bc54940ed861e1c4c35e815702b2283c19c815d115e21340588559070a05342ad838901da158c3c68d7b0c3a1a343478d79152e1924315860b04b21bc443a887d10ca429c36682cb09e2295c31e8a9281db1af42ac854f070a0ddc076870d0e121a2c2cd86210d7103b6187871302ae0564507833902ba22bc42680b1029a156c1c486490cba297c06b82c719da1be430c8a9704b21f243de82ae8163153c0ac83770d2203b4384870b0ae60bbc32a865d0cb602c41b282f1109a147407f8a9514be0384242451d82ae2b4c57d80df090b1bdc66a436582ae056c2aa837f0d221b940ae814d02b2156c1c48ae11222310453689cd1876308438984f90636127428e82c7067e187461e8259087e0512058c6910a9e0ddc38486490e1615541bf86e502ae05340ad84c1099a131c1b2883d17c61c4c0588101127a3ad456f849d0f9e204c24240b18e26055c0ae814d02b2280c4538a5b14d6035c163833f093a12146728815219a1b143b887c90e6a02c4078436582ae056457242ef81da15541bf86910dca055c0ac82ef06ca2b9608481050d2e28521b2c6910a9e0ddc38486490e1605740ac8a7106ca2b9449e8101114e10fc21a8a6f0bd2299a572c83d094e0b4c2aa837f0d221b945f18713098e13040ae814d02b2156c1c4836710a2187433e86c3028a256c08088a704b229ba4adc15d02ae22d412c8ae286cb15541bf86910dca)))) (q (q (ReplayFast.packedGroup 6 0x4740ac80ed005604240ae8157020a22740ce8a1104b21c5c0ad8933016205342ad838906ee27fc18482cb027a1e348e3833b0b42168c1b790a70eae21f437a85d513fa0904042878500c20fd41018a0700da2ad209ec55506fe1b9431086a30ac90476076802b021205640ab81050a9e0ddc2888515098a130c506878d033e0564076802b020a04240ab8513141214543c6837f0aaa17d408e830f061228544ff86370dcd047601580ed021204140ab81590a2a1e342898a090bf627f419b85f50ba2056c4998511141a095450982d30a6e057444e819d142210fc12c8717021602c42ac814d0ab6439c1b7858b0eae1dbc502839b07720cfc01491751ace02dc079818f0726003c692922d0fc100ae0ae81570ab60e2401588b5027e0674076883d023a29c4253814d02ae05640158a0309da04f4179878d0a2a0d9c41d885105a6057445a8ae306c21a042b6873286c3055c01580ed023a29c42c08ae285e703b441e811d14e2055c0ac802b140613b42a7814d0ab60e241bb82f306c218643868ae30c92160441343618ab60e2430e81570056174409e80ed107a047453884a702b2280c276814d05e60d9c41d8ae312b6160430742f381da047453881570056153c1bb8511098a130c2898adf15b605dc57182f30bde17d41b0833f0e120d8e3328564867f1be419f436182ae0e6c20c8ad70b1635b219fc5590a9e122a179c54f06ee067e386870b0cd219946b485a10ac905de2ad83890bd2186208ec13d02ae00ac076815902ee067c08e85110a2a2b7c12a878c827b055c015855b07121c5c09e419f82ae00ac0ac8a0301da20f42ac83850946127456e8adf04aa1e340ce895b033e1a3434792330cc618e45628acb17c60c5406282cb068220820cfc15702ba22d40ac8a030ab61554030806b07ee2b620bbc15702ba22d42ad8389027f10fc09e411d81da055c0ac802b140613b40a683670f8a21b439f811c827b1874571411d81da055c0ac802b140613b441e80b10ab20e1408e862b0d1d04760ab815914060dfc2aa91f915ce1b9c31c8add018e11b2015c0ed107a05740ab814d02b20dfc2aa81010a2e229c08e878d0e220674537843f00561b9437391c70c56168409e8a710c7218ec5348a4d09ce128c06487c519961cfc2658468827b05640768101033a29bc28b8157023a1e34388815d114e10fc2aa837f00561b9c31586e5238e168441e82d3094e16040a68d6d0d0212fc8a5402b805605640768101033a29bc08e80b10ac604de6bd8d7d0c1635e2015c15d02b203b408088a7033a29bc21f8157023a1e34388802b0a2e20f40588559070a05341bf85550ba21bd443d813b0dca2f8c2758367094e29c409b868e82770dfc2aa859b238d04de315887510ca21ec0a6815909d61b341b383150946293431e8a68823b056407681010ab60e2408e861d14dd0476015815901da040441e80b10ab20e1408e813b026e29c43638a5b01ae33b437c868c826f17440ae81590202229c51f8089087e096438b81070a2e20f40a684a7026e0d9c39a85470f6a20ec3c38759043a183c8f480b50b1a035c06a820b005a1cc209bc1590ab205740ab837f0ab615542758a730dca1a8c09b85750bea0284656858b0766298a09dc0ed0202056408e8a3f02ba229c28b883d0a9e0dfc2aa83770e1a1c2c09d86490c4a29c4253813d09d629cc37386a30c5604dc8f286690cd6211c5358a5b0f0e03848f4411d805603b428b8101107a153c0ac837f0aaa0e241bb811d0e1a1c2c3248625027629c4253813d09d629cc37386a30c5604dc8f28669247619ac4238a6b010a296c3c380e1028504f6076883d094e0b4c0ae81590202229c21f82590e2e00ac28b814d06fe15541c48827028a0d9c2c68851143a19f431586e717c61ae441283150b462564526413b86ee0564080883d070a0dfc1c486c714b6035c6728ce70c16338a08ec15d02b20404453843f0e2e145c41e814d0ba217c42fb85fb14ce022c09b811d14e21b1c12a8a5b14d6035c24e8aa8823b129c08e413782b20dfc2aa84eb09ce29cc53486110dcd04760ae8159114e10fc12c87170ab205342ad83670e6a151c41d90cb0eb2183c20680b50b160e3c01483b914c500ae0ae815901da04044538107107a02c40ab8363068e04ec09b8343067e1e3451f8a5b0a3a1b1c5378a71087e47ac0158035005a42a450e8797094206040bb86c51a4a17c437c86f081db03b42ad8389023a2f8209cc52122b504760ad80ed139a067c61f84a705a60bcc0ac8a6d02ba24440ab8ae1070a05341c48259087e04e408f8313062e046408e8c0317662d1401480351bda2d3209cc15b139a0574488815715c204ec09b8343067e47ac5ef8c21005200d43dc8b4c823f04e421f8259028a0dbc08d811f0eae1dbc3c2813501dd04e612c813f027a04e41b787570ede35820cfc2f301da056c4e6815902ba24440ab8ae1016215641b2819f059e0b1c1658b4d1842300c0ce86c7187a1e3421f852122ee056c4e6815914da055c570814d0c5618f431d8c39229a13cc25191c085e703b40ab8ae1016205641bf855b0aaa0e2438b87110e26319c61e878d229a1a8c30c85e322d5067e076846f06ca067c0ad89cd02b229b40ae891102ae2b840588559070a05341b7846b0ede21941b08b4d006a207c61c82f30d1d) (q (ReplayFast.packedGroup 6 0xa2c50a830f0d960bae431870f0de61924346428b82ae056c0ac89330c7218ec50589ff0192333a103c559070a1a34678839b079211bc38b884d00560e4c914862b02ba055c0a6815905d603fc18688bd040e0964261878d090a490c31c863b15f22b2406382cb051512160ab815919e200ac91480ff09861e34103830d0c92213431585a9029a121425089670da2218c437870f214e1bcc163851b15a6198c57d448582ae18e457c80c7199d0bae1c9864919e20e6c1e4846f0e2e213401592290b520e140ae815702b20dfc1c48377115e283c261825906721e3429084851af21bcc2b5887510fa342443284bf06160bac51b81e91a6d12fe315814d02b21b2c8538a9b059618ec52b448582ae0564678802b2452130c3c68a0f06722134315814d05da490c31c863b1526295c16580c9051711ac3a6828a879300ac1e4839288df055c0ac8a9701fe2bf21cdc02b07260e6c61e83c9897e204a1cdc559070a1a340ae8911087e0f240ab8ae102b233c401583932452130c3c6852108de16a4324861f05de12142c28583169a30ac262855f0b2e16641cd90bd2262094a1cdc15702b233c43c6854f0ab60e241bb85d50ba62f7c61b823d084e06041cd8678898b30ac1c9861f0ab2156c2b2857907651216678802b07120ddc6ba85d517be14742b2857b090a08f21e4c15702b233c401583932452130c3c683c90ad6204c30f84c5097e0bbc2b28c3d0a3b165c2cc851c897f156c1c4861f05de186a1e4c15702b233c401583932452130c3c684bf079114766bc8d751ada34bc2ea85d31f5913161c4855b072600ac30f82ef0c3630f40ad89cd02ae2b841c2857b0cbe06b461d8b4d01b2161467044c38a9e0ddc38587090cb2164c53a44bf82b229b41c2837f07120ddc31c863b1872300c06785b287930e142ac84a10d1a0e4c315815914da13e401585a906361b44431870f10de055c570852118c633c4237815d1222056c4e68385029a156c1c48649217a34142e8861b187a09642c285d5214e2d345ef82c7035a06041e443f599e20fd461f44a199e2055c0ac9160890b07a40e541c783d2071a1fac15702b234821e4ccf102ae05646108acb0202296a1c9cd4f0ad235121b2c57b0ac90d860ae815911ce01ac51b433f82ba055c57a892901122fba19ac01d1fcd0bce2b98a7485df15cc1c342cd884211e2129c2590c1907fe2dd8564833b096421f8830827f129c35a413d8dd6194a09dc597026f0fb41e8411d859e1212085d06d078503b62028215070102c605886970d2a2c0a058cae915c100ae0158cf0805b1874508402b8ab20e140ae8157029a05641bf855502b602c4076802b02120414499889d033a284438b843f023a04dc2e8802d0f1a04ec19d86e50dea285443a870f09d60c3c43287350d9a129c315868f142500b609b85d1023a0564076802b021205740ab8105113a0674508843f0e2e042c0a6837f0aaa067c016813d23da20ec1b384eb09ce285450586e50dce1a8c308413d81da00ac0848105033e04dc08e815902ba055c44e819d142210fc12c871702b624cc0588559070a05341bf8555071204f432486f90dca35ec50a84eb061e16c43e287cf06ce2ad443280fd0d9a18ac3478a1305a61634166836f13f227fc19a816914020aec0d6413d82b2055c2ac83850d1a16045094075805a067c2e8815902ba055c44e843f04b21c5c0ad8933029a0dfc2aa87cf0fa21dac39e883701e602d405b860d001e0074394874b00ea285437386370c2227fc0648a0a80eb094c2d78074805b05640ae8157113a10fc12c815b126615641c285750aee15cc2fb85f50d1a27f40508a091426023465a8ca7195a327c2c5858d004e43943cc843b005a47aa09bc15702b203b40158109020a0674508815b1266153c1bb813d026e1c34334866b141a280406f8ce719ca182c6704137827a157c0ac80ed005604240ab8105033a2844058837f0aaa471c09b413d823a0564076802b021205740ab8105113a0674508843f04b21c5c0ad8933016215641c2837f0ab6155409e86e7142a13ac187813f0f1a158c19d8d7b1afa16bc2e98a07141207fc24e84a7141a284c345865707e20f242b241ff82ae056c0ac89330ab2053439a81450e1e0b1c16986f31402284c3249100827f0564076802b0212055c082813f13fe15541bf86e7142a0c3c275811d02ba22740ce8a11087e096438b815b126602c42a7814d0ab60e241bb870d0e16067c31286b90f8a1f442d085a310ca1cf436785af0b62281c55a83f503fe01840b480b7006a27e209fc02b02ae03b4084810502b215541bf86e7142a0c3c275811d02ba22740ce8a11087e096438b815b1266153c0a68377059604fc3868649033e1f3c0a280fd066a0b3450086c71425067e0ac815702b624cc24e84a7141a0954509413f81da00ac084815702b204142aa837f0dce28540ce8a110162158c2d5413d823a0564076802b021205740ab8105113a0674508843f04b21c5c0ad893301620534315813d142a13ac18786cd10da0d9c251849d094e282c5068a130c7a09544ff878d0596151209ec11d02b203b4015810902ba055c082889d033a284421f82590e2e056c499814d06fe15543728621027a18ec31f8a13141615944d482d3094e139c35183670f1a0cec1b782eb05dd04f62aa837f0dca) (ReplayFast.packedGroup 6 0x15e41d240ff82ae0564507802b01fa05dc50880ff0ba217bc2fa8565023f1c5c0ab815901fa040450a84eb033e056c499815d113a153c0a683770d561c2430f86650cce2834500851101be33a40ce86bf19d904061bf85550d4a1b9207fc15902ba055c44e802b141e03f40bb8a11087e056c499854f029a0ddc385870d0d561ab43528649142a13ac2b286590cd219ac5098a0d1402144406f8ce7104e182c67240fd82ae05640ae889d01fe10fc21a8a1101fa282207fc15702b2047c50a84eb0e2616a40cf815d113a153c0a6837701fe17442c981010bd228440ce8511141a04842fa87090d561592090c5930ae60d8a080c0ff0ba2055c0ac811f142a13ac38985a9033e057444e814d1412144c080819d1421047e352811e820305640ab8a090b26056c499815d113a153c0a683770bd6178c4fe80a1049a023462f85650d561c2408f8137196e199c32a8a1519661b0c3608a0114260cf409f40ff8b52067c0ab81590a9e05341bb870b0d221a9450a871309d6048450485130fa20d9c41b886d0d9e040418c83150c5627ec4ff815702b2153c1bb870b0e1a1aac2ca85a90ab60e2430d8a1101fe19a42b2412182ae05642a783770e161a9450a84eb0e261aac2ca819f029a094441d83670a220484506425182ae05642a783770e161a9450a84eb0e261aac348870d0b52067c0a68251141a14441b3886d0d9e040418c83150c5627ec4ff80ff01fa284207fc15902ba055c44e8559070a0e243478a1301fe27e40b4826f035a15ec33a42518b2a04862b2854f06ee17d4334870c823f0dfc2aa81370dc50466079846d0e7e1da207fc58d0e6503f62ad83890bd2186a058c62510bd02be27c86d0805733c4015815d02ae05340ac815b072618ac91480af01620fd438a828b01fe2b844e68911026e129c3c6852101fa0c5c189812102320c6c5d98c03188218fc2e28c3918661cec8f340fd8162055c07f8ae102b233c40158393245204dc3c68347015e0fd40ad89cd05a6129c0ae891105161c5431585a9029a047c5d9825100d232ec39080fd0f5e1a042b581de823f02c407f814d19e2055c570815d12220a2c0ad89cd015e0fd438a82d302b200ac1c99229026e1e341a384a7023e30f4290862b0b5217042e184a1186613e43688439227103fe14580af01620fd438a802b072648a43158cf10b5205740ab814d02b2156c1c4884d01fe0c3416988bd026e1e3419d82eb08de0bb4250924312ce47e4431886f0c361c3c85385d1049a1bd4560851f23222bd2176ccf10162053401585a9015e0fd4145830d109a0b4c0ae815701fe22f40ac8393245204dc3c6833b05d611bc38a85bf0b822bc455a808300d6094464c872105e21ebc0ee42eb8e2a160412c843f198d0a2e05780b107ea1c540158393245218ac678815d02ae05340ac815b14da22bc4a48a0f094e0b4c09b878d0a420a2c185830f061228dc54d8a570b8a170431f8a8708de2a4c8f385810dfd0a2e145815702b202c45078cf100560e4c91481370f1a14845368339015e0fd40ad894905a6129c0ae88af0e2a18ac2d4814d05da094412c82eb146e11bc25085c30d962a1c432843909ea1f12176c715029a156c1c48cbb0f9203f438786810dea16042e8839a8517055c0ac8cf100560e4c91480b1026e1e345368a0f067202bc1fa815b12920b4c25387150c5605342ad838905da490c311828b05d632ec07e86810b020e6e30d846e85d705640ae88af14da33c4015825104b228dc2e0846e851700ac2c980b102b202bc1fa85590ab6159417785750516161c1d98a7c851733c4058815902ae00ac1c99229026e1e3405783f50ab2153c6bb864b09162a5209bc54f06ee0a2a058c02b072648a4678854f02ae05641bb80b1026e1a643c6828b8e161c24103c61f05dd02c60158393245202c46ac410189d61b22058c15702b202c4501851702ba229c678883d015e29c42538715005616a40a684cf0982040453284390f8a1fcc1ee410199e213040ab81590162280c28b815d114e20f40578a71094e1c541c9862b005616a40a68101109221444328367087e29bc2df85c317c620943684101816233c441e80af14e20b4c253802b072648a4315854f02ae05641bb867d0d0219242c0870914de1e342df9240816333c441e80af14e2129c38a802b0b5205740ab814d020213b445a80b117c604dc26784c7040e2b642df8ae30b0210fc4148732840f10e403587c50fe60f8209bc02b072648a46ac40b182ae05746788101116a13b441e80af14e20b4c253871500560e4c914862b0b52153c0a681590ab60e241bb831b0da2208c431886910da160438780fd15c619f430d86490ba21c243c680b10a2a1bd41b38345086a2aec8c88ada815f00ac1c9922919e2055c0ac82070516130c3c680af24823562057c15702b233c40159229051604dc08084c30f1a1454388815d116a13b441e862b029a18e431d8add158a128c06382cb015d04de678828b107a00ac914862b0b5205740ab814d02b2229c50184c30a2e1e3438882eb0c7218ec5348a4d09ce128c16580c9015f333c26784cd199611a42cb8137101e1cfc64287710f8a02bc07942eb82ae056450183470a2e15641c28be3248213ac17586c8851700ac914862b19e216a42ac838502ae0564082810909861e3434c85150676))) (q (q (ReplayFast.packedGroup 6 0x14ee314853a8fcb133c1e141378c8a04dc32147d58c8a190c36a847083d707ac0e247cd8b4221523e5c62913511eee8da912f034a3bc40c6816f04b60d4c16e838c8f6b0aac0be479d8b3e33fa3cdc0172349079e0f392028f330a6c0b8479385c244aa2c5c5a10b1505de13c91e303ca05da282c59d0a091af635e92228f1b016c82b802321551e1e2bc91568847065400f84228b1b007c2c6467588ee41d2190c05d004604d4202846682530c8409443a387460b4c33a46d7839e1b5a3c2c21510e51d8605c850a88471cc489f4415884610542ae44898912108c1d247538a5a027233ec4cb10121fbc4208477074a0fe4838466580a238122c6d0a90cf9119e10c84668b17162c26c84d70b19119e85984668147428421282372366330c3a9866501451d4e8508425046e46cc66180a30e9b00fc1d0473f8eee044a39dc8071089162e1e9858b07a11c6e905871a8e6b106c90591be8e670f4c39983ce8c6b108431a408f803a023a399c3c7231e3aa4176471ba36e106c8c7822305d91c562a8855707e245fa289c05d0a25116e232845a8dff0174201864d24491bc620187608daf0f5476146d187f20292367c47d10811b3620188728a3b14743c9814b0d7511a640684688d8f1b0470446c58a620522361c80923ad1b06008800f1d4d1afe2d8909523ad1ad60078eba8d5f37f40078e908d5738940078ed88d47099c30e469d88ca475a34bc465210d1a2e7c2868180263b3225acf4300263a7a258c4b1096a216a268c02109a20e52307c60f07a519fe203821910e5129e0128407042a04d4253467d8f4a3202337c215080e20ba336c021004e397a334c02100aa42a2333c18f05ae062a31ac63507a51996134862c8cb742e487746578172010a326c0210c99195684e84588c9b0154392464b856a063a31fc7e11012131231ec47d212e16c231bc191008518d6862823323060292316c18b031e0b5c0d845c3804a170a0e5c305039504fe09f80468c3303ec0214611803600946d2460f817216cc294809c8c030aec84045e9804617a22f8c00d0026366a2f7c2bb0ce917b66d3805b1b7d17ae23e8025073117a6109911e8b8711f484e91d68243048418285b9073648822d9c0b920d202741acc3590291115e26584c71012115a2d8c47d217d12e6116818e81f703dc07d84b9008d12a625484708b5f15242a8848c8a1701ec03f850b025916ae23b82ec8b1b0f9c2ae840f079d162e20b83e68b0f0b84347458588fa009484c45838f9a02022c0c03511f515161ad867087d70d2c1c643e787ce0faa2a1c34b069a469a29ec6a90a790c8e19191d48a7b0c8c3714539869a063a29bc6f90d61069e0d3818c8a3b14a40a345179ca6395c2008e50817f097c05f41fb83f607cc1c6451389960f0a282c41907a6254c1e744f58046131a275c2130d6d07761789056815b02b40ee44e389f6140c1e844e189661a1a263c05d0e49104620883e7079d13161cc916508b911d6265805d210511ce23a855108e504860f5812087d70fac2ae42239d520f4a0c3c02508fa48bc0c34115822a073c04041e383c6088c0e444c3900a116a260c7110f7506760aa819c823b055408e44878af2121a25fc05923e1129e02b906a894300948c2448b829e1f2a242c05d234511be01586d688a7129431a443580be247a1fac22919e50f86918917c879346748d341238e26048a0e3c599038d03fe31d80fe84a710fc12943bb8b3625521cdc62324310e4e8cd91b286c7189434e43578c4a19ba1a4c62323010ce62cf91888633009c0bd431589f21f9217ec5a507a10bb62be83a485d715f41d142d3896e45da145c2e722d109be229917084b30b9c8b6425586a21aba128c5a50399010625c80408477143438d419f8c460a5c8c082e9224506160f4817082ef06340c781a30342473209fc2e301f504de19685050dc904862d182fc823f138c2a484e08203188c32240ff86520b8407ec6e30aa21a3a06ec25b0475034e0fc816c80eb05d407882b10f7a1d9a016c02b0a9e055c0ac855b07120ddc50780fd01fe01d4355870b0ba2047c016407582ae056407e8101142a13ac50485130ab60e2409b802d02ae056c0ac8933033e040450a871302ba22745048435029a151c3b8812114260b4c07980f10eb20d9c436825901ba01d450080b7016a036c030800f009a023439689fd0eba19cc4fd83190b621b443ea862d01a504de0ab815b02b224cc0ae889d0ab2156c01480370776281203ac15902ba055c44e82590c12056c499819f020228543898a09086a05342a387710242284c169875906ce20ec2a7837706ae19b4356870d0ba2183c2c689f900ea00a409f87b90c0101d60ac815d02ae227412c819f02b624cc07880b7016a013403a40dd82ae056c0ac8933033e040450a871302ba22745048435029a151c3b8812114260b4c3ac86e905d2283409b829f02ee03c405b80b501e60374030800f009a023421d834913fa0514339831913f505de0ac815d02ae22740ad8933005200d401b89f9140a04fc2ac855b074a0ee209fc385071206140d7413782b2055c506815b1266284c169815d113a0e141c48a0101be19340788ceb005200d433a89f90af606ba090c19f02ae056c0ac893302ba22742ac83850ab61b1c12a8a01141a0b1c06f80f1005200dc50283b90d1a) (ReplayFast.packedGroup 6 0x328c04384031a75021e0e780ed0e5e23c43fc8381226e455418683370422083404387e70fd2345c82f814d00ca1ca20a6c15702b6141c8b38c6502ba055c0a6815b074e00dc21e8c75016e012c3ab816906de0b2c56348f18e5e056c0ab8507039e0f548ff806b191a324c0138c8104221e7c82f9059072a484c18c472f82ae05645228089141103b60ae88f10422344a054c33f19c2153c1c2815d02b20dfc2ad838906ee056c213823d242232540fc80ed1a5634cc3978d291942323c6758219148a23c4054806b18ee481c4af40ed99c232540fc854f0ab60cfc213921124020e241bb823d039e05740ac8ccd01da31a46b18d231962325c201821119d931a6076838906ee08f40ae815919d631a464f8c83042633b6522806b11e131a61c48377047a05740ac815b19da06ec52289a311e21e7c035905f20b23234649831918d20e9c8b34ccd8a9e156c2138ccd1ae132561c4837f1a0d03b664a8ca701da358a666c15902b6356c68c8ca9080e08642c68a451346030c665433f86fe0e246838ce103f232dc19f81cf02ba055c1c483770c52217c2ba823d1a66348c6668c97001e163404d8cb08c6f06646b6433f839e0cfc1c483770ba208f40ae8157013648046508c9f1936327410981bb0f3e41643d2815d02b6008c8608bef0c6e31aa19fc38906ee174411e854f0ab602142158cf71a0a0cfa683d217040534166788d3f0996350267bc54f0aaa136a676c38506fe0e241bb8cec99e715642ad83b899db085410c872e91ef15a469a433f82ba055c47b833e99d710042028ca699d341dc0dd4cb78a9e155426f8cb699c333f42b58d4487e3156c2aa908507e114de3128536999f066c0cc8cf6998f00ec4494cc38af2433a65ec211063132de015837f06ee0c1a657d0ab14b532b62a7815d02ae156c04d809d046e109a64cc4bd05d200aa64acc951962327c10984010701325620180ed0702084469142a3800600041514c8b84c606ba642c2e30fa5319e0d1828f02dd040614b810098c705bc8a7817098c315ec15d8c5f831a09740c745878c4e414c57884ad0b0d310613480c0987f398c73284011cc130f60b48646840f186c103861c86530ca43714a4d987a3d9c5269034987b30f481e84cf1ed130f626584c91edd10361c8840c986f157c2e34c2b9856341c0e88c94986709940fe4c2b83a6075c6454c2183c206a60d4816c88b311fc22c47bb8afa1eea1f5c051001e10ea16ac2d507d52fbe109817a97c71b4c2ca92290d66149c27d84da917b015445e4be197c22f8c26584cd20152f8e80b84cf1ffd2f867b28f5909923d5a3d6c7ad1e9e3d242648f468f5b1eb426784cd1f3d2d362d282ff1bf12bfe15b818895eb16648dc41c98b4a0722574cae9023d2bc631382bb0af619e242bc85701d12bb67de8fc508ca3aca574c4dd09fa48d2573c1e51be12b760d08adc8d8b026c362809e95c70c245714ae58c4e18a43834ae385921f22570c7b710f92b7e313853495bb07840b6477d8c42191c32084b705c21a3229bc59b0a6d113e22785c685cf12ec173868c8a2721043be851294e73f5c10c8fb692cf01344b34851835246b2260c51b098120a62d188508887110c41441778ac205da378c0590de1028e2ba80a28cdf0084337419d8e2e0672245c711091528062cb8a008f37002c3cd48f58af629ca300c57b0c0112e62bb84b88397168c0e544118b3a10421c9c8f507252b6e05c804695b31d5c059442581724284212809d20d214b41ac4ad78c422af2569c263065a080a565c54b09b51ac636986b08c9715ec11588f50c9648e41158a730f1d088e20d82229593106c1d24ac58da637d2560c59523b52aee00f8e4489c7168431084e2956b0a648dd4ab3880212124adc62112b52a6e15582a894df00945374a99842605ec2c785da952f2a8c07941b982de05c40c881cf037205ea53ec16f02e2068c0f74a73857a08d40c74a71899210042c24a6f80ba20143674a6b8b3a0bca31ac5a50c69297e23d914486cb187c1b24a5b80b632f2526c4cd207127e601189f92151283e23f8a0e8b9716642e541ab852e444c0b881ab03de0c04523c2b9069128fe2659070943b01442f44a13852e05c240bc135102d160e09d83ed03f2160c86f4a118a561c12507c2ab12b128362b086d324521acc8c683750e31282e14b90de940b08244264a038abe0724110918c89c71b4c2714a0183da424409d83ed0d5217324fcc47f13f127fe1ae870c93f31d8c40390ef020e1172428d21b0399138e323864309c621422e5c1ed07da172a4e6c01f00aa259e39890888f231e447f1495b8da6191a4acc4c9027a1cec22e4955802e03ac07349538b3229d249ec1e902d9247e02e80551d01239e2aa84dc917b04d4089486d8b3221b245ac775022122be0fc8ec290df017c1e2486d83d246f2429d0ad0cf921462598470909f084c0e9805b0375213602d915290930bc485848478a561c2a418c055003a04d41d0c8310e59088e1d082230749163602b858c8e7f015400e81350e7e1cb241ec77110f920c685b80e89053154c2a6844909ba0f323ddc90b0f75209e2cd8676904b42f40a187418e8221f2411c05b1027084c85487970f4a204a3cec5a11a19088e905841b044646da0f3c1e70f39208614f819e902b084c409c1bb21b205ea407c5a30399)) (q (ReplayFast.packedGroup 6 0x32446518d27005a285c1f6802f0dca35643498a14811f34fc02e8cf0810f335c01180171a2631e44858ce08057018c682808707f2018c25e802b06fe0ddc15083070b420f4a043c5550ab6010c04783f319221c943f08d4119ae021c651920b0bd634ea047c08f1a7e1ca43d0920300860fb46a58063097a00ac174815d02b2073c0de8d2721aa0352047c04307aa43442638cf080c735042aa855b0086043403083f30ab2153c0ae8157011e482c69d848d02b6027466b847d02ba05641fc83c71f462a54031893082b715542ad804300c20fcc905855902ba056c004920d18f1023e047810c810f021c678410d808632440868033a4060fc4019410d992203b602183ed01d903562b78cfc80870e04021808f994633c402a877f010f043408b8cc48087021c0218cd7241648448bc8d3b07f212f42c28d40810f153c2aa84db02ba05640218087194600bc019808319221dfc0478d3f1a4e33c402e8d0500560ba466b815d02b2056c20c80d5073a25240358896810f33c40218cd7026a023c0438032811f05740ac8083011e3242086ccd7003a1cb43bb810c811f0e5c047439d82b2056c1ce89408787082417486a6873b05740ad899100d2223a086c135021a3264249439782ba055c0ac8397140e01a445b439782ba055c0ac807100da22721b0c47d12ad037665291a68087010c1ce854f0aaa349c42f8c910efe037426e82fc81bb33c40278cd71ab2153c0ae81570aaa34fc26f84cf005603741cb8d1300461c9439487ef0eea0f141e1811107f201c405081c106c1217e0218d2702ba056404181ed2409010e1c081b3008632da20cc15d02ae1c9435387ef04120f141fc80a0871311fc4ab408f82ba055c0ac8ab713f601ac459404399ae0e741c48ca3003a1dfc02886a7041208540218d4d07f210640478d3a8eff003c662408f99ae00740288729011e1e843f081bd0efe075c6ab8d4b107f189c177438980a2335c9058d3b004a06cc2a7815d02ae0e241bb809d01360fe421082090e1608f40df879f20be1dfc1cc8d5708ee2bc2395c4bd0b09010e0288cd7003a010c0e791288d4f42a483046378b261caa1cec2e90739124e00e813522350e76015854f11cd0e160098956870347fc648433f845a470a102c0c513a503766788ca30e7e335a017c15d02b600bc90887cb01ba0e7402240dd82ba483c01740a98af2254a017c02f2416021e1828086805f31e40ae8157072e0e140ac837f0ab60e241bb885f005e33cc0548cd3035e338c39183ab0332339c30d88c5143e2d5c3058ce501ba334486a81e9191201a458640dd87120ddc1c2837f015215ac67140a98152168c017862519e631e40ae8157072e0e141bf8555071206bc06e8381060a072c102833f0d4e07a488986e70d6619ac867433f82ae056c555420582ba056c48b89d5006a2d5206ec5590a9e1232017cc7910be006c0ae81570ab2153c0ad849311821e5c470833f01ba08140ae8157072e006c18285b90056082425e883f013a0fe431b8f93005e05ea19fc01b11c205740ab8397060a16e40158209067e20fc0bf90d3197d23860ae815701ba0c140158cdf097a47d484c48c182ba055c63c801b0fbe03748fa839890bf31e466d815d02ae0e5c68b8023060a16e40158209107e217c3cb817b0332357a42fccdb2182332242ac47d0c7d1fe638881448eaf009c39883188e5f101451f46a78d4e333c68f46ad963e230401b89728d4f064c8fb46379a36426468b45f98f061172021c15d02ae056402188ef0bf22e3c0348a428bf302240468aee8be7003c4ab4457945a24dc0648a348407438404a40ed9a96159c6a2404382ba055c02180ed040601c4459809111a9080e0ae815702b2228c048889c81db055c0ac806d011601ac4fd4043808601ac397404382ba05644708071115500ce02180330e4632da021c043006615ec076854f0ab6109c908838906ee090415d818e81db010c019857b19c2242c0e7838502ba05641bf838906ee189c15d91a7031a08240b4856504fa32dc05882e9247e1ab4353820304824844578848700fa0fe423b922307aa117c0768d6f0ff231dc6968cc119de005c00584568703055c0ad820d137a257407089d4841b083461280d91599083606f80d715d500ce2a7855509b6153c2ac8043091e32dc31481cf070a05740ac837f071200ac17480330afa0bb442f83f904e61594101868d0d4e01f432183d51ade1fe447b8d2e806700cc65680428067010c2ac854f0ab600cc2be848f05da10ac29d8cb68067010c670920102be00cc4938c9d19ba32e466d8cdf0036100c00592151f2500ce67080430ab2153c249855b0852242c0ac820d004a0cfc0198c7d18d631fc6368403232a2a2c063865480670cfc01292010702332c64d840300650e0619f920101d6430487d87a5211e46548698ca1196a32ac14f923d033e32ca19fc47d090235ca106cc7b194e35946648d5d01d611fc8ca40a9815234ea0a6c577070d03b666e838119a900ce01980311f25037690a8d40815335141d58c78810f153c2aa84db0055010e02180a902ba055c04d809d0bf217cc42a8cb68087021c6548d271a32084490081cf0376021c6548d271a32084419f8d5b0f3e416418c8191008618dc63e404382ba056c02140879a4e0cfc2a7855b08520ddc06e920119c2) (ReplayFast.packedGroup 6 0x2cc09383bf024a243c5ff8c3514ce11545a44125877e1454388833b0d3242f443a870f21d21f0c0828605055a294a082c30b020a0492093c6e300e201b445388a5113e1a640b08fa481671254059833b068a2f7a059c71121da21d405990e914da300c61c8911019e049a24ac929151a30645b58c5508ab01b42c540b390f21cf4387842f08aa0ab451488cf01662ca222ac42f14ae240c5ec80b380e2023405942ad82c22b8c6158cf881f31c4432480f9146e2ecc5d08b17178e054419d851f226a2b8a07cc6490a2a03e4331845509d20ab222ac8db175a2e945858b8b011a0d040ba8494855b145419d8699217a21d443b88190f7e13541df8b9d16222e445d382c902ea0ab207cc5150e2203e419d869909d242f443a881909aa134c1df8bc508aa2f0a07ccbb111b62e5c5178baf093210e4349806b019e03e2274c5150d3204145168a1911420554274460594520efc5114469810613b430286630c660c1c234463396ca2a243eb8c1488d322c43198469174518ce31986e30e0e0efc54e8c5b0b162e02371c6e31c2518ce6028c1f17b6306c0da86328faf248c5e08c510f030b240b080cf0e1301a43c0446991d228ec5e78bcd17962f240aa8439019e11541df8d6b08d11c1e5488c5716e2162e06782c90b151b8e71381d31c1518ce1df8e128b7b1b8c34686890aa218cc2b285bb0c3a185c1be859b0b791b8e1c1837b0c3a16ec2b286330d0e154431486e289d31c4419d8ab915c5139e27384e909de2dd2273cb6309ce2d7a327c51b0e220d043278d55101516f637186e50c660e1a22bc5090b7a1b921a3c3470de5093612684568d633f542b78f78891b15342ab848c8103437c0fc8327010119ce31085950d610cae02790ae80ff01f4195807e88af19143eb84568233128c08c43b98c4a15942bc83b88133111c04c45fb855610522f7c4191c52366a20cc00f00163602113c375056e06ba0cbcdc700163b320c1c183032e0d6c633822701da0c7c42f8170830719cc20c818302d91066339835b15ca319c20c870b108e1c1c2a585ef14261a3a20cc19706b623dc33985fa832f0d6c633841915ca19cc0cb829301da17ee12e816c8a5739dc73e8e7102f239ca23ccfd30ace3f520cbc27d0302065a20cc7f106b6319c11380ed0526242c1ad8c67044e03b414982370bf608b410486e90c46189c1cb87090a56149c17691e308f2073c20c8a4d1f9a19944934419883219940dd87a5100e24c45f083e720163cb436790169263201c74f8f591ec248f47b144199ea6384475d8be11cce3c4c02684188ccb017c02d8664924f3d541f38ffc8ce70d6c633825b01da056c0de8673020e2b94485c27d030246ba47bc2fb060a03b4633823c8c2b0a3c08345ff849e0c441b7435d8aae15441f940ef858e037c077414b86ba052a18ec34d021900ae18e802a88831494220810282af09741c183750b46055a2e5c5730bfd02fe89d85cb2322441a04cc099017d17f61098ebe831b15f40c643bb8df2166c1dd85fd0c2a445a478c751229100f63a3803c8f831f0473948ef85ae03b2470c5150e22054418688e091cf09ac10391768bff1be42cd85fe8aab16842aa42b1858a05d415840b5887a02d23aac15309e6031c3aa48e18d32076a412c5210122175c4124495a17a2b8410e436d806e0b1c25280f084830dc41be8240866b101402c833486970d2c086436b887a129401b82cb018a2d121b4c36906d60db424a80f291830b9407640af863602ba45bc15109f244e418a48b3893e1d0a1d7c58f075d109e8bc8426912f16fc1fb424d849a262c0638b9e849b033c0628994816b022412680b489db13b444b8a8509ce2a1a44bc4e909de2a4a276c4f309ee13b46274063889a018a280c501112e26040708976912f035c06c8b408a032ac44a880df154d103628c840c85ef0b2c17b412b8a0204aa436c0c910d921ee06c80f090db10f41658d5290bf0c741a680ec8a7314e408648518802084c1c5478b888e31020a0c87b0f1605023ecc23d01491e3e75281991d551dfe0ca8db88e9b06546cc47339f7e15ac7ba4693861a0c5c1898b968b1705843c0455d96e613bc5b0455b83a200448558ebe8ab334747c2455589ae0f422a7cfd108ca3aea288d00709963d82286c7a50ef2044217bc0c901e5049609282f703ae07447da44698a22115424c84690f9d141613381fc89bb066463844c78a4a487a20cc00f022e124a20ac02302fe42e4074435d882a14cc1ae864b07261c3220ac53306ba168c2cf870a87e31bac17882130f4d0f9e17887a686f31434197812c82b30de40ac874d01390f26851831885ab104426b8102805700ac16a439d8056318a0d5c02b03550e5e0158a7c82ef00ac0bb438d805621b21c0c02b19fd0dfe015873286f300ac20a43778056162a0fdc02b07cd07c6015850483df00ac0fd4121805604820dec02b03dd0576015885082b700ac0f84159805647ba0abc02b0f1d0436015914e821700ac1e4410780560de2081c02b0ab903b6015838c81ab1324085408fa1de451c87540878e220d0465d406380ee48c2021c0210fb2459a019c0bd154245ea017c57b219d00b68ac8a5c8057010c2ad8555005600cc1f9402b81da021c016802b0efe3242016ccf1011e018c25e804302ae05641bf8555009e015402d81070206))))) (q (q (q (ReplayFast.packedGroup 6 0xc4402584550596038c5b888d3072200dc4368dd903b236ba071c2830d22076c15f80e283b71c440ed423b92fe2c9459a8b1316e60b2c188823b16be16fc30b86e50ba2178c2f2869116f20a0c388910c8477232c59a8b1300da0dac1bc8a248263021c173836d05860f2c07f8455067a187430d92270b7e17042e885e30bce15d40b581310aa2152c25682c104762d7c5bc897f164a2cd45b38b1316e610dc38883450a36092416583910622429c05a887d0ffa139c37a840b0d220ef426f423b85ce0db41608455067a08ec5988b2112f62d745878b6516c20b2c064824908620c443888345016a130465d84f3167a1dac51082db103a0cbc556835501d908ee21b84ef0502109c5bf8b15164e2cdc5b48711068a147c11d442789de10dc1bd839116222dc45918b330622092416580b486f73fcc2b58f808507146428d8b70850313bc21b897512fa25c44c389731302147c12483110e220d141c887cf028a3e044068281050611b2160c15312fa26041c88d38826316a4173836d08aa0cf434686871b420dec160862b0dba040c2138437087204c40a781530a8225444bb89870a5a193c4c044398e2214fc5bc8b39130e032408c8d3d0756351a098c4370a1e115421c84ef116602dc03081311436032406789348873143c0718b79164a2cd45898311049210e40a24455893e12944bf443989de139c59f852309821572213c50f01c62d7c5988b2112f62d745878b3d16ca127c0a9843104920c442608711028a2d8429184e68797021c25b871d0706186c2ba83b28587021c19e826b0c3a186c2e08577058503fe043833d05ce25e45978153059603fc5a785bf222e471430b824706fa099c58f85d10bc617945868b5b16a20c4438883450f921c3c28486e50a3e0abe34886f481ff021c173897906da2d4c2518153067a13bc07f861d0c36489c2e085e30bce0aba1b6c63909c10cf6170863b0d110b0e172817103590abe5868b5116b62c7c59789790a3e10bc388834504770924165823a81ff0dd4123838304ce0984136826b22561a3438e8b1f161a2d542a5849709762cbc462897905960c440aa8439016a2d6c07cc5e30e1902d638883450a360512043c6490cb2197c2b9857b0af2198430d8617048e099c130826d04d616fc05a80ff01f205ac31586830c721b741d981030a1e096404340e381c60d0419e8b2a850b10dc24f84ef11660a140a241758622058485d40b789de127c3e887f51035021e02580b7010e081c0ba8ba917f60ab60b08dac82eb36b43bf8dbd02ea2e4c0b08bd6810f0ab416182af059e054c16388dd11da23ec48e891706220cf406f80870f7e0ac2163c03b01ad0b0e15788d911f2241c0b0803b1b590abe01a80d6855b0ab44cd89af137e222c4c689c5137a271c1a282c909de10dc0aa831109321fe2156c2ad110a2224443816102ea3dd2156c2c502aa0ab44d8899f13aa276c4c789cf067a1264388831109de10e40a242ad8072035e6d6877f1b9102de06b80b712e2261c4bb8975130225ec4bc888306221c441a082c3093213bc21b8155028902de2518105016e2c2459e8b2d16760a2e036886c820b128c0a988c3118e234c46280c909de10dc3888742816f0b1c2518153020a10f405b80df16fe2c542ae8b370e220d0411dc3110289041616384a302a62c345978b4f16b60c4427784390e2246c205bc43d006e0db43b3876d0f7a1cf405b8105163201b45b24105858e0d0415740d796262dcc59f8b7912fe2d4c4658b3501be054c163836d06221dac04340b58ae6185c30d826b04da09841c186610af6197c32c86490da60a2c3478497096612dc08280b50a960dd40a440b580961a4406b80b5155e14045bc88cb0a420d1c3a091e8816b081c6dc8175138630a46118909159e0b3c43d8b1d0169081e0ff8cc7122907fe01c803513a5035e0258be9164a26945ee8abf11e600e406b8d9e824b24bc45c889312120d1406b8824820b15cc30b85bf0c360e0c369868f096e152c14586d904da09841ba86610af215ec32f81250a7a052408284270141041630d837502920c14174826d04d6012c13082670abe182421683cb020a07fc103816d055a08ec7bc83bf832636fa156ce590326362a11dc21321621e7c41685db080a101c7f742079e223d447db8fb9094e397a0ffc501040e07fc788420780961ab45918b2916420efc6d141ff842608647204105860a09b413582610209049e0c981951bbd04160258aed01fa373408281990d5a14041088e42824b15cc30b861b04d6099c33085610da60e0c1be816d053a09f2082d0511de6119482340fd8a9e3f62059c5bd0166189407e837d07060414347855103fe1b9a082c0b30b7a1b4c391861681fb02cc2de87230c3502ce2de8627016503be06380ee81f30df41c180fc816702cc0ff861d06fa1b82059c0ff0b7a192431586830c72081c473856506ea091c1be826704c209b42dd845702d6185c11d91cf0ba2177c29a8a6b0bc2020c2348711016603e45c78b9b14662c3c5de834502a20c4c16487aa81f313b43248105060e03e4092410589da2a1c6098b63189e1e0449040f9820a03e2092cbfd168e30c4532878112190416388833b0d3243b443a870f21d21f0c0828a21055a294207ccb5d1506303c61782c906762382059c08309da05ac324830701f2) (q (ReplayFast.packedGroup 6 0x1f12038c0d901be2b3a035c51b00d501b611c80a480d71c4440540698686209201bc0b3010e0cf41b682c3079600dc034861d0c36489c2d485bf0b8217442f185e70aee05ac035806d02a6129401d80c500e2020c5cd8ba3173e2e7421b84ef016e02ac0308771103e430c5164083867a0db4067803b094a0b3c0a980ad0e220d140418bbf178610dc28f80b5028a0c4c1848a3506462eba05ac4f706f228d2041c71102a6020c3b7836f06260c2405a8a3306462eaa05ac0c909de04641438ea6815b2f2c0648ecf1d66065475340718b52031419e836d019e00ec05a84a5059e054c2d4836d067a01c46088c1d182e10dc38883450a3e02b40a2831706f22952056c4e509ee29543af90c31802018418581b5015901c601d84a5059e054c2d4833d01f21da43b587f301fe305440d807101c503fe07f83170616038c40d8a5106462ff207cc03b094a0b3c0a9833d103e038c07c837914a503e60a9833d06f203e205bc431016d03e62188a5114b202de388851f016d038e03090c314a6296452883450e2213bc21b851f01561f3c3e881450f6e1f8c3fa81d5075a0f74201821a818b0cf41b6803b02a603140718bdb17ae2f4c5ea8711086e147c05b806100e2430c51e40e3807602d60b080b51b59031625281530189033e01d84a502a6093c12580c597262e3c5c88b89172a020c21b84ef0ee202aa036c2e700da093c125898880db0db419e82e700da26944cc89ad134226244d1849f05921c4421b84ef0a3e05d406280b706820cec038899b133a24e416d873880db0db419e82e7016a0214639806d02c22644067899480db26dc4d98437010a03140678161137626d4388851f016e018403680c11111033e2778437093e262c4cb899305921c441a2851f050a0a1c0a240c599f634440ca8d4280d70b0c043833d00d218742e0816b07960db42df861b0aee179c2f185d1244e00dc173806b016b0b9c02440ab8e22147c2a3408389460bda035c5a900d6302c4d88bd1181a302460384a302a61c44217851f09de1f142a387f30eb2020c47d826f00c20f8a041c24b006a4492035c5a900d6020c0558bb911ba2eec5c68bb7176a128c0648035011a10bc28f84ef06d102ae0b080859b5a3e1c0cc8f74810716a41378061010a093c041408582a62ee45dd8bb7176a128c388842f0a3e13bc3e287f307c5020e164831102c2077c3d887af0fee020c6268c47188a10bc27783e28107054c3888721068a2fa45f28be7094613bc217851f06cd01ae164899f131e276c4e889cf04960d1418881610e2201ac446826f076e018404281df0f5202ac3d9846b043a1374681406b885e092c1648155011a01b456c85fe80d300dc1e582c3010e0db419e82e70ac20dd4123838304ce0984136912b0d1a1a240b5804b0a96125c05a80f900d60de43158069040e020c2c089b081070b24041898f111a24fc0b080cf09e61c22041c2c9006a032448e88ed11ba1c441a2831102c2085a034c62b00d2223447d80c511b901a604180e3181626c452782cf062e01a439340e382c2365c0718a79019224fa071c0cf0409020e4c78b9917762e341268a310e220d14189811c80d7021c1ba83830d1a152c07c86890c56125c2a883cb05860b9c136804b067a099c0b5912b006e0db42b080e3007201ac1bc81050b7e184c36980831b0204bc1268d9a825f01b40b080691b6a36cc6db86eb151104162b086170aee03cc156824c81e736743a68d9680d700dc04382e7067a0db41e5838322560b0c133816b04da012c34685510a96125c344862b01c601ac1bc803904da099c2b0855f01e6360404185bf0c2e15dc0f18dad0efe37746ce8dc103a60932079c061112e2e6c0348a5080d700e4133826d00960f541bc80831b0201b40358a2c81c70dd407c826704da02d4130837d01c60b3c01d8131018a241447f88eb1202146c1a280f3018e0de445240f38e2203cc082876711fa1c3c097413191c6235c46a88e511d2032417b87110a360d143b3870f020a237c097c5bf0c2e1b942e882ae820b10dc27788b281ff1c441a28cba818b0b3c188816101fe2a5c0628379115903fe0648aa305ed038e136826104ce0df41238375112a22244498885110e0b2418880e30ba2178c309889b0dca146c1a2869103b5038e30b870d0b7e226c44787110a360d1421b84ef028902d60aa81531112221444681611a0631c41d581991a020bac67a403787960b0c043836d067a0b9c07f8131070609b4895868d0d1215442a5803702aa054c44140378c5609b4130826707060df4123837508aa08ec05a83d5086e038c01b85a90c261c34082812f16722c1c388851b00da02da097c12f03b1041644181050a36234a097c06d025d07662778437163225c4388851b019222ca097c4ef086e21b440d89870fe61c4428d87c481c72c544c08b370516233205ac24706fa099c130826d0476115405a898116c22cdc46685bf051a21b205ac26d04c2099c1c1837d048e0dd422a80370b7e184c5988b2112f62c3c463870d05960324188843d10da2d9422980b500c2288409784e6806f05ac30b86e50ba2178c2f285750aee1a44141803716362ccc59c81d9118500de3488249050611540718b19160a22fc1a280370dea20f417b4249850625f44c3897311060766218808d068a10343fd86f481c7) (ReplayFast.packedGroup 6 0x1222048c5951419023631087d481174774056403d8756066401e90da811315bc7ae40878cf219c42d7848d0a5a12b40814083897208b419f859f0316199c1a581cc80f308dc052407581d61d14144879b21ae039a038c23f04be442c121406980261b1a031c1410271012e73c82131ccd00ee02f8ce88073009c1e4403586fa08f2014c6210da6256c32082e1020a0c94014826701da0c042ca86d30c420762016c35b069a1aca015c6b90a4e1aca014c95b04e61b4c2ca85c7020a256c03c86210aca488c32080290f2600ac170811d020e1a3424b854b0aa21df417383250b5218ac34886b909b60fb412881fd1a1630cc1ba824700961c642e88577005a018c0438035010a01c408b8d81007600e4034407198e60b1c0348943128e251421e8519042e253201ac035127e22a453f8a7714f62a0453c8a4114c6054c1678717087e1464278833722a100d60388713015e00d403a888c80e327640638c4a806b21a4435876b106e094c4eb8c49006a207a031c08d00c623145ac8b5516ae2d4427c807080c7018c044843d0e2602bc45b886b106e094c5bd851916d9018e46688c9025e2342016c04b005a018c045808280c7021c04880c700c601a2048c2071b4d00b6025808d005a024436581f3061e29a2048c94d058e2a02016c86310d61cdc41b802d04a6095c454402d92960b1c016408d9446287c44f8a25144e28ac28c843102aa076a045c08902460c6c057886310d61cdc41b808b04a6031c4c1408b96962c9419b82f481132ddc5be8b6f170613cc0384083913e220c46588d1018e058203ac0c71256249449689150a3204c2016cc2d17d600b453f406380c607fc01c89d913aa275c4e884f100e314640ce4069912a21fc448888d025e2262031c06313da27cc4a589e913c2275c38984f1062a1464432808280c710fc306883510761cdc3e383af1392267c49f802d866e0c3417a402b8da6256c310864105c216542e3810500561ae41e381ee8057047431086d30c82256c17080290d1a152c1a8870d0bea0e1a014c6d30b2a171c4ad8105064a188432082e10d0601c40f180ed0dfa19cc27e84db0c421b4c320825912b618843698641020a0c9417085950b8e1a0c03881e301da1bf433986b30a46143c2a6836512d601e427e8441069e217c01583330c9216a43158691005a00a403180690de62dfc4c38b8716e22e1424e8153011101a643a887710ca1dac0f98b7d028a26140778b4280c72de45578b2500d22d9a014c6490d2202340a98075005200ec01a83b900c6245c489891b1232022c0924075859e024405080f10ece1c3c3798ad500ea2b0a050c49d09462bda048c2cf012202841a388770ed603c424e84a318a502861678c5917e2309c24e807481230b3c05080e10122050c3c4876b0f7e03c4158849d094630a2070ca4b17f22fd45fb8713094610cc3aa40a1868e01a443b876b01e212742518bf2811b02344998939128601a44a7408d81e602344d289eb00d2258a046c15109e6023407080a1093227bc03489a681e705444f189e5134627044f0831b0baa092c08c40e1886627d403489aa8143076c24589f6811b02344b2402d92b618843698641020a0c9417085950b8e1a0c03881e301da1bf433986b30a4608142bc854d10be172c27e83650c9244cc016408d92da25a44b0808b8866085a044c43303b500b6082895b064a1884369864105c203b42ca86b3069e00ac33984fd0882217c18182e9014200b40b58089187a034c1f94089835a14040da804b041a021401d877f01e500b64ad86210da6190417085950d66217c082832501da0d3c03c8673097a00ac18183d501420ba40e781df005a38dc21a8e3280e30f941f4810309b21bec339402d814200b4070816b02ea0224063808d011500b6050802d00e2086c28b8c3f022e37a46f38de510a23782038c07113ba0f7c4b0407180e2031c629408982d605d40638a0911560224522408b93fa022c451421b82d6031c0ba408d82d605d4048808d018e2272079cdd71b82377c6d484a71b21021e07980870f1d085e24c81da83c71b4c2ca81e30b8d07ce27886c883b71c4c27881da83c704140f986210da619042ca90cf03c61964339420585c21884076802b06a219cc33c868d0aa22b2a0f7c5950d721acc29384db0aa2154c27e868d0b8e1be4133861a836b06d4224844e83c713f426d854d07e5077e18081ee83b71f1443286c88107055424d808281df1264077410786b6041a0ecc6b30e021bf430d85570d19075627e8523020506d625b83b282eb04940ba8af301122fb20bac08b011a2afa092c925024a23ca0b5c50711222204048888681c3391c7248e3f1c8a2144720402d805a24ec07080df12650586278846d12de1b220a2ca8f153e28545248a610682209208ec95b0da61654310811c820b165431085650b2a1b4c3108641028a1ae4359865902090516139895a80e3031c0384131886222da097c51908621c4c45b411d84e61aca08cc2c503b504162ca86d30b9209542f18a0c81ff149426b840f020503e615e82b501d9038e148829501d90366266879120fd033e52d82f10a1903262d28380818b43f47ba40b781721b1205ac2111902007c86340b384ba0d4c0c0823c815b15f40c540ab97de416c2fe409d813a0d6404f40878326066c75b4083887a))) (q (q (ReplayFast.packedGroup 6 0x11341cf809f0412055c00c856f1b95055e23b8156815f168411185790ac2457c165841b236e07c41f083f72412027c057820d14060704359420d84361aa48cb41ad82e60ee40f88201018103fe2bc879c80670ee4060817301fe00ca0abc5f902f503fe2d08379044500ce1dc80c1054200cc07f82af008b15ac2b7901880670ee406081730b42155c1d88033008903d6011801f1c85011e2b58e74808b011402380f502ae06b2060c0c10337004c081c56b1d9d03061dc80c106ee07c40b98103041a049c06b819b050b15ac80d419b848600640cd424380b642a43cb8bee841b040c1dc81f102e6012c106805b1cea077c721420d80b6007c106819507ba406a081c0c10772168408191b707da1ac2093c41b0a9616ca081c1f11fae399c1e48fd281830ee408183e701820a140f8856b024e00646e4412780b642a43cb87a5024e2fbc80d40c18b42457c26c91b708360efc1d78dbf003203040278e10818342a43cb817b0412027c22680c0824f064c09382431b05040e1dc83bb0b420f9c8db841b0596457c25e84d90796040c1d8839f08ee15ac7e983f300b60fc21f9c0111c350fc64ab80231e450f9e2b58e1b1fa639d400883e687d3013c02d80551bc10806314820087cf07442c643df8cd609f214ec0231e39096e0118388848707442fe42018b420c140e585b904b6090c1b8837318de00b4100827d0da60a721eed0a90f2e1e945f7816321150f6e00f858d02c608321ebc47f0705075600f820c817715bc7fa4049813a1134060810301760ec41cf81d5009206b41b981490fb10de62ba85790ac2168418281cb0b720de412d91b7048638b41b88c6f040209f4414829c8797106c226809c8793015421142a1882e136415043bb8ad640321bcc305039616e410d8378877315ac7f943b78ad63a121d7c0111c210eb611991c2873341cc43743919eaa0e2e2ba8f5e87070aac87587950ac2157c84783d686fb014c02f8e0086f300b4359802b0e190dbe7b985671ee10d9e00b836686db11fc8d5436b802e0e22123c01b048d0da627d856286cf3f9c191895686cb00741c443618d4221ba1acc02506c10d3e2b38f7286971d1c3cd434788ee46aa1a2c05f100a212a1a1c023004e3bfa1a0c40100090cfe3cb90ea852b1bac14a433d8c4644f219dc56b1eb50cde1d38ada865f3d6c2b58f42865b41e47a54325a34e189c0c1848681f315ec07c80ed0a8a469a191c3f90b550c6e23e803c862f11fc1558955217203ba18ac407043200e201ec00b01d600f2189c3f90e550c4675e8956827f04fc022430f8ad64002185c56b209d0c26297870485fb085435342f78bb63ae451f42f5804e11fc82f828920b20e641fc808e837f369c6cf827704f60ba417a8dd3099a0bdc0c785650412070c2f68dbf037e0b3c6e691b31b150bde2bd85771ba247f46e642f584e637dc17d8dc90ad636b40d1816e837f13348fe8dd10af6063c10481bf0f4e1e9437488070cea2bc2173cdbb1bb606546d84035869a00d4183420588260812171d15f0abe2b22170c117019d0b6e131885883a7074c05a42d5a0b62fba14ac2130529080610090dd101d030604e80c10bb20dd488c42558556095207fd23501fe0bf2167c2f1109a204445e42cba36e13f48af42c185e20b02164c47d0de109b62b48f60833715ac6e440d781ae0214136819b1f7d0b1e76785671da10b1671a800b1b150b0e09a847f0bf50b062668fa0857b133417890751f42200c37487a1140a181a15ac623070d0ac6888900e855f0fa41f28102852b0aac14a90ea855b0aac07782959086194a148c2ab10610a362b6856f1f190a2e80c82878ad2408a142c285002200246d642859c1200346c0428380ae016c727428180ae016c72a426f80ae016c725426d83260212133c1bb03ae074c7044261804a42a20d1c1a1034603b212fc5671eb9057613188c081670b5c3dc825d06a602cc0ae81ac84ab04d4108841484a738941298e031c3238946fe9073100e41d423b847d08fe38547118579074a433c70d83f91fbe385c2cb85671c39094e1298e1d04aa386a12bc64d0c7d095670187a50ad215ac7108e09071a0a5c7088171039e296a129c5671c35093e23d8838849b3c8c2b48f28843f087c125c2f901d9092640085910ca1091e005823d88f61194879423b88060012113c47b0c7d087634d81fe83ab12bc0ea421b865a171486e420386ea080a10bc3ed23b1083602b821120fa10ea103c405042a0e2a102c41f0205080e13486c483ff015400e9142828f461c0a38531074907f617191f283e70dcc0d841ef801e1cb20f1c853109901e61fc807883bf008c39886b683b70f6c007847483b3132c22d41b5845203b20cec0b9016e0d3c04d418b8d2e386a0bac13b1c3505ae7db8fbb1f7a37cc7e44161874a1d4c04e41558b4a0a843f6918305a1012e0aa804b1cbd05565398211042a3f0a0a9c45f005203f20a8c6430c8e12cc6d041458ba61a5418a87730de9050e028855a8283007c101413980aa124a098cbe3005104be00f8966807b006c01e40cf80b6033a092c5730775048e0128f96812f016404b411d80b60f9a08cc05b07e1041e15d8586820b01743f240f386e6089a078c4d905a903be01187b481cf015c82e40e18036436a063c05f0375020e2bb8082815f14cc4ff40a18af2) (ReplayFast.packedGroup 6 0x132c1f380d70ad63a2c3918e8c8183100c060824f1e421b34104856b054316e47f4424f8542017491687e109960b241278f270e46086a084c109008d08762b58e3a83a71c8c80f41098212074c3454219880a086410e913e83a70424009803302ae0b2c15481951d2204d4205835707e21c8c2bc878701623b140e98ef687e3438c77c43579dbe1c8c77042a9821200cc0ab82cb00263a5c09a82a908fe43bc41588408213011c0198157054204242b5903b21c6411a084c03302ae0a8402e801f099604241c4856b0553406c39190e3207d0426150856b02123cca150c05d003e1c943f7872f0846101410c88731e7d055e1f881571ce2004c1ab8ee51dc63a4c3918195026a10320abc3f10552103c15087231e3e055c804440f80aa19fc2118f3687e30ec41f8440d9dd2102e32d80ee87e30aa400f805508760a241f8840b026a0a848718723206a43bc81b440b9e5e438c79c43f180aa108c80043e7880228fa19fc9f9067d0f9674c87231d350d5e7738ee31d26101c1ab43e18e4a1fbc51f43cb8e6203ba1e4c571200d0efe2b88f288763004c76543af89020aac25040c180aa007c0604109a1c63d02060c21101821a9c0848fe687071b3c1bcc78301dd0d8e2b8904c86af0864153c1ff054e17aa18ac16702ca02d2173c6b309fe1b9a165c72f0fce41640b2913e858700cc187403786c60d5c14f90550412172c3038445006e10a42928536855f132c37f419382e6064c17342a98ad63a0a150c56b208509563108130842f15c481142018ad640720e0c629026244b43698ac5060a0bec2828c36815f3d540f88f5e806700cc0578f428183015c00f82110e9d02be019833a812b09147d540918af2088a033cf090ad23c32024d0f11f11010e78585671e1100f67cd87231f3100ce0198f850092009c02180330b42019c102855101223e1c7538f0308fa00f46d6917f0c1e0fb41fc84211f123e2c30590f48123009c2d08f871ef23a9c7818a010b7218d423e8f8904123e2c01e860b1b5a0704417406780661b1c0334085900e1f7c23d84c480cf019c0248027006616849178227075e00cc024862900ce009c02d80070eb642a43d287970426415c82a82e9053e09f413f805b1c123a9c13390871f12117c014855880cf00cc3638049004e00cc15081cb039e38247538f03009e3ea439483f90e9648d41ea90648093010c01981730b420124102854b1f0207c48db841b024e3e2c0608dad010a440c0338f78809305cc2d0821703e2088c8db841b0596457c1bc84d90091019e00c8242808700cc72c8091008600cc7c280550066019c7bc8211055e3c0c23e813504aa0ebc203866f07620c52033c055006628043e683050b723e1c78182091f1211f409a838300ce0eba048c0331cb200cc7c28033012a3e0405787cd0f2e3c0c2bc8763012102be3e68f811e0615e454d8f8e812b00cc7c08f790f9a16e42bc8f0304120b0c7c74091826a43bc7c74043808600cc7c24067804e101c2334043806639640198e09006602440b9820107d20aa402182af00ce16840078e8f012a22ec0578eae812b1c8c75640679c12101c1088027001e019c3cb8833153222ec2684067880e084401387df0ea20e5404a8067015617f42c7879f105a48da1d8c58f09a10b1e3918fae808705cc10083e9004e42a43cb8833055e010c01982c7075f3e2c17ec7231f1d0b1e013922d0b42089a021c027080e2a6402142af80663e1a154c17304020a82048c1730402024410b420d9f0e15a47c640918066396401986c7003e00cc0f883e921521e5c3d2820d053e0a847c5801f0e5a1d74314803305fa039c17481cf04fa1f3413f8579012237ec54d8e0c812315e410881f10066457415480911d4e156484342a99e162a6c7d942a180663de210bc0331f01083615489cd1efd08162d08205079e0f4c26c81fa840b107c10281fb0aa900ce01983ba83bf412c391904683830fe4307416387f212f484d40af804e089c3b290ee8067058c0578032824b004c163410380263aea01cc56b1e4500ce01980270b4200e40818013024a11f414881ac824b058c01980270b4206b402d922f0876089c82c821b024a3c9c2758f22824b085c150403982c600cc2d081c1055e00e4009820d008e11f401381730b42015433f8f9307f2441c1e781250096077c80d403988fa16840e08ed71c6a3aec7678211032a00e418a83f91da6441c09283ce855f00cc0818013008e009c3348797035a084435b8f22841b004c23e8027041a18fa148d22f0c7d0836917864d1cd907060138227214a070474882ab1c6a0aa475d41c1844e004c917864d0419058e0e0829102c600cc013804f002242a43cb82ae873f15bc81242af8ad618a418285b9041208841179055053e09f4071857120390a868ec842102490a460e082910775027e104809e852300cc2d080270022013c916822721521e9410d856b1fa607442fe87232035086e2b5901e82c7058c0b982018b4218a43e68305039616e4100921d043617dc359416382c6011a106c56b1cd5058e0d683e902c607062b58e1a82c7058c01941ad8ad63f4a0b1c01104221d5c0b1858c82af120414840d788f6255a060c1cb00ef01dc04e4033818200cc057ca01008900ce06083b9077605cc2d08033035a46dc20d915f097a035c057844907ca)) (q (ReplayFast.packedGroup 6 0x101c2f587db0fba102484781ff20ea08242dc8f9082ab08142d281551f220c1401982d11ee9055610281550489113602e844c82970fe462e814b0fd9055678180250b4a192c0aa8f8f07f242d47a142c1899a3d0a153c40100c108167c58f7905823e14781802508fa3d0c02d82a71cb211347c18f430b420a4418d8069043e081402484b100511136265906e85833e2c7bc8f851f223c0c7a1802508fa133417890750582426440185d720c511267c786eb05823d0a122c38f04890e661cc8796888f0bc49178860888b0cbc2428f8e888300842038f92887f165c53a443d89922142219c4cb05910a9e2038215054d00260048432887313347f14437809e10da0f7c04f03dd107e7c0841f1f063dd47c2859d004e00cc2418f031e863e1c7c88f8f08fa18fc26690a50c7a16240774437899a035a20fcf83048b3e1c20f8f811eea00cc7c282451f223d0c21c87a503b909167ba8f85086e3de412280bf1e86382403484cd009e0d647814439900e3d0c83a847d1e0510de0198f90813f029c04f4435a27a0122219c01b075618c21b0c4150e650c461888fe686471324375914506460d8220ac04504022b5c20a4431803a36921f7c579016102a62b58245043e02a47bc43279eee15ac7e5407b817207e486f8ec300f60fbc193442990e2415a213c56920250cae806856b1f090896178832a83bf077c8104181899e0bc47f140ad844a060405643a5883e406a184ca1106120e92211c05f00b63d5a1f0c3e12035107e2b58f8a8447165c111425f84be3d6a05bc57d017205848f083f9016e08247d6441784363e3a20ac3e71f21085e20a8abd042d105656b80948827013402b8e00881f40042b39002881b0fc4024440ba00215a480343f18b2e277a1f3c56b20410f96178878c85ef016c02a8e6883e7317c0c681f3194907f60fe87d285bf0bdc16f420384063b3a1f0c56920510b0e161832e8787111c03f43bf9da6002c6e643b79c36003c76743a39c46003c76b4383801e383a1becf0300263a421b9cf8f00263b5a081c1031ef107660ec8fbe866b407c2b4902e864b367c0058e90864336e40058eb2863717c4881400d9f2200346e940698d8201a46f743179bc600246c542fd85fa36240098d8485fb00340058e3085ef002c0078d7e85bf36540048dea85b336ac2b48da88587133c16742ad9cf60a862b48e74851b1e5c3d28814851744741438e8884cf05bc64581708493447414541d58b1a43640ea42439fb215a47e9422f856a025683c8045012908860238e58843f0834100c5710401019e1df8066842f0a3410b8f88840715a476a4097842a025a0efc569206107662b48fc483a707a40c2893d22121664135919283830aec19241998af20e8a0a2c51f0289060612e82028167060405941938452087a0bfc523098d057e02e837c800f057c0034075802e01d20a7c14f155104c602e84cf1fcd04862b7902681f715d433e40c18af219f2030c05d07c100f600380331f06001c78180610182438c19780071f1603ec01e812108fe0c2c75884051cb104860038f8e807b00f400387870af202c43638f791f12084c30583211cb202842d983f905ed03ee0039103007901860038f0301820184197803d000e132c09082fd01f50486265847d05560e0c42082490c7903ee000847d000641bc7c54061800e3e0201ec03d0066001c7c1403d800e3c0c03080070046030401e832f000e13d43f78e5921c61cbc7c5403d865e132c02e8389007a0b2472c403d9cb60cd401e4061800e3c0c0608061000e008c19784cb00ba13d485483890fde1e947c787231f160f9c51f8f8107f21e1c2bc80a11ef202c42d9821304ce3e22060c0071f0901860038ea7000e36b40038f03033200640038f85062e0c6c7c78f810e461e1c1978f8b04863de2003c17f0d0215ac00381d300460cbc090805b21521e5c314817f018238ac03081910326195c05c80fb05b20b7c1b9827d078602da030c02317de03bc0ef400783a6008c019832f0242016c003874902fe01842b581d120823bac2b8906520ce41241ea81c120890486019832f03a605fc06081310ad6008c8208fe9054238ac02e820921521e5c2b890eb20920484825413180660cbc0e9802302fe013c00387490ad618a48208fe91dd60c1483390450ae204c482441d39e4205fe197817f00720b0c060802305ea15ac02e847d099641bc0e9901a82ff15ac0ec803905860304197805d00460c2c15680130ae210ec31483050b724164104822f044205fc14f827d01c64072156cedd0f0e3bd20ecc56b03b1018e23f82ad00c6102a1a5c47f01de1e0c42041d980720b0c1db832f002613d440481d907ca0d2c7f943e58046017485487a509960e247e98ff3203e40744278579225a40621dbcea11d823b741db90e31de50ede011821300ba0f740b3816505aa031a1d7c3a710b50d5e22f84650052401a1a5d0e320350bd617a88010d9d0cde1c28ed2861711fc4208eb110020fe41449059011d0b2e28184708553016c0278e12849f064419b421d8ade0c2a10ccf2502f23caa0cac47b08fa3caa0abc34b0b61042602c804d1c2d0306197803302ae04240608013043a004c201824f1d2a3bac09a8195075e086477687231ddd093e2018013004e132c16582c921360f92060c0c1076e0174013922d0fde) (ReplayFast.packedGroup 6 0x14ec006407986ae3b2a006c00d065501d60218fa6807f00940914033899e04141ea8114801b00342be80a300661cd4039832f007e0c3a019c00d014615f4019832f015a01cc03a80a111ea00bc15d86270e16169c0c686710cf201e41698d49079101e647a82bb031a0b9407684ad190a469c05081490c4e028c2be80e322de1b7c04581b1063a173c323850302b101d600680a3006601cc197811f0afa0c2403a80791f9e3f5c7ed80db1d7501e6006803301460cbc5f0807500e602b42be842300f201fc33e80b7215a07aa03fd0052012085478f40798afa0c6c03c83fd0cf901e66e2900906d63c7a03ac0a3082a01ce0218f8a80670034051857d0446106c564918f08ee12ac1d3844300660584103848f0a92148c29683cd014a0fdc10480b90242022483a8801101242b44268f131d7601d46df403380663e2a006c073023e2f8400683930c02124403c8ffd1fde3c741978ff71ff6017405d4079801a0e4c122860100e62f841978195013e0b3c012830f00ba29c419b400d80e62f8408f800d1f023ff47e68fef1d923c74197842305e2004c1358e1500f23fec248847f042a0dac61d8ff71b8608dc0ce40798af60aec643807e801b01cc08e82370aee46cc1978279057615942c98079024a003203cc0731f0601e47c8411d97c20914197811d0af60aec0c78209013e050c23e907510061e84426810314de3f3a0a1cf1300fe3c7a04fd00b1db23cb402e809e823b0bb40ca82d1059e41d4211802510020d641c2905f07620dcc8828ed2817711fc375814a81530fe485a407f909a04743d286e9100e0d1c5784079899201cc08f8245065e46cc02e829f04ee0aec24880791e023c3c1788f05187501e623e9093015204cc03c407385f20914039822b0b4a2d3412881c90d8a468413b826501da06248d4821722760112039c2f9048a01cc03f8fcd1fee3c747aa82f1099a47f47fd802f0b2e02ea04fc01306b101fe17c809f03c61334092813b220e165c1f6807f07f200bc05c8585032a0c946cf8f1300360a42092c6b1024a050a0f1cefd0626022204fc069013e3d7c70f8fd703c63b4a04fc09f099a0cfc178805b0286297c1ac8597005e3caa19fcf13067e38420a1c4cd00b615bc1ac8f24813f380c7a98efd00a211f401287250c7e165c04440739fba3ff476c8f2d1eca016c00980251f520fe40398e25220e0482039c05b00261ca43a581d1022e050c04f8072822b0bc402d8a5b022a044219fc04f06b10cb683f832390e2296a189c13b0626441a17cc2370aee46cc210859d014a46648b9421784561b143c58c4108121fb20f5c2f1042e0c8c0f58e1e801b3ff480590331e5a121453783f9002200348348e2485a30b447e742ed9ffa402c8168ab320650aa602e82a885a33f5c1a08fda859f3c7c79383411e550a561dd81551f2909be2bd81fd840210fc02240db89960174009857d06221bac2b58f1708fe256462e80db03fa27c2091c48102460f641d0426b83a20b8210bce232066074452d41eb80a23ec20a7c117029d078e08b81d1029f133406740a9804a11f442b40439f0a1744122814f008602a43148305101e1e1c01e820913523ebc1eb8f08815317441228043029e3dd4033c5a30121010e0a780430ba206cc1228f431e063e447c3813d0151010e2e88043048a019c7ba857d077a0cbc2e88e59080a3ac423b82ed245610ac2978f0315e211fc7c7414f83c617440a7803d1f0d078e7ba85d1048a053c085c629042d025e09a8096806717440a780331eea1744122814f0b42024631489de80cf010c0a782451f063e447a18f750b4a042c1bf820907f200bc7818e5910e607fc1b9875110661772021c14f048a024419781e31f063e4402185791f1e283c78140438cfa010c31384348087010c19e8067141e0dcc27a413d855611fc09e907483c709140a78091065e3e0c7ba803f8afa08ac05692392102352433382b701da1b1417c8451007e07ac620409182fe169420d826b22be024457485292412029405c820900d23c0c7a1833f1f1d010e0218a0f1f1d053e7c28f79029e078c7c88f75042609bc7a184cd059e3c0a137ce3104de392c26681dd05e21e943bc8807022241fc71e80cd07c9078e0a7824503c63de41de87ad065e3e4414a85790cfa42b40ee8f74852b0b447ba41e3829e3de412281e3052a15e40508f911eea3e0c20d8223065a01a42d9831a865b0f94196440d8b6e200a14acf751f220a547a6837307c90b06266821483c70914160857903c63c1a160cf751f220b047a182d182323e3a14ac47f0529078e1118042829f053c7bc83bd0f5a0cbc122857d1e060b447c782bb1f22469c10481e287fb42b4502862c85a33e4410ac2f123f9053e0a782d11cba3e947be832f0f5a08541678f0685a3091420686230419053e1228f830afa106c0b08207029e3de2103c41b231e0aec0c6803f05a1053e2be8ac908ee11247c8413d8e7604f208dc05d0992084c17881dd023a3eb410387a50dde1bb41fe8779100e0444089907f0236033423083e5029d052e0a59092881315340a4426b8e363dd2045c57d011609ac887417f8b4a106c8af817f15d10b468c7844323bd09160aa8f80815302a47c740718b4a07b41f6913b00e2467a102c599012905567c582051f0a3c0c23e80251e8611347c181551cb2)))) (q (q (ReplayFast.packedGroup 6 0x40a42ba8d490cfa00dc3bd80d30222010406180cd13cd007e05b81df08ca017c2648159068a00c42b48803003e07ca05bc125001605642b488030f421fa405b83d503d621247ad40fb88160424085820303c238848188d511ec2060408d877b01f640a20f1c477205242840ea8e7a83c3077c0ac856910061dd470d81811eb5042608581e30816080c02f81091ff240c426481e106b23ca20f0c4c90016373c12480d321be07e40c882930ec20ab4201839919790426084846503c2002c092846500be056487c85691006100c0f9c7e9016e0f540f5c2491cea22bc6e441e38216078c3328fef1c2e3b2c803800f245a20245f0845a83c7080c02f81e31ff205d48188e21004e1ca43ba81811ec1078e232819903c315a47f99021004e0d120e8d0171eb22f8411241c9851e46ea0e1c32d019a033a0e0c02306860b846ff40cb815a030c06589b881473b6c0518f30836305c409b82e504cd06a6013800f07d642a482c87a5104242320d3c2df1d263cf479a823d1e75066e076815b035106662b483b68327075c056418da252084c1df418981da06f40d441759c42003c76a416d9c2a003c76441679d9a003c70c41618d6a3842087c10f2029052e0a58e1082bf057c7e741598992116a0aac05b02a70144701414b809e3d4a0a3c35d0595051617f824a828707840b6825d0389026e30d844b0aa60ca457a40878ae602e40de870301360d54043413986f20db2095c023049904a679685e900c73cb4819834b00c504962b49020821315a47f940db9ffe07c48084057877a042406d40498092015c0288de282471e5c87f411d8c4a168c18186fd01f1043e39190108217109c806403b8426100401d4103832a117207cc2e70d7503a6108828d080a23c2072c0e51ed9039e0138023157503962b48f6a81c7008c05540bb8552057c7ab40b7899241ea05ac17102de073c0c880b48163015407140ad80b632ba054c0230795020e63381c080930124056407f87e63e1a032c00d064d0166012807e80930154209404380ba0bda01bc567050d00360068002804339640108f8100e608342ba82b5009100c6864880908b500867c28021006200dc2018444806f00c40218155041a1be401b84bd0ce6012201bc6f90ae6166c02c8403077a0e3c1e286f10fce11dc82c803680873e4426482c91e0500c61c78003083d00867ba800380063e1400180211cb201cc91f8adf00623c0c23e8f911ef2015c24180e71f0500c656f923f05763c0c7c08f911ef207c48d38f8304120b0a010c0031cb2000c7c78003010600c4010832f02523e0a018c0031e06000c041832f00aa02dc08f87ad008615dc00e847f026a0d9422e88011006427c144877501d2039445e810f053e0a94174830d067202c40a391a715f608240ff809307f2019401891d30e4e15242548af88107010c05b80bb010600842ce857700063de423d8f4301523e4205dc003008607c47c040b78fe2010a058cf451ef602ec7ce404380063e2c0018042815b0fa4726408b869a064c183402f8c460fc2001c3bb008e022c01780ad0162000c56f8123061e100c7d48038816302b4045802f016e000e00980b107623a44201800308fa10cc8498ea2816315ec0588094816f0cbc02a82af200a02dc78f40bb85e2038a056c02f011602b4010832f032a04ac1d840ad805e022c05d80ac81cf100c84940ad80422f84197864d00aa035c3f79009015a40ca05dc7f1065e065402a84bf08824012045c3bb008e09bc0178021011602ec3f880e6815302a415e40e78b3a004c76b8ed90106021408184b50f4a059c52d40bb811600bc05d801300420dcc7698ed9080e42d425a40bb811600bc1c7812500d1022e045802f01760474073847b043502ee2b5821b01763d6a073c4410749038e23f8816805f066c0178046812301542668956805f00bc045c57704020ad4022402f8772039c2be810b0116052c313802f057631848d38209023e0cbc5f0814701c6169c0488ca5048216a40d383330a860d6c07c827d090e18ec09c8f2102863cb209cc13510e61cfc09c8b0115fa051458140e3857606348d38c61005e189c2be8229038609f416e80e3090e211c0cc414b81ce052c1dd812302e60d841878039043613241b2414b8afa052c02240e782a6039c1dd41538afa07f2073c04502a600e402b81b30436007439487a1071212f42b580e702e9054e0d6857d02970cf4100410b82160ee20a4c47d20e904ae20184cb213104a62018fe481e3168407883d107a610740fd4125808a04ec1f6910709b20f0c21640e7835a0e940e880e68247015c02c8fce823b015c02a8f5281b7014c6f140bb8b4a008423d8256816f101c7d4401b8036361a056c4031fbd02966c885671b2502462be81f3234d01fe00e80171b19003600680a50b2a024403f40a5809201fc0068691082901fe006807f045616e2044c3f91f5101fe03f80890529028e8608dd4813f430c094812b0d71022604483b9001a1fc4044800d013e028c56080a5065e02b423e80250ad63fac2268fe0815b3c6478a8ab31e3502960818f531e26054c0ca80250b8643cc1fc804f220e3842051c6b1013f022404f800d1582028c1978195007200941d2844d061d028e0ca833b0b2a00e4012819b0521027e0228089801a022402187f11f3102260aa807f8aee) (q (ReplayFast.packedGroup 6 0x38bc91a40418692444c63788ee806f18a42d08e9d0f9a0c1408080f901f61c7c8e487190c5d00c623c800b005616841248677052e18a40b98031139603fc8898171006e02d402081c900c60ddc0de81270602012c73e83d71c850106889800b1396168414b862902e6099c3f582d705ca0d2432182e90d5206e48af804a806f092414b800b005600c407f8171039e444c0c883bd011a036c80a80a91e4100c6005802b0b42092433b8173006215fc0058249052e05cc01b8267052e18a41cd82b30d0a03ba018c00b0056168412482970c5205cc179911302e206441318041019600c40e4806301e210440fa81bd0aa21a8c1808701025a09f42378353097a180c1fc8421078e0a0c03e80a7020a39bc84d8e7c806305cc005802b0492032c88982970c52099c16b82e50692190c35482cd05060a5c01880b5058901061248297001600ac2d082f302e605c48898263032218a403b80410392018c078841103ea06f42a886a306021c04096827d08de0d4c30183f908420f1c03e80a71ce604161088140808300ac0058249008201dc0cb803080ef0a5c00f828101e210848ec81710a9601da046c05b06dd00ae005808d0b460c1474e802b069216e41a9814311de444a015c00b0c5202342d18e9d060a03e4082810102121c348e8802a8213002c04680fb0f95040608087ca820b0d6c2dc41018b460c143148e9d01f217dc2dc40fb860a168c3148ae7039616e407c811d0c2a0f7a018d1130e520644018408d811a11e2077c1010c861b5435284a9036d023612480fb05620234207800b01de3b5c0bc8ed0811b03ec1248297001618a40b981c9222605c405a8063011a14aa077c4232226064414b800b02e6099c16b8219033e1e7c3d29059218203bc6e840a984260aac15180a8811b1c54346808c81f7002c124842301f600de14b80370c5206ac0e4911302e22b4c08692230c860d24341865d06d211c207dc00b052e1c8c0b987eb02e2099c0e7839b05d206340dc4063a2420b6c1b882bf04f900de3148301057209f201ac063052e188c07d400b801600d401b8063852e188c0c28c21039205c40f2813701da018c17f8a470d19026e39487e9020900de01a82970016188c0c2817301f500d60058249006a16640f48c21039205c414991930336026c17f8231038d00d6124800b02e6074a005c037006a002c88981910212160c0a581611e26008c85487290f2e1dd4105829f06920ba47088fd11d763f7421c8f52821300d423c40fb8362444a071c47705c63c4c23e8fcc815f03f40b08fcd029606548794037848600d60058173006e02bc31182971416444c0b881f5026e0b94031815d01c6099c34680b505720d241748035033a012c72180230371038e535868c815f002c01b8583049102ae139827106bd00de00580fb021207c401b8297222605c41298e911da606440e780e2806f002c08481f101f600dc355829702e2094c0e78f2d143a40b201bc037001604241c780fb052e444c0b882530322073c00780ab0046053c77e40ab80a202ac65780ae8213042476c810901f600dc14b81711d923a440e78e9f06460522084c10901f6444c1298ffd032201440d4410981f60a5c889817104a606440e780cb00a2003c0d48caf1ea903ee07d8202819b42a406640fb801604241298051001e04ac07d4109840600dc0848253019601440078725215220241468ff71e4e1a748144109806e002c08482ad03aa04460cc817482130b3412984bd0196120c028800f100a030207dd0a903e2033614683e081873fec7378a9b1e39030622d81031ff1021e0ca863e806f05cc0858623052e00dc505911302e204dc0fa815d05ca018c05a82670d1a0ae41a4834d033a39ca031c55109661b949114037a02e042c0b3829702e23c8401b8f588083009c0118f308077208c7ac401f80b60144703400b80163f74121801f141611e200fcfcf1fa213240af81611e263d4c0118a6f071213d47e680c11fb5002e00f800b052e3ffc765900b02e200ec5f08f57039e070a01dc29702e23c7c7ab8037839e00da005c01f00160a5c7668ed9099205c474f81cf05e2296c19687a308be21740204037804602b2018c43b0f4241641d4819e8017007c14b862302e600c401b8a0b222605c409b819117c2073c172800b00763d94796834b206615e42b282670b4e109405a8e7e807700ec2c6806300461fac77e8e4319b2046c2128f2680c70e3c02f90a9195e0c4414683908077070c12f400b852e188c0b88a0b026e096488981f502ba0b940e7819102e6032c0058ffd1eca3cb401d8433205a018c73f8239010e099a005c00b0185032e013829c8187017c65789571eaa11f477e400b8016070c7aa8efd1b4e0b2431e83af1c9d00de01b805f052e188c889817104a606445f081cf001e16340618f651e5a04a401185e90af2076c8168387204d030e00780c300460b8477e40c380be32bc18880ab071502de01385ac80831af434f403780be0a5c889817104a606445f081cf03523ff47aa81c1044900c600f82970c46405c0188a0b02e204dc790811f1eb22f840e782590046032c06740319c323c8401181d0803f102c07d81090216080c00f80412062132401880368083008c794403780be42a44ab828d03c500c600f90310992354402f8473203a047c7b082f10236) (ReplayFast.packedGroup 6 0x1bc45a4029800a002c2ba85770101009e002800b0aea009c1bd40058aee01340028009804a3c42002c5771f7e159c7e08733008a01342b98fc708f6011c01f80050b06383c02880091b7200ec01480511f8e11ec4ab800f1d6500a625e80631f9213347a84005809a15dc7dd800507f60ffc01440058aee3eec7df85671f821ccc2b98fc7009a011484d8005097a012c7e440298aee15cc01f8045008e01347e3847b0e663efc2b38fbb1d66017c0d98029008219542018e5e80833f0401490f3001e0c840208e0e80533f046888d1508be118423180290f8a3f240b587f3099217cc1f1404b807e15dc01486d30ce6012c2f18147186d01362ba85771f71011e2ba85771f7201142b985770abe01847e38fb70c6a19b472f822700d61c94026804680d73acc062800f0192383a030c0450ae615dc7e38fb71f7611ec7a884cb00ba2104400880320be1dd441c8e5f04664314174830502263f2409986d10009011e70783810e6501162bb8fbc807f15dc10f800b03b100660128854802344ec1f69107233e01c405c8098800300fc000807d062a011a000c02b007e01840088019000e1094000806b0046011402d833a80d73a4477e8f2d1e4e3364266811902363cac0368f1e808b0f741424001800e002c0008013096a3b6476981dd02ca0b5200cc01900fa002c18a82fc803300642b5805f2002106c8838044803317c42b5856f001640646e4821f0032188c1ee86370509004601f807700d6004403ec56b07b639d2035cde3062a01aa03bc02b007e15ac70d856b000e011481080770b2e457c25e8ecf04d63d6a03bc56b2002002c00390211d9e01f4197406b87b6378a030c3bb007f00fc0058072807f00ac0058575045e01e2015c02b00c2002c01f802080c3002c110403f862a0f6a015c09d000e032c015803f00c23ff47648f551e3a1334009805b07ca096c7fb84831ff50186003833b00b60184854922f0f4a2024035807707ba40b203bc1dd02923c9a035c4830b3a021a030c0070016004c18d806906fa3b6403b814905e210a4769403f800e3fc480b86811e423d641f2805b202200fc241901480570274065800708462f8404f802b1ffa34f469c8ec91eaa3c747f782f10026046c04d830b00c20d144ab84470d4e10bc2318461041e01aa015c423000e002c050802b245a2024053808d20160a9c816408d85e205240468f1e814f108c0058007014200ac916880901ae029c819862705de0482053c149020615bc41f8f248057002c00983b1063601a41be802b05ea3b4c1b9856f0c4e0bbc76840a19dfa12d41ac409f97c2108c7f890171ffe3b3434081d11e423d6404d82610e5238641ea87a50eea045204ec00b02e609147c0841f00163e14781847d1e86016c26582f51f1e027431382ef1f223e241788149081a035204ec00b007a0b1a049c4c90272059412d408fa056087409d8163220d0236793843d1e59021600383e681030ef420f403f804e0aac1308123007d01f6267826a80f3002c10f40778b3a1084307406d883602e4050809c80c719cc1a8922880772ad401d404b8b361b4c01490df03f2012c2e6850305360a6423881890a961c0426d86728097166c36990df01a607e42e482990c2606ba015c4010426017c015879f0fce031c36b83c08083437c0fc829b0ec100ee0ad8799033500c6007804f224d00ae82c905f004e0e5412783188017002c0158037071a00c201bc29709c618a414b86d30c860954180816f05ca0e72018c02b0062160c01880370076010407e814b02c23c4c7ec8f531d7638447eb802303de045c261875d211e12f406890f701c6037c0978e66808304ac088800b00823d7c8148ed31e4e48bc2328809030e11647fb80ff205500ee7e8803702ce00ea020c82302a6204a01bc031090607c4065803703e200ac241800b0ba21654020804b02aa002c01581f10196120c854843b0e4a1e5c14480631e3a030c7fd8421011d018e2ca80868097032c0b681750d5e0edc1d1819505563fb404288448083032c7908e192026043c766900d1fe20aac1f5867b0902194201bc0af1fa100c6121802b006e072400585950c5205cc018804121be0a4c0cd830100c601b403d856502e6012c19a83d7049901b601590df052607e4018842300f6142c05390111ffe39cc07a80e880c7072486f82930336165431486fd00f608fc28e80aa808300dc0188423022204ac066403b8076008c7904031884600ac0e4800b0b2a18a431b883f0062437c06981f9052606440cd876106021c0428e80e70d761acc25e86d900820a7c1af80810412142c1ea817b014e1e5c3a8907320f63d5c7388093026a3c7a020c0e702fa1e5c403804102fa1e5c8398fff0f8221ba018c02b001618a431b8595013e00c41ba83010e021aec35986d909b615342a585290a4a0ecc09f806d017901060608202806f010401b403b8076404201bc2430bde00dc05d87eb019900de01b80418056034c86f829303f205cc88482690a1500de005802b0c5218dc05b810b001600ac41f86290c6e02ec0208079006d0106005802b107e042c05d86290c6e17bc392880904060cd406084cb05b203941238510806f17bc7f787250d86069a018c1c90336056c17d82930db60cc2015c00b0c5200ac2d08031060a1f3474e82510286010407c80fb006e))) (q (q (ReplayFast.packedGroup 6 0x3431180050022086c23f813d1da639e402a838480230034311800f0d22002c0048007000a00040088013002e0054185821a802f05fc20d860e8027003c266869100160024003802304a601a4027856b0712407a008c00f0d22001c0068623000a002c00480230006000400b8015002204f47698ff7002610dc0478252802313341b98ffb06b20e7c02780111c45005e011800b06160dcc81580511ff50056804813d2009001600080050ded0026000800900e5003e0058001010a01cc01d8f90800f002c00382050001001e0008adf1986002c0398007004600042b58095050a0dec7ad8ecf204211f453884cd070a400402780bf04a5003603c800303b10026010859f0079000e000800d15ba319c0bb8ae701da0bfc15b822907ea09f40b481c48003003c7ad800f04da005c000800d002a05bc0c88aa5001e000c0048e9f1b4e011c7aa4017801e3bf200ac00f1eb60004006829704da003e007805b0002003400e8c670006005400f829700120dc415b80431bee2a940cf808b037e1e7c3d2818f20be001400b90c11db23b5c1608ed2802f3c8c78e819501c100561268001001a007419a800f00020034001820304920054552817121be011420c81cf1bee005c2b48465065a408200bd0311b9e005c0564015800200341248203000611fc007805b04fe09d40a683e10582005420588411566423c87d80190ad240c455e8ff880333fcc3dd8dc8802b000400682490406000c007805b0b2e160c4ef80150ffe423c3ad90fb003215a40c540198b2e40c40168dce802b117487b84bd02ea3fe404483d2801f090c0018f131d7600040068fd3003e0a5c889800900862a940c88fcd008e06fa004c001001a007c2a180428003005400180011f6e3d447598f111f72016c399847d004a00240078fbb0092132c7e380d700820e0a007c0250b2e009c2d08fc11c1e3f2400781928013006c00080031e2200547dc802508fa3d447db805b1d6615940028fc3001211347e08fbb004e383c00781d71f52458c01840098002000c7888f51002a3ee47db801b0aca00147e187331d6600247dd85831c1e003c00c401b8002000c7a887331f6e188c31491e315da00a47e44015800200547e481d91f7e1ccc2b380371f81005600180011ea23acc00a8e0f022e3edc26682f104d603647ba8aed052e28e406740158056005400180011f6e3d447888fc100363f0c01f883f084a3f247e38e5f05e202c200dc00300023d447db8f11002a3f040178fbb099600ac00d807b0e6500be2c19107228207c4062802e805700540008fb706423d447888fc100563eec883914103e200be1fc8e5f0f0a3f0a015c00300023d441908fb71e2236e400b922f0fde3acc02d90c10f4a43ec3bb80151f82132c019836b1f920fbc7e340158002219a001c0011f7a00347e8810b052e444c5528171032e073c00f80f30006016c00a8f708007003402182e9052e2a94001819f234e1e9489486110145007e006911303420a5c0b88623003a319c1cb804501da0434569815122dd0056006842300b6007c2c1834e8007082411a81bb00061e9485480150861007601782bb00550006000800b003a3de2004c47d001101260048fc300920762004c0090899012628980491f6e079c88a838d1f81012626588411012001430f88271e223acc7e48025245e0e1c0e185b51f810106399847b090a210420088031f861dd43d087e9000a079c7db81d9104e00cc7e440278626310a00cc597004a48bc00c401b9cbe006c04b401d800206b200dc01d0046397a001c05700060104017801b1b1e390c71c80eb18ce03dc0138e6f1d0e12042488e8507560ed44ea402f98ce15ec31382bb02de09f429c81708037009c7378e430082015c0018c6700361244017862301ee0294026847d0d7e117c322871d13aa03ac71a404180060a5c017402b852e15ec0838183031d009e001804100360a2c0158c670c460a5c013912b0e3a0baa015cc670056020a020c01b005e019c2be8003052e272c6fb804105760372020c2971bee0e5c314911302e2012c5698151069100be145801b80360a8473d8003005e282c0204043856e0d22020c2a11cf62b5c02b8052805f0a840178e7a8037006c737402b852e00ac0b8401b800601041508e7b0006282c0218003054239ec02b829702e201140e782b706920ba41c7801b062e44a47334043800601242c180431c9d015e1508e7b0006069488940539ce60c5c73f8d8b1ce2390c264805706cd01462008130809b0eac73a404b86020bec0d140478756055a00dc05900363912020cc6700822b740a2404582de05c40fb81a280832b7402081c7231606d2020c22d038d00fe002853a807b43140028ad0807700143e5402d8c52319c2c181a51de200ec57f802d0c3217148e583ce8077319c0ad8ef080570aec2bd8349031e0c7c0454029839e0cb2013c13702e100160028575005215ac013802b1fa5009e0148005004e0eec01d830f000e15ac810857500160dec2b9841708f6025431a80bf1cea01fc0488f5a8077001c2b590210aea002c1bd8573082e025411d84c91cea00ac0d683ad03da386c03f805301ad00a6002800b004e3e1c7c28029007a002c7c1857506f615cc20b847b004202547c884c900023de41d690c5065e07b4174805d1c12210428989571006) (ReplayFast.packedGroup 2 0x1c0008adf0b3e001401e862304f6247c01081cd04121a04854879721d60d8a007cf59000f001c0018733001b00340018001071a00d488980010c4600143e585b9060a02cc1a440078016002419d8007001a188c002800b0012000400780110b4a166400a805d01260e7a008c00f099a002c00480070046)) (q (ReplayFast.packedGroup 1 0x1c00280030016003c03a86350041000e00380031f7900160018007000a002c7de4005800a001c0324005800e001403a800f800e0eea002c023001e) (ReplayFast.packedGroup 0 0x10072003400440018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25699 : (runProg 6 (evenMask 217) (s25699,get4 s25699 0) p25699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h34 h50 h66 h73 h77 h89 h98 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s25699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R (R (R Z7742 u34 34) u98 98) u116 116),(R u1 Z3 1)⟩,⟨Z1144,Z5061,Z1144,Z1144⟩,⟨Z1989,Z5601,Z1989,Z1989⟩,⟨Z2836,(R Z6934 u77 77),Z2836,Z2836⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4734,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1321,Z5155,Z1321,Z1321⟩,⟨Z2209,(R Z6005 u116 116),Z2209,Z2209⟩,⟨Z3078,(R Z7145 u105 105),Z3078,Z3078⟩⟩,⟨⟨Z622,Z4832,Z622,Z622⟩,⟨(R u89 Z1505 89),Z5305,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2378 112),Z6365,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,(R Z7308 u75 75),Z3252,Z3252⟩⟩,⟨⟨Z967,Z4946,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5411,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 Z2639 50),(R (R Z6721 u34 34) u98 98),(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3454,(R (R Z7522 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R (R (R Z7758 u34 34) u98 98) u116 116),(R u1 Z101 1)⟩,⟨Z1177,Z5079,Z1177,Z1177⟩,⟨Z2019,Z5658,Z2019,Z2019⟩,⟨(R u113 Z2924 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4753,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1368,Z5193,Z1368,Z1368⟩,⟨(R u48 Z2254 48),Z6122,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7196 u74 74) u77 77) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z681,Z4871,Z681,Z681⟩,⟨(R u96 Z1548 96),Z5331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),Z6430,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3317,(R (R (R (R Z7355 u34 34) u75 75) u98 98) u105 105),Z3317,Z3317⟩⟩,⟨⟨Z1016,Z4970,Z1016,Z1016⟩,⟨(R (R Z1814 u67 67) u97 97),Z5438,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2724 113),(R Z6770 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z187,Z3854,(R (R Z7797 u105 105) u116 116),Z187⟩,⟨Z1198,Z5105,Z1198,Z1198⟩,⟨(R u112 Z2058 112),Z5745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),(R Z7056 u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z405,Z4785,Z405,Z405⟩,⟨Z1413,Z5230,Z1413,Z1413⟩,⟨Z2305,(R Z6186 u74 74),Z2305,Z2305⟩,⟨Z3164,(R (R Z7232 u74 74) u116 116),Z3164,Z3164⟩⟩,⟨⟨Z748,Z4912,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5357,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z6542 u34 34) u98 98) u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3339,(R (R Z7384 u75 75) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z1070,Z4994,Z1070,Z1070⟩,⟨(R (R Z1894 u33 33) u53 53),Z5480,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2775,(R Z6823 u116 116),Z2775,Z2775⟩,⟨Z3589,(R (R Z7592 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3872,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5136,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2140,(R Z5887 u74 74),Z2140,Z2140⟩,⟨Z3034,Z7098,Z3034,Z3034⟩⟩,⟨⟨Z531,Z4805,Z531,Z531⟩,⟨(R u96 Z1452 96),Z5263,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z6270 u75 75) u116 116),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3206,(R Z7263 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z894,Z4929,Z894,Z894⟩,⟨(R u32 Z1628 32),Z5384,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),Z6582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,(R (R (R Z7450 u34 34) u77 77) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z1122,Z5032,Z1122,Z1122⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨Z2816,Z6889,Z2816,Z2816⟩,⟨Z3651,(R Z7661 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,(R (R Z7746 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨Z1997,Z5609,Z1997,Z1997⟩,⟨Z2840,(R (R Z6949 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z308,Z4738,Z308,Z308⟩,⟨(R Z1328 u25 25),Z5164,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2232,(R Z6038 u75 75),Z2232,Z2232⟩,⟨(R Z3100 u116 116),(R Z7158 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z634,Z4842,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5315,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z6398,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3260,(R (R Z7314 u75 75) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4952,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5418,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 Z2644 50),Z6734,(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3463,(R (R Z7526 u34 34) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R Z7763 u34 34) u98 98),Z141⟩,⟨Z1185,Z5083,Z1185,Z1185⟩,⟨Z2025,Z5687,Z2025,Z2025⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7015,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z354,Z4758,Z354,Z354⟩,⟨Z1378,Z5197,Z1378,Z1378⟩,⟨(R u112 Z2269 112),Z6138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,(R (R Z7208 u74 74) u105 105),Z3141,Z3141⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4878,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z5335,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),Z6458,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3321,(R (R (R Z7359 u34 34) u75 75) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z1027,Z4974,Z1027,Z1027⟩,⟨Z1827,Z5447,Z1827,Z1827⟩,⟨Z2734,(R (R Z6787 u77 77) u116 116),Z2734,Z2734⟩,⟨Z3527,(R Z7551 u105 105),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3859,(R (R Z7820 u105 105) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5113,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z5770,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7064 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z475,Z4791,Z475,Z475⟩,⟨(R u32 Z1424 32),Z5242,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,(R Z6198 u74 74),Z2312,Z2312⟩,⟨Z3179,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3179,Z3179⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4916,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1598,Z5365,Z1598,Z1598⟩,⟨(R u112 Z2472 112),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3372,(R (R Z7404 u77 77) u105 105),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5002,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1900,Z5487,Z1900,Z1900⟩,⟨(R Z2782 u114 114),(R (R (R Z6842 u34 34) u98 98) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3614,(R (R Z7596 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨Z3042,Z7110,Z3042,Z3042⟩⟩,⟨⟨(R Z538 u9 9),Z4812,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1466,Z5267,Z1466,Z1466⟩,⟨(R u48 Z2350 48),(R Z6282 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,(R Z7270 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z920,Z4933,Z920,Z920⟩,⟨(R u32 Z1636 32),Z5391,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6602 u105 105),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3433,(R (R Z7454 u77 77) u105 105),Z3433,Z3433⟩⟩,⟨⟨Z1128,Z5038,Z1128,Z1128⟩,⟨Z1958,Z5544,Z1958,Z1958⟩,⟨Z2821,Z6897,Z2821,Z2821⟩,⟨Z3665,(R (R Z7667 u105 105) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3716,(R (R (R Z7750 u34 34) u98 98) u105 105),(R u1 Z41 1)⟩,⟨Z1160,Z5069,Z1160,Z1160⟩,⟨Z2006,Z5618,Z2006,Z2006⟩,⟨Z2866,(R (R Z6972 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z320,Z4743,Z320,Z320⟩,⟨(R u89 Z1337 89),Z5171,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z6062 u34 34) u98 98),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3105,(R (R (R (R Z7178 u34 34) u74 74) u75 75) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z643 u9 9),Z4854,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1530 32),Z5319,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),(R (R Z6409 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨Z1770,Z5423,Z1770,Z1770⟩,⟨Z2648,(R Z6742 u116 116),Z2648,Z2648⟩,⟨Z3500,(R (R Z7530 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z154,Z3823,(R (R Z7767 u34 34) u98 98),Z154⟩,⟨Z1189,Z5092,Z1189,Z1189⟩,⟨(R u48 Z2035 48),Z5718,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z7039 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z372,Z4767,Z372,Z372⟩,⟨Z1385,Z5202,Z1385,Z1385⟩,⟨(R u112 Z2279 112),Z6154,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3152,(R Z7215 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R Z723 u74 74),Z4889,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1570,Z5343,Z1570,Z1570⟩,⟨(R u112 Z2436 112),Z6474,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3325,(R (R Z7363 u75 75) u105 105),Z3325,Z3325⟩⟩,⟨⟨(R Z1041 u116 116),Z4981,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1853,Z5458,Z1853,Z1853⟩,⟨Z2749,(R Z6799 u105 105),Z2749,Z2749⟩,⟨Z3533,Z7557,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R Z7837 u116 116),(R u1 Z200 1)⟩,⟨(R u32 Z1215 32),Z5118,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z5801,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7073 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z481 u9 9),Z4797,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1431 32),Z5252,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2316,(R Z6238 u75 75),Z2316,Z2316⟩,⟨Z3184,(R (R (R Z7252 u34 34) u74 74) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z5374,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),(R (R Z6559 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3388,(R (R (R Z7413 u34 34) u77 77) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z1101,Z5013,Z1101,Z1101⟩,⟨(R (R Z1922 u69 69) u97 97),Z5511,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2787,(R (R Z6846 u34 34) u98 98),Z2787,Z2787⟩,⟨Z3618,(R (R (R Z7645 u34 34) u98 98) u105 105),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5145,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z5973,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3047,(R (R Z7129 u34 34) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z590,Z4818,Z590,Z590⟩,⟨Z1486,Z5280,Z1486,Z1486⟩,⟨(R u48 Z2360 48),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R (R Z7277 u74 74) u105 105),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4937,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6614,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3439,(R (R (R Z7468 u77 77) u105 105) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z1134,Z5050,Z1134,Z1134⟩,⟨(R Z1971 u98 98),Z5565,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2828,(R Z6908 u74 74),Z2828,Z2828⟩,⟨Z3671,(R (R (R Z7734 u34 34) u98 98) u105 105),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3735,(R (R (R Z7754 u34 34) u98 98) u116 116),(R u1 Z91 1)⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨Z2015,Z5627,Z2015,Z2015⟩,⟨Z2890,(R (R (R Z6994 u34 34) u98 98) u105 105),Z2890,Z2890⟩⟩,⟨⟨Z336,Z4749,Z336,Z336⟩,⟨Z1348,Z5184,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6098,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R (R Z7184 u74 74) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z677,Z4864,Z677,Z677⟩,⟨(R u32 Z1534 32),Z5326,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),Z6418,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7339 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z999,Z4966,Z999,Z999⟩,⟨(R (R Z1791 u33 33) u51 51),Z5433,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2714 113),(R Z6751 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3506,Z7535,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z7775,Z160⟩,⟨Z1194,Z5100,Z1194,Z1194⟩,⟨(R u48 Z2045 48),Z5733,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R (R Z7046 u74 74) u105 105),Z2984,Z2984⟩⟩,⟨⟨Z380,Z4777,Z380,Z380⟩,⟨(R u89 Z1399 89),Z5217,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2286 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3156,(R Z7226 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z737,Z4907,Z737,Z737⟩,⟨(R u32 Z1575 32),Z5351,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,(R Z7373 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4986,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1869 u116 116),Z5466,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2758 u53 53),(R (R Z6808 u34 34) u98 98),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3564,(R (R Z7588 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1221 32),Z5126,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5827,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3030,(R (R Z7085 u34 34) u98 98),Z3030,Z3030⟩⟩,⟨⟨Z519,Z4801,Z519,Z519⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,(R (R (R Z6255 u34 34) u75 75) u98 98),Z2335,Z2335⟩,⟨Z3192,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4925,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),Z5380,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),(R (R Z6566 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3399,(R (R (R (R Z7446 u34 34) u77 77) u98 98) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1932,Z5516,Z1932,Z1932⟩,⟨(R (R Z2809 u51 51) u53 53),Z6851,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3644,(R (R Z7649 u34 34) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z293,Z3884,Z293,Z293⟩,⟨(R u89 (R u73 Z1296 73) 89),Z5150,(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,⟨Z2198,(R (R Z5990 u34 34) u98 98),Z2198,Z2198⟩,⟨Z3051,(R (R Z7133 u34 34) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4826,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u89 Z1497 89),Z5293,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2364 48),Z6353,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,(R Z7288 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4942,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5402,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2615 113),(R Z6670 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3447,(R (R Z7502 u34 34) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z1140,Z5057,Z1140,Z1140⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨Z2832,(R Z6915 u74 74),Z2832,Z2832⟩,⟨Z3680,(R (R Z7738 u34 34) u98 98),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R (R Z7743 u34 34) u98 98),(R u1 Z4 1)⟩,⟨Z1145,Z5062,Z1145,Z1145⟩,⟨Z1990,Z5603,Z1990,Z1990⟩,⟨Z2837,(R (R (R Z6936 u34 34) u77 77) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R Z299 u66 66),Z4735,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1322,Z5157,Z1322,Z1322⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨Z3081,(R Z7146 u116 116),Z3081,Z3081⟩⟩,⟨⟨Z627,Z4833,Z627,Z627⟩,⟨Z1507,Z5306,Z1507,Z1507⟩,⟨(R u112 Z2385 112),(R Z6377 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3255,(R (R (R Z7310 u34 34) u75 75) u98 98),Z3255,Z3255⟩⟩,⟨⟨Z969,Z4948,Z969,Z969⟩,⟨(R u96 Z1652 96),Z5413,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2640 50),(R Z6725 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3455,(R (R Z7523 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R (R Z7760 u34 34) u98 98),(R u1 Z102 1)⟩,⟨Z1178,Z5080,Z1178,Z1178⟩,⟨Z2021,Z5665,Z2021,Z2021⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z6999 u34 34) u98 98),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4754,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1369,Z5194,Z1369,Z1369⟩,⟨(R u48 Z2255 48),(R (R Z6130 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3133,(R (R Z7201 u74 74) u77 77),Z3133,Z3133⟩⟩,⟨⟨Z694,Z4875,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5332,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z6434,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z1017,Z4971,Z1017,Z1017⟩,⟨(R (R Z1815 u67 67) u97 97),Z5442,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2725 113),(R Z6771 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3522,Z7544,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3855,(R Z7804 u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨Z1199,Z5106,Z1199,Z1199⟩,⟨(R u112 Z2061 112),Z5746,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),(R (R (R Z7058 u34 34) u75 75) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z470,Z4786,Z470,Z470⟩,⟨(R u32 Z1414 32),Z5234,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2308,(R Z6188 u74 74),Z2308,Z2308⟩,⟨Z3165,(R Z7233 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z749,Z4913,Z749,Z749⟩,⟨(R u32 Z1580 32),Z5361,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z6545 u34 34) u98 98) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3341,(R (R (R Z7401 u34 34) u77 77) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z1083,Z4995,Z1083,Z1083⟩,⟨(R (R Z1896 u33 33) u53 53),Z5481,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2776,(R (R Z6839 u34 34) u98 98),Z2776,Z2776⟩,⟨Z3591,(R (R Z7593 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z249,Z3873,Z249,Z249⟩,⟨(R u96 Z1238 96),Z5138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2143,Z5899,Z2143,Z2143⟩,⟨Z3035,Z7099,Z3035,Z3035⟩⟩,⟨⟨(R Z533 u9 9),Z4806,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1456 96),Z5264,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z6272 u75 75) u116 116),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3207,(R (R Z7265 u74 74) u105 105),Z3207,Z3207⟩⟩,⟨⟨(R u50 Z896 50),Z4930,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1629 32),Z5385,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3428,(R (R (R Z7451 u34 34) u77 77) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z1124,Z5034,Z1124,Z1124⟩,⟨(R Z1950 u34 34),Z5541,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2818,(R (R Z6891 u34 34) u98 98),Z2818,Z2818⟩,⟨Z3654,Z7663,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7747 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1149,Z5066,Z1149,Z1149⟩,⟨Z1998,Z5610,Z1998,Z1998⟩,⟨Z2841,Z6951,Z2841,Z2841⟩⟩,⟨⟨Z309,Z4739,Z309,Z309⟩,⟨(R Z1330 u25 25),Z5166,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2236 u105 105),Z6045,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3101,(R Z7159 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z638,Z4843,Z638,Z638⟩,⟨(R u32 Z1521 32),Z5316,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),Z6400,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3261,(R Z7315 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4953,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5420,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,(R (R Z6738 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3465,(R (R Z7527 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3810,(R (R Z7764 u34 34) u98 98),Z146⟩,⟨Z1186,Z5086,Z1186,Z1186⟩,⟨Z2027,Z5712,Z2027,Z2027⟩,⟨Z2946,(R (R Z7016 u105 105) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4760,Z359,Z359⟩,⟨Z1380,Z5198,Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R Z6142 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3144,(R (R Z7209 u74 74) u116 116),Z3144,Z3144⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4883,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1559 96),Z5339,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z6462,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z1029,Z4975,Z1029,Z1029⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨(R u50 Z2745 50),(R Z6790 u77 77),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3528,(R Z7552 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3860,(R (R Z7821 u105 105) u116 116),(R Z193 u66 66)⟩,⟨(R u32 Z1206 32),Z5114,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z5772,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R Z7068 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z476,Z4792,Z476,Z476⟩,⟨(R u32 Z1425 32),Z5247,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R Z6202 u74 74),Z2313,Z2313⟩,⟨Z3180,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u77 77),Z4917,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1599 96),Z5366,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R (R Z6550 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3375,(R Z7406 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5004,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),Z5493,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2783 u114 114),(R (R Z6843 u34 34) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3615,(R (R Z7612 u105 105) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5142,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2161 u34 34),Z5958,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3043,(R Z7112 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z567,Z4813,Z567,Z567⟩,⟨Z1474,Z5271,Z1474,Z1474⟩,⟨(R u48 Z2351 48),(R Z6286 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3222,(R (R (R Z7272 u74 74) u105 105) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4934,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5392,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6603 u105 105),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3434,(R (R Z7455 u77 77) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z1129,Z5041,Z1129,Z1129⟩,⟨Z1959,Z5547,Z1959,Z1959⟩,⟨Z2822,(R (R Z6901 u74 74) u75 75),Z2822,Z2822⟩,⟨Z3666,(R Z7674 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3719,(R (R (R Z7751 u34 34) u98 98) u105 105),(R u1 Z43 1)⟩,⟨Z1161,Z5070,Z1161,Z1161⟩,⟨Z2007,Z5620,Z2007,Z2007⟩,⟨Z2870,Z6974,Z2870,Z2870⟩⟩,⟨⟨Z321,Z4744,Z321,Z321⟩,⟨(R u89 Z1338 89),Z5173,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2240 u75 75),Z6066,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3108,(R (R Z7180 u74 74) u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z644 u9 9),Z4860,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1531 32),Z5320,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z4958,Z992,Z992⟩,⟨(R (R Z1786 u33 33) u51 51),Z5424,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2708 113),Z6743,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3501,Z7531,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z155,Z3824,(R (R Z7768 u34 34) u98 98),Z155⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨(R u48 Z2038 48),Z5720,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2973,(R Z7041 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z377,Z4769,Z377,Z377⟩,⟨(R u89 Z1390 89),Z5203,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2280 112),Z6158,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3153,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3153,Z3153⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨Z1572,Z5344,Z1572,Z1572⟩,⟨(R u112 Z2437 112),Z6478,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3326,(R (R Z7364 u75 75) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z1042,Z4982,Z1042,Z1042⟩,⟨(R (R Z1865 u98 98) u116 116),Z5459,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2750,Z6802,Z2750,Z2750⟩,⟨Z3536,Z7559,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1216 32),Z5119,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z5817,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7074 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z484 u9 9),Z4798,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1432 32),Z5253,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2318,(R Z6242 u75 75),Z2318,Z2318⟩,⟨Z3189,(R (R (R Z7253 u34 34) u74 74) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4922,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z5375,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3394,(R (R (R Z7424 u34 34) u77 77) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z1102,Z5014,Z1102,Z1102⟩,⟨(R (R Z1923 u69 69) u97 97),Z5512,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2795,(R (R Z6847 u34 34) u98 98),Z2795,Z2795⟩,⟨Z3619,(R (R (R Z7646 u34 34) u98 98) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5146,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z5977,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3048,(R (R (R Z7130 u34 34) u98 98) u105 105),Z3048,Z3048⟩⟩,⟨⟨Z591,Z4819,Z591,Z591⟩,⟨(R Z1488 u25 25),Z5285,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2361 48),(R Z6314 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R (R Z7279 u74 74) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z936,Z4938,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5397,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2612 113),(R Z6646 u105 105),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3443,(R (R Z7469 u77 77) u105 105),Z3443,Z3443⟩⟩,⟨⟨Z1137,Z5052,Z1137,Z1137⟩,⟨(R Z1972 u98 98),Z5566,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2829,(R Z6909 u74 74),Z2829,Z2829⟩,⟨Z3672,(R (R (R Z7735 u34 34) u98 98) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3756,(R (R (R Z7755 u34 34) u98 98) u116 116),(R u1 Z92 1)⟩,⟨Z1172,Z5075,Z1172,Z1172⟩,⟨Z2016,Z5631,Z2016,Z2016⟩,⟨(R Z2891 u116 116),(R (R (R Z6995 u34 34) u98 98) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4750,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1351,Z5185,Z1351,Z1351⟩,⟨(R u48 Z2247 48),(R Z6102 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7186 u74 74) u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4866,Z678,Z678⟩,⟨(R u32 Z1535 32),Z5327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z6422 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7341 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z4967,Z1005,Z1005⟩,⟨Z1796,Z5434,Z1796,Z1796⟩,⟨(R u113 Z2718 113),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3510,Z7537,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,Z3831,(R (R Z7776 u105 105) u116 116),Z161⟩,⟨Z1195,Z5101,Z1195,Z1195⟩,⟨(R u48 Z2047 48),Z5738,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R (R Z7047 u74 74) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z385,Z4778,Z385,Z385⟩,⟨(R u89 Z1401 89),Z5224,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2287 112),(R Z6178 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3157,(R (R (R Z7228 u34 34) u74 74) u98 98),Z3157,Z3157⟩⟩,⟨⟨Z738,Z4909,Z738,Z738⟩,⟨(R u32 Z1576 32),Z5353,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2459 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3333,(R Z7374 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4990,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5472,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2762,(R Z6811 u105 105),Z2762,Z2762⟩,⟨Z3566,(R (R Z7589 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3869,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1229 96),Z5127,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5846,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7086,Z3031,Z3031⟩⟩,⟨⟨Z520,Z4802,Z520,Z520⟩,⟨(R u96 Z1446 96),Z5260,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6258 u75 75),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3193,(R (R Z7258 u74 74) u105 105),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z5381,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),Z6570,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3412,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z1116,Z5020,Z1116,Z1116⟩,⟨Z1934,Z5520,Z1934,Z1934⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6863 u105 105) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3645,(R (R Z7650 u34 34) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3885,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u89 (R u73 Z1299 73) 89),Z5151,(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3054,(R (R Z7134 u34 34) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4828,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u89 Z1499 89),Z5298,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2375 112),(R (R Z6361 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,(R Z7292 u74 74),Z3249,Z3249⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4943,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5404,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2616 113),Z6686,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3449,Z7503,Z3449,Z3449⟩⟩,⟨⟨Z1141,Z5058,Z1141,Z1141⟩,⟨Z1978,Z5591,Z1978,Z1978⟩,⟨Z2833,(R Z6918 u75 75),Z2833,Z2833⟩,⟨Z3684,(R (R Z7739 u34 34) u98 98),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R (R Z7744 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z1146,Z5063,Z1146,Z1146⟩,⟨Z1993,Z5607,Z1993,Z1993⟩,⟨Z2838,(R Z6938 u77 77),Z2838,Z2838⟩⟩,⟨⟨Z300,Z4736,Z300,Z300⟩,⟨Z1324,Z5158,Z1324,Z1324⟩,⟨Z2212,(R Z6034 u74 74),Z2212,Z2212⟩,⟨Z3082,(R (R Z7152 u105 105) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z628,Z4837,Z628,Z628⟩,⟨(R u89 Z1510 89),Z5313,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2386 112),(R Z6378 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3258,(R Z7311 u75 75),Z3258,Z3258⟩⟩,⟨⟨Z971,Z4950,Z971,Z971⟩,⟨(R u96 Z1653 96),Z5414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2641 50),(R Z6731 u74 74),(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3456,(R (R (R Z7524 u34 34) u98 98) u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R (R Z7761 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z1180,Z5081,Z1180,Z1180⟩,⟨Z2022,Z5666,Z2022,Z2022⟩,⟨(R u113 Z2930 113),(R (R Z7000 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4755,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1370,Z5195,Z1370,Z1370⟩,⟨(R u48 Z2260 48),(R (R Z6132 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3135,(R Z7202 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z695,Z4876,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5333,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3319,(R (R (R Z7357 u34 34) u75 75) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z1018,Z4972,Z1018,Z1018⟩,⟨(R (R Z1817 u67 67) u97 97),Z5443,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2726 113),(R (R Z6772 u75 75) u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3524,Z7545,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3856,(R (R Z7818 u105 105) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1200,Z5107,Z1200,Z1200⟩,⟨(R u112 Z2064 112),Z5760,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),(R Z7059 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z471,Z4789,Z471,Z471⟩,⟨(R u32 Z1418 32),Z5236,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2310,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2310,Z2310⟩,⟨Z3167,(R Z7234 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4914,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z6546 u34 34) u98 98) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3352,(R Z7402 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4996,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5482,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2780,(R (R Z6840 u34 34) u98 98),Z2780,Z2780⟩,⟨Z3608,(R (R Z7594 u34 34) u98 98),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z258,Z3874,Z258,Z258⟩,⟨(R u96 Z1241 96),Z5139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,Z5903,Z2146,Z2146⟩,⟨Z3037,Z7103,Z3037,Z3037⟩⟩,⟨⟨(R Z534 u9 9),Z4807,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1457 96),Z5265,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2348,(R Z6274 u75 75),Z2348,Z2348⟩,⟨Z3208,(R (R Z7266 u74 74) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u50 Z899 50),Z4931,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1631 32),Z5389,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6594,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3430,(R (R (R Z7452 u34 34) u77 77) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z1126,Z5035,Z1126,Z1126⟩,⟨Z1953,Z5542,Z1953,Z1953⟩,⟨Z2819,Z6892,Z2819,Z2819⟩,⟨Z3658,Z7665,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R (R (R (R Z7748 u34 34) u98 98) u105 105) u116 116),(R u1 Z38 1)⟩,⟨Z1151,Z5067,Z1151,Z1151⟩,⟨Z2002,Z5616,Z2002,Z2002⟩,⟨Z2864,Z6957,Z2864,Z2864⟩⟩,⟨⟨Z310,Z4741,Z310,Z310⟩,⟨Z1333,Z5167,Z1333,Z1333⟩,⟨(R (R Z2237 u75 75) u105 105),Z6050,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3103 u116 116),(R Z7161 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z639 u9 9),Z4850,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z5317,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),Z6402,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3262,(R Z7317 u75 75),Z3262,Z3262⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4954,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5421,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨Z3467,(R (R Z7528 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3820,(R (R Z7765 u34 34) u98 98),Z152⟩,⟨Z1187,Z5089,Z1187,Z1187⟩,⟨Z2028,Z5713,Z2028,Z2028⟩,⟨Z2958,Z7033,Z2958,Z2958⟩⟩,⟨⟨Z360,Z4761,Z360,Z360⟩,⟨(R Z1382 u25 25),Z5199,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2274 112),(R Z6146 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3146,(R Z7211 u74 74),Z3146,Z3146⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4887,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z5340,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),(R Z6466 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3323,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z1037 u116 116),Z4978,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1840 u34 34),Z5456,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2746 50),(R (R Z6796 u34 34) u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3530,(R Z7553 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R Z7830 u105 105),(R u1 Z195 1)⟩,⟨(R u32 Z1209 32),Z5116,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z5773,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7070 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z477,Z4793,Z477,Z477⟩,⟨(R u32 Z1426 32),Z5248,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,(R Z6218 u74 74),Z2314,Z2314⟩,⟨Z3181,(R (R (R (R Z7250 u34 34) u74 74) u98 98) u105 105),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4919,Z777,Z777⟩,⟨(R u96 Z1600 96),Z5368,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3384,(R Z7409 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5007,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5498,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2785 u114 114),(R (R Z6844 u34 34) u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3616,(R (R Z7643 u34 34) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u34 34),(R Z5962 u74 74),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3044,Z7116,Z3044,Z3044⟩⟩,⟨⟨Z573,Z4816,Z573,Z573⟩,⟨Z1476,Z5272,Z1476,Z1476⟩,⟨(R u48 Z2352 48),(R Z6290 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3225,(R (R Z7274 u74 74) u105 105),Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4935,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z5393,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6606 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3436,(R Z7458 u77 77),Z3436,Z3436⟩⟩,⟨⟨Z1131,Z5043,Z1131,Z1131⟩,⟨Z1960,Z5559,Z1960,Z1960⟩,⟨Z2823,(R Z6905 u74 74),Z2823,Z2823⟩,⟨Z3668,Z7683,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3724,(R (R (R Z7752 u34 34) u98 98) u105 105),(R u1 Z89 1)⟩,⟨Z1164,Z5071,Z1164,Z1164⟩,⟨Z2010,Z5624,Z2010,Z2010⟩,⟨Z2876,(R (R Z6992 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z323,Z4745,Z323,Z323⟩,⟨(R u89 Z1340 89),Z5178,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6081,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3109,(R (R (R Z7181 u74 74) u75 75) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4861,Z671,Z671⟩,⟨(R u32 Z1532 32),Z5321,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R (R Z6411 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7335 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z4959,Z993,Z993⟩,⟨(R (R Z1788 u33 33) u51 51),Z5430,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R (R Z6748 u74 74) u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3503,(R Z7532 u105 105),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z158,Z3826,(R Z7769 u105 105),Z158⟩,⟨Z1191,Z5095,Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z5725,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z378,Z4773,Z378,Z378⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3154,(R (R Z7220 u74 74) u105 105),Z3154,Z3154⟩⟩,⟨⟨Z735,Z4905,Z735,Z735⟩,⟨(R u32 Z1573 32),Z5345,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),Z6482,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3327,(R (R Z7370 u75 75) u105 105),Z3327,Z3327⟩⟩,⟨⟨Z1044,Z4983,Z1044,Z1044⟩,⟨(R (R Z1867 u98 98) u116 116),Z5464,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u50 Z2753 50),Z6804,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3542,Z7560,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3866,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z5120,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z5818,Z2084,Z2084⟩,⟨Z3026,(R (R Z7075 u77 77) u105 105),Z3026,Z3026⟩⟩,⟨⟨Z517,Z4799,Z517,Z517⟩,⟨(R u96 Z1440 96),Z5257,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2319,(R Z6246 u75 75),Z2319,Z2319⟩,⟨Z3190,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4923,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z5376,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R (R Z6561 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3395,(R (R (R Z7444 u34 34) u77 77) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z1103,Z5015,Z1103,Z1103⟩,⟨Z1924,Z5513,Z1924,Z1924⟩,⟨Z2796,(R Z6849 u105 105),Z2796,Z2796⟩,⟨Z3620,(R (R Z7647 u34 34) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z272,Z3882,Z272,Z272⟩,⟨(R u89 (R u73 Z1290 73) 89),Z5147,(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z5978,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3049,(R (R (R Z7131 u34 34) u98 98) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z611,Z4820,Z611,Z611⟩,⟨(R Z1489 u25 25),Z5287,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2362 48),Z6349,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R (R Z7281 u74 74) u116 116),Z3235,Z3235⟩⟩,⟨⟨Z941,Z4939,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5398,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2613 113),(R Z6658 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3445,(R (R Z7491 u34 34) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z1138,Z5053,Z1138,Z1138⟩,⟨Z1974,Z5571,Z1974,Z1974⟩,⟨Z2830,(R (R Z6910 u74 74) u105 105),Z2830,Z2830⟩,⟨Z3675,(R (R Z7736 u34 34) u98 98),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3758,(R (R (R Z7756 u34 34) u98 98) u116 116),(R u1 Z99 1)⟩,⟨Z1173,Z5077,Z1173,Z1173⟩,⟨Z2017,Z5637,Z2017,Z2017⟩,⟨(R Z2892 u116 116),(R (R Z6996 u34 34) u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4751,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1359 u74 74),Z5186,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2249 48),(R Z6106 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7188 u74 74) u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z679,Z4867,Z679,Z679⟩,⟨(R u96 Z1546 96),Z5328,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),(R Z6425 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1014,Z4968,Z1014,Z1014⟩,⟨Z1797,Z5435,Z1797,Z1797⟩,⟨(R u113 Z2719 113),(R (R Z6758 u74 74) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3512,Z7538,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z165,Z3832,(R Z7781 u105 105),Z165⟩,⟨Z1196,Z5102,Z1196,Z1196⟩,⟨(R u48 Z2048 48),Z5743,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,(R Z7054 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4779,Z403,Z403⟩,⟨Z1404,Z5225,Z1404,Z1404⟩,⟨Z2295,(R Z6180 u74 74),Z2295,Z2295⟩,⟨Z3158,(R Z7229 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4910,Z739,Z739⟩,⟨(R u32 Z1577 32),Z5354,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R Z6535 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3335,(R Z7375 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4992,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨Z2768,(R Z6812 u116 116),Z2768,Z2768⟩,⟨Z3572,(R (R (R Z7590 u34 34) u98 98) u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3870,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1232 96),Z5132,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5856,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7087,Z3032,Z3032⟩⟩,⟨⟨Z521,Z4803,Z521,Z521⟩,⟨(R u96 Z1450 96),Z5261,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6262 u75 75),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3201,(R (R Z7259 u74 74) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4927,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z5382,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),(R Z6574 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3417,(R (R (R Z7448 u34 34) u77 77) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z1119,Z5030,Z1119,Z1119⟩,⟨(R Z1945 u34 34),Z5525,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6869 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3647,(R (R Z7651 u34 34) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3886,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5152,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨Z3075,(R (R Z7135 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R Z616 u75 75),Z4829,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1501,Z5303,Z1501,Z1501⟩,⟨(R u112 Z2376 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),Z3250,Z3250⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4944,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5406,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2617 113),Z6698,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,Z7504,Z3451,Z3451⟩⟩,⟨⟨Z1142,Z5059,Z1142,Z1142⟩,⟨Z1980,Z5599,Z1980,Z1980⟩,⟨Z2834,(R (R (R Z6922 u34 34) u75 75) u98 98),Z2834,Z2834⟩,⟨Z3688,(R (R Z7740 u34 34) u98 98),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3704,(R (R Z7745 u34 34) u98 98),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1147,Z5064,Z1147,Z1147⟩,⟨Z1996,Z5608,Z1996,Z1996⟩,⟨Z2839,(R (R Z6939 u77 77) u105 105),Z2839,Z2839⟩⟩,⟨⟨Z306,Z4737,Z306,Z306⟩,⟨Z1325,Z5160,Z1325,Z1325⟩,⟨Z2223,(R Z6035 u74 74),Z2223,Z2223⟩,⟨(R Z3099 u116 116),(R Z7156 u105 105),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z633,Z4839,Z633,Z633⟩,⟨(R Z1516 u77 77),Z5314,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2387 112),Z6381,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3259,(R Z7312 u75 75),Z3259,Z3259⟩⟩,⟨⟨Z980,Z4951,Z980,Z980⟩,⟨(R u96 Z1654 96),Z5417,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 Z2642 50),(R Z6732 u75 75),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3460,(R (R (R Z7525 u34 34) u98 98) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R (R Z7762 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1181,Z5082,Z1181,Z1181⟩,⟨Z2024,Z5686,Z2024,Z2024⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7011,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨Z1377,Z5196,Z1377,Z1377⟩,⟨(R u48 Z2261 48),Z6134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3140,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3140,Z3140⟩⟩,⟨⟨Z697,Z4877,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5334,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R (R Z6454 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3320,(R (R (R Z7358 u34 34) u75 75) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z1023,Z4973,Z1023,Z1023⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨Z2731,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2731,Z2731⟩,⟨Z3525,(R Z7548 u105 105),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3858,(R (R Z7819 u105 105) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z1201,Z5110,Z1201,Z1201⟩,⟨(R u112 Z2065 112),Z5767,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),(R Z7060 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z472,Z4790,Z472,Z472⟩,⟨(R u32 Z1419 32),Z5239,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2311,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2311,Z2311⟩,⟨Z3175,(R Z7235 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4915,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1582 32),Z5364,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6547 u34 34) u98 98) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3359,(R Z7403 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R Z1090 u81 81),Z5001,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,Z5483,Z1899,Z1899⟩,⟨(R Z2781 u114 114),(R (R (R Z6841 u34 34) u98 98) u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3613,(R (R Z7595 u34 34) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z259,Z3875,Z259,Z259⟩,⟨(R u96 Z1242 96),Z5140,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u34 34),Z5951,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3038,(R (R Z7108 u34 34) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z536 u9 9),Z4808,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1458 96),Z5266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R Z6278 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,(R Z7268 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u50 Z902 50),Z4932,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1635 32),Z5390,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z6598,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3432,(R Z7453 u77 77),Z3432,Z3432⟩⟩,⟨⟨Z1127,Z5037,Z1127,Z1127⟩,⟨Z1954,Z5543,Z1954,Z1954⟩,⟨Z2820,Z6893,Z2820,Z2820⟩,⟨Z3663,Z7666,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3715,(R (R (R Z7749 u34 34) u98 98) u105 105),(R u1 Z40 1)⟩,⟨Z1159,Z5068,Z1159,Z1159⟩,⟨Z2004,Z5617,Z2004,Z2004⟩,⟨Z2865,(R (R Z6961 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z315,Z4742,Z315,Z315⟩,⟨(R u89 Z1335 89),Z5170,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6054,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R Z3104 u116 116),(R (R Z7174 u74 74) u75 75),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z640 u9 9),Z4851,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1523 32),Z5318,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3264,(R Z7318 u75 75),Z3264,Z3264⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4956,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨Z2647,(R Z6741 u105 105),Z2647,Z2647⟩,⟨Z3498,(R (R Z7529 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z153,Z3821,(R (R Z7766 u34 34) u98 98),Z153⟩,⟨Z1188,Z5091,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z5717,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z7036,Z2959,Z2959⟩⟩,⟨⟨Z366,Z4763,Z366,Z366⟩,⟨(R Z1383 u25 25),Z5201,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2275 112),Z6150,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,(R Z7213 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z721 u77 77),Z4888,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1561 96),Z5342,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),(R Z6470 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3324,(R Z7362 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z1040 u116 116),Z4979,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1844 u34 34),Z5457,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2748,Z6797,Z2748,Z2748⟩,⟨Z3531,(R Z7555 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R Z7833 u116 116),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z5117,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),Z5797,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R (R (R Z7072 u34 34) u77 77) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5251,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,(R Z6230 u74 74),Z2315,Z2315⟩,⟨Z3182,(R (R (R (R Z7251 u34 34) u74 74) u98 98) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4920,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z5373,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3385,(R Z7410 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z1095,Z5012,Z1095,Z1095⟩,⟨(R (R Z1920 u69 69) u97 97),Z5502,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2786 u114 114),(R (R Z6845 u34 34) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3617,(R (R Z7644 u34 34) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R u89 Z1281 89),Z5144,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2183 u98 98) u105 105),(R Z5966 u75 75),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3046,(R (R Z7128 u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z588,Z4817,Z588,Z588⟩,⟨Z1482,Z5277,Z1482,Z1482⟩,⟨(R u48 Z2359 48),(R Z6302 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3226,(R (R Z7276 u74 74) u105 105),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4936,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5395,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6610,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3437,(R Z7460 u77 77),Z3437,Z3437⟩⟩,⟨⟨Z1133,Z5046,Z1133,Z1133⟩,⟨Z1970,Z5561,Z1970,Z1970⟩,⟨Z2827,(R (R (R Z6907 u34 34) u74 74) u98 98),Z2827,Z2827⟩,⟨Z3670,(R (R Z7733 u34 34) u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3733,(R (R (R Z7753 u34 34) u98 98) u105 105),(R u1 Z90 1)⟩,⟨Z1165,Z5072,Z1165,Z1165⟩,⟨Z2014,Z5625,Z2014,Z2014⟩,⟨(R Z2887 u116 116),(R (R Z6993 u34 34) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z326,Z4746,Z326,Z326⟩,⟨(R u89 Z1342 89),Z5183,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3115,(R (R (R Z7182 u74 74) u75 75) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4862,Z676,Z676⟩,⟨(R u32 Z1533 32),Z5322,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),Z6414,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7337 u75 75) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z997,Z4965,Z997,Z997⟩,⟨(R (R Z1789 u33 33) u51 51),Z5432,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2713 113),(R Z6750 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z7774,Z159⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨(R u48 Z2041 48),Z5727,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2979,(R Z7045 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z379,Z4775,Z379,Z379⟩,⟨(R u89 Z1397 89),Z5213,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2285 112),Z6166,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3155,(R (R Z7221 u74 74) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z736,Z4906,Z736,Z736⟩,⟨(R u32 Z1574 32),Z5346,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),Z6490,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3328,(R (R Z7371 u75 75) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z1063 u17 17),Z4984,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5465,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2754,Z6805,Z2754,Z2754⟩,⟨Z3543,(R (R Z7568 u34 34) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3867,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5822,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3028,(R Z7078 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z518,Z4800,Z518,Z518⟩,⟨(R u96 Z1444 96),Z5258,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R (R (R Z6254 u34 34) u75 75) u98 98),Z2329,Z2329⟩,⟨Z3191,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4924,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z5378,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R (R Z6562 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3397,(R (R (R Z7445 u34 34) u77 77) u98 98),Z3397,Z3397⟩⟩,⟨⟨Z1105,Z5017,Z1105,Z1105⟩,⟨Z1927,Z5514,Z1927,Z1927⟩,⟨Z2807,(R Z6850 u116 116),Z2807,Z2807⟩,⟨Z3642,(R (R Z7648 u34 34) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5149,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3050,(R (R Z7132 u34 34) u98 98),Z3050,Z3050⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4821,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1490,Z5292,Z1490,Z1490⟩,⟨(R u48 Z2363 48),Z6350,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R Z7283 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z957 u17 17),Z4940,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1646 96),Z5401,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2614 113),(R Z6666 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3446,(R Z7494 u105 105),Z3446,Z3446⟩⟩,⟨⟨Z1139,Z5056,Z1139,Z1139⟩,⟨(R Z1976 u98 98),Z5583,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2831,(R Z6913 u74 74),Z2831,Z2831⟩,⟨Z3677,(R (R Z7737 u34 34) u98 98),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3759,(R (R (R Z7757 u34 34) u98 98) u116 116),(R u1 Z100 1)⟩,⟨Z1175,Z5078,Z1175,Z1175⟩,⟨Z2018,Z5646,Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R (R Z6997 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4752,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1360,Z5192,Z1360,Z1360⟩,⟨(R u48 Z2253 48),Z6118,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R (R Z7192 u34 34) u74 74) u77 77) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4868,Z680,Z680⟩,⟨(R u96 Z1547 96),Z5330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),(R Z6426 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1015,Z4969,Z1015,Z1015⟩,⟨(R (R Z1813 u67 67) u97 97),Z5436,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2720 113),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3519,(R Z7539 u105 105),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z186,Z3852,(R Z7785 u116 116),Z186⟩,⟨Z1197,Z5104,Z1197,Z1197⟩,⟨(R u48 Z2050 48),Z5744,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z7055 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z404,Z4784,Z404,Z404⟩,⟨(R Z1411 u75 75),Z5228,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2304,(R Z6182 u74 74),Z2304,Z2304⟩,⟨Z3163,(R (R Z7231 u74 74) u105 105),Z3163,Z3163⟩⟩,⟨⟨Z740,Z4911,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5356,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2463 48),(R (R Z6538 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3337,(R (R (R Z7377 u75 75) u105 105) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4993,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1873,Z5474,Z1873,Z1873⟩,⟨Z2774,(R (R Z6819 u34 34) u98 98),Z2774,Z2774⟩,⟨Z3575,(R (R (R Z7591 u34 34) u98 98) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3871,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1235 96),Z5133,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z5883,Z2136,Z2136⟩,⟨Z3033,(R (R Z7097 u34 34) u98 98),Z3033,Z3033⟩⟩,⟨⟨Z522,Z4804,Z522,Z522⟩,⟨(R u96 Z1451 96),Z5262,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2345 u77 77),(R (R Z6266 u75 75) u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3202,(R Z7261 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z883,Z4928,Z883,Z883⟩,⟨Z1624,Z5383,Z1624,Z1624⟩,⟨(R u113 Z2511 113),(R Z6578 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3424,(R (R (R Z7449 u34 34) u77 77) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z1121,Z5031,Z1121,Z1121⟩,⟨(R Z1946 u34 34),Z5537,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2815,(R Z6870 u116 116),Z2815,Z2815⟩,⟨Z3649,Z7655,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4733,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨Z2205,(R Z6002 u105 105),Z2205,Z2205⟩,⟨Z3077,(R (R Z7136 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z621,Z4831,Z621,Z621⟩,⟨(R u89 Z1503 89),Z5304,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2377 112),(R (R Z6364 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3251,(R (R Z7298 u75 75) u77 77),Z3251,Z3251⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4945,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5407,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2626 u116 116),(R Z6715 u75 75),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3452,Z7508,Z3452,Z3452⟩⟩,⟨⟨Z1143,Z5060,Z1143,Z1143⟩,⟨Z1988,Z5600,Z1988,Z1988⟩,⟨Z2835,(R Z6923 u75 75),Z2835,Z2835⟩,⟨Z3697,(R (R (R Z7741 u34 34) u98 98) u105 105),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25699 ok25699)
