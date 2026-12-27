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
private def s10651 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 5167996941) (lf 5829873768000938803216) (lf 13288128534)) (node (lf 84628054252200188107194376) (lf 6376054863) (lf 9371729701549977747484) (lf 135251071254566)) (node (lf 97318390292645) (lf 1135043461982863572) (lf 10804740118) (lf 97318390292645)) (node (lf 16711622839) (lf 3277079) (lf 134149948227598) (lf 16711622839))) (node (node (lf 22541666230281) (lf 14027432137) (lf 9298059812248247402512) (lf 135256305745942)) (node (lf 122058542678175) (lf 1810593) (lf 7822239229252087496734) (lf 16376184902)) (node (lf 1433647) (lf 1702428837122097210) (lf 13557309514) (lf 1433647)) (node (lf 12685107373) (lf 3440941) (lf 15837872148) (lf 12685107373))) (node (node (lf 81000834017453136196747268) (lf 135254830153943) (lf 8855148807692109463576) (lf 111056177938458)) (node (lf 1324083581899038726) (lf 16846266603) (lf 9371900844932887904296) (lf 16779149434)) (node (lf 3288719401) (lf 115457138711701987074490430) (lf 7305550241306580729868) (lf 3288719401)) (node (lf 17114325179) (lf 3318163) (lf 11408850964) (lf 17114325179))) (node (node (lf 1187857) (lf 138003676356811) (lf 9371909843336049639448) (lf 13557334090)) (node (lf 97318121808009) (lf 69826438094895) (lf 7896161328929044070458) (lf 97318121808009)) (node (lf 1482805) (lf 2105585) (lf 11007000588) (lf 1482805)) (node (lf 126457663258823) (lf 3244411) (lf 11006066710) (lf 126457663258823)))) (node (node (node (lf 106501) (lf 990906280989769868) (lf 7600761199080276983824) (lf 1071967769371164694)) (node (lf 50031738724379) (lf 17114587355) (lf 7600959364060951412764) (lf 1062960574142955562)) (node (lf 130303739125925) (lf 2023543) (lf 93469293232154) (lf 130303739125925)) (node (lf 16711622809) (lf 3244315) (lf 11007016974) (lf 16711622809))) (node (node (lf 110512261177481) (lf 1522266157846528083) (lf 9371900831738748370960) (lf 16375906330)) (node (lf 270353) (lf 1712289) (lf 7896161313535881281566) (lf 1126010965704982602)) (node (lf 61026049777679) (lf 9372081034555501134010) (lf 76974940848136) (lf 61026049777679)) (node (lf 16980091061) (lf 3350935) (lf 11006066708) (lf 16980091061))) (node (node (lf 112160656195725) (lf 5973385241) (lf 7600842268271616311320) (lf 130849266352154)) (node (lf 127005338443943) (lf 16040943819) (lf 9298239969427482083368) (lf 127005338443943)) (node (lf 11879702697) (lf 140204578824383) (lf 891789696731086860) (lf 11879702697)) (node (lf 1564857) (lf 3473761) (lf 108857154650132) (lf 1564857))) (node (node (lf 10182981046451145187332) (lf 137453853434058) (lf 6715326497336932417564) (lf 15973253230)) (node (lf 1400875) (lf 140203773452463) (lf 7896161339924160348238) (lf 1400875)) (node (lf 16443154597) (lf 3260675) (lf 93467883945996) (lf 16443154597)) (node (lf 4899528713) (lf 3441021) (lf 15837904918) (lf 4899528713)))) (node (node (node (lf 4764803079) (lf 131405532717255) (lf 7895963147455695224848) (lf 137447141425174)) (node (lf 1286173) (lf 106390194915959185433296928) (lf 9298059818845317169180) (lf 16375955498)) (node (lf 130304007577741) (lf 9372063017957968363702) (lf 15839010842) (lf 130304007577741)) (node (lf 12819325099) (lf 3211559) (lf 91268994875406) (lf 12819325099))) (node (node (lf 1812045835) (lf 5704933397) (lf 7379400274593406222360) (lf 11408850970)) (node (lf 1319057) (lf 16242262246) (lf 7896107275837910876200) (lf 137452510462026)) (node (lf 131403384971431) (lf 1711438235534327868) (lf 11006967816) (lf 131403384971431)) (node (lf 4228341807) (lf 3244363) (lf 111061680865300) (lf 4228341807))) (node (node (lf 43432789811215) (lf 16711885013) (lf 7600878297068635340824) (lf 16778215450)) (node (lf 126456052383911) (lf 15772246187) (lf 9371873826633658515502) (lf 126456052383911)) (node (lf 16174686381) (lf 9445881518900173848766) (lf 76971317051404) (lf 16174686381)) (node (lf 1450145) (lf 3482023) (lf 13556596756) (lf 1450145))) (node (node (lf 47832447000599) (lf 14832853205) (lf 7379454319987958022172) (lf 7305676356389798494246)) (node (lf 102816082665643) (lf 1153054011731837136) (lf 765700456734605324) (lf 102816082665643)) (node (lf 12819292327) (lf 3350935) (lf 909805195020632078) (lf 12819292327)) (node (lf 1486230763086635018) (lf 3408255) (lf 16375906326) (lf 1486230763086635018)))) (node (node (node (lf 2617434119) (lf 5436416017) (lf 7600959357463881646096) (lf 16778215446)) (node (lf 120958896832669) (lf 1826977) (lf 7822176178857304195102) (lf 9224281872839343685702)) (node (lf 130304812884109) (lf 136905775554777) (lf 891803996489564198) (lf 130304812884109)) (node (lf 8389107771) (lf 3195179) (lf 129751902208014) (lf 8389107771))) (node (node (lf 2885804043) (lf 1761367) (lf 6420178589958019465240) (lf 108857154650138)) (node (lf 12080971941) (lf 16577781959) (lf 8855364989270316662824) (lf 16778215506)) (node (lf 8781505959783715651750) (lf 2089087) (lf 111059801817096) (lf 8781505959783715651750)) (node (lf 8523341855) (lf 3227987) (lf 11140382740) (lf 8523341855))) (node (node (lf 95668115996815) (lf 67626072694859) (lf 8855364980474223640600) (lf 891803996690890790)) (node (lf 1333096279248805896) (lf 1080994218401956012) (lf 9372080992216517935150) (lf 1333096279248805896)) (node (lf 1990837) (lf 1056881) (lf 909804095509053452) (lf 1990837)) (node (lf 598021) (lf 3449251) (lf 15972810772) (lf 598021))) (node (node (lf 10256777044239291965446) (lf 16980353237) (lf 9297915703657241051164) (lf 111061815083046)) (node (lf 128655344107691) (lf 2007283) (lf 108862456250388) (lf 128655344107691)) (node (lf 3825655849) (lf 3244301) (lf 909805195020648462) (lf 3825655849)) (node (lf 128656686547147) (lf 6420151563962208682000) (lf 93463991631894) (lf 128656686547147))))) (node (node (node (node (lf 1409359877) (lf 130306155323595) (lf 6198808649475800924176) (lf 111056177938454)) (node (lf 118759605141657) (lf 8523603999) (lf 7896026204447548293148) (lf 108863060230186)) (node (lf 130304007577771) (lf 1135043461982863540) (lf 1318934) (lf 130304007577771)) (node (lf 12416622761) (lf 3293463) (lf 891790796242763790) (lf 12416622761))) (node (node (lf 40134926082057) (lf 16174948557) (lf 7822347307946563190800) (lf 137455329034262)) (node (lf 270367) (lf 1777873) (lf 9371765731446508404766) (lf 135253218738246)) (node (lf 25841409253391) (lf 1702429936633724986) (lf 1318994) (lf 25841409253391)) (node (lf 12685107357) (lf 3457325) (lf 130849265860628) (lf 12685107357))) (node (node (lf 112711552868493) (lf 1777753) (lf 9297870665461944008728) (lf 13556596762)) (node (lf 1324087979945549830) (lf 15906726091) (lf 8855401018067335692328) (lf 16376512622)) (node (lf 3288703017) (lf 140204578889967) (lf 7453124193896525578252) (lf 3288703017)) (node (lf 12819292335) (lf 3375457) (lf 129753780928532) (lf 12819292335))) (node (node (lf 79724190736521) (lf 122060556427466) (lf 9372026936926361485336) (lf 134153975922762)) (node (lf 101716168319113) (lf 140203907735783) (lf 8043735281518988918842) (lf 101716168319113)) (node (lf 12416622757) (lf 3162371) (lf 134151425589260) (lf 12416622757)) (node (lf 126458200129735) (lf 3342715) (lf 111055640674326) (lf 126458200129735)))) (node (node (node (lf 172037) (lf 1695823) (lf 7822131135164449013776) (lf 1107996566926999574)) (node (lf 32437673615371) (lf 14967070879) (lf 7822320292945868685340) (lf 11409178666)) (node (lf 130303739125901) (lf 1684412239320891446) (lf 108862456250394) (lf 130303739125901)) (node (lf 1531963) (lf 3326235) (lf 134151425605646) (lf 1531963))) (node (node (lf 92369178460297) (lf 185823237144659) (lf 5829873772398985314328) (lf 11140382746)) (node (lf 1319071) (lf 9445732885817342951584) (lf 7822203205952626606120) (lf 15839346762)) (node (lf 97318524510351) (lf 9298289549712696230074) (lf 74772293779464) (lf 97318524510351)) (node (lf 12684992669) (lf 3375425) (lf 213012) (lf 12684992669))) (node (node (lf 112161729937549) (lf 8120901657) (lf 7822203197156533583896) (lf 1933338)) (node (lf 127005875314855) (lf 16040943787) (lf 9372026945722454507560) (lf 127005875314855)) (node (lf 16174686383) (lf 9445881521099734106302) (lf 909804095509004300) (lf 16174686383)) (node (lf 1564849) (lf 3539297) (lf 13288128532) (lf 1564849))) (node (node (lf 10182981059645284720644) (lf 8389369941) (lf 7600770212876601507868) (lf 1999012)) (node (lf 1342097980676988938) (lf 140203773255855) (lf 9371909873022863589454) (lf 1342097980676988938)) (node (lf 1499191) (lf 3293443) (lf 891789697536802828) (lf 1499191)) (node (lf 118761216090310) (lf 3473789) (lf 16374775830) (lf 118761216090310)))) (node (node (node (lf 1543626759) (lf 113813078204559) (lf 9297915697060171284496) (lf 1933334)) (node (lf 15944730714125) (lf 1827037) (lf 9298086840443081441308) (lf 135251339690026)) (node (lf 103915460010125) (lf 9150697582724241866934) (lf 93469495533610) (lf 103915460010125)) (node (lf 16845889723) (lf 3309863) (lf 8781397854696597929998) (lf 16845889723))) (node (node (lf 2885787659) (lf 14765719765) (lf 7600761203478323494936) (lf 129753780928538)) (node (lf 99517413531813) (lf 16577847527) (lf 8855337967672552390696) (lf 1126034060818202698)) (node (lf 105015105904783) (lf 139105067245805) (lf 91268592222216) (lf 105015105904783)) (node (lf 8523341879) (lf 3293515) (lf 1343508) (lf 8523341879))) (node (node (lf 43433863553039) (lf 16711885001) (lf 8855337958876459368472) (lf 16376496154)) (node (lf 126456052433063) (lf 139104127393965) (lf 7896161322331974303790) (lf 126456052433063)) (node (lf 16174686377) (lf 1056895) (lf 9395421196) (lf 16174686377)) (node (lf 9445588753034933305504) (lf 3211639) (lf 134153975185428) (lf 9445588753034933305504))) (node (node (lf 47832447049751) (lf 14832853197) (lf 7600815248872875294748) (lf 93469628776486)) (node (lf 102266259734699) (lf 1153054011731607728) (lf 909815644810723340) (lf 102266259734699)) (node (lf 16577454263) (lf 3482023) (lf 747675606019391502) (lf 16577454263)) (node (lf 1486237360156401674) (lf 3441023) (lf 909818389160312854) (lf 1486237360156401674)))) (node (node (node (lf 4764917767) (lf 7583965201) (lf 7822320286348798918672) (lf 130857722298390)) (node (lf 990895282853224588) (lf 1810649) (lf 7822203200455068467230) (lf 1126008766681727046)) (node (lf 6936768500368374268044) (lf 1153058410315055288) (lf 909820594022334506) (lf 6936768500368374268044)) (node (lf 4094074909) (lf 3244331) (lf 16375726094) (lf 4094074909))) (node (node (lf 2885902347) (lf 65426781003847) (lf 7600770210677578252312) (lf 13288128538)) (node (lf 12081004709) (lf 16577781927) (lf 9298086847040151207976) (lf 137454792163410)) (node (lf 8781505959783715618958) (lf 69827243729007) (lf 15838806024) (lf 8781505959783715618958)) (node (lf 12819325111) (lf 3277139) (lf 891806189405683732) (lf 12819325111))) (node (node (lf 113260302041231) (lf 50033349713947) (lf 9298086838244058185752) (lf 11141414950)) (node (lf 97318121824421) (lf 1135037413930401964) (lf 7896107283534492270646) (lf 97318121824421)) (node (lf 1990839) (lf 2105599) (lf 76971317084172) (lf 1990839)) (node (lf 696325) (lf 3473785) (lf 1998868) (lf 696325))) (node (node (lf 13745439023113) (lf 16980353229) (lf 7379481341585722294300) (lf 11140743206)) (node (lf 128655344124075) (lf 16846348531) (lf 111061479538708) (lf 128655344124075)) (node (lf 3825655833) (lf 3244303) (lf 9529638926) (lf 3825655833)) (node (lf 128657491853515) (lf 7379382255796850196496) (lf 11408850966) (lf 128657491853515))))) (node (node (node (node (lf 73733) (lf 130306960629963) (lf 6420169578360718196752) (lf 13556596758)) (node (lf 17044376608779) (lf 14967070935) (lf 9297978754052024352796) (lf 1062958375119667242)) (node (lf 103915460059301) (lf 1117027414004367540) (lf 15839010838) (lf 103915460059301)) (node (lf 16711622837) (lf 3375385) (lf 909805195020681230) (lf 16711622837))) (node (node (lf 79791760533807327459983364) (lf 14027432081) (lf 7896161305839299887120) (lf 108862657576986)) (node (lf 270365) (lf 2105561) (lf 7896107270340352737310) (lf 137452242026566)) (node (lf 61026049810471) (lf 140204578660539) (lf 1933473) (lf 61026049810471)) (node (lf 12685058221) (lf 3359031) (lf 16374743060) (lf 12685058221))) (node (node (lf 112711552966797) (lf 5973401685) (lf 9297915701458217795608) (lf 671770)) (node (lf 1324087980348203014) (lf 15906726059) (lf 9298122875837170237480) (lf 135255903092846)) (node (lf 7583703057) (lf 140204578889951) (lf 8781289767206029213708) (lf 7583703057)) (node (lf 17114325167) (lf 3408225) (lf 134151827439636) (lf 17114325167))) (node (node (lf 7674638256168252833928) (lf 137453853442267) (lf 9372080980121890029592) (lf 1343570)) (node (lf 828759099802173604) (lf 132507192058063) (lf 8855392028460266979400) (lf 828759099802173604)) (node (lf 12685058213) (lf 3195139) (lf 91268860657676) (lf 12685058213)) (node (lf 126458200178887) (lf 3391869) (lf 5503139862) (lf 126458200178887)))) (node (node (node (lf 1006706695) (lf 61028197556295) (lf 7379454313390888255504) (lf 671766)) (node (lf 50029859659787) (lf 17114587351) (lf 7896107269240841109532) (lf 129753781256234)) (node (lf 97318390243469) (lf 1684415537855774774) (lf 111061479538714) (lf 97318390243469)) (node (lf 67623924883483) (lf 3440927) (lf 7305658328797149446158) (lf 67623924883483))) (node (node (lf 109961364504713) (lf 185823505580115) (lf 6420169582758764707864) (lf 909820588183601178)) (node (lf 1319069) (lf 1925351) (lf 9297978760649094119464) (lf 130855440597066)) (node (lf 131403519221927) (lf 1711438235534573660) (lf 74772293795848) (lf 131403519221927)) (node (lf 16980091053) (lf 3522881) (lf 15837904916) (lf 16980091053))) (node (node (lf 112161730035853) (lf 14564384969) (lf 7895990173451506008088) (lf 1998874)) (node (lf 100067236446375) (lf 16846250187) (lf 9372080988917983051816) (lf 100067236446375)) (node (lf 11879686313) (lf 9445881521099733975230) (lf 76971317035020) (lf 11879686313)) (node (lf 1564833) (lf 3285391) (lf 129755660206100) (lf 1564833))) (node (node (lf 30238650343447) (lf 6241820701) (lf 7895918118056491204636) (lf 16510124150)) (node (lf 1342104577746755594) (lf 9372026984762366017710) (lf 88519813054472) (lf 1342104577746755594)) (node (lf 65424633159703) (lf 3318163) (lf 15838838796) (lf 65424633159703)) (node (lf 972891882211819656) (lf 3359103) (lf 1343510) (lf 972891882211819656)))) (node (node (node (lf 2617368583) (lf 5436465225) (lf 7822203192758487072784) (lf 15972810774)) (node (lf 33537051025429) (lf 1827033) (lf 7896161312436369653788) (lf 1108019660161204266)) (node (lf 130304812884133) (lf 9372058511608756486326) (lf 111061681578058) (lf 130304812884133)) (node (lf 138001528610987) (lf 3424553) (lf 1098971777096564750) (lf 138001528610987))) (node (node (lf 5033271307) (lf 16376332501) (lf 7895909108658213191704) (lf 134151827439642)) (node (lf 98967590600869) (lf 16040911047) (lf 9298059825442386935848) (lf 1933394)) (node (lf 131404458746027) (lf 9445872513900345000124) (lf 93467615510536) (lf 131404458746027)) (node (lf 4228243487) (lf 3342667) (lf 16375906324) (lf 4228243487))) (node (node (lf 43433863667727) (lf 16711884953) (lf 9298059816646293913624) (lf 135256305745946)) (node (lf 1384489) (lf 1135039063399416012) (lf 9371900848231422787630) (lf 1384489)) (node (lf 1499317) (lf 1056893) (lf 129751767498764) (lf 1499317)) (node (lf 630857) (lf 3252619) (lf 671764) (lf 630857))) (node (node (lf 10256632915856673923078) (lf 14832853149) (lf 7822176177757792567324) (lf 108862791794726)) (node (lf 1053944579064430763) (lf 16577896691) (lf 10805673996) (lf 1053944579064430763)) (node (lf 16577388711) (lf 3547567) (lf 765690004797308942) (lf 16577388711)) (node (lf 1486237360290619402) (lf 3539327) (lf 11140382742) (lf 1486237360290619402)))) (node (node (node (lf 4765048839) (lf 14027448525) (lf 7896107262643771342864) (lf 16376496150)) (node (lf 17044242358287) (lf 1810641) (lf 9371729702649489375262) (lf 15839313990)) (node (lf 8707709976289488486564) (lf 1153058410180837560) (lf 129753781903402) (lf 8707709976289488486564)) (node (lf 8389107741) (lf 3309867) (lf 111055640641556) (lf 8389107741))) (node (node (lf 5033385995) (lf 47834326425623) (lf 7822131139562495524888) (lf 129755660206106)) (node (lf 1368103) (lf 15503777959) (lf 9371873823335123632168) (lf 1999084)) (node (lf 1450033) (lf 115457138711704186634616894) (lf 16375676936) (lf 1450033)) (node (lf 12819325103) (lf 3293523) (lf 909820588183601172) (lf 12819325103))) (node (node (lf 113261375783055) (lf 67626072694811) (lf 9371873814539030609944) (lf 11409850410)) (node (lf 101716168335525) (lf 1957999) (lf 9371873831031705026614) (lf 101716168335525)) (node (lf 1990843) (lf 2105597) (lf 9395453964) (lf 1990843)) (node (lf 1468220762355195910) (lf 3187075) (lf 16778215444) (lf 1468220762355195910))) (node (node (lf 84628054252200188107210772) (lf 14832738461) (lf 7600842270470639566876) (lf 15839051814)) (node (lf 1417261) (lf 2023667) (lf 1318932) (lf 1417261)) (node (lf 3825541145) (lf 3277077) (lf 129751901716494) (lf 3825541145)) (node (lf 128657491869899) (lf 7600743184681767469072) (lf 134151827439638) (lf 128657491869899))))) (node (node (node (node (lf 1409392645) (lf 130305886871693) (lf 7379400270195359711248) (lf 129755928674326)) (node (lf 50029859676187) (lf 14967070927) (lf 7379535384781250838556) (lf 111062083518506)) (node (lf 95119232770189) (lf 1135041812513849524) (lf 11007172634) (lf 95119232770189)) (node (lf 16711622825) (lf 3424537) (lf 1071934784021938190) (lf 16711622825))) (node (node (lf 79791760605869319544422404) (lf 16174948553) (lf 9298113855443775946768) (lf 1343514)) (node (lf 270361) (lf 1777825) (lf 7822347315643144585246) (lf 1126034060549767238)) (node (lf 61026049810447) (lf 9372081034555501134042) (lf 2105588) (lf 61026049810447)) (node (lf 12685058205) (lf 3424567) (lf 135247849242644) (lf 12685058205))) (node (node (lf 94568470151309) (lf 5973401625) (lf 9371702677753190219800) (lf 15838363674)) (node (lf 100617059377319) (lf 16846282987) (lf 9371909852132142661672) (lf 16779214970)) (node (lf 11879702701) (lf 140204578889919) (lf 765688905285664780) (lf 11879702701)) (node (lf 96718788214909369626001440) (lf 3440993) (lf 1125993373518610452) (lf 96718788214909369626001440))) (node (node (lf 46731190542357) (lf 137453719216330) (lf 6420178592157042720796) (lf 1933476)) (node (lf 828759099802173576) (lf 140203773452495) (lf 9298113886230101524552) (lf 828759099802173576)) (node (lf 16443220149) (lf 3227907) (lf 765688907970199564) (lf 16443220149)) (node (lf 1646665) (lf 3416479) (lf 213014) (lf 1646665)))) (node (node (node (lf 1543577607) (lf 61028197556239) (lf 7600815242275805528080) (lf 15838363670)) (node (lf 10404369013426366930954) (lf 14966972575) (lf 8855337961075482624028) (lf 15839084586)) (node (lf 130304007577765) (lf 140204444672231) (lf 1318938) (lf 130304007577765)) (node (lf 16845873339) (lf 3522847) (lf 7453232281387094294542) (lf 16845873339))) (node (node (lf 900812294652559497) (lf 185823505596499) (lf 6715317487938654404632) (lf 93463991631898)) (node (lf 1319065) (lf 1990887) (lf 7600959370658021179432) (lf 16376217674)) (node (lf 105015105904807) (lf 14020102025499227422780) (lf 9127018504) (lf 105015105904807)) (node (lf 1564735) (lf 3211591) (lf 108862657576980) (lf 1564735))) (node (node (lf 25840603766799) (lf 16711885015) (lf 8855220865286147522584) (lf 16509747226)) (node (lf 126455515512999) (lf 16846250155) (lf 7822347324439237607470) (lf 126455515512999)) (node (lf 11879686289) (lf 9445881521099197104318) (lf 9395404812) (lf 11879686289)) (node (lf 1548449) (lf 3457393) (lf 111056177938452) (lf 1548449))) (node (node (lf 47830836387863) (lf 8389369885) (lf 9297870667660967264284) (lf 16778559610)) (node (lf 1342104577880973322) (lf 13577380161132323012656) (lf 88520081489932) (lf 1342104577880973322)) (node (lf 93696104730989123407757334) (lf 3326211) (lf 765690004797292558) (lf 93696104730989123407757334)) (node (lf 1663051) (lf 3383707) (lf 15839035414) (lf 1663051)))) (node (node (node (lf 4764852231) (lf 7583965263) (lf 7822239221555506102288) (lf 1998870)) (node (lf 51129237069845) (lf 1827025) (lf 9372080982320913285148) (lf 909835981883523142)) (node (lf 130303739076749) (lf 1693423836756377656) (lf 15839035553) (lf 130303739076749)) (node (lf 16845856939) (lf 3457321) (lf 9530130446) (lf 16845856939))) (node (node (lf 1812062219) (lf 16376365269) (lf 9371648634557661675544) (lf 909835981346619418)) (node (lf 11544101029) (lf 16040911015) (lf 7822347321140702724136) (lf 1998930)) (node (lf 105015105872015) (lf 9445872513899808129212) (lf 891787498513547272) (lf 105015105872015)) (node (lf 8523341871) (lf 3195219) (lf 137449960325140) (lf 8523341871))) (node (node (lf 81605370723245044522893318) (lf 1794139) (lf 7896134288639582126104) (lf 137455329034266)) (node (lf 1333096279248805926) (lf 1135039063399415980) (lf 9372026949020989390894) (lf 1333096279248805926)) (node (lf 1532085) (lf 1056889) (lf 90169348931596) (lf 1532085)) (node (lf 696393) (lf 3309943) (lf 1933332) (lf 696393))) (node (node (lf 10256777044238889312262) (lf 14832804045) (lf 7895963154052764991516) (lf 1062958374851231782)) (node (lf 128654538801323) (lf 16846332147) (lf 10804740116) (lf 128654538801323)) (node (lf 3825655861) (lf 3178761) (lf 891790796242731022) (lf 3825655861)) (node (lf 120410416455883) (lf 5829855753602429288464) (lf 909820588183601174) (lf 120410416455883)))) (node (node (node (lf 1122313) (lf 16174948559) (lf 8855337954478412857360) (lf 134156391399446)) (node (lf 86441664369572614550765582) (lf 2105565) (lf 7379517371482252951582) (lf 130855172161606)) (node (lf 8707709976289488486540) (lf 2056315) (lf 13288874054) (lf 8707709976289488486540)) (node (lf 12685107381) (lf 3326251) (lf 180244) (lf 12685107381))) (node (node (lf 5033517067) (lf 65426781003799) (lf 7895918115857467949080) (lf 1126008766681628698)) (node (lf 30239724216359) (lf 16040960235) (lf 9298113868637915480104) (lf 16510713974)) (node (lf 3288719405) (lf 115457138711704186097745982) (lf 6272532573176966791180) (lf 3288719405)) (node (lf 12819325087) (lf 3342675) (lf 93463991631892) (lf 12819325087))) (node (node (lf 927837191354318991) (lf 67626072629275) (lf 9371900836136794882072) (lf 13288898630)) (node (lf 92919941079177) (lf 69826572574767) (lf 7896161326730020814902) (lf 92919941079177)) (node (lf 133053390700724) (lf 2105593) (lf 134149814042636) (lf 133053390700724)) (node (lf 1468220762757849094) (lf 3219847) (lf 137454792163348) (lf 1468220762757849094))) (node (node (lf 84628054252200188107210760) (lf 1826911) (lf 9297942725255005323292) (lf 16375922726)) (node (lf 1351112876781576204) (lf 2056435) (lf 137449758998548) (lf 1351112876781576204)) (node (lf 12416639157) (lf 3211543) (lf 1071934784021905422) (lf 12416639157)) (node (lf 1679437) (lf 7822104113566684741648) (lf 108857154650134) (lf 1679437))))))
set_option maxRecDepth 524288 in
private def p10651 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20e0c48082864b070419244f185a203ea1c1c2f902d20fbc0c583828527042405d427981a2034c06e80db0a4d09a60d6827904e9099e134829304cd13be08b80b6874b02fc03f816f074a0e121f3c26f066103d608480f485230aec1584145828a086c14843e18586081c0fd43c3846216d21e0c03907810c8616881f880cb053c032424d878609341f342e980760d6a172c2c105ee0ccc195421f85ca087c179413382d20be4183412b826604ac0a541cf846208b208ec2c903f9042e11683e1064102b617b82cf06660cac19486f3038a0ba41a740ab8a1e02b401884f480b702c4055821300b502b6279811d021602c405686e30a2d047627984f1007600cc2778047023a045c01d8510823b02c405681cf03a2011c08e8207009113b628581e909d913c627884f2808f02c4056804689e3142401884f10162144c389851c89e7146c05880ad09e600d401e84ef0dc6141a279c51b016202b4286803109e61b8c28a451b8e36146c01d850c8e3700f401f8508821702c4103810a8307060c0bf80d085df051410d82ee8e33056405d410f822a043c0a5410d821a044c0a54717842607e237ac2bb0de91c5611e822a8e27081c08b804a8a4f04bc0a542f1820e03dc07c82f10a4d0c961448325066d1c4616881f90dd61c3e0f081e5049b0a14126470d82120b6a293c1070a4e1c2438680ba8e1703e407b80b701761c2c0cf870e8e1b067c386470f837a1c360a4814a8e1702ec0c180b681c7038c05c4709820e149c0c180ba86df0dbc1da470781be1c1605b81a501710e5615e80d2804f01ec01342ab84760e52126c24d05550b6610482d88217042c02540cf829a06840a540cd819e033415681bb01f500ae05880af01be00aa381c3bf045511b601c835a84f70b5c16c81a904f606aa234c2ad05b60b5c111c22305e50fbe0b4815e878f093c18d416785f2059c0af408384aa020a178c0f7037a03e214fc29f07dd0aae14f83c683a70a7c155414b853e074a081c2f305e2052c08180f6834f0a0c0dc81a6886b11b40368434885f11a4037842e83330634077409b8332026a1d3c03d074d149e08380b684830bec120429f8a4e0be414f46e1807e1b82380c2bf05611bfe17c82b086470c8c07741298252005406046fb87ca0d721c5c38b07711b6602182088da7037c06746cd85821bf20c0c2c3040e07e20aac181063502d60aa80b488730db407643a9801e0ea21d6c0fd07590e0e1c180ec87df06940a381d287cf0ad40f043d986da03aa1eac1690171030e0b580c2867f00640614079847e05b403c427d84fa0cfa1e6c18301cd0f2e002800f06cd0e2e1cd80ec86d30e2c1174003801e000c1b443c98dde08b21cac25b072907d637781f4878b0eec1154079803201e2062c16d003203121e0c12301d50eb606a80b68753000c1b541dd803607721d3c25b03c2078c1058239072b07d4377837c87171bbc366438381fa02ea1bec25b045d0a46177837305210de6139826486af10e41e5408184920202197c355065d0c5e1ab8316867b0d4c19e433f86a60cfa03ec0a700f901fe053807e86630d54198432d86aa0cb21adc3a906b50dbe1d4838a86cb0f041c1436387b20e9a1b0c3cd06f90d7e1ea837885230f24148435d878a0a42000c36300010d6e1b7800086a30d94000409f8146027a1a7c35b07cd03c60d080f080cb02c403240a181560282179c36105e50bc61b082f0810702bc041431d86be0c721a6c35b06a10c6e1af831a86970d6c1a7433786b60d3219ac35b069509d61ae833683570d7419a409984ea0262022c1ab0089071e1ec83948137071c148809b07590f8e031804a80af00dc02b43df858a042c07c436986d200021d9c25d04590d9e1b38000873f00c436c4323873e0c8c1d483e2875f00041d783df06c90dee06f80b6813b0ecc0764057813a004c02b80010da60dea040c0a500ce05f404043e785120d421e3c22104e60aaa177c35905dd03c607886fa865f0674197438f85220f1c03e437586ea0e3a1e8c18d01d90e5e1e88396870f0f641c343a587de0e921e3c38707b20f1a1e9c3df07a50f3e06f80b886e70dcc1e743e587ce0f921eec0b301c90eee00083bb079a0da21e1c2b503c90dde1ee8376834f0a4419e83ed078502660d380988347068c04cc0ad013110e6029805108711bf617b82b08df7051c08f43cb8876013c22443ab80e6114213ec3ab038d026e1ba83ca808b02b413e804501350e8e1d183d107d50eae1d583ed87de0fb21bfc3df06fd0e261ea83888df3059405d46f7829a0694059811a8deb0bec15846f3859e0ac2378c2c7056e0a92377c3b107711bb616882b085970b2c15846eb85a207f2374c2ff058e0acc15846e7858e0ac21a0c35306811b9608b80ba87c30ee41ea83e08dc7041c02346cf85fa0ac21d9c3b30d990e66367839887030f341c046e183ea0ecc07746df800e1b6400086d307110dc61b8839e86db0e741b5c00106da0daa0efc6db03bd1b7611786db875e0f7c1db43b187aa0ec2152c2ff05610a7e1af835d054a0a7c1198300808300c4049800700811b66049808e877b0f041de46d7879a0eea36ac01d01851b4e1ea83668da3018c02e46cf87220302366c03f03e50ece1ce83c107651b2e01e81f487370f541cd439187be0e42364c03b024a03ba188c2bb0621) (ReplayFast.packedGroup 6 0xa411880010cce0b1415882f902ba0f7c33186290ac6080413b400f8002009400786ed05f21af2007c001004a003c0144025858a042438c82b0801f003c32586ab0462002c01e8025034d003e2f4861d001e0be416540298002176c17c82b1058a175a013c5ad09ee0a9a012c12700320582007c2310a0a181c30d851504ee083c10085ef0afa04ac2aa400382e60fba000c03900020af415c80030d2219cc34785c10c62197434981690032002c118823f0dca0f140188568800700e400082b9057a0ad4001803b004a002c118800f00320f1411f86c5018219b2007c03900020ab415a82bd0572000c01d8025001e08c400582af0cf219fc33e865b0d0205a411f80bb01ee0f1416980130e2e1642007c2310016096c13b81a7039e07fc1008019001e0efc2b2867d0cb603441648532804b16cc03085b90bb2175c07e811706f200242a740038c9a18ac327864b0b56189c0b48019047e002c11886e5078a00cc2ae4001807200040018025004e002c118868f0d0e0b0c15881fd05fa0be434a8595047e004c01b83c4804f170c2de82130b890096319862d042618d2001c5c1001608c4318803d074e0ed4093823704ee00640ff82010d1e19740148534800300e4012809102520564001800b000200ac01386608057060c16182b103fa0c1417c820b0d86146c2cd40278d5e1ab429c86cd00561ac413486788007174410985da800308c4005803b001e000c1d4807b00020f141b083810dae0e741bb823900d601a40e781e30336024c043808903ce01d407680ef004e02fc0bb814301fe035c0e383a082b300ec2eb86ab0d7a199c118818302d202ec36080fd031a0e2c1d94129854a084413386ab057e0ac417c815d046a174c359823103990246321864b04261932012c03903de00fc01282b105fa056417c82ff046a074413383b504b60dc4094818d0d8d009601f8025074e049c1da83710122002c1188515046e0ebc13b820b003207fc100816105820784014866f0b1215841ec8198805300ac014856483c314f429481fb0a6105861a0853a81230ed41b8803f0bae0b042ee818d01da03f4030c5db0b6601260b480ba804b00fc2d580250c960b04328825903ea073c10583b903c20ec40f981ff0402157429780290c4d0096118800b001e01ec00183cb00020f141b083b106ee08e4035806903ca078c0b080910416079c0f88027004a07fc10080d500c202e4024855683a3194c32a86570c5208fc12c86e506d208042af412982ba0be407684e301fa1c641e1404d87c2081c08b804d0dc9049e12d8005001e0f2c11b83b1077e0df201cc61303a20a6409385fb057a0abc1568615045e17b430b85f50c0a002401c81690af603dc05d82d30e2d049e30981d10532049c2fb82c305620be42fe4127825200ec15086050586060c0fe82b105fa0be431186210b0209740c681268543182430f821385861bfa094c5e305860ac417c85ea824f049c1504039802a00e4109836b01fa0e4c05b80d502510aa6157833305ca0ca423481cb069d0a8619d83228533184c2cf85e7046209dc100822f8aa6185c2f681fb82d21b920e6c25d0399074615a8613057e0ac417c8616839b0634271413b866603da046c05b008d01e611f8365077a01e4046822e815b02b407d40f7860e0c0c0fd829880b70a9c02d80f682070ccc18340f7854e04240e681d1027603da023c2a7008e0aa40814047858a0a9c08482a10552011c16c43c9821202da153c2c5054d09de12d83c904ed0dd6083856c8683199c015867c8097006433e4029822e13bc014804a8593045c1f141f584b200fc0fa81ce854f0424385429984a208ca0ccc03b03310936146834a84230ad410842138072084a068c673075e1642015c02b01a109061a0809f06ea0fd2060c03b024a0dac1c9839d0181084610882c9049a079415881f905320a9c12043c78c121ba430543ad82d60e0a1bdc125018303ac1d680c0860b07e40f242a585fe1b9a134c18d0a4d070e18282690605060e16682a481bf0bfc37940d18e0e1b4c06f837b01a202e40a381c30306052a013c00f004d09e60c283c682b7056c38c810504f104ae08387090176055c0b2812b01e50936164824c8a4f00ec364801906d9084e00a82128a3b0024005854c8a37049c02b4517807a00ec34443b584b60efc1da837d86fa08e40f2820b0d95145612d86cb0dde073a288c0330ab1084e1b5851083fb1c5c109805b03f911b6109805b0e210ebe009846c83fb1c3c0fe4277807a09da147c23d06f9077600d83af03b9028614780a086b700c41ad451383ba1b6c38a4511873a0f0200bc017006e0d6a287c23d0dba07720efc01b03bd03e60cb80f8834f096c01e81a68023004400d852c86f300641bc431382ea0c4a1ecc1210da10de609283d883bf08f40ef87148453096c11b83bf0451077611e81dc83f307f40fc828506f102660c2831c809b026402641bb8376052a286c1bd01a514262c28587041a160a08cc1190222052a13bc25b03e5093610881fd049a07e20fdc27104ee07ea11bc03d06b508d611b829b0469141e14a8264845b095c11644f5803608f41748702845b07fc0fd41a7877608b20a2c0a90289028e05181a6855700f4155409d807e0272066c12f019903d616280f487df0be41f7432f84de0cba279c2bd03c9)) (q (ReplayFast.packedGroup 6 0xb406480b6805b032c0e28069013200b41a5824d066a0a541898049063900b601281c501f6032c0554025838a02640128069019600b40b280650157052405b402d82be031c05a40258de2071404c812d00ca059407f81c5013204b4032816505d604c4090833905f20bf403a8707066e0a3414484f30e32047407e80c5005a009434280f100021a9c0558638805b040407880eb073a0004016801106d50406000868c81e300fc01d85108197071404c814700ca031406580f1016201a407fc15f018e1c1207dc18f032e019404c813880fb05ec038807c810b067c04240f9850e087405740f785660d0c16382ec817f05e405f816e81df029c1368067071d03b6141805505c20902074c18700c903860ce83e681bf029413786fb065d010e112804281b3067c0de806481af143406040d1841a049437040ab831a0c8a042c0ab0109025e055809680eb02ac03a40478156011a067c0ab0231032e055810c818b02ac08740c18156033a058c0ab053d02be05581d280cb02ac0a5404380860192056c435090502ae00085228147028c26d806f093d028e038806d0949009e1b6802681430534073409981ba058c05c40978172033c05d407785fa0c4403b824f013102562c78593041a1632048c0b3060d023e0d481aa804b023c31b80250d2d023e047869b04be18e2047c25b04b218fa046c14f0235022e080808981c202da043c033000e0d42042c17f037501ee19982c105ca0ca4144827104c501e6162870c80ef0bf40ba82bb062901ae08286f880c3036c030405d80b2028402e406985fa0bfc19a4061820202da02dc2f7060e0c041298185063500d601a820103e5015e11382d4809709540c4831a808f0abc0ad403d86b2051201cc353014500b6000851c805705340d6811e802f0a54131400f86660c9a000c0170bce00041188039002e003c13b8201045e184a007c0170c09000601580010072005c00785a10b3a011c155820d0b4a168c15b86cc805700ac118803c805700b400080390056005c007803d0016012c0d3801d0be9012e01d85f3003a03041e2823b078d011e2d085a705821bd2000c001002e180201cc02d001e005c30980390c2d00f600b859e805b005c2f6402b805600b201cc169005100b600b85fa8057005c0234029859a0bdc09d401b85ee040a00bc01b002e003c01482cf005900a600d800f002e00b407c86270212192a00dc5ab002f003c00b82c1059a0b3c0148517003500a600780170582000434e4017801e005c034802b00c2006c018802904620bfc0ef82b1041600e4025805b01560a9c1ba80f8807319842b0866b00f2199a00dc069003608f402b83c4805300ec01880288057006c01e40298b8213f42d982f10a9d005e00080170462172a00bc001001e01ac00b86a3047e08ac1dc839b0d42197c01486fd0076021a00bc001001e022411f822b076e0efc1bf839107a600ac074803905d2002c00b4039803219d2015c02b003205b4062833f007201dc185817d0282092c18b83db072e036403d80850b750226000800f0d4601ae374806b0d3e197c01480190182002c2e5408787aa032c1c140858b5e03e4083854880f30604103833305aa0b6c0a8821e8097012c3434075817202ec06e810c80d701ac350402b805619c2014c0290d0501ae01b867480d3076c0ec851280c300ec27a805783ae077201ec03d07760a3a01cc00906b500de17a8290804f00ec1e8400f801e009c2d5802d8002179c00582310c7608f400d81df078a082c3188033007e192c32181810ab9009e007802d0462009c2d4402d801e00dc00080390a26189c01682a70c9500b60f380af016200b427640398a1618f41538624806f14042f482a70bc1003e00080370b3e003c2e5801703b6075c28781dd04ba00ec2e340178002167c2e5801b047a077c289820b03aa076413b83c509ea16f4018805a801f000401b859f0072003c0eb850f04ba13fc2db82a70bbd003e00080370b3e00e400d823d03be144c38a820b03aa07641df8277078a005c018800f0ae2152c27d812b0b6100e627c85af054e173201bc00b046200dc02b8039047a006c0ef84f5078a08a410580310d0e016e34781810ad100e602b82310bf600e430c4057806e08c40058047047a006c0ef83c50452082c007804b8a421aac1538660801f0b44375832103f2003c1398265051612a4045808509c2068c24a40478bda140c1538612806f08c400080370d061a9401cc03b04ba0ecc0c683b902160e241cd839f011e06640768097012a04fc19883a301fd00de0008028805719dc28c82a70cb100a628f869d054e197a007c271001d009612e8698801f141c11940018002003c15682b5057a0ae40158025007200dc015800b0002003c15682b5057a0ae401280390c4e19a432d866d0cde17b4014833b02da08fc1eb830c807308c4005805b0cfa1afc29282f10ada184c3258019047e00c41e24029803201e41b54025801e0af415a82ad000200a400582310072011c2f6865b004a1982023c0470d56069c02586128073000400782ad056a0af4325808d0c4d00de0cb8667015a19aa015c00f057a0ad415680010053175c04685b2804b00640d3400f8002037c014800b001e009416886ed08da0c1417c815d041603ec090802b0be2015c2c5402b8dda0be43144025801e) (ReplayFast.packedGroup 6 0x4ca003c6b90d6e05a4003800b0422147405d802701fa007400c860c803b0dac21c8043031a1922003c5d50a3a1adc0b483d50176007406a802701fa00dc21c800700ad007600e80190bfd009e01d80330ab5002e000868b006a002c00085ce8017014401a800100161aa40b480bb0c82180c07e8026806b00d400085d4806b0004005805102d200d40fd80bb01fa183c32386bb004f0064013403580a2002c01f80190aa218442f2818d006900fe1ea80d5007e0d9c1a8839b0722030c1c14057831a156a028c0010d6d013e0b180e2806f17fc0288037009d01162e480450bfd015605d81c3030e00f2003c01d000e021c1b58391073a0eb436a405380ca031404440518ad6001c2e4404f803210e2004c0090016151a018c0010ace00c4317404b85e6088c14e808f00f1012600085f8802b02ec05c80fd01aa0052013c03b004d01161d48536806b097c01a836f073d004e009852c80870e4c1ce837a807b02e405080ba8073042414983c9079a0b140a9827a801f0bdc00740378d36063431c402f81b60374032402d829a03a2011c0010cc90086031805d037e016200fc303060e09440aa400f80f6003a00dc17500ed005e0e4802c801f0bdc199801b0602061406481a5001e0544032819305820ccc17b8100801f006c0ab833305820b54064801b008a0bdc15881330602003c13c8017030a032c058831b04860a5414d805b0096069418f832b04c6081c278811b0dee02340e5813d005e0d3c16e82b5003e16cc05b80210862101c2478489091a1244245847b090e029c0be835904360a0413581b10135008601b835501c2008401183fa806f115403384e680430fa41f5838706e60bbc22984e50042020200fc039006e103425a84b1096612bc137801e806f00f401b821906aa038406f83eb06e60bbc2618281097100f6208840f01ce104a01cc47308e2100c23a847708f20a0410a80a9020500de25f84c509761324136801e8047019c2128423084e106c14080f0803f0a0401e40178666006c17b8301030a0b0416a80c9002e0cac0fb80fe802f032c17b83330602006c0c2800f06360a540e0834d05ce1c02007c33305820b5400d80c9034a0bdc1808185063201440838065068e003c139826305ee0ccc180808300360bdc1998301019206940c282c105aa0c64028810700ca0d1c0078329050a09fc14b803707ba011413980f9037e036404281af06120c7c00b801f004600e419e84c7088e133425e84cb048e029c029403987e20fcc1f2838702161314076844500fa12b2011c4c1093212ac06384b6803f0c2418f8039014e013c00f802300420124021841d0832108420f805700d9013e0be804f00aa01fc1c283ed067a128c1d2849c80ab091c12484a8809f05f4027805501560fcc1c3807f048e0924274405582fa13ac26884dd048e0e92027c17d009e017c02a809f071a0e1c1b1807f017e091c12484de80bf120426c84d509ae0d54124821701dd013e05580c707e60e1c03f82470492134a01cc039085610b421980c7086d00e603780390896117c063843c80730294136804f00be00e41228461018e1132037c0a508b61174224845108b2067416f81410169017e10b8463018e113a01cc10300721192027c05f087d005e00d82f706660c0406481a5030a0b0416a831900a2041c0328347001e0ca4142801705720a5c06c80f704e600dc18486d9009d017e22184410876015e10b810c80a7085c081404f8192006c0d282f706660c040c2806505820ca40df8085001e09cc07c80d9009e02b4029809109de0822029c0e500ae00bc051404f80360bdc1998301030a0b0419480d90192069403281bf008a003c12b8085032a07fc02f818b01fa033c0278571013a15ba028c203040a02bc1308345001d013e02f806f00e602b407d804f00ce014c028406f80be01c4037810f0a12025404985450a861504068853e80df01bc22b83ab087501be037806709d1013e05680fb00ce11ac204804f08f9014623380510809043e056806701f5014e05680fb00aa014c0338400821b0914081410786660b0408382d4821709ac196410386aa09ac08141078192044417b833306020b043678107061e003a00bc18505ee019404281c1001e0c5418d829b002d03fe160832b06520a24131829b053a09cc18d82d506860544179405781fe088402b410784e6098c14b8208819f064c067410386ba0f94196407d848a01f2058c1c5016104061948349068e0bcc151831a81ff094c0f540a3816e028a07dc06d01f6129c02784ce81f70144029849a80db108c0368414815b0d5c1fe83f700aa0fe2039c5790afe15cc2bb80d10ae901c6056842f00e601c421540ed8926125c237847f090a06cc07640cb80360ccc16082f70195032616082f705620b0419982f7060203ec1958329061e032207dc157003501be033806e81e3085406f40e7850208541aa80de8197055c19440b582f202d2064c2c106660b5c19282e305510176031805c802b048c1e08015073101be03780710941031e0da80ec816f14c40f4865e816b0d4c13e406d8852102c1ff8417036e01b4076407d80ce01f2055c1b90679003e17b82c1001d01a601886de80930bec15882b903d900b60e5817101cd001600580050a5500960168025038a026409680650342036405d402d8196))) (q (q (ReplayFast.packedGroup 3 0x1c028816900520bfc0b483330606003c0c980b9030e025a003c0010d69000e0038009001605a417c82930116013c05d81050386019400e819100060c6a005c00902d2001c17c8293017a0082004c0070d7a002416281090116013c05d816504f6014c0258191026a03d2004c6bd000e02f401c4007802a05a4003800b07aa02ec06a80fd004e013416180310012012400c836b06ce0e4c1af833f02d60fbc0c580010b7e18bc2b38069045a0102013c0070d1d008602a83d4802b1a44003c001017a1adc17c8169000e07ec1ea80bb0386044c0168187003a005401e831b02e60fbc0de80210b31007614d825104ea) (ReplayFast.packedGroup 2 0xe541ce843900220112004c02307aa036c0b480bb05f2005404c807500120194060802b003e059a005c121026e03ac005839d06d600340094015803205d400a401981320aec17e81750172057c06b80ba802b05a415d801b004a034a007c17107dd002e0008596801302e405d8115005d001e01180038006)) (q (ReplayFast.packedGroup 1 0x5c409780cd02be02cc07940058002001c33d80230d161adc0b483d5079e02ec00280fd0012005c005803b0c89002e011800f031605a41e7800b0706) (ReplayFast.packedGroup 0 0x50002008c001867a800b001401180610132011c03580650322))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10651 : (runProg 5 (evenMask 217) (s10651,get4 s10651 0) p10651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h73 h77 h89 h98 h116
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s10651 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u34 Z1931 34),Z4751,(R (R (R Z7364 u52 52) u75 75) u116 116)⟩,⟨Z591,(R u48 Z2406 48),Z5114,(R (R Z7621 u52 52) u116 116)⟩,⟨Z1122,(R Z2993 u114 114),(R (R Z6234 u75 75) u77 77),Z1122⟩,⟨(R u96 Z1446 96),Z3427,(R (R Z7065 u58 58) u75 75),(R u96 Z1446 96)⟩⟩,⟨⟨Z158,(R u112 Z2067 112),Z4866,(R (R Z7395 u58 58) u75 75)⟩,⟨(R (R Z773 u75 75) u77 77),(R u112 Z2480 112),Z5251,(R (R (R Z7784 u52 52) u58 58) u116 116)⟩,⟨Z1148,(R (R Z3130 u53 53) u57 57),(R (R Z6606 u52 52) u116 116),Z1148⟩,⟨(R u96 Z1547 96),Z3530,(R (R (R Z7183 u54 54) u74 74) u75 75),(R u96 Z1547 96)⟩⟩,⟨⟨Z272,(R (R Z2238 u75 75) u105 105),Z4933,(R (R Z7461 u77 77) u105 105)⟩,⟨(R (R Z959 u17 17) u51 51),(R u113 Z2712 113),Z5402,(R (R (R Z7836 u52 52) u54 54) u116 116)⟩,⟨(R u32 Z1206 32),Z3236,Z6892,(R u32 Z1206 32)⟩,⟨(R u96 Z1602 96),Z3756,(R (R (R Z7232 u52 52) u74 74) u116 116),(R u96 Z1602 96)⟩⟩,⟨⟨Z353,Z2335,Z5046,(R (R (R Z7540 u18 18) u52 52) u116 116)⟩,⟨Z1027,Z2807,Z5732,Z1027⟩,⟨Z1307,(R u112 (R u96 Z3310 96) 112),(R (R (R Z6953 u18 18) u52 52) u116 116),Z1307⟩,⟨(R (R Z1814 u67 67) u97 97),Z3869,(R (R (R Z7293 u18 18) u75 75) u77 77),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z1972 u98 98),Z4760,(R Z7373 u75 75)⟩,⟨Z628,(R u112 Z2430 112),Z5149,(R Z7662 u54 54)⟩,⟨Z1128,Z2999,(R Z6302 u77 77),Z1128⟩,⟨(R u96 Z1458 96),Z3445,(R (R (R Z7089 u18 18) u52 52) u116 116),(R u96 Z1458 96)⟩⟩,⟨⟨Z186,(R (R Z2105 u9 9) u33 33),Z4888,(R (R (R Z7408 u18 18) u58 58) u77 77)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2485 112),Z5292,(R Z7802 u105 105)⟩,⟨Z1167,Z3153,(R (R Z6725 u52 52) u116 116),Z1167⟩,⟨(R u96 Z1558 96),Z3613,(R (R (R Z7188 u18 18) u74 74) u77 77),(R u96 Z1558 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u48 Z2255 48),Z4971,(R (R Z7470 u77 77) u105 105)⟩,⟨Z969,(R u113 Z2719 113),Z5413,Z969⟩,⟨(R u96 Z1232 96),Z3252,(R Z6908 u74 74),(R u96 Z1232 96)⟩,⟨(R u96 Z1644 96),Z3761,(R (R Z7258 u74 74) u105 105),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z481 u9 9),(R (R Z2347 u77 77) u105 105),Z5061,(R (R (R Z7553 u18 18) u52 52) u116 116)⟩,⟨Z1042,Z2831,Z5817,Z1042⟩,⟨(R u89 Z1342 89),Z3323,(R (R Z6976 u52 52) u116 116),(R u89 Z1342 89)⟩,⟨(R u34 Z1822 34),Z3876,(R (R (R Z7302 u54 54) u75 75) u77 77),(R u34 Z1822 34)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2015,Z4793,(R (R Z7382 u75 75) u105 105)⟩,⟨Z671,(R u48 Z2471 48),Z5155,(R (R (R Z7675 u52 52) u58 58) u116 116)⟩,⟨Z1137,Z3047,(R (R Z6330 u54 54) u77 77),Z1137⟩,⟨(R u89 Z1503 89),Z3500,(R (R Z7101 u52 52) u116 116),(R u89 Z1503 89)⟩⟩,⟨⟨(R u1 Z199 1),(R u34 Z2145 34),Z4911,(R (R (R Z7428 u52 52) u77 77) u116 116)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5376,(R (R Z7807 u52 52) u116 116)⟩,⟨Z1187,(R (R Z3184 u54 54) u58 58),(R (R (R Z6800 u18 18) u52 52) u116 116),Z1187⟩,⟨(R u32 Z1574 32),Z3665,(R (R Z7207 u18 18) u74 74),(R u32 Z1574 32)⟩⟩,⟨⟨Z309,(R u112 Z2280 112),Z4994,(R (R (R Z7478 u52 52) u77 77) u116 116)⟩,⟨(R (R Z986 u67 67) u81 81),(R u113 Z2726 113),Z5565,(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1242 96),Z3262,(R (R Z6925 u75 75) u105 105),(R u96 Z1242 96)⟩,⟨(R u96 Z1655 96),Z3830,(R (R (R Z7266 u52 52) u74 74) u116 116),(R u96 Z1655 96)⟩⟩,⟨⟨Z522,(R u112 Z2375 112),Z5078,Z7569⟩,⟨Z1070,(R Z2887 u116 116),Z6054,Z1070⟩,⟨(R u89 Z1397 89),Z3328,(R Z7045 u74 74),(R u89 Z1397 89)⟩,⟨(R (R Z1894 u33 33) u53 53),Z3882,(R (R (R Z7317 u18 18) u58 58) u75 75),(R (R Z1894 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u48 Z2048 48),Z4860,(R (R (R Z7387 u52 52) u75 75) u116 116)⟩,⟨(R (R Z720 u74 74) u77 77),(R u112 Z2476 112),Z5201,Z7775⟩,⟨Z1141,Z3081,Z6414,Z1141⟩,⟨(R u32 Z1523 32),Z3519,(R (R Z7153 u54 54) u105 105),(R u32 Z1523 32)⟩⟩,⟨⟨(R u1 Z206 1),Z2189,Z4923,(R (R Z7454 u77 77) u105 105)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u113 Z2615 113),Z5393,(R (R (R Z7822 u52 52) u105 105) u116 116)⟩,⟨Z1196,Z3211,(R (R Z6857 u52 52) u116 116),Z1196⟩,⟨(R u32 Z1582 32),Z3701,(R (R (R Z7221 u52 52) u74 74) u116 116),(R u32 Z1582 32)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2312,Z5032,(R Z7492 u18 18)⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z2783 u114 114),Z5586,(R (R Z1015 u18 18) u52 52)⟩,⟨(R u89 (R u73 Z1290 73) 89),(R u48 (R u32 Z3284 32) 48),(R Z6938 u77 77),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z3861,(R (R (R Z7279 u52 52) u74 74) u116 116),(R u50 (R u34 Z1728 34) 50)⟩⟩,⟨⟨(R Z538 u9 9),(R u112 Z2386 112),Z5086,(R (R Z7606 u52 52) u116 116)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u113 (R u89 Z2928 89) 113),(R Z6198 u74 74),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u32 Z1418 32),Z3375,(R Z7060 u75 75),(R u32 Z1418 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z4737,(R (R Z7336 u75 75) u105 105),(R (R Z1920 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1953,Z4752,(R (R Z7370 u75 75) u105 105)⟩,⟨(R (R Z614 u74 74) u75 75),(R u48 Z2411 48),Z5132,(R (R Z7654 u52 52) u116 116)⟩,⟨Z1125,(R Z2994 u114 114),(R (R (R Z6270 u52 52) u75 75) u116 116),Z1125⟩,⟨(R u96 Z1450 96),Z3428,(R Z7073 u77 77),(R u96 Z1450 96)⟩⟩,⟨⟨Z161,(R u112 Z2070 112),Z4876,(R (R Z7396 u58 58) u75 75)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2481 112),Z5257,(R (R Z7785 u52 52) u116 116)⟩,⟨Z1160,(R (R Z3131 u53 53) u57 57),(R (R (R Z6630 u52 52) u105 105) u116 116),Z1160⟩,⟨(R u96 Z1548 96),Z3531,(R (R Z7184 u74 74) u75 75),(R u96 Z1548 96)⟩⟩,⟨⟨Z289,Z2242,Z4935,(R (R (R Z7462 u52 52) u77 77) u116 116)⟩,⟨(R (R Z960 u17 17) u51 51),(R u113 Z2713 113),Z5404,(R (R (R Z7837 u52 52) u58 58) u116 116)⟩,⟨(R u32 Z1212 32),Z3248,Z6893,(R u32 Z1212 32)⟩,⟨(R u96 Z1603 96),Z3758,(R (R Z7233 u54 54) u74 74),(R u96 Z1603 96)⟩⟩,⟨⟨Z380,(R (R Z2343 u77 77) u105 105),Z5053,(R (R Z7543 u18 18) u58 58)⟩,⟨Z1029,Z2818,Z5733,Z1029⟩,⟨(R u89 Z1335 89),Z3317,(R (R Z6956 u18 18) u58 58),(R u89 Z1335 89)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3872,(R (R Z7299 u75 75) u77 77),(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z1977,Z4777,(R Z7375 u75 75)⟩,⟨Z632,(R u112 Z2431 112),Z5150,(R (R (R Z7667 u52 52) u105 105) u116 116)⟩,⟨Z1131,(R (R Z3023 u51 51) u57 57),(R Z6314 u77 77),Z1131⟩,⟨Z1466,Z3449,(R (R Z7092 u18 18) u58 58),Z1466⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z2107 u9 9) u33 33) u57 57),Z4904,(R (R (R Z7417 u52 52) u77 77) u116 116)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2487 112),Z5333,(R (R (R Z7803 u52 52) u54 54) u116 116)⟩,⟨Z1177,Z3156,(R (R Z6757 u74 74) u105 105),Z1177⟩,⟨(R u96 Z1559 96),Z3614,(R (R (R (R Z7196 u52 52) u74 74) u77 77) u116 116),(R u96 Z1559 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2261 48),Z4972,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116)⟩,⟨Z971,(R u113 Z2720 113),Z5414,Z971⟩,⟨(R u96 Z1236 96),Z3259,(R Z6909 u74 74),(R u96 Z1236 96)⟩,⟨(R u96 Z1645 96),Z3764,(R (R (R Z7259 u52 52) u74 74) u116 116),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z483 u9 9),(R u48 Z2360 48),Z5065,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116)⟩,⟨(R (R Z1065 u17 17) u53 53),Z2833,Z5827,(R (R Z1065 u17 17) u53 53)⟩,⟨Z1360,Z3325,(R Z7002 u105 105),Z1360⟩,⟨(R (R Z1865 u98 98) u116 116),Z3877,(R (R (R Z7304 u58 58) u75 75) u77 77),(R (R Z1865 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2016,Z4797,(R (R (R (R Z7383 u52 52) u54 54) u75 75) u116 116)⟩,⟨Z676,(R u112 Z2472 112),Z5170,(R (R Z7676 u52 52) u116 116)⟩,⟨Z1138,Z3049,(R Z6354 u18 18),Z1138⟩,⟨(R u89 Z1505 89),Z3505,Z7103,(R u89 Z1505 89)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z2184 u74 74) u98 98) u105 105),Z4913,(R (R Z7429 u54 54) u77 77)⟩,⟨Z920,(R u113 Z2612 113),Z5378,(R Z7816 u58 58)⟩,⟨Z1188,Z3189,(R (R Z6812 u52 52) u116 116),Z1188⟩,⟨(R u32 Z1579 32),Z3668,(R (R (R (R Z7209 u18 18) u52 52) u74 74) u116 116),(R u32 Z1579 32)⟩⟩,⟨⟨Z310,(R u112 Z2285 112),Z5017,(R (R (R Z7480 u54 54) u58 58) u77 77)⟩,⟨(R (R Z988 u67 67) u81 81),Z2780,Z5566,(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1245 96),(R u48 (R u32 Z3274 32) 48),(R (R (R Z6926 u52 52) u75 75) u116 116),(R u96 Z1245 96)⟩,⟨(R u96 Z1658 96),Z3852,(R (R Z7269 u58 58) u74 74),(R u96 Z1658 96)⟩⟩,⟨⟨Z531,(R u112 Z2376 112),Z5080,(R (R Z7572 u52 52) u116 116)⟩,⟨(R (R Z1089 u69 69) u81 81),(R Z2891 u116 116),Z6070,(R (R Z1089 u69 69) u81 81)⟩,⟨(R u89 Z1399 89),Z3335,(R Z7055 u75 75),(R u89 Z1399 89)⟩,⟨(R (R Z1896 u33 33) u53 53),Z3883,(R Z7324 u75 75),(R (R Z1896 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u48 Z2050 48),Z4861,(R (R Z7388 u54 54) u75 75)⟩,⟨(R Z721 u77 77),(R u112 Z2477 112),Z5228,(R Z7781 u105 105)⟩,⟨Z1142,(R Z3103 u116 116),Z6462,Z1142⟩,⟨(R u32 Z1531 32),Z3521,(R (R (R Z7160 u52 52) u58 58) u116 116),(R u32 Z1531 32)⟩⟩,⟨⟨(R u1 Z211 1),Z2203,Z4929,(R (R (R Z7455 u52 52) u77 77) u116 116)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u113 Z2616 113),Z5395,(R (R Z7826 u54 54) u105 105)⟩,⟨Z1199,Z3222,(R (R (R Z6869 u52 52) u54 54) u116 116),Z1199⟩,⟨(R u96 Z1599 96),Z3703,(R Z7229 u74 74),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2313,Z5034,(R (R (R Z7495 u18 18) u52 52) u116 116)⟩,⟨Z1016,(R Z2785 u114 114),Z5666,Z1016⟩,⟨(R u89 (R u73 Z1296 73) 89),(R u112 (R u96 Z3300 96) 112),(R (R Z6939 u77 77) u105 105),(R u89 (R u73 Z1296 73) 89)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z3862,(R (R (R (R Z7280 u52 52) u58 58) u74 74) u116 116),(R u50 (R u34 Z1732 34) 50)⟩⟩,⟨⟨Z567,(R u112 Z2388 112),Z5105,(R (R (R Z7612 u52 52) u105 105) u116 116)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u113 Z2930 113),(R Z6202 u74 74),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u32 Z1419 32),Z3385,(R (R (R Z7062 u52 52) u75 75) u116 116),(R u32 Z1419 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z4741,(R (R (R Z7337 u52 52) u75 75) u116 116),(R (R Z1922 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z1958,Z4754,(R (R (R Z7371 u52 52) u75 75) u116 116)⟩,⟨Z620,(R u112 Z2428 112),Z5136,(R Z7655 u54 54)⟩,⟨Z1126,(R Z2996 u114 114),(R (R Z6274 u54 54) u75 75),Z1126⟩,⟨(R u96 Z1452 96),Z3432,(R Z7074 u77 77),(R u96 Z1452 96)⟩⟩,⟨⟨Z163,(R u112 Z2071 112),Z4883,(R (R Z7402 u18 18) u77 77)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2482 112),Z5271,(R (R Z7786 u52 52) u116 116)⟩,⟨Z1161,Z3147,(R (R (R Z6654 u52 52) u54 54) u116 116),Z1161⟩,⟨(R u96 Z1556 96),Z3572,(R (R (R Z7185 u58 58) u74 74) u75 75),(R u96 Z1556 96)⟩⟩,⟨⟨Z293,(R u48 Z2243 48),Z4950,(R (R (R (R Z7468 u52 52) u77 77) u105 105) u116 116)⟩,⟨(R (R Z962 u17 17) u51 51),(R u113 Z2714 113),Z5406,(R (R Z7838 u52 52) u116 116)⟩,⟨(R u32 Z1221 32),Z3249,Z6897,(R u32 Z1221 32)⟩,⟨(R u96 Z1607 96),Z3759,(R (R Z7235 u58 58) u74 74),(R u96 Z1607 96)⟩⟩,⟨⟨Z405,(R (R Z2344 u77 77) u105 105),Z5056,(R (R (R (R Z7546 u18 18) u52 52) u105 105) u116 116)⟩,⟨(R Z1037 u116 116),Z2819,Z5770,(R Z1037 u116 116)⟩,⟨(R u89 Z1338 89),Z3319,(R (R Z6965 u52 52) u116 116),(R u89 Z1338 89)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3874,(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1989,Z4789,(R (R (R (R Z7377 u52 52) u75 75) u105 105) u116 116)⟩,⟨Z633,(R u112 Z2433 112),Z5151,(R (R Z7668 u54 54) u105 105)⟩,⟨Z1133,(R (R Z3025 u51 51) u57 57),(R Z6318 u77 77),Z1133⟩,⟨Z1486,Z3463,Z7098,Z1486⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),Z4907,(R Z7426 u77 77)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u113 Z2511 113),Z5361,(R (R Z7804 u52 52) u116 116)⟩,⟨Z1181,(R (R Z3179 u54 54) u58 58),(R (R Z6772 u75 75) u105 105),Z1181⟩,⟨(R u96 Z1560 96),Z3619,(R (R (R Z7197 u54 54) u74 74) u77 77),(R u96 Z1560 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u112 Z2273 112),Z4973,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116)⟩,⟨(R (R Z983 u67 67) u81 81),(R u113 Z2724 113),Z5417,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1238 96),Z3260,(R (R Z6910 u74 74) u105 105),(R u96 Z1238 96)⟩,⟨(R u96 Z1646 96),Z3823,(R (R Z7260 u54 54) u74 74),(R u96 Z1646 96)⟩⟩,⟨⟨Z518,(R u48 Z2361 48),Z5067,(R (R (R Z7555 u18 18) u52 52) u116 116)⟩,⟨(R (R Z1067 u17 17) u53 53),Z2835,(R Z5970 u77 77),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1380,Z3326,(R (R (R Z7022 u52 52) u54 54) u116 116),Z1380⟩,⟨(R Z1869 u116 116),Z3880,(R (R (R (R Z7314 u18 18) u52 52) u75 75) u116 116),(R Z1869 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u48 Z2035 48),Z4819,(R (R (R Z7384 u52 52) u75 75) u116 116)⟩,⟨Z677,(R u112 Z2473 112),Z5172,(R Z7685 u58 58)⟩,⟨Z1139,Z3051,(R Z6370 u18 18),Z1139⟩,⟨Z1507,Z3510,(R Z7115 u58 58),Z1507⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z2186 u74 74) u98 98) u105 105),Z4915,(R (R Z7431 u58 58) u77 77)⟩,⟨(R (R Z931 u81 81) u114 114),(R u113 Z2613 113),Z5380,(R (R (R (R Z7818 u52 52) u54 54) u105 105) u116 116)⟩,⟨Z1189,Z3207,(R (R Z6823 u52 52) u116 116),Z1189⟩,⟨(R u32 Z1580 32),Z3670,(R (R (R Z7212 u18 18) u58 58) u74 74),(R u32 Z1580 32)⟩⟩,⟨⟨Z320,(R u112 Z2287 112),Z5019,(R (R Z7486 u58 58) u77 77)⟩,⟨Z989,(R Z2781 u114 114),Z5571,Z989⟩,⟨(R u89 (R u73 Z1283 73) 89),(R u48 (R u32 Z3280 32) 48),(R (R Z6927 u54 54) u75 75),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z3854,(R (R (R (R Z7272 u52 52) u74 74) u105 105) u116 116),(R u50 (R u34 Z1724 34) 50)⟩⟩,⟨⟨(R Z533 u9 9),(R u112 Z2378 112),Z5081,(R (R Z7599 u52 52) u116 116)⟩,⟨(R Z1090 u81 81),(R u113 Z2921 113),(R (R Z6078 u52 52) u116 116),(R Z1090 u81 81)⟩,⟨(R u89 Z1401 89),Z3339,(R Z7056 u75 75),(R u89 Z1401 89)⟩,⟨(R (R Z1897 u33 33) u53 53),Z3886,(R (R (R Z7326 u52 52) u75 75) u116 116),(R (R Z1897 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u112 Z2058 112),Z4862,(R (R (R Z7389 u54 54) u58 58) u75 75)⟩,⟨Z735,(R u112 Z2478 112),Z5234,(R (R (R Z7782 u52 52) u54 54) u116 116)⟩,⟨Z1143,(R Z3104 u116 116),(R Z6474 u54 54),Z1143⟩,⟨(R u32 Z1535 32),Z3524,(R (R Z7180 u74 74) u75 75),(R u32 Z1535 32)⟩⟩,⟨⟨(R u1 Z212 1),Z2204,Z4930,(R (R Z7456 u54 54) u77 77)⟩,⟨Z936,(R u113 Z2617 113),Z5396,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116)⟩,⟨Z1201,Z3234,(R (R (R Z6871 u52 52) u58 58) u116 116),Z1201⟩,⟨(R u96 Z1600 96),Z3704,(R Z7230 u74 74),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2314,Z5035,(R (R (R Z7506 u18 18) u52 52) u116 116)⟩,⟨Z1017,Z2787,Z5686,Z1017⟩,⟨(R u89 (R u73 Z1299 73) 89),(R u112 (R u96 Z3306 96) 112),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u89 (R u73 Z1299 73) 89)⟩,⟨(R (R Z1789 u33 33) u51 51),Z3866,(R (R (R Z7282 u52 52) u74 74) u116 116),(R (R Z1789 u33 33) u51 51)⟩⟩,⟨⟨Z588,(R u112 Z2389 112),Z5107,(R (R (R Z7618 u52 52) u54 54) u116 116)⟩,⟨Z1095,(R u113 (R u89 Z2934 89) 113),(R (R (R Z6210 u52 52) u74 74) u116 116),Z1095⟩,⟨(R u32 Z1430 32),Z3417,(R (R Z7063 u54 54) u75 75),(R u32 Z1430 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z4743,(R (R Z7340 u58 58) u75 75),(R (R Z1923 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z1960,Z4758,(R (R Z7372 u54 54) u75 75)⟩,⟨Z622,(R u112 Z2429 112),Z5138,(R (R Z7661 u52 52) u116 116)⟩,⟨Z1127,(R Z2997 u114 114),(R (R Z6294 u18 18) u77 77),Z1127⟩,⟨(R u96 Z1457 96),Z3434,(R Z7078 u77 77),(R u96 Z1457 96)⟩⟩,⟨⟨Z165,(R u112 Z2073 112),Z4887,(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2483 112),Z5285,(R Z7795 u58 58)⟩,⟨Z1164,Z3152,(R (R (R Z6664 u52 52) u58 58) u116 116),Z1164⟩,⟨(R u96 Z1557 96),Z3575,(R (R Z7186 u74 74) u75 75),(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u48 Z2249 48),Z4951,(R (R (R Z7469 u54 54) u77 77) u105 105)⟩,⟨Z967,(R u113 Z2718 113),Z5407,(R (R (R Z7841 u52 52) u58 58) u116 116)⟩,⟨(R u96 Z1229 96),Z3250,(R Z6905 u74 74),(R u96 Z1229 96)⟩,⟨(R u32 Z1642 32),Z3760,(R Z7237 u74 74),(R u32 Z1642 32)⟩⟩,⟨⟨Z472,(R (R Z2346 u77 77) u105 105),Z5059,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116)⟩,⟨(R Z1040 u116 116),Z2830,Z5772,(R Z1040 u116 116)⟩,⟨(R u89 Z1340 89),Z3321,(R Z6975 u105 105),(R u89 Z1340 89)⟩,⟨Z1818,Z3875,(R (R (R (R Z7301 u52 52) u75 75) u77 77) u116 116),Z1818⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1993,Z4791,(R (R (R Z7378 u54 54) u75 75) u105 105)⟩,⟨(R Z643 u9 9),(R u112 Z2436 112),Z5153,(R (R (R Z7673 u52 52) u54 54) u116 116)⟩,⟨Z1134,Z3030,(R (R (R Z6326 u52 52) u77 77) u116 116),Z1134⟩,⟨(R u89 Z1499 89),Z3467,Z7099,(R u89 Z1499 89)⟩⟩,⟨⟨(R Z193 u66 66),(R (R (R Z2109 u9 9) u33 33) u57 57),Z4909,(R (R Z7427 u77 77) u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u113 Z2512 113),Z5374,(R (R (R Z7805 u52 52) u58 58) u116 116)⟩,⟨Z1185,(R Z3182 u54 54),(R (R (R Z6787 u52 52) u77 77) u116 116),Z1185⟩,⟨Z1572,Z3644,(R (R Z7206 u18 18) u74 74),Z1572⟩⟩,⟨⟨Z308,(R u112 Z2274 112),Z4975,(R (R (R Z7477 u52 52) u77 77) u116 116)⟩,⟨(R (R Z985 u67 67) u81 81),(R u113 Z2725 113),Z5559,(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1241 96),Z3261,(R (R (R Z6911 u52 52) u74 74) u116 116),(R u96 Z1241 96)⟩,⟨(R u96 Z1650 96),Z3829,(R (R Z7265 u74 74) u105 105),(R u96 Z1650 96)⟩⟩,⟨⟨Z519,(R u48 Z2364 48),Z5071,(R (R (R Z7556 u18 18) u52 52) u116 116)⟩,⟨(R (R Z1068 u17 17) u53 53),(R Z2865 u52 52),(R Z6042 u77 77),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1385,Z3327,(R Z7041 u74 74),Z1385⟩,⟨Z1871,Z3881,(R (R (R Z7315 u18 18) u54 54) u75 75),Z1871⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u48 Z2038 48),Z4842,(R (R (R (R Z7385 u52 52) u58 58) u75 75) u116 116)⟩,⟨Z678,(R u112 Z2474 112),Z5192,(R Z7769 u105 105)⟩,⟨Z1140,(R (R Z3078 u52 52) u58 58),(R (R Z6382 u18 18) u54 54),Z1140⟩,⟨(R u89 Z1510 89),Z3512,(R (R (R Z7152 u52 52) u105 105) u116 116),(R u89 Z1510 89)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z2187 u74 74) u98 98) u105 105),Z4920,(R Z7453 u77 77)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u113 Z2614 113),Z5390,(R (R (R (R Z7820 u52 52) u58 58) u105 105) u116 116)⟩,⟨Z1191,Z3208,(R Z6849 u105 105),Z1191⟩,⟨(R u32 Z1581 32),Z3699,(R (R Z7214 u18 18) u74 74),(R u32 Z1581 32)⟩⟩,⟨⟨Z326,Z2295,Z5030,(R (R Z7487 u58 58) u77 77)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z2782 u114 114),Z5583,(R (R Z1011 u18 18) u52 52)⟩,⟨(R u89 (R u73 Z1286 73) 89),(R u48 (R u32 Z3283 32) 48),(R (R Z6932 u18 18) u77 77),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z3856,(R (R (R (R Z7278 u52 52) u54 54) u74 74) u116 116),(R u50 (R u34 Z1726 34) 50)⟩⟩,⟨⟨(R Z536 u9 9),(R u112 Z2385 112),Z5082,(R Z7600 u54 54)⟩,⟨(R (R Z1091 u69 69) u81 81),(R u113 Z2924 113),(R (R Z6174 u74 74) u77 77),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u32 Z1414 32),Z3351,(R Z7059 u75 75),(R u32 Z1414 32)⟩,⟨Z1899,Z4734,(R Z7335 u75 75),Z1899⟩⟩⟩,⟨⟨⟨Z141,(R u112 Z2064 112),Z4864,(R (R Z7392 u58 58) u75 75)⟩,⟨Z749,(R u112 Z2479 112),Z5248,(R (R Z7783 u52 52) u116 116)⟩,⟨Z1145,Z3105,(R (R Z6578 u52 52) u116 116),Z1145⟩,⟨(R u96 Z1546 96),Z3525,(R (R (R (R Z7182 u52 52) u74 74) u75 75) u116 116),(R u96 Z1546 96)⟩⟩,⟨⟨(R u1 Z213 1),Z2205,Z4931,(R Z7460 u77 77)⟩,⟨Z941,(R u113 Z2708 113),Z5401,(R (R (R Z7835 u52 52) u54 54) u116 116)⟩,⟨(R u32 Z1203 32),Z3235,Z6889,(R u32 Z1203 32)⟩,⟨(R u96 Z1601 96),Z3706,(R (R Z7231 u74 74) u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z350 u69 69),Z2315,Z5041,(R (R (R Z7533 u18 18) u52 52) u116 116)⟩,⟨Z1018,Z2796,Z5687,Z1018⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u112 (R u96 Z3309 96) 112),(R (R Z6943 u58 58) u77 77),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z1791 u33 33) u51 51),Z3868,(R (R Z7286 u54 54) u74 74),(R (R Z1791 u33 33) u51 51)⟩⟩,⟨⟨Z590,Z2401,Z5113,(R (R (R Z7620 u52 52) u58 58) u116 116)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u113 (R u89 Z2937 89) 113),(R Z6230 u74 74),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u96 Z1440 96),Z3424,(R Z7064 u75 75),(R u96 Z1440 96)⟩,⟨Z1924,Z4744,(R (R Z7363 u75 75) u105 105),Z1924⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10651 ok10651)
