import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s41774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 5534662810227242549260) (lf 57349)) (node (lf 30239724216359) (lf 7822131139562495524888) (lf 8781596026274342125606) (lf 30239724216359)) (node (lf 1564857) (lf 8043708250025619996712) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 738678859104550926) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3359023) (lf 9224470992137856385036) (lf 1006739467)) (node (lf 97318390292645) (lf 8043681219631762702360) (lf 9003083075740035301450) (lf 97318390292645)) (node (lf 120410282221707) (lf 9150666020136072118318) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 137449758998554) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7305658333195195957270) (lf 7600842263877932630150)) (node (lf 16308986039) (lf 9371864809538799108124) (lf 16308986039) (lf 16308986039)) (node (lf 5436416017) (lf 9150666026733141884986) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 141300532576326) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044376608787) (lf 6346436645261274316816) (lf 130849266532378) (lf 17044376608787)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9298276037806919712880) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 9224002615577585745928) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 9224047653772882788364) (lf 4764803079)) (node (lf 819750800968704134) (lf 7895963151853741735960) (lf 9002902914162754109482) (lf 819750800968704134)) (node (lf 14228750536) (lf 9372026945722454507560) (lf 14228750536) (lf 14228750536)) (node (lf 6376087631) (lf 1098966829294845966) (lf 6376087631) (lf 6376087631))) (node (node (lf 909820592747806859) (lf 3162439) (lf 1107963581577773070) (lf 909820592747806859)) (node (lf 61026184060971) (lf 9371909843336049639448) (lf 1126034055449444456) (lf 61026184060971)) (node (lf 14832738507) (lf 9372062981116543303732) (lf 14832738507) (lf 14832738507)) (node (lf 1925291) (lf 141298250874916) (lf 1925291) (lf 1925291))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 9002902903167637831702) (lf 7674566190327676371080)) (node (lf 16443154597) (lf 6641584558137745408030) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157712302098) (lf 9371909869724328706120) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 68727329169461) (lf 1157555959674814538) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51131384569883) (lf 7895990169053459496976) (lf 7305676355290286866468) (lf 51131384569883)) (node (lf 4094124077) (lf 9372026940224896368670) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 747686057956655112) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 9002686722688942260232) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13356032135) (lf 3293467) (lf 747674510937079820) (lf 13356032135)) (node (lf 101716168335497) (lf 7822203197156533583896) (lf 1125993373519118378) (lf 101716168335497)) (node (lf 118210990497927) (lf 9371756733043346669614) (lf 118210990497927) (lf 118210990497927)) (node (lf 14966972575) (lf 945844442500841494) (lf 14966972575) (lf 14966972575))) (node (node (lf 112709673787531) (lf 3293515) (lf 765690008958222350) (lf 112709673787531)) (node (lf 131403384971431) (lf 9371657643955939688476) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 8855419040162426601526) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554170245292) (lf 1157540564095877158) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1237015) (lf 3383707) (lf 9224470997635414523926) (lf 1237015)) (node (lf 12416639127) (lf 7379481342685233922078) (lf 12416639127) (lf 12416639127)) (node (lf 16443416787) (lf 9372081008709192351820) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 1126015366369067090) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431759) (lf 7600977371862391160848) (lf 909817291662245924) (lf 52231030431759)) (node (lf 12684992669) (lf 6715425583125804515368) (lf 12684992669) (lf 12684992669)) (node (lf 51133398212635) (lf 1157560353292206088) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243663455) (lf 7748380183268449107976) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 909804097522712588) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 8043600154838469885976) (lf 1071965570348154950) (lf 96218878664843)) (node (lf 12101532535098593320968) (lf 8855337970971087274030) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105561) (lf 141298653020186) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3424599) (lf 1125977980356329486) (lf 43433863553039)) (node (lf 3288670225) (lf 9371729701549977747484) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 9371864826031473524794) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407411798191) (lf 1157540564364312618) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 118209782210711) (lf 7600761199080276983824) (lf 1098969576328445978) (lf 118209782210711)) (node (lf 8120639543) (lf 7527109338470707314718) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 9372081013107238862932) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 1157560360539963508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319071) (lf 6198808653873847435288) (lf 9224443983734231646244) (lf 1319071)) (node (lf 17114325179) (lf 8855274917277769089064) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 1157536164304470028) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 8781559980984648679432) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7453124193896525578252) (lf 155655)) (node (lf 1324087979945549830) (lf 9150296712871999160344) (lf 1071947978162110502) (lf 1324087979945549830)) (node (lf 1548473) (lf 7896161319033439420456) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 765700456868823054) (lf 14832853205) (lf 14832853205))) (node (node (lf 1812062219) (lf 3424567) (lf 6272568603073497448462) (lf 1812062219)) (node (lf 11611234469) (lf 7600977376260437671960) (lf 9224480033421971603530) (lf 11611234469)) (node (lf 129207314768011) (lf 7379517383576880857140) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584161865) (lf 765702107411333156) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187857) (lf 3482023) (lf 7305676347593705472022) (lf 1187857)) (node (lf 16241868980) (lf 8043744272225569259548) (lf 16241868980) (lf 16241868980)) (node (lf 16174948559) (lf 9372062984415078187066) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1157559257941311558) (lf 16846348531) (lf 16846348531))) (node (node (lf 50029725442059) (lf 7600815242275805528080) (lf 1108016358136594458) (lf 50029725442059)) (node (lf 67624193450027) (lf 8855364983772758523934) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798002144061571222) (lf 10805583898) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936701104218) (lf 7748272096877392019464) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 945832893064888332) (lf 2617434119)) (node (lf 1035927981531652230) (lf 9297915701458217795608) (lf 8781559999676346351658) (lf 1035927981531652230)) (node (lf 1630279) (lf 6862972516317008347180) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1125988427059118094) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3293511) (lf 7453223274187839537166) (lf 42333143932939)) (node (lf 34637770743823) (lf 9372080980121890029592) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980237) (lf 8855274924974350483510) (lf 13758980237) (lf 13758980237)) (node (lf 16846250187) (lf 1157559255659610148) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812127763) (lf 3244411) (lf 909809595080851478) (lf 1812127763)) (node (lf 12685058213) (lf 7527028273677414498334) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970954121427) (lf 9371927884122838220872) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028021) (lf 1107996567665557578) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736280076) (lf 9150404794865009737744) (lf 8781415881189735350308) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 7600833269868454576168) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 891801246032773128) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 1098953083653931016) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 40133852209159) (lf 3440925) (lf 7453250294686092181516) (lf 40133852209159)) (node (lf 792726454291169416) (lf 9297942723055982067736) (lf 9224471008630530801706) (lf 792726454291169416)) (node (lf 127007486173319) (lf 9371765740242601426990) (lf 127007486173319) (lf 127007486173319)) (node (lf 761937) (lf 141297311350806) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3490125) (lf 891790798524825614) (lf 95118293082253)) (node (lf 131403384938639) (lf 8043537106642709839900) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 9150666024534118629430) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 1157555957258895398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 3539327) (lf 891802890870751258) (lf 47832447000599)) (node (lf 12819292327) (lf 8043564129339985739806) (lf 12819292327) (lf 12819292327)) (node (lf 1777877) (lf 9298122896727891165262) (lf 1777877) (lf 1777877)) (node (lf 1684415537855774774) (lf 134151224066152) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 105014031999119) (lf 8043708236831480463376) (lf 9224281854147646013476) (lf 105014031999119)) (node (lf 4228341815) (lf 7379517376979811090472) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195851) (lf 1157503178955145228) (lf 67626341195851) (lf 67626341195851)) (node (lf 115457138711701987074490430) (lf 7453250292487068925960) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 92919001325703) (lf 3408169) (lf 9224281840953506480140) (lf 92919001325703)) (node (lf 129205167055019) (lf 9371765728147973521432) (lf 9224444002425929318470) (lf 129205167055019)) (node (lf 14027399305) (lf 8043708253324154880046) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 141300800765978) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 1071939182068449302) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 9150512904345811009594) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 1157555957527330858) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963870386419859607) (lf 6198817656675055681552) (lf 909835981346619418) (lf 963870386419859607)) (node (lf 8120639529) (lf 8855274911780210950174) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 9371927891819419615318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 1157562559697469558) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1351717) (lf 7600761203478323494936) (lf 7453250308979743342630) (lf 1351717)) (node (lf 12819226783) (lf 7527172394363048755240) (lf 12819226783) (lf 12819226783)) (node (lf 999920078253867210) (lf 141296640262156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105593) (lf 945830695518486536) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1130630) (lf 3293449) (lf 6272568601973985820684) (lf 1130630)) (node (lf 127005338443943) (lf 6420223625954293252120) (lf 9003083055948826001446) (lf 127005338443943)) (node (lf 1515697) (lf 9298122875837170237480) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 909815644944941070) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033385995) (lf 3350935) (lf 9002686725987477143566) (lf 5033385995)) (node (lf 11879686309) (lf 8043708241229526974488) (lf 1126015363751673938) (lf 11879686309)) (node (lf 1053962173263995018) (lf 7896107282434980642868) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7047028777) (lf 909817295487451172) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854089) (lf 3252619) (lf 8781415873493153955862) (lf 26939175854089)) (node (lf 1387141674337476644) (lf 9298140883638609985564) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948553) (lf 8855365006862502707272) (lf 16174948553) (lf 16174948553)) (node (lf 2056435) (lf 1157562556476244038) (lf 2056435) (lf 2056435))) (node (node (lf 50031738740763) (lf 6420241635954756255760) (lf 7305658340891777351716) (lf 50031738740763)) (node (lf 12685107371) (lf 8855401012569777553438) (lf 12685107371) (lf 12685107371)) (node (lf 1777753) (lf 725156514947497992) (lf 1777753) (lf 1777753)) (node (lf 139105067229371) (lf 9076437670186895654920) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 7453223273088327909388) (lf 10134560903)) (node (lf 31338833174537) (lf 7600833261072361553944) (lf 945849387216158762) (lf 31338833174537)) (node (lf 12027664488512367419398) (lf 8043708252224643252268) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967070935) (lf 738678859641421846) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143965709) (lf 3424585) (lf 9002749776382260445198) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 7379409283991684235292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679501) (lf 9150485880549023481910) (lf 1679501) (lf 1679501)) (node (lf 15772262573) (lf 1157562554194542628) (lf 15772262573) (lf 15772262573))) (node (node (lf 14295474329) (lf 3375485) (lf 9224281846451064619030) (lf 14295474329)) (node (lf 65424767508503) (lf 8043537107742221467678) (lf 65424767508503) (lf 65424767508503)) (node (lf 133055538446547) (lf 9372062992111659581512) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982863540) (lf 115459526295634) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224588) (lf 8043618164838932889616) (lf 7453376408669798318116) (lf 990895282853224588)) (node (lf 8389107741) (lf 7379481348182792060968) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 945844441561317384) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 7453223270889304653832) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133315338245) (lf 3408159) (lf 9076563773175485513740) (lf 40133315338245)) (node (lf 1400875) (lf 7600869289869380583448) (lf 8781560015069509140550) (lf 1400875)) (node (lf 1035941177416278150) (lf 9150422825756193669166) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827033) (lf 1157559254720086038) (lf 1827033) (lf 1827033))) (node (node (lf 774704907479523466) (lf 3227987) (lf 9002920913168100835342) (lf 774704907479523466)) (node (lf 8781442908838841073806) (lf 8043555121041219354652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 7896107285733515526202) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 1157560355305472038) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84023517438318590189256710) (lf 6420151563962208682000) (lf 1071946878649925658) (lf 84023517438318590189256710)) (node (lf 16577388711) (lf 8043591150937750011934) (lf 16577388711) (lf 16577388711)) (node (lf 2007253) (lf 9298140911126400680014) (lf 2007253) (lf 2007253)) (node (lf 136905775440055) (lf 137449758998632) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 999903581619609750) (lf 8043744265628499492880) (lf 9076743930354720194596) (lf 999903581619609750)) (node (lf 4228309023) (lf 8043600163634562908200) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 141296639623180) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106334) (lf 9002776794681489833992) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261177481) (lf 3260715) (lf 9076743917160580661260) (lf 110512261177481)) (node (lf 1053944578930204810) (lf 8043618169236979400728) (lf 8781596046065551425610) (lf 1053944578930204810)) (node (lf 50033081294923) (lf 9371873826633658515502) (lf 50033081294923) (lf 50033081294923)) (node (lf 16242262246) (lf 10805379098) (lf 16242262246) (lf 16242262246))) (node (node (lf 113809185431687) (lf 3490145) (lf 7305649325995941199894) (lf 113809185431687)) (node (lf 11879686289) (lf 8043618171436002656284) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 8043744288718243676218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 1157560355573907498) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330573028833030774806) (lf 6862900443329807499280) (lf 1098987168514752538) (lf 10330573028833030774806)) (node (lf 12416639129) (lf 7527172388865490616350) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 9372062999808240975958) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 6051162634893771505672) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2751766533) (lf 6346391613663047041048) (lf 7748524314949199642662) (lf 2751766533)) (node (lf 516157) (lf 8043681228427855724584) (lf 516157) (lf 516157)) (node (lf 1126021967331868874) (lf 1157559254048997388) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227907) (lf 1107960283043528712) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1105927) (lf 3293455) (lf 675616916899020812) (lf 1105927)) (node (lf 100617059360903) (lf 7379454317788934766616) (lf 7453376411968333201450) (lf 100617059360903)) (node (lf 2105521) (lf 9298140890235679752232) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 88520216346638) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624254603) (lf 3473729) (lf 945833992576516110) (lf 13624254603)) (node (lf 11611185293) (lf 7896161310237346398232) (lf 1099009158747635816) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 9371873829932193398836) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 1157540563961659428) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 7453376400973216923670) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9372062967922403770396) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 8043744296414825070664) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 111061479784522) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85232590957988797898440714) (lf 6715398548333900709904) (lf 8781397866791225835556) (lf 85232590957988797898440714)) (node (lf 16845856939) (lf 9150566932148176764958) (lf 16845856939) (lf 16845856939)) (node (lf 5973385289) (lf 725162012505718792) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 7305586267904576503816) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 97318121824421) (lf 6862972505321892069400) (lf 9224317886243199926314) (lf 97318121824421)) (node (lf 118211393167559) (lf 9372026947921477763116) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 891801246972297238) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 9002758783581515202574) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 8043492070646436053020) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 8043744286519220420662) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980222125) (lf 1157533967026012198) (lf 16980222125) (lf 16980222125))) (node (node (lf 14228357272) (lf 3473789) (lf 1098960780235964438) (lf 14228357272)) (node (lf 11437260579666835849238) (lf 7379472335485979164702) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1531287651155091538) (lf 9371909871923351961676) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2023543) (lf 1098993768604794962) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870927) (lf 7600959357463881646096) (lf 9002902910864219226148) (lf 34636696870927)) (node (lf 16980091067) (lf 8855220874082240544808) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1071945231127920648) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 9002749773083725561864) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 891789699013197836) (lf 40133852274697)) (node (lf 1342097980676988938) (lf 7527091320773662916632) (lf 8781596043866528170054) (lf 1342097980676988938)) (node (lf 48933166964745) (lf 7600959373956556062766) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810649) (lf 141298250317850) (lf 1810649) (lf 1810649))) (node (node (lf 918828892453732493) (lf 3391829) (lf 9076743918260092289038) (lf 918828892453732493)) (node (lf 3288719377) (lf 7527055294175667142684) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 9298059835337991585850) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735727) (lf 1157533967294447658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 6198808649475800924176) (lf 891803990382395418) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 9372026966613175435342) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 1108016361022341230) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270367) (lf 9372026932528314974224) (lf 1107975676206317604) (lf 270367)) (node (lf 8523341855) (lf 7379535391378320605224) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 765700456734605324) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881518900173848766) (lf 891787499989942280) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 900812294115631238) (lf 3391789) (lf 1107962482066784268) (lf 900812294115631238)) (node (lf 24741897609229) (lf 9371783742546483036184) (lf 1071967769371410506) (lf 24741897609229)) (node (lf 1486237360290619402) (lf 9298122879135705120814) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577847527) (lf 134151224066074) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198697607) (lf 3244399) (lf 8781388851895389683734) (lf 113811198697607)) (node (lf 16174686353) (lf 9371783744745506291740) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 8855419042361449857082) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 1157536168196784198) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14563877015) (lf 8043492064049366286352) (lf 1098989367538040858) (lf 14563877015)) (node (lf 16711622837) (lf 9150485867354883948574) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 9372026973210245202010) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 630578721601978376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11544101029) (lf 6862900447727854010392) (lf 909818391173873702) (lf 11544101029)) (node (lf 1056829) (lf 9371846801737359360040) (lf 1056829) (lf 1056829)) (node (lf 8389369947) (lf 725162012908371982) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 9224443968341068857352) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 6051171644292049518604) (lf 90117)) (node (lf 10846928735012546469894) (lf 7895918115857467949080) (lf 9002956955159259398182) (lf 10846928735012546469894)) (node (lf 1564849) (lf 8855364989270316662824) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1157515273717448718) (lf 8389369933) (lf 8389369933))) (node (node (lf 1812045835) (lf 3391797) (lf 9224479999337111142412) (lf 1812045835)) (node (lf 11879686315) (lf 9150485864056349065240) (lf 9076870052035007725642) (lf 11879686315)) (node (lf 129206375243915) (lf 9372026949020989390894) (lf 129206375243915) (lf 129206375243915)) (node (lf 15503777959) (lf 141304022384666) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174410) (lf 3408241) (lf 7748380190965030502422) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 8043708243428550230044) (lf 12483739828) (lf 12483739828)) (node (lf 7583965201) (lf 9298239979323086733370) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 1071965573770756166) (lf 16846332147) (lf 16846332147))) (node (node (lf 17044376608779) (lf 6420223621556246741008) (lf 134148204068890) (lf 17044376608779)) (node (lf 33539064422427) (lf 9371864810638310735902) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 9372063014101892137072) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 6051171642093026263048) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 738667307118837772) (lf 1543626759)) (node (lf 1035927981531660455) (lf 8043537104443686584344) (lf 9076689890457726533674) (lf 1035927981531660455)) (node (lf 1671368) (lf 9298275998224501112872) (lf 1671368) (lf 1671368)) (node (lf 8523604059) (lf 1157559254183215118) (lf 8523604059) (lf 8523604059))) (node (node (lf 1155085) (lf 3211591) (lf 6125057700878335901710) (lf 1155085)) (node (lf 34637770743847) (lf 9298140881439586730008) (lf 1126035154961088616) (lf 34637770743847)) (node (lf 1679563) (lf 9372080995515052818484) (lf 1679563) (lf 1679563)) (node (lf 16846282987) (lf 1071946882073083940) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 9076689879462610255894) (lf 7674638256168252850316)) (node (lf 2007221) (lf 6715371534432717832222) (lf 2007221) (lf 2007221)) (node (lf 1522266157846519826) (lf 8855419050058031251528) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905641320629) (lf 1098989370558283850) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478020867438799962124) (lf 8043564121643404345360) (lf 7453250307880231714852) (lf 10478020867438799962124)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 1157516372826439688) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 9076473698983914684424) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7305658333200028598407) (lf 3326235) (lf 9002758782482003574796) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 7895990173451506008088) (lf 9003083058147849257002) (lf 101716168319113)) (node (lf 127007083520135) (lf 7600878309163263246382) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587295) (lf 945838393777602582) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049483) (lf 3342667) (lf 8781415869095107444750) (lf 95118293049483)) (node (lf 131403384971407) (lf 6346436651858344083484) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 9150566945342316298294) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554572898476) (lf 91270270484518) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 17044108140551) (lf 3408255) (lf 9224480004834669281302) (lf 17044108140551)) (node (lf 16577405111) (lf 7527055295275178770462) (lf 16577405111) (lf 16577405111)) (node (lf 1745107) (lf 8043744299713359953998) (lf 1745107) (lf 1745107)) (node (lf 1684415537923154006) (lf 1157562557281550418) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 86441664369572614550798358) (lf 7896125277042280857616) (lf 8781559996377811468324) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 1125988426656464904) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 747672311913824264) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 79791760605869319544422404) (lf 3260711) (lf 8781559983183671934988) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 8855256894083166552088) (lf 1098987168515031110) (lf 102815948431499)) (node (lf 14027399367) (lf 9150485876150976970798) (lf 14027399367) (lf 14027399367)) (node (lf 1777825) (lf 108862456250394) (lf 1777825) (lf 1777825))) (node (node (lf 43432789794827) (lf 3473751) (lf 9224470993237368012814) (lf 43432789794827)) (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 7896134307331279798330) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 93469293740074) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 7895909104260166680592) (lf 1107976775717404698) (lf 118209782145159)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 8855419057754612645974) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 1126034058066739316) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319069) (lf 6420169582758764707864) (lf 9076897052742051069988) (lf 1319069)) (node (lf 12819292335) (lf 9150422822457658785832) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 945844441829752844) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 9002920909869565952008) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 7748272099076415275020) (lf 155659)) (node (lf 1324087980348203014) (lf 9297870665461944008728) (lf 1098969576328986662) (lf 1324087980348203014)) (node (lf 1548465) (lf 8043744278822639026216) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1157518572252381198) (lf 14832853197) (lf 14832853197))) (node (node (lf 2885804043) (lf 3506487) (lf 7453160223793056235534) (lf 2885804043)) (node (lf 12684992683) (lf 9371864807339775852568) (lf 1071972167417921618) (lf 12684992683)) (node (lf 1053962173398221003) (lf 9371765743541136310324) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584161833) (lf 1157518573728776228) (lf 7584161833) (lf 7584161833))) (node (node (lf 9346855575561) (lf 3506545) (lf 7453250300183650320406) (lf 9346855575561)) (node (lf 16241868982) (lf 9371909845535072895004) (lf 16241868982) (lf 16241868982)) (node (lf 14027432137) (lf 9372080998813587701818) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1107994370789785670) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738724379) (lf 8043537100045640073232) (lf 1126030756914511898) (lf 50031738724379)) (node (lf 67623924883483) (lf 9150512888952648220702) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076770979996205891734) (lf 90170759061540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122097210) (lf 639585920856735752) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 4764917767) (lf 3293463) (lf 76972793479180) (lf 4764917767)) (node (lf 1384489) (lf 9371702677753190219800) (lf 9002920928561263624234) (lf 1384489)) (node (lf 47834058006599) (lf 7527055302971760164908) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 1157562552718147598) (lf 8523604047) (lf 8523604047))) (node (node (lf 15944059559941) (lf 3342663) (lf 7748371179367729233934) (lf 15944059559941)) (node (lf 61026049810447) (lf 6198817663272125448220) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712333) (lf 9297996782744185028662) (lf 1712333) (lf 1712333)) (node (lf 16846250155) (lf 1107975679092113444) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570224147) (lf 3277179) (lf 8781559988681230073878) (lf 5570224147)) (node (lf 16443154597) (lf 7600815249972386922526) (lf 16443154597) (lf 16443154597)) (node (lf 119861130461395) (lf 9298239987019668127816) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 1157560357721391178) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958028) (lf 9371765723749927010320) (lf 9002776810074652622884) (lf 10478164998020239958028)) (node (lf 8389107765) (lf 8043555127638289121320) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 1157533965012746248) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 6125057697579801018376) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 40134925950983) (lf 3473693) (lf 7748398199865981878284) (lf 40134925950983)) (node (lf 828755251310133384) (lf 9371729699350954491928) (lf 9224480015829785559082) (lf 828755251310133384)) (node (lf 127008023044231) (lf 7600896323561772761134) (lf 127008023044231) (lf 127008023044231)) (node (lf 1056861) (lf 1071945232067444758) (lf 1056861) (lf 1056861))) (node (node (lf 112710479126669) (lf 3359055) (lf 9002902898769591320590) (lf 112710479126669)) (node (lf 131404458745999) (lf 9371702679952213475356) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 9372026953419035902006) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 1098969579348983846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836371463) (lf 5756068777307456864272) (lf 909817289648668698) (lf 47830836371463)) (node (lf 12819292311) (lf 8855220868584682405918) (lf 12819292311) (lf 12819292311)) (node (lf 16443449557) (lf 9371909873022863589454) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672231) (lf 141303619682408) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 122608365592719) (lf 8855364976076177129488) (lf 945846088681275428) (lf 122608365592719)) (node (lf 4228341791) (lf 7600878305864728363048) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 725162012774154252) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578889967) (lf 7748398197666958622728) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110511187370119) (lf 3162411) (lf 945832894541742092) (lf 110511187370119)) (node (lf 129205167022219) (lf 7379535382582227583000) (lf 9076897071433748742214) (lf 129205167022219)) (node (lf 14564270217) (lf 8855364992568851546158) (lf 14564270217) (lf 14564270217)) (node (lf 1925351) (lf 115459526115354) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 1107967979624284182) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 9298086856935755857978) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017710) (lf 1098971778372239402) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386017198214) (lf 6346391609265000529936) (lf 945864778902454298) (lf 963870386017198214)) (node (lf 8120639513) (lf 9150422816960100646942) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 9150666042126304673878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 5239505895649074839560) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29140078370853) (lf 7895909108658213191704) (lf 7748398214159633039398) (lf 29140078370853)) (node (lf 17114325167) (lf 7600959370658021179432) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051474) (lf 1071945231396356108) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105585) (lf 9002956938666584981512) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 872488965) (lf 3178765) (lf 7305586270103599759372) (lf 872488965)) (node (lf 100616656707719) (lf 6641584554839210524696) (lf 9076870032243798425638) (lf 100616656707719)) (node (lf 1515681) (lf 9371909852132142661672) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1157536164438687758) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033517067) (lf 3375425) (lf 9076473702282449567758) (lf 5033517067)) (node (lf 11879686285) (lf 9150512885654113337368) (lf 9003083080138081812562) (lf 11879686285)) (node (lf 1053962173398212746) (lf 9371846808334429126708) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528037642313) (lf 909817293339967524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898505) (lf 3277175) (lf 9002776802378071228438) (lf 44531361898505)) (node (lf 1387172460931514421) (lf 9371927859933582409756) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027399313) (lf 9150512912042392404040) (lf 14027399313) (lf 14027399313)) (node (lf 1990867) (lf 945866983227408458) (lf 1990867) (lf 1990867))) (node (node (lf 50031738707987) (lf 7600833256674315042832) (lf 7453232293481722200100) (lf 50031738707987)) (node (lf 16845873339) (lf 9150548917749667250206) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 1157502079175065608) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 6051207670890045292552) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 7748371178268217606156) (lf 11208302727)) (node (lf 57727112241161) (lf 7895981166252251250712) (lf 8781596028473365381162) (lf 57727112241161)) (node (lf 1468216364308684806) (lf 8855364991469339918380) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 14967070927) (lf 747686058896179222) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217707533) (lf 3457353) (lf 9076536752677232869390) (lf 42334217707533)) (node (lf 97318524510375) (lf 7526983236581629083676) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 9371846809433940754486) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 765703206922960934) (lf 16980517069) (lf 16980517069))) (node (node (lf 14295670937) (lf 3391869) (lf 945838392099880982) (lf 14295670937)) (node (lf 34638307581975) (lf 9150341752166807830558) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 141301337882706) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 9297996761853464100880) (lf 7748524313849688014884) (lf 1302559)) (node (lf 12685107381) (lf 7600842277067709333544) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 1157540562082611208) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 7748371176069194350600) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40133852209157) (lf 3440927) (lf 9224137725765430362124) (lf 40133852209157)) (node (lf 32438747504683) (lf 7896017195049270280216) (lf 9002920943954426413126) (lf 32438747504683)) (node (lf 1035945575462789254) (lf 9297996778346138517550) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1827025) (lf 1157560354231730198) (lf 1827025) (lf 1827025))) (node (node (lf 918820095555379338) (lf 3277139) (lf 9076707889463073259534) (lf 918820095555379338)) (node (lf 8781505959783715651726) (lf 9297933718055750565916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 8043681238323460374586) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058063) (lf 1125991177113255974) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 6862873421732043227152) (lf 1098968476816801818) (lf 84023517546408279781031942)) (node (lf 16577388695) (lf 6863008537417445982238) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 9371927887421373104206) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 141304022384744) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 999903581619609742) (lf 9371909838938003128336) (lf 9224317882944665042980) (lf 999903581619609742)) (node (lf 8523341879) (lf 8855256902879259574312) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 738678858970333196) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106302) (lf 9076563770976462258184) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 9224317869750525509644) (lf 110512261243017)) (node (lf 1053944579064422538) (lf 8855274908481676066840) (lf 9002956974950468698186) (lf 1053944579064422538)) (node (lf 1486237360290627659) (lf 8043744282121173909550) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 958569) (lf 17247830042) (lf 958569) (lf 958569))) (node (node (lf 96217938911371) (lf 3514795) (lf 7453223278585886048278) (lf 96217938911371)) (node (lf 16174686381) (lf 8855274910680699322396) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 8855401027962940342330) (lf 5436465225) (lf 5436465225)) (node (lf 9372022478413690945710) (lf 1125993376136511530) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252200188107210760) (lf 7379409277394614468624) (lf 1107994367903711258) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 7600959365160463040542) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 9372081014206750490710) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 6272523563778688778248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3020201989) (lf 6420178589958019465240) (lf 891803992664358950) (lf 3020201989)) (node (lf 516153) (lf 8855337967672552390696) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 1107974028415385612) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 1125974681821446152) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1006706695) (lf 3375377) (lf 8781325796003048243212) (lf 1006706695)) (node (lf 127005875364007) (lf 7527028270378879615000) (lf 7748524317148222898218) (lf 127005875364007)) (node (lf 2105505) (lf 9371927866530652176424) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 141296774479886) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476787339) (lf 3506497) (lf 78072305106958) (lf 11476787339)) (node (lf 12684992653) (lf 8043744270026546003992) (lf 1108016358136594536) (lf 12684992653)) (node (lf 12249052440094493458444) (lf 8855419039062914973748) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 90166933094433) (lf 1958123) (lf 1958123))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 7748524306153106620438) (lf 82209907429036952849072136)) (node (lf 1548469) (lf 9372080982320913285148) (lf 1548469) (lf 1548469)) (node (lf 1522266157846528083) (lf 8855401035659521736776) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 111059332300874) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85232590957989897410068490) (lf 7379481334988652527632) (lf 9002758795676143108132) (lf 85232590957989897410068490)) (node (lf 1126004373065261226) (lf 9298140884738121613342) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901717) (lf 88519813054472) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 7453160220494521352200) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 9076536751577721241612) (lf 13355835527)) (node (lf 101716168335525) (lf 7379481339386699038744) (lf 1071950177185366058) (lf 101716168335525)) (node (lf 127007486189767) (lf 9372080991117006307372) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587351) (lf 1157533965952270358) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136196747268) (lf 3195211) (lf 9076545759876487626766) (lf 81000834017453136196747268)) (node (lf 131403519221927) (lf 8855148809891132719132) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 8855401025763917086774) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573144268) (lf 909818394999078950) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 14228553880) (lf 3506557) (lf 1107967979624923158) (lf 14228553880)) (node (lf 11437512784544570728486) (lf 8043555122140730982430) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1531287651155116117) (lf 9371927886321861476428) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69827109511255) (lf 1157559258746617938) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431771) (lf 7896107262643771342864) (lf 9076689887159191650340) (lf 52231030431771)) (node (lf 12685058221) (lf 9150368779262130241576) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978131) (lf 1157555955245629448) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 9076536749378697986056) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 8781541968785162420236) (lf 40134926016521)) (node (lf 1342104577746755594) (lf 7600878297068635340824) (lf 9002956972751445442630) (lf 1342104577746755594)) (node (lf 57729259986953) (lf 7822320302841473335342) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 91270269943834) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3424597) (lf 1071934784022577166) (lf 1171471)) (node (lf 7583703087) (lf 7600842270470639566876) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 9371846811632964010042) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 909820594022334506) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615582834823) (lf 6420169578360718196752) (lf 945847186716147738) (lf 100615582834823)) (node (lf 1515577) (lf 9150404802561591132190) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 9372062995410194464846) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 1157560360137310318) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270365) (lf 9372062961325334003728) (lf 1125990074984235044) (lf 270365)) (node (lf 12819325111) (lf 7527109343968265453608) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 1157518572118163468) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 9002902895471056437256) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294652502150) (lf 3440941) (lf 9003083041655174840332) (lf 900812294652502150)) (node (lf 90671650296583557193433100) (lf 7600959361861928157208) (lf 1098989367538286666) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 9371909855430677545006) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 141303619682330) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198828687) (lf 3285391) (lf 9002749780780306956310) (lf 113811198828687)) (node (lf 12550856885) (lf 7527172387765978988572) (lf 12550856885) (lf 12550856885)) (node (lf 7583965261) (lf 9150566947541339553850) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 945864784204152902) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12416393353) (lf 8855148803294062952464) (lf 115455700910106) (lf 12416393353)) (node (lf 12416524441) (lf 9298059819944828796958) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 9298276025712291807322) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 8781280757807751200776) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12080971941) (lf 7379409281792660979736) (lf 9002920926362240368678) (lf 12080971941)) (node (lf 466993) (lf 9371864816135868874792) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 1157507577135939598) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 9076897037348888281096) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 6272532573176966791180) (lf 155653)) (node (lf 1324087980348211239) (lf 8043492068447412797464) (lf 9076743931454231822374) (lf 1324087980348211239)) (node (lf 1564833) (lf 9150512894450206359592) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 747686058359308302) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3424565) (lf 6051207674188580175886) (lf 2885787659)) (node (lf 103915460059301) (lf 9298059816646293913624) (lf 9076897073632771997770) (lf 103915460059301)) (node (lf 129207314800843) (lf 9372062977818008420398) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108016365720617126) (lf 747687708901818404) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581174406) (lf 3441009) (lf 747680008495218710) (lf 7600842271574581174406)) (node (lf 133053390700724) (lf 9371873816738053865500) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448525) (lf 9372026955618059157562) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 1157555959406379078) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437673631771) (lf 6862945479326081286160) (lf 135247849914394) (lf 32437673631771)) (node (lf 67624059232299) (lf 7896134291938117009438) (lf 67624059232299) (lf 67624059232299)) (node (lf 9076798002144061571270) (lf 9372081028500401651824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 6272532570977943535624) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 2617368583) (lf 3211543) (lf 765688905285713932) (lf 2617368583)) (node (lf 1035923583082487942) (lf 8855193843688383250456) (lf 9224263843047671382058) (lf 1035923583082487942)) (node (lf 1736904) (lf 9372062974519473537064) (lf 1736904) (lf 1736904)) (node (lf 6376087583) (lf 1107974028549603342) (lf 6376087583) (lf 6376087583))) (node (node (lf 15944059559947) (lf 3227975) (lf 6272631653468280750094) (lf 15944059559947)) (node (lf 25841409253391) (lf 9372026936926361485336) (lf 9224471046013926146158) (lf 25841409253391)) (node (lf 13758980237) (lf 7379535399074901999670) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 1157555957124677668) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 3195259) (lf 9224263832052555104278) (lf 7674638256168252850312)) (node (lf 12416622757) (lf 6862945487022662680606) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 9150566955237920948296) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1157559258209747018) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164982626875817996) (lf 8855220860888101011472) (lf 7748398213060121411620) (lf 10478164982626875817996)) (node (lf 8389107771) (lf 6420241649148895789096) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 765700456466169864) (lf 14564384981) (lf 14564384981)) (node (lf 9372076526007534436538) (lf 738665108095582216) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1122313) (lf 3375389) (lf 9076545758776975998988) (lf 1122313)) (node (lf 6789194545579406164104) (lf 8043564126041450856472) (lf 9076870034442821681194) (lf 6789194545579406164104)) (node (lf 127008023109831) (lf 7896026214343152943150) (lf 127008023109831) (lf 127008023109831)) (node (lf 9371950412022486253726) (lf 1157540563022135318) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112710479093899) (lf 3391821) (lf 9002776797980024717326) (lf 112710479093899)) (node (lf 105015105872015) (lf 6420223628153316507676) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 9298140897932261146678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 141298385092646) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 3473791) (lf 747687700647411738) (lf 30238650343447)) (node (lf 101717107859607) (lf 7600842271570151194654) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416787) (lf 8855401038958056620110) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923153974) (lf 130852689133672) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 86441664369572614550798350) (lf 9371864802941729341456) (lf 9002920925262728740900) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 7600869298665473605672) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 1157562552315494408) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 9002758780282980319240) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 84122371432583) (lf 3309863) (lf 9002920912068589207564) (lf 84122371432583)) (node (lf 129204227498123) (lf 9150404799263056248856) (lf 1107994367903989830) (lf 129204227498123)) (node (lf 14564270279) (lf 9371846805035894243374) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 141300532297754) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3359067) (lf 738672804676976662) (lf 43433863667727)) (node (lf 7583703057) (lf 6863008536317934354460) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 8043708259921224646714) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407143362735) (lf 141298653528106) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 819742003801809030) (lf 8043483056850111528976) (lf 945849385739436058) (lf 819742003801809030)) (node (lf 8120639541) (lf 7822257243650597011486) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 9150566962934502342742) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 1157562559563251828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319065) (lf 6862891440528599253016) (lf 9224471005331995918372) (lf 1319065)) (node (lf 12819292319) (lf 9297996775047603634216) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 1157540562351046668) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105599) (lf 9076707886164538376200) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1161938600137375748) (lf 3178761) (lf 639588119879991308) (lf 1161938600137375748)) (node (lf 100617059377319) (lf 9371657641756916432920) (lf 1107976775717945382) (lf 100617059377319)) (node (lf 1548449) (lf 8855401018067335692328) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 891801246435426318) (lf 16980353243) (lf 16980353243))) (node (node (lf 5033287691) (lf 3359035) (lf 7748308128972945932302) (lf 5033287691)) (node (lf 11611234445) (lf 7822347312344609701912) (lf 1098993765584797778) (lf 11611234445)) (node (lf 981897982156300426) (lf 8043618184630142189620) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121032777) (lf 891802896977936420) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175854093) (lf 3211639) (lf 7748398205363540017174) (lf 26939175854093)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9371864833728054919240) (lf 16174948557) (lf 16174948557)) (node (lf 2023667) (lf 1157560357452955718) (lf 2023667) (lf 2023667))) (node (node (lf 32437673615379) (lf 9150341744470226436112) (lf 1126035154961088538) (lf 32437673615379)) (node (lf 11585104751533025091626) (lf 9371873817837565493278) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9076798002144061472918) (lf 17247830049) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 8781289765007005958152) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 4765048839) (lf 3326231) (lf 6125057699778824273932) (lf 4765048839)) (node (lf 22542605918217) (lf 6420241640352802766872) (lf 9076707904856236048426) (lf 22542605918217)) (node (lf 47834057990151) (lf 7895990184446622285868) (lf 47834057990151) (lf 47834057990151)) (node (lf 6375989279) (lf 88520752578582) (lf 6375989279) (lf 6375989279))) (node (node (lf 24740152582149) (lf 3375433) (lf 738668411193950222) (lf 24740152582149)) (node (lf 34637770711055) (lf 6346391615862070296604) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810637) (lf 7822320307239519846454) (lf 1810637) (lf 1810637)) (node (lf 15772246187) (lf 1157560355171254308) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3309947) (lf 9002920917566147346454) (lf 5570256915)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 9372026963314640552008) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 1126010968322555978) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 7600896307069098344464) (lf 9076563786369625047076) (lf 12684861581)) (node (lf 4094009373) (lf 6641611585233067819048) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 909815644542287880) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 6272631650169745866760) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13745036271621) (lf 3490077) (lf 765688909446594572) (lf 13745036271621)) (node (lf 828759099802173576) (lf 6715425574329711493144) (lf 7748542346939895201862) (lf 828759099802173576)) (node (lf 1035945575865450695) (lf 8043618181331607306286) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 1157555956185153558) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552868493) (lf 3457359) (lf 7748542316153569624078) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 9372062982216054931510) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 1157559255793827878) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 5829855753602429288464) (lf 945846087204503578) (lf 47832447049751)) (node (lf 16577454263) (lf 9371729702649489375262) (lf 16577454263) (lf 16577454263)) (node (lf 16443482325) (lf 8855419053356566134862) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672183) (lf 135250735710312) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 855771900802154638) (lf 9150512881256066826256) (lf 8781596025174830497828) (lf 855771900802154638)) (node (lf 8523341883) (lf 7822239234749645635624) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 1157507577001721868) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889951) (lf 765686710423339016) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 110512261111943) (lf 3195179) (lf 8781596011980690964492) (lf 110512261111943)) (node (lf 1053944579064430763) (lf 7600896311467144855576) (lf 9224471024023693590598) (lf 1053944579064430763)) (node (lf 972891882211819656) (lf 9150512897748741242926) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990887) (lf 115457378631706) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 6125057705276382412822) (lf 81605370723245044522893318)) (node (lf 16174686383) (lf 7527109337371195686940) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 9371873833230728282170) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 1157559256062263338) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419851398) (lf 6420178585559972954128) (lf 108858631045146) (lf 963870386419851398)) (node (lf 12416639157) (lf 9297996769550045495326) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 9372026971011221946454) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 5534653800828964536328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 24741763391493) (lf 8043483061248158040088) (lf 765703203097755686) (lf 24741763391493)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051466) (lf 1157555955514064908) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 2483101701) (lf 3211535) (lf 7453160222693544607756) (lf 2483101701)) (node (lf 127005875314855) (lf 6715371531134182948888) (lf 9076897053841562697766) (lf 127005875314855)) (node (lf 2105529) (lf 8855419032465845207080) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 945844441963970574) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 3408193) (lf 738668406630465550) (lf 9597722763)) (node (lf 103915460010125) (lf 9298086838244058185752) (lf 9076897078030818508882) (lf 103915460010125)) (node (lf 1679437) (lf 9371864822732938641460) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 1157536165915082788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3309943) (lf 9076563778673043652630) (lf 44531361882121)) (node (lf 11363716799950966136868) (lf 9298239962830412316700) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 9371873840927309676616) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 1157540566511796298) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 7895981161854204739600) (lf 7748380198661611896868) (lf 85231410240267290920763402)) (node (lf 12819325099) (lf 9371909846634584522782) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 725157614459142152) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857179) (lf 6124994647185017716744) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 13355786375) (lf 3473689) (lf 738667311682322444) (lf 13355786375)) (node (lf 57727112224777) (lf 6641611576436974796824) (lf 9002956957358282653738) (lf 57727112224777)) (node (lf 1468220762355195910) (lf 9371873825534146887724) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17114587355) (lf 1157516373765963798) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217674757) (lf 3490121) (lf 9224110705267177717774) (lf 42334217674757)) (node (lf 97318524510351) (lf 7600770212876601507868) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139655) (lf 7896134305132256542774) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517037) (lf 1157518573862993958) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295670941) (lf 3416479) (lf 8781596017478249103382) (lf 14295670941)) (node (lf 65425170161687) (lf 6420241643651337650206) (lf 65425170161687) (lf 65425170161687)) (node (lf 1531274456747122770) (lf 8043708269816829296716) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1135041812513849524) (lf 1071972170840522834) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044242358287) (lf 9371783738148436525072) (lf 891802893152731172) (lf 17044242358287)) (node (lf 12685107373) (lf 7895990182247599030312) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 88519813693448) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 738665112659066888) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40134925950981) (lf 3490079) (lf 7453376395475658784780) (lf 40134925950981)) (node (lf 10994520702001000833034) (lf 6863008534118911098904) (lf 9224281872839343685702) (lf 10994520702001000833034)) (node (lf 1035945575865442438) (lf 9371783754641110941742) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105567) (lf 1157562553255018518) (lf 2105567) (lf 2105567))) (node (node (lf 918828891648401546) (lf 3293523) (lf 945833994053369870) (lf 918828891648401546)) (node (lf 8781505959783715618958) (lf 9371720694350722990108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 8855337977568157040698) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058031) (lf 1157562554328760358) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 8043465042451602014224) (lf 1107975676205760538) (lf 87421443301511)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 9150666037728258162766) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805995245751) (lf 1099009161767583854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140627843072142) (lf 9298140877041540218896) (lf 1071946878650482724) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 9150404808059149271080) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 1157515273583230988) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 9224137723566407106568) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 756688309946753158) (lf 3326251) (lf 1071933684510949388) (lf 756688309946753158)) (node (lf 1417261) (lf 9150422813661565763608) (lf 9076743951245441122378) (lf 1417261)) (node (lf 1486230763086635018) (lf 8855401021365870575662) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 860197) (lf 130852689133594) (lf 860197) (lf 860197))) (node (node (lf 113810124955787) (lf 3539297) (lf 7748371183765775745046) (lf 113810124955787)) (node (lf 11879653521) (lf 9150422815860589019164) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 9298122885732774887482) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1157562554597195818) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774792) (lf 7526983229984559317008) (lf 1126008766681628698) (lf 10330573028833030774792)) (node (lf 12416622761) (lf 7822320294045380313118) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284696) (lf 7453115184498247565320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10773132750418941878276) (lf 6641539518842936737816) (lf 9002902911963730853926) (lf 10773132750418941878276)) (node (lf 516145) (lf 9150485872852442087464) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 1125988426924900364) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 9003083039456151584776) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1543577607) (lf 3408145) (lf 9002686724887965515788) (lf 1543577607)) (node (lf 127005338427527) (lf 7600815246673852039192) (lf 891806191687614506) (lf 127005338427527)) (node (lf 9445588753034933305504) (lf 9150666016837537234984) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1071945231530573838) (lf 1826911) (lf 1826911))) (node (node (lf 13624270987) (lf 3522881) (lf 1071934784021938190) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 8855401009271242670104) (lf 1126030756914511976) (lf 6936768500368374268044)) (node (lf 1495245659191222284) (lf 9371927873127721943092) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2056427) (lf 90170758856740) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 891795196571336726) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 6346436652957855711262) (lf 16443220149) (lf 16443220149)) (node (lf 12470404365078758055954) (lf 9150548940839411433544) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 66528305913909) (lf 141300801011786) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 7527055287578597376016) (lf 9076545771971115532324) (lf 1286173)) (node (lf 1548349) (lf 9371927861033094037534) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 141296371187720) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 675614717875765256) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 11208417415) (lf 3244315) (lf 9224110704167666089996) (lf 11208417415)) (node (lf 92919941079177) (lf 7527055291976643887128) (lf 1098971775352242218) (lf 92919941079177)) (node (lf 113812943986823) (lf 7379508373079091216430) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 909815645481811990) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720907) (lf 3244363) (lf 7305676343195658960910) (lf 86321394720907)) (node (lf 105015105904807) (lf 9150296715071022415900) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556239) (lf 9150548930943806783542) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554573144236) (lf 1157536166049300518) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 14228553884) (lf 3539325) (lf 1125982378402840598) (lf 14228553884)) (node (lf 11437512784544570728470) (lf 6715398556030482104350) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368595) (lf 9372026965513663807564) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511223) (lf 1108000967859552338) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 9150485859658302554128) (lf 9224263839749136498724) (lf 34636696838159)) (node (lf 12685058205) (lf 9297942731852075089960) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 1157559253780561928) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243729007) (lf 9224110701968642834440) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 9002902897670079692812) (lf 40134926082057)) (node (lf 1342104577880973322) (lf 7822239225953552613400) (lf 9076743949046417866822) (lf 1342104577880973322)) (node (lf 12101532535098593321030) (lf 7896107279136445759534) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810593) (lf 141298384551962) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3473749) (lf 1098956382189453326) (lf 25840603766799)) (node (lf 3288703017) (lf 7895990175650529263644) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 8043699252721969889338) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 1157536166317735978) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118207768879239) (lf 6862891436130552741904) (lf 91266444738586) (lf 118207768879239)) (node (lf 3825655861) (lf 9371765731446508404766) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 9372081009808703979598) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 1126030759531855982) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270361) (lf 9372080975723843518480) (lf 9003083054849314373668) (lf 270361)) (node (lf 12819325103) (lf 7600896320263237877800) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 891801246301208588) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 7748542312855034740744) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294652559497) (lf 3457325) (lf 9076870017950147264524) (lf 900812294652559497)) (node (lf 11068316686594672508940) (lf 7822320290746845429784) (lf 1107996566927245386) (lf 11068316686594672508940)) (node (lf 113813212455051) (lf 9298140893534214635566) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911015) (lf 135250735710234) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 3309935) (lf 9076536757075279380502) (lf 6420178585566483398790)) (node (lf 16308953269) (lf 9371846795140289593372) (lf 16308953269) (lf 16308953269)) (node (lf 5436448785) (lf 9298140900131284402234) (lf 5436448785) (lf 5436448785)) (node (lf 16175194321) (lf 1157540566243360838) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563877001) (lf 9150296708473952649232) (lf 1071972167417741338) (lf 14563877001)) (node (lf 16711622825) (lf 7600977379558972555294) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 9372063002007264231514) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410180837560) (lf 9002641686692668473352) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12081004709) (lf 7526983234382605828120) (lf 9224281855247157641254) (lf 12081004709)) (node (lf 96718788214909369626001440) (lf 7822347321140702724136) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 88520215707662) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 9224470989938833129480) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7305550241306580729868) (lf 90119)) (node (lf 1324083581899038726) (lf 8855148807692109463576) (lf 9224317884044176670758) (lf 1324083581899038726)) (node (lf 2105535) (lf 9371873823335123632168) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1157516373229092878) (lf 8389369885) (lf 8389369885))) (node (node (lf 5033271307) (lf 3359031) (lf 6124994650483552600078) (lf 5033271307)) (node (lf 95119232770189) (lf 9371846792941266337816) (lf 9224471026222716846154) (lf 95119232770189)) (node (lf 120410416439435) (lf 9372080992216517935150) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 1157516374705487908) (lf 8121098345) (lf 8121098345))) (node (node (lf 7600842271574514024582) (lf 3457393) (lf 9076545764274534137878) (lf 7600842271574514024582)) (node (lf 16241836212) (lf 8043735265026314502172) (lf 16241836212) (lf 16241836212)) (node (lf 14027448521) (lf 9298276008120105762874) (lf 14027448521) (lf 14027448521)) (node (lf 2007283) (lf 1098987171535028294) (lf 2007283) (lf 2007283))) (node (node (lf 50029859676187) (lf 7379454313390888255504) (lf 137447141605402) (lf 50029859676187)) (node (lf 67624059232283) (lf 8043708244528061857822) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191327264458147414166) (lf 9372081032898448162936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 7453124191697502322696) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 4764852231) (lf 3227927) (lf 891789696731136012) (lf 4764852231)) (node (lf 1035927981128999046) (lf 9150341748868272947224) (lf 909820590197129258) (lf 1035927981128999046)) (node (lf 1736908) (lf 9372080988917983051816) (lf 1736908) (lf 1736908)) (node (lf 8523604055) (lf 1157560353694859278) (lf 8523604055) (lf 8523604055))) (node (node (lf 42332338626571) (lf 3260743) (lf 7305649321597894688782) (lf 42332338626571)) (node (lf 61026049810471) (lf 9372062965723380514840) (lf 9224480056511715786868) (lf 61026049810471)) (node (lf 14832738507) (lf 8043618185729653817398) (lf 14832738507) (lf 14832738507)) (node (lf 16040943787) (lf 1098968479837356068) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7748542320551616135190) (lf 7674638256168252833928)) (node (lf 16443187381) (lf 7379454321087469649950) (lf 16443187381) (lf 16443187381)) (node (lf 133605361361107) (lf 9298140907827865796680) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 1107996569813041226) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958042) (lf 9371729694952907980816) (lf 765702103586127908) (lf 10478164998020239958042)) (node (lf 4094074925) (lf 7379472340983537303592) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 1157518571849728008) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 74773770223624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133315338247) (lf 3391773) (lf 7305676342096147333132) (lf 40133315338247)) (node (lf 828759099802173604) (lf 9150368770466037219352) (lf 9076897056040585953322) (lf 828759099802173604)) (node (lf 118211393151111) (lf 9150404811357684154414) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 88520753217558) (lf 778329) (lf 778329))) (node (node (lf 112711552835723) (lf 3457357) (lf 9076563774274997141518) (lf 112711552835723)) (node (lf 131404458746023) (lf 7379454319987958022172) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 9371927874227233570870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 1071947981584711718) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47830836387863) (lf 3506559) (lf 765702099425329178) (lf 47830836387863)) (node (lf 135802102669479) (lf 7895990176750040891422) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449557) (lf 9150548944137946316878) (lf 16443449557) (lf 16443449557)) (node (lf 1684412239320891446) (lf 141303216980072) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664369572614550765582) (lf 7896134284241535614992) (lf 9076707901557701165092) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 7896017203845363302440) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 725157614727577612) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186097745982) (lf 9076545756577952743432) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110510650499207) (lf 3326247) (lf 9076707888363561631756) (lf 110510650499207)) (node (lf 102816082649227) (lf 9297978751853001097240) (lf 1126008766681907270) (lf 102816082649227)) (node (lf 13490512009) (lf 7896134300734210031662) (lf 13490512009) (lf 13490512009)) (node (lf 1712289) (lf 111061479538714) (lf 1712289) (lf 1712289))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 82470351618070) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 7896026204447548293148) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 8855364999165921312826) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 1071950180607967274) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963857191877664902) (lf 9371648630159615164432) (lf 93465468026906) (lf 963857191877664902)) (node (lf 3825541145) (lf 8043618172535514284062) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 9298140915524447191126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 1126035157578367094) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319057) (lf 7379400274593406222360) (lf 9224480012531250675748) (lf 1319057)) (node (lf 17114325175) (lf 9371783751342576058408) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 88520082128908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 9224281838754483224584) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 6051207673089068548108) (lf 1138823)) (node (lf 96218610196615) (lf 6346436649659320827928) (lf 1125991174495862822) (lf 96218610196615)) (node (lf 2105533) (lf 9150548923247225389096) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1157533965415399438) (lf 14832853149) (lf 14832853149))) (node (node (lf 2885902347) (lf 3506491) (lf 675618016410648590) (lf 2885902347)) (node (lf 97318390243469) (lf 7896134288639582126104) (lf 1108000964973756498) (lf 97318390243469)) (node (lf 1053955576194228362) (lf 7822320306140008218676) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121032745) (lf 1157533966891794468) (lf 8121032745) (lf 8121032745))) (node (node (lf 44531361898509) (lf 3228023) (lf 765694407004733462) (lf 44531361898509)) (node (lf 64325524299813) (lf 9150566931048665137180) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 7896134315027861192776) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 1126008769299300422) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859659795) (lf 9371702673355143708688) (lf 6272640672762163413028) (lf 50029859659795)) (node (lf 11585104751533025091610) (lf 8043744273325080887326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798001593970114710) (lf 141303619682337) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140411) (lf 9002650693891923230728) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 6272631652368769122316) (lf 9597689991)) (node (lf 57727112241189) (lf 7379472332187444281368) (lf 9224281857446180896810) (lf 57727112241189)) (node (lf 1468220762757857351) (lf 8043618180232095678508) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 141297310711830) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3408201) (lf 8781388847497343172622) (lf 24740957921293)) (node (lf 61026049777679) (lf 6862900449926877265948) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 8855337975369133785142) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 1125990077601628196) (lf 16175161517) (lf 16175161517))) (node (node (lf 12147990681) (lf 3342715) (lf 9076707893861119770646) (lf 12147990681)) (node (lf 31339772698647) (lf 7895963155152276619294) (lf 31339772698647) (lf 31339772698647)) (node (lf 133055538430163) (lf 9298276015816687157320) (lf 133055538430163) (lf 133055538430163)) (node (lf 1135043461982863572) (lf 1157562556744679498) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14832345229) (lf 7896044212248988041232) (lf 9224137738959569895460) (lf 14832345229)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 1157536164036034568) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 7305649318299359805448) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 22541129293829) (lf 3359007) (lf 8781415867995595816972) (lf 22541129293829)) (node (lf 828759099802157192) (lf 7379508360984463310872) (lf 909835983359918150) (lf 828759099802157192)) (node (lf 963883583378350214) (lf 8855274920576303972398) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827037) (lf 1098966829831716886) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3195219) (lf 909805197034340366) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 6862963500321660567580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 9372080996614564446262) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 1107976778603741222) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84022336846697872777953286) (lf 6198790635077291409424) (lf 90166933094426) (lf 84022336846697872777953286)) (node (lf 12282290327) (lf 7379508364282998194206) (lf 12282290327) (lf 12282290327)) (node (lf 1810645) (lf 9150566958536455831630) (lf 1810645) (lf 1810645)) (node (lf 136905775440087) (lf 141303753916520) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 999887088878010510) (lf 9371873810140984098832) (lf 9002956954059747770404) (lf 999887088878010510)) (node (lf 4228309039) (lf 7896026211044618059816) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 88520081489932) (lf 67626072694859) (lf 67626072694859)) (node (lf 140203773386943) (lf 8781415865796572561416) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92919001391241) (lf 3244331) (lf 9002956940865608237068) (lf 92919001391241)) (node (lf 1053937981860438154) (lf 7896044216647034552344) (lf 945866979402203210) (lf 1053937981860438154)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 141301337702426) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3473761) (lf 6272631657866327261206) (lf 87420906365067)) (node (lf 11879686313) (lf 7896044218846057807900) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 8043735281518988918842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 1107978977626996778) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1071965570347876378) (lf 1253401)) (node (lf 12416639145) (lf 9371783745845017919518) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 9298276023513268551766) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 630578716367486984) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3020234789) (lf 6198817661073102192664) (lf 9002776811174164250662) (lf 3020234789)) (node (lf 9371806279240076607646) (lf 7896107275837910876200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126020867820241098) (lf 1098966829160628236) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3219847) (lf 1098953083654569992) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483134469) (lf 3244303) (lf 7748308127873434304524) (lf 2483134469)) (node (lf 127004935774343) (lf 6862945483724127797272) (lf 9224471006431507546150) (lf 127004935774343)) (node (lf 1450145) (lf 9150566937645734903848) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1157540562485264398) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3440961) (lf 765690004797341710) (lf 11476770955)) (node (lf 12684992677) (lf 9371873814539030609944) (lf 9224471030620763357266) (lf 12684992677)) (node (lf 1495245659191222346) (lf 8855364995867386429492) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 62129453998121) (lf 945846092506480676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 3342711) (lf 9224137731262988501014) (lf 44533509398537)) (node (lf 1515701) (lf 9372026939125384740892) (lf 1515701) (lf 1515701)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 111057654333473) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590831888008332066826) (lf 9371720687753653223440) (lf 747687705076613156) (lf 85232590831888008332066826)) (node (lf 16845889723) (lf 8855419026968287068190) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 1157503178686709768) (lf 8120901719) (lf 8120901719)) (node (lf 140204578791611) (lf 6272568599774962565128) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 10134610055) (lf 3490073) (lf 8781388846397831544844) (lf 10134610055)) (node (lf 89462576903014139050622984) (lf 6715398552731947221016) (lf 9076743933653255077930) (lf 89462576903014139050622984)) (node (lf 1468220762757849094) (lf 9298140892434703007788) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 14967070879) (lf 1157518572789252118) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217805837) (lf 3539273) (lf 747675610448707598) (lf 42334217805837)) (node (lf 131403519221931) (lf 7895918118056491204636) (lf 131403519221931) (lf 131403519221931)) (node (lf 52232104534087) (lf 9371900852629469298742) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174915757) (lf 891803996489564198) (lf 16174915757) (lf 16174915757))) (node (node (lf 12080873624) (lf 3441021) (lf 1071939182069088278) (lf 12080873624)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 9371900864724097204300) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982617780) (lf 1157555960211685458) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52228882915351) (lf 7527172381168909221904) (lf 8781541981979301953572) (lf 52228882915351)) (node (lf 12685107357) (lf 8043564134837543878696) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 141296371826696) (lf 16711884953) (lf 16711884953)) (node (lf 16980598973) (lf 8781388844198808289288) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 7748524300655548481548) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 7379517368183718068248) (lf 945864780378947654) (lf 1342104577880981547)) (node (lf 1646665) (lf 7527172397661583638574) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 90170758299674) (lf 1826977) (lf 1826977))) (node (node (lf 918828892453707914) (lf 3342675) (lf 9002956941965119864846) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 6862972507520915324956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 9150485882748046737466) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 891806195512819754) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985504407) (lf 5829873768000938803216) (lf 1125990074983677978) (lf 100615985504407)) (node (lf 135801968320663) (lf 8043600158137004769310) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 9298239990318203011150) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 1157559260625666158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 9371927853336512643088) (lf 1098968476817358884) (lf 1318945)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 747686058225090572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099197104318) (lf 7748524298456525225992) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 900803498022609030) (lf 3375405) (lf 1098955282677825548) (lf 900803498022609030)) (node (lf 26941055131661) (lf 9297996766251510611992) (lf 9224317903835385970762) (lf 26941055131661)) (node (lf 1486237360156401674) (lf 9150548926545760272430) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 958501) (lf 141303216979994) (lf 958501) (lf 958501))) (node (node (lf 113811198697611) (lf 3211631) (lf 738672809240461334) (lf 113811198697611)) (node (lf 16174686377) (lf 9297996768450533867548) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 9371909862027747311674) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 909835987185123398) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893321) (lf 7895918111459421437968) (lf 111057654333466) (lf 10268893321)) (node (lf 12416622745) (lf 7896107270340352737310) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 9298239996915272777818) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315284664) (lf 7748263089678137262088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99517413531813) (lf 6715326495137909162008) (lf 9076689888258703278118) (lf 99517413531813)) (node (lf 499761) (lf 9298059825442386935848) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 1157562552583929868) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 9076870015751124008968) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 2617319431) (lf 3440913) (lf 9076473701182937939980) (lf 2617319431)) (node (lf 127005875298439) (lf 7822176175558769311768) (lf 8781541985277836836906) (lf 127005875298439)) (node (lf 14295867593) (lf 9298239969427482083368) (lf 14295867593) (lf 14295867593)) (node (lf 6376087639) (lf 1157555955648282638) (lf 6376087639) (lf 6376087639))) (node (node (lf 13624500363) (lf 3547567) (lf 1098956382188814350) (lf 13624500363)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1108019656671527016) (lf 1433647)) (node (lf 14027432139) (lf 9372026952319524274228) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 90168611373092) (lf 1925323) (lf 1925323))) (node (node (lf 79724190736521) (lf 3473785) (lf 8781541974282720559126) (lf 79724190736521)) (node (lf 1482917) (lf 6420223629252828135454) (lf 1482917) (lf 1482917)) (node (lf 1522263958689046546) (lf 9298122893429356281928) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 8389566549) (lf 1071967772794011722) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 7600842263873569800208) (lf 9224119724561060380708) (lf 51129237069837)) (node (lf 4094124085) (lf 9298239963929923944478) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 738678858701897736) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 8781325793804024987656) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13355901063) (lf 3277083) (lf 7748380185467472363532) (lf 13355901063)) (node (lf 97318121824393) (lf 7600842268271616311320) (lf 1107978974741200938) (lf 97318121824393)) (node (lf 127008023060679) (lf 7600869301964008489006) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587343) (lf 1157536164975558678) (lf 17114587343) (lf 17114587343))) (node (node (lf 95117487743115) (lf 3260747) (lf 7453250295785603809294) (lf 95117487743115)) (node (lf 96218744414351) (lf 9297870667660967264284) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 9371909859828724056118) (lf 52232104501263) (lf 52232104501263)) (node (lf 131957100478636) (lf 945847192018108454) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 116560313417880) (lf 3359103) (lf 9076870023447705403414) (lf 116560313417880)) (node (lf 12416639143) (lf 6862972508620426952734) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 9372062994310682837068) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 1157560358258262098) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882882575) (lf 9371846788543219826704) (lf 7748542328248197529636) (lf 52228882882575)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 1107974028146950152) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243728959) (lf 7305658325498614562824) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 7748542315054057996300) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 7896026202248525037592) (lf 9224317901636362715206) (lf 102816082665643)) (node (lf 99135754527527676485877768) (lf 8043681231726390607918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 93469293232154) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3359063) (lf 1107963581578412046) (lf 43432789811215)) (node (lf 3288702993) (lf 8855220867485170778140) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 9298077849736501100602) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485231) (lf 945849391041364010) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782161559) (lf 7379400270195359711248) (lf 1071947978161569818) (lf 118209782161559)) (node (lf 3825655833) (lf 7379535385880762466334) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 9372026969911710318676) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 1157562559160598638) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270353) (lf 5829873772398985314328) (lf 9076870031144286797860) (lf 270353)) (node (lf 12819325087) (lf 8043618178033072422952) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 909815644810723340) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 909801898499457032) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1138699) (lf 3506477) (lf 9224443970540092112908) (lf 1138699)) (node (lf 11068316686594672459788) (lf 7896107267041817853976) (lf 1126010965705162826) (lf 11068316686594672459788)) (node (lf 129207314784459) (lf 9371927869829187059758) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 141303753916442) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600770206283894702214) (lf 3342703) (lf 9224110709665224228886) (lf 7600770206283894702214)) (node (lf 16308986037) (lf 8043699236229295472668) (lf 16308986037) (lf 16308986037)) (node (lf 7583965257) (lf 9371927876426256826426) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 108862456528966) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7969822190145161576584) (lf 9297870661063897497616) (lf 1108000964973576218) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 7896125284738862252062) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9372081016405773746266) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 9076428662987640897544) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 7600770210677578252312) (lf 945847188192903206) (lf 1368103)) (node (lf 1564861) (lf 7896134297435675148328) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 141296773840910) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 9224479997138087886856) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p41774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3c43687ef10be228c1039391086d4e3e97386791c6e39fc35187e70fca1c443ce87fb1cd2179473793130aba1e7c1cc8e6126fe0e042dc87eb269a37fc26e86ef053e0974103800b0fff219c29187ff11ad4d3604582a504b91fee9738e370d461f9c3f287110f3e0e64730937f07021e742dc87eb01261fea986ce59261219cc73d4e37a5ce19e49bf86a30fce1f94388879f07320e043ce85b90fd64d3471b8ef11e563d3c047938f0ff74c343f587e510da21cc3f787fb10be2304103847927230a7c25986eea71f08ac1178ead26cf0c7c0fd5325805e03fa71bd2e70d461f9c3f287110f3a4d349bf879f07320e042dc87eb264a4d9c377829f1c6e4b6443687ef10be081c348937f26264b9c35187110fce1f943ce85b90f3e0e041cc934d264a1fac9b386ef053e38dc96c886d0fde228c42f820b040e4e1c3f484350e821a2c6c153878e7e1a6421a4e37a5ce1a8c3f387e50e221e7c1cc840703fe10643f593670dde0b343ce85b907024c4c9a6865b0caa17a4992867b0cf24e1c71b87671dda4c2433a8e8a9c6f025497181ff0fd2198432a8415080e38dc1ac858d066e159465e53878cca198432d841b081e06c49c38543271b11b421253878cc219542a1852d027205dc2c65367a5ce1a8c38887e70fca1e742dc879f07324c4c9a6865b0caa17a49bf84b326ce3b74048847911761fbc45184370aa6150c2965367a69a195497384b30d461c443f387e50f3a16e43cf838107324c4c32d85e9264a4dfc04793870fe621bc9b3538b802200bc1265323863e4c8a9c3c08f114a10dc2a9852d0ce64d9c43987fb118211e42a08f24a6cf1fac3f3930ca64b1fac3f38f1d1dca024c98687eb0fce21cc3fd88c1264a11da9a6d31325ce19ec33c937f0d461f9c3f287110f3e0e641c0879d0b7207fc3f586610caa106420385e50b0a4d34096938726ce15749ad85230966233c46886ef0fde1fcc166885f114620f41058207086a0cb419b935f1c923b9401b816d011e06cc0cd535f8fd61fa49af53678b724e1c1c081ff0fd61f9420c84071de23d3c04793670dde0b3404e938b271a10d42af92e31ca54e3622d92df1b814e2e45188a90fde1fec436886504aa081c13a9370a6cf12cc23d9367086622ac12e93898ffe21d29c3c7eb0fca0a7c37784b309ba4d6c77882a51c4d4d3697386a30fce1f94388879d0bca3ccc9a693818ce63cea989d2e70cf64dfc73286a30fce1f94388879f073219ec76c808f1e020e043ce85b926264e029c2c873270700343fcc7fb0ff14e0612e886d0fde217c1038673045e3c249848e8ea62719ec3f587e70fca0a7c15286ef2626383a9bfd2e70e2200b49bf867b27023c02989c4b309ba3be49898478a70319cc78493090cea3a3a9bfc02d000e4b9c35187e70fca1c443cf839907021e742dc81ff0fd6106420386e90dd612cc14f82cd09ba138c77c8e651db24df623c930525b14bc69788432a6f71ffc433537990ce10dc9bbc7ff11554dd609481b5033603b441d9373924e20529b8c22b045e07e4756536f840e4db645488e710c94dae2998426a6d310cc9b3c45708454d9645187ef117611e2664c7eb0fd21a5c34c8cc8a6c7148c9b0d359086d4d7e34b86991ad54d76012935b8aba10dc95a935991464d5e49388cea6ab244445e52e78fce1f9434e92e70e221e729a9ce7b0ce639ca9a8c7110ce14d3e2528426a69b1fa43f3934b86461cc29a4c4a50d754d1e42b886aa66b1fac3f39334a68b1a1c665534388da4d060188010a67f00c4126533d91ce235299dc47b084d4ce612f86bca66f23ec469533585121af2973d2e70d3a196c32a932f0bd14cce0168208a6630a9c12c532f8fd61f9c25186baa65b0094157820aa6573d6c25c8f0ca5cf1a743f387e50e1e1e7c2f2839925cd4ca6008826303f94c9e012802d1c1d215e4918856a64b125435d48139246204a991c54302794c863f487e725c94c7e23b931d801a22f498ac9110fe1019e0338124a5cf0e042dc87eb0fce4b9c7748e77262a1aea98dc11f005e4c6604a8100a62f4b0410353159e42023c3f587e7092a4c3c989c8c10ff621cc986c25b25f309d435e52e78fd61f9c35d8381261a16e424a92f910e61fec460930f0fd21f9c78e867325cd4c463a08c84a61f024c23b530d8fd21f9c772867325ca3bb2985c09525f94c263f487e706421cc2983d30308f14c16439930391ce2302980ce95045e3c7297fc09108f14bf601d8010a5f73aa41178f4aa5f30a9c95c825d012639a297bc7eb0fd21f946128c1d0d922eea97ac4b925e711e421b92f1a5aa22ea977c7e90fca15e43ad52ed84ea0962975c6650caa00fc2bd845502da13b407a8010a5d315ec22a52e79e4a4b962a0872ea5c700dc00852e1812a4b7e0178010a5bb025400852db84164b0c12e52d9811e097296bc87304b94b5649388a2a5a7244443752d19cee3c842e88f36987f1fa43f38c3f18da1c6c63752cf9aa61b246a652cd8eb60d4c2c352cb8af614c2964c029005a38ea963d2b9258b082c961c86d2583249c42f52bf897210da95ece4d054e38da95dc7eb0fca0b0437552b9811e0a9c12e52b7886a115c21252b5825a148a959c02d04154ac63f487e70fca1d7c17d8730a55f1a043ae52ad9e6e0a9c76052ab89fe0b8c34b86f8a553106420a820d048d) (ReplayFast.packedGroup 6 0x17448f5821f043a085c1858b1f27b707841ef81cca7a319b48f491a3043e4fba917c5b9002a48bc33793d10ba247ac02093e3097a12ec9ed9224a7c7000c00080ed08ea4f7640a8927117547ae9dc91eaa7a319bc8f491a3063e0c1c91cc21303f548be91785d10ce21c443899238a79b04f409b833f105148be9a8922ea78b1a0433f93dca7634d5c42f53a9a6aa234243cc8e71259192e251848e8ab703b4199d0731149080e199804f009a06d49d8864b033a05040098015008a156c43c93c504064f4415780e1013e4f3483390630cf24ea29f0d2c111754f7e9ac8522a7a3011400a801302820674325804f009a06d49d8833310f2156c0ff80db278a080c15780e1279a004402193d120ce41f435693d98cf619c29e8c0130cfe4ea49e7c6ad0ce14f36002800300024f2e23c93b711760e043f7830b104a0cb40a74203808a00540098141033a4ec410193c58e1a37cc81d93b5863e04f409b81fb0b620dec0bf53a9a0c61a9c3384203800a000c0008203065a0c2c1c093b4a0a30ec49e248799bb2414443c902ea08f1a9c9f548798e1a0c7c183813d026e0d0c414c5b102fd156e199804f009a06d49d8864b0282004c2dc855b0ba617544148879013e419c9e7905e90f307fc06d8013008a000c00088790f920044259804309aa411c15793caa49703b443090739222205a823d07d27c241b243cd06727c2417a414d051279e412a2adc5b90666013c02681b52762192c0ff81410222077c06d8013002a01142ad846f0ba220a48238879055e492c84193cf20e5492e38886ab07321e949d4830907ce0db41ac87570f9614c48364879a7620504009801504060cb443c93a9072a0e6413382631bea073459a50478026013c02693b103fe050400a8045208e0e649eb93a9053e0cb41015047a1064f848394829a0a202849f0904a8ab7013c02681b52762004c00a8829208e492c38883990ab6027c184831f2061156e009804f009a06d49d888292496411c2ad93bd853e4f5a925d07f20d2420c922c6a520a71c349f55047a0a6413c82890490e221aa49f5455b836a156c027800300024f2a2adc04d009e004c00a84b301c2080c196924b0ab6027c8299245205d20a6027804d2762004c00a800500060004157820704062184431832d0fe61fdc40b882901da054425984c10aa6492c2ad800f013e41449e690468ab71f242ad524ba0d240c4922c71127dd1f2635684928ab7414c824838d8d52124a199c04f009a06d49d8864b033a04440ef810901b64f4414f82af055a03849de9245071a004c002800300024edc23c83a3117622fc3f787f7104a24ac0a8814f065e0ccc9e2880b0f1224fc3ee86270f910e3602681df00060e3423c45578ab6155c326438d802600140018001117622fc3f787f7104a20fc1c65245809e01349d885b90ba217549ef809727c6013c02693b100a20054002800124961c449f6924527b2229c3fb8829029e0cb49f7c31f060d4fb69dc91a4a48b4f6c21392450a86486a9f1c09727c54fae33c8670a7c7125400a800500060004925871108ea22ec3f7882502a2053c2a9832d0a620c1c18f91a4a7bf013c02693b103fe05040848015008a03449f193dea7d3228c9f3c7ef117611d29f2c7cb0cf21d929f1c28727ae474c8f393e18e1600442bc8042a7af1aac9eb45798af214c29efc141008a492c9ed924527bb010c008524ba4724f3c92553db8e2219c435193b924654ef60ce801527794f660008432871b066c0a783a3071a0ccc4a0888ca7630014000833727614f5e1cc8272a7ab1a8c33853d1809e06d400180012796013c02681b504060cdc325819d02120054002800109664ef425e84bb040e218c3fb882902a2154c9e9800f012e12c406c93d1248a11529e9c4b101a54f4614c91a0a79f1c2c9dc52458cf619fc92253cd8cfe11529e5c0ed277f205c3f98861040d4ef69de80d101a60a349df53bd812e02649de831f23454f263ee862b0f914ed69da819aa78f1f743e44333908a224c19953c58fbe181c1fe81ab112a4f0e49a8846a7831f8c37c939787fa241c484889890f30eb413d887910fa2004402889510960cce9cb8332a77f0a6425491a2a77b025c04c91a327770a640fe53b98a8614ba9dbc0050006066c41f87f7117e11e2494c8d111cb244449445d7896203622acc55f0ab2175c32688e5128223a29dad31710754ece04b828701a14ec60a788290fee218c1044333865e0ccc1fe53af8e1a19c29d6c70d0ec14eae4a088caa7530c0c185870d0e220c7c8f353a7a60a4c3a9d2c099094a034a325c64b009e0a940018001273e0962325c11103be004c00a83ad0c964e8e0d5884b100a21f413f53a1863e07f29cfd31710d94e7619581fc8c9706d4026804f054a080c1978333075a005400981df0222192c9cdc3fd112a200443c827ea733220c44288011006225442483fd272f192c0d54203800a0004101814f272b218c9c9c8fb10514e463f587e70fca35743648d569c170a9c1578e0aa5cf174c9ad4be38cca106c20c80cd02452f863f587e917c62f643498be08ff74b9c35187110ff619c29c7d36d08654dfe47388a8a6270cb40b6530d88f238de982825c8ff71c4471b8e730ff608bc98647fba5ce19e471b8e7f26264dfc35187e70fca1c443ce87eb0ff639a42f28e6f0aba)) (q (ReplayFast.packedGroup 6 0x231c24e4203808a005400981df0226013c02680510406087c0a093f527c606749da9411026d505634e86c0a8270eb420f89fd274718149d15411863e40f4a06902ca81f067409b540d872e0d24388830aa76b05049da53e3836a4f8aa04c1fd049d4f8e0ce93e313de27eca04813702720c7c18d8dd51ba640f420e841f05ee502e34e86bea81304dca03c2ef077607dc6ea8dd30839501617783bb03ee0a729f1c19d02823a4c9f185910b6216d42db85ab16722ddc5ba8b79075a18043f081ab108e2124400880311d6236c2ab8534a7db0ea49f654039d5e3ac420e540183ca3a4c330841ca7ff07dc12753fd83560c54424891d11094fee3848670a7f3107c09e53f78d5619c29fac0db03c207349d0818b27a14fce20f80d8a76b3a4c2d893b4a7e30e8c1ad837706f60dc45908b2327db0f249cc8310a7cf1a0c33853e383ca3a4c33085b10b6a04f459393d387760bbc20e53d1880a036c0e783e90ca218dc3208e93148a038454853cd83c207329e5c69d0ce14ed62da8424a743101406d81cf07be0fa432886411d264d5e53680e1147148e6592837b13f1481e42683fd100e226a8feca2925122fda8f5c1e103ca27ba8f4ceb31d6a10725a1c325047607ea414c137105204f23fbc6a327b1175e5a0928913e5087e0ce8109043e025c147c28d01a1087e10f819d036a05040268015008a0014000828f0e1a1c4438985d723ce474c2b081510a4618869ab88248baf0c7c09b813d03f60dec414428f843e080c0ce81b5009a036c002800300020a3c3108b43028201340278109002a001400180010fee0cb40a788250fde20ec43688bb03360e0418485d706da000c13a83bb04b2463c7448e8b069207348f5841c8fef013c084800500060c2c183838127b6066c41f87f710e222fc2eb83b307020054001827523d609548d78e891d160e5c18b841c8c43087c0da8620968703849e54621809a0014001800127de0cb40a788250fde20ec8f4819a8baf036414ac49508ed0a3e1018015051e4ed404c91a3232647245a18015051e4ed404c8e911d2a080c8c991a3043e06740da8141009e042406d82950c420cfc1a48381039a0c2418d841d0bae47ae17382ef163d0a56002800306160e040cd883f0fee21c412e428f840606740da8295001e02649d0828f23d30e0440ac31f06110a560a08109008a2054069421f840606740a08015008a0a542e8821f0e221c4c8e99207063e07ec09b813d047620a62d88e92843f0a542e8821f01c2062c2dc8203033a06d4414800f23d6038414f804d02120054002800300024fb415591e9065a053c41287ef10da22ec8fe51e9a77246548f491cca3d706d40ce82030b72062c10f80e1052a17444148141009a0424002800127de0cb40a788250fde21b445d91eaa3fb47f423a8275092a03628f5c00323d6036424a8474a3d7011413a80c7084e108c2d691fd23d60cfc749922f863e04da8fec00304b547a633e82289053042400a80d101a609d424a882927da000c5edc475260a096a414c10901a612540268005000600049f7832d029e4f9c4124295843e0a7c101819d0282042400a804517b619b438891e9013247f479691c910520a528f4c71101a600448f484a5239147a6388922f0cda47a417e9238a45f12948fe51e9894a0a568fe8f2d04460c7c11d829497b7087c0c58203036a00549da800f01320a3c9d09193234647245a1c2ab23861a8c33e867090530c7c9e64295826e20a409e428f809a00540028003000209d4917832d029e20943f7886d17b609d40018295051e096c8f48edb1dba0cfc5a153b5833a04249e94bdb84b6468a40ad3ef00220c7c40a4b438692107240ac4a503f6084c1b78137027a3aec41445598d4619f49a8421f833a050400a80450ab2174410f87110e263d049da91d2843f15642e8821f031616e410181b50282013402780db002a00140018001102a0cb40a78825104e1fbc3f9886d102e03b4238825d23d64fb49d080c716860bec0fb8bda96870c240fd93db041a2d0a40ac5590ba2087c007818b0b72080c0ce81b50282013408480db002a0c2c18393db102a036424a93ef27da0014001800104ba4f8c43684b3097a12ec3f7882502a2154c2989195239a46cc33e8454902b16e4028804d009e00540228003000209d4063831f27a211c407688150fde21b412a93eca7a32ca44fe8b7106ea4a260f285b502fd3a4e0f2817e8ab3087c04c800f0316080c0da80150c421564336871123fa4724114831f03fa0c0c14a83dd073518860268015000a000c000832d029e20943f7886d0c424e8412e91a28c43000c13a825523d23b6c8d18edd067e0d2414a828f0839156610f8099001e17ec0c58203036a013408981df002a00140018001060e0c7c8c991a31d26097443687ef102a20940768151096618842a9855923621a0c22a522f86160c1c1d993ef2326472474a8e91072e0c5c20e82e705de088210fc5fb0316080c0ce81b502820134027811303be042400a80050006000406880d304ea087c12a886d0fde205441280ed02a2053c19685530c4216e400884a5245e174425d92890e221c4c903804124bd4a262988307063e465402091b2a45f48bc9f7870d0e221c4c944856124ed48be8c98e93008215648d8421f892a16e406d8015094a0044917866d27a2) (q (ReplayFast.packedGroup 6 0x27bc20193ff13e204d450089fb0282036c002800300020fe41d089f9032a0f841ee883b141a175c3f780e1104a27fc0a8843d285f189ca178633140a17d4a1d542f8a16502625284e88e43078c30c80cf036114e602280150026077c0898111009e013402881b504060aa40e6878f13ea100c4f794090f1e0ffc0da804d008a005400981df02260444027805104060aa40e689df03c650bc5009439036217cc30786190c3628144fe8a0b286a1f7c39094370f0a1ebc49b89391006201446d88c70a72174424c5439836a01340e68045002a004c0ef81130222013c0288203055250bc50089fb02821e3ca1985d701c227fc283840713be078c0028003000206bc06789fd0bfa50d4a1b8381287228341f787dd065a053c41287ef1076065c311943b1406169c31c8668a877164c28c864d0a6a2366475893511b150e62838407078e0f9c31f89f70cd20c442d987e1141150de1e38005000600044fc819507b60f8441d89f7141a1fbc1ae87dd104a0ff40a8889b0b26189c478c80711e21932a19c3dd286627e2a1ac5fd0f1e0f1c0e68045002a004c0ef81130222013c0268051036a080c1548141000a000c00083f9073e27e40ca83db07c20f7441d89f7141a175c3f780e1104a05442c986270e82193447488eb1016200449f88c50f8a12642ea93b6a85f1e3c20383ff036a013402280150026077c0898111009e014410182a9039a277c0f189fb13de050406d86150b5a06c40618011285e0e04a1985d701c227fc283942b0cd2084c31f83eea8670f1c1f183eb13ee2834a18c7dd062150be02280150026077c0898111009e013402881b504060aa40e689fb0b5a1e3c0a089f907ba175ca16c0e113fe5066283843d08d91e3e0da804d008a005400981df02260444027805104060aa40e689df28320ef40f189fb13de050406d81351402501c4f8887b083a0ba42eb80e113fe1e3c43f89fd0c3250b40d8487f8bfa21faa16c507018a004421e846d094a1944274542b887a010a3c7c045009a01440a0804f13de277c1de81e3083a0ba42eb82f7140e00540098135280e27c45008005000600041d083af13f20654505883b0c361fbc4128151029e154c191831f05fe1ee4296869d0f261e3c5028a0d0a321b243a091cd23a219e4375487b8fce1fa45058a090bfe0ebc38c859b0a7609fc46d891d10f5501ea039429819e109aa0cc1b5009a011400a801303be044c088804f00a2080c15481cd13de277ca0c840b284f0f04a0454258b22169c2d985ad1406282450083650e3a17fc59248c98c0621fe13f849d10fe23cc464541983be044402681b50406011400a80130226013c02882a9039a27d4a0c89df03c627ec4f78141083a0bbc17b82e913e2281c2eb83a70fc603844ff9425283606c42f986150c362804505872104fe1ecc43e89091271506e0f181af283550963f183a700260054002800300021874319863f0c7228145068a0307ae1b24a11814f104a1fbc41d819504a61e1c13d87c7283a21daa11c35d0e8250861fe93c7283f224ca0ec941127d506e28386690b5a04eaa0cc015000a000c00087db0fca1f9c3f48a0d141628241d5871b06ca0c544418801112a0ff41e683d3032a053c41d9417924e20929fac7db0fca1f9c3f48a0d141628241eb93a187560d949ccc71b2745073602280150026077c0898111009e013402881b504060aa40a080db03c207340e783e507d20fb49d083c707fe193c32886530c82278c0d88b7116ea1f7418889e927e24e6450880e114394fc651d80e114f54e662019398a7db1cf43a08a9ea7c7474c2e891c8a73304d40228b7b969e03142134311873e0d741fe939906212dde49a888296eb292c0708a9696e328dc0708a5a969f004459cc24d008211b24f4ca3501c229424f1c9e301c227a2154c14101b6079474985910ca2196433085b10b6a16dc2d581cf164e2ddc5ba8b7915621f840978b4f0e3a0d941548b250bfa17fc5b88b7b078a10740d883c7019e2ce41d393a3862a0ff49ccc883126a2252592c7e10a76236440088eb123219342b1876e85530bbc1748b390bae0e9c18a8883110a2004401889510f60ff4154827a840706d40a0804d009e04440ef80db00260054101877f27460d6c2008409279a2c944f7837506de27d44fb83a927da48e41cd8251062222149cc8803079e21ec4f9827b04be27c2592c40908020d6c1bb837b06e24fc45928b2316420e6c1d48251062222149cc8803079e21ec58f827b04be2c729d1c203036a0504028804d009e044408981df008a4fd49da89ef27464f8aa09c5b30ef54f8e4fd801328261dfc0ce93e30271504e0098015281e501c4f889fb033a504c09c483d83362344488883ca74701140268141036a01440098113009e080c9da93a303be06d40a093f5276a27bc4fd8403281e505c12753e3880e0ffc2a7855127c61ee41d88a0aa82f06740fb89f1075a4f8c09c53a3808a01349fa805113f60674084813706361dfc0ce8139033a107c2a1854f01a6025c04c839b0bde27e40c58a04843f107c0694203836a0504028804d009e04440ef80db0026005410f820308024f340ce93a313de50461ba8136a7471044204819d06ee0dec9f88b25164e2c841d4813d28222c7420f93a3165150460fd903d07320a729f1c41f13fa18140d5884b100a) (ReplayFast.packedGroup 6 0x288411385a70c7210e42c6800f13c52aae283841508221f743f18a2b144a1b9c37f482586b6042406d837706e20dfc555882503f6408a412c41108024fe4069800f012e20925d6c40908020e6c562c711060d2aae0ef8aab01ba06f45d68ac50b622eea555caab16422ccc5918b1f07521f841e783ee8edb06f42d8c3a90fc20fba13dc0e101be27ca10fc1a506f650420d2c1cf035e0504028804d009e044c0ef8013008a09ec10f8a19164e2b1c74981bf0b2216c42db8bed17ea18043f081a4843f09ec0e781af0282013402781110226077c08480db00260054022928913de03740de81bf01be284410f8a1c8c0b0f7420e45578e0619c210fc141251227bc10f93672045087e0a09289043e141c202840707c628540a68a210b4e18e421c866909d2153c9a7421f82824a244f081371cb2285c1d181a3108e200444a88eb02824a244f081371cb2285c1d18139043e4fcc06385570aa2286c3ed87e91cf618141fe8a270eda19322abc0990a0e0b9c1dd80c726ae10742a18a1b09d239ac6c486050872155c5104e59876604e418f8e571cb2107420f82e701b14fc64518434a7a718cc3344b7596ea22329e8c5070c662d04540866908f64f162d68426a76b18c43344b7185d22dc29abc6550cae1072447c6330a0e11ec4474b7581c2037c2eb4b418c12182c2134a6b88f613a243fc3eb07ba0f8c43f49e98d4e1baa446c9ff01ba28fa41dc89507f909ee41d81cf035e0144026811103be004c00a827b078e0ffc20389e913f6037451d83eb07ba0f8c446887e93d320ec535827b035e004c00a8045168227a25b8d43700212d0609c81090806107c9ff80d894d720ec09b488f849a0b1c2764331829a296a13dc83b039e06bc028804d0222077c06d8013002a29ac4fd89e701ba06f40df80df147629ec09b827b145e07dc72c888e84f70ba41d681a3108a211c425880b1002201449f889510fa09ec12882cd05a6083436286e714ae2a1c3ee93c706620ff2535c83b035e004c00a8a6a9503141ca168668946f27dc06e8a3694d704dc084813914d639646e881f727e529ae084888f083e03644f4c31f2045223e0fb8e5727a514ae295852d0e1e17b241dc04527691d8e3b180e101be2d023b1cb7301ba31620e7c14101b620ec0e7461f8f8a0e3ea0f83fc839f187c0f08141009a013c06d876307d2073c50880e1111e28720e7c1e10282036c447838f0ec60fb41f483e507be100c1ff861f03c20144026811103be00540228b7127e22dd49ab87dd07f227a40e7864f0ca2194c0d8813516f5073e0f0814101b6073a4f1c75f278a1d7438580110882161a1c7c7630c3e07840d78141009a036c0098045071e223e32081ce871f0fb41f483df078e05040ef8b7526ae278c1d193d103461e1c426838f100e223a446c9e7150e29ac52b87dd0746068c422884710162004446889507fa0d84541838f0efe1e1c3c18a81150a1ca430687b890ff21fc543542f83c2073aa16c46509d1481e21e80109a2f13a427786a50dd51d8e0a080db27991d7e3af866d0ec532b61ac8c8f8e1a0c22594c77d08da1dec39188f58cfe1d92440c7dd0fc22a9a404c80911e921fe3ee887794ae293c1fc8a6a8c3f050406d80450c3e20ee20093cc904b0b34169867d044d1fbe401891a834b06943c7c64d108e24d4475461f83c205047498651039d14e668b8c8f195a1f8418842038bea080a1f7d20703450cd62f9860f0c2a281450082038c3e50ea0d7c1df02260444027804d036a080c0d780db028210049e6833513de0df45048001000a000c00a837513ea0dbc4fb87e107f2065441d87ef104a05442cb923913be1054204835b07de0ac438a871d0e36280450586150f721e4418343f987920c421f7c1df02260444027804d00a206d410181af01b6050420093cd066a27bc1be8a0906ea27d44fd89df082610241ad8045000a000c00083a707560e7c4f88a0b24720654390861b107627f40d887ef018620940a88597041e280438e85fd1649083e208840101b616b4008820f285a27ca107c25f041e0b3219ac40906b60054002800300020ddc1bd837106fe2aac5918b21166604c4596871d0b360ac41d3839f163a0654390883b16521fbc2fe8825164a0542158c7e1062a220c400889512320ff419a876e839b185430c8426835f14e43c7840307fe06d40268045002a004c0ef81130222013c0288203055207344ef81e313de04d450093ff13e20ac44fe887f075e06bc505861b036106be08482b1008a0054009804d00a2077c0898111009e06d410182a9039a277c4f7878f080614e49ff80d5013206bc09a8a0113fa17f44f88141000a000c00083f907420ebc4fc819514160f841ee883b141a175c3f780e1104a27fc0a886272876281431987930bd90ac60da804d008a005400981df02260444027805104060aa40e689df13de1e3c1ff84030a724ffc4f8813514020f1c0f189fb0282036c30c850b036203140089435287227fc21e942b03fe084c10785d7285e0e0412983ef04f618fc43b84ef10161b1444082b0a85f0ffc4ef81e30c3206c40028003000227e40ca83e1107628343f787dd104a50bc0a85439880603842eb9437841e0932a1ac045002a004c0ef81130222013c0268051036a080c15481cd13be14e43c783ff03c618640d880c50022)))) (q (q (ReplayFast.packedGroup 6 0xcc617483bd03c610741f583dd07c60f3c44083310a322a5c5368a5b15261cf409a8a8d0b36187c548860f0c6219a42858a890bfa19344758801118a1272198c3bd03c60ba420e83eb07ba0f8c1e788810662141c2d881350b26297c54f8aa114de2a6454d859b27da187a2c9c14d14ba080c53043cf8efa1cac30e877b0e2a1ca428c8739152a2a5c5368a8d0fbe0f3a1e9c1bf01ba05040ef8b750a32290c09a8a410b260f4c3ed87e70fd2292452386058e3217fc2ebc64d11b214ea1e9c5070b62291410187df0fc2292452387290ef90e3e1de81df0c0a0e3c32886590b4e16cc2d68a03141228043f08203140a0f1e0f181b1055202645b8438f8bae27dc1e389ff0a320e3c50143c78bae27dc17483c70fb61f943f387e90fd628345058a09140e18ac1e983610e7a1b1c9e3893f1016224c1fe83af27fe27c21e3c5d713ee0ba41de81e3083a0f1c1f583dd141a27e43158825104e282439e81351402166c391861f140a183c9da461f8fba17d43c3864d0c3e1f12413c7dd0efa1cac3bd87150e52280439c8a0b079f0e943c185ff079d20961de81e305d210741f58a0d0fba0f1c2eb89f714061d0430e8a090b2e04d45008203140a183c391876d877a078c5bd81b08e4718ac3ee850b0a2227f450385fd0d8e19349e3861fa83a23a230ec2e90efa1c8c3bd824d04221d92302c1df01b62dd430286610b4e16cc2d68a03141228043f082030c3a2812109c213090e0aa230ec1e327a1181628385191406181450487e1026a28041018a050b62101c43d940713e1084e90380110426010a302c5070fd21df439585b10e5228045028a0b0fbe080a1c7c38f14121cfc30287e50ebe39fa302c51914060e3c50487e10a0e16c45028203026a28022d8c1e3104d0e3e28381e30fd21df4594872b0c7e0d7621386190cd10c4602280150026044c088804f009a01440e781a5043e06bc0ef80db062206f40df80df071e16c42c886610b4e16cc2d6876d0662175c17481e30c3a297c54f8a9906ba1f8438e83f9056229bc1ce86048c3b0ba40f1814d14ca29743f083650c3e1c74101841d164a29842fe888f14b10cc654785d7066116c617488250b62141c30e85190bae078c47a8a5f153e1f841fc8a6f076e0f7420e87e50ebe2a8439e8e7e91eb0534532861f11ea1f94534875f0e7639fa47ac1e3083a0fac1ee8a6914aa1cec29c8a61104f183c9e9461f86ca1f841ce83c507fa299c44a871b1002220c18a45b185d2078c2eb8a5b06ba209c2d88a930fc20fe453683b7083a1f9c30f8a94904f0fac1ee8a97286229b2412ca510a321db6529814d0bae293230ec50705d21fa43be85b1039a1dec236870107d60f8c47a438f81ba078c0a081df01b62dd451a838f0b22194432c86610b4e16cc2d68a43148e29043f083650e3a080c5928a450bfa28f4295c47b15010e3e28380dd037e06f40ef838f148e1f841b285191486053451b861d0a561f9c524861f87564e62295c1e30a5619a230ec60f0c2a29141018a408a570d943f086330c7e2914525873b0a7228e429582ef145a0e9c9cd453986ca1f8429c45198a0e10e4236438f81ba06fc0de81e303be036c3f4877d039a1dec38a8a430e7205349e88a37148a1d3452587dd04062904393851914910c4602280150026044c088804f009a01440e781a5043e06bc0ef89f506220a7c17494330bae27dc1c785b114110e3e0d281e3039e013408881df002a001400180010fc20d941fc838f13f203b41db8817083a1fcc3f38827141605441d5871b0b2e0ac22ebc2e9041a09321c7c3650fc2078c1fc89f9076e10743f287e70fd628345058a0707a61cf41d586c7071e4f222d8c1e30fd2509c20e43118282077c06d8b750622175a28cc3ab0bf21e041e7c7c50f5e24fc4a08930862327d49fa81e30622194432c942514160f14a0d81b0866b17f439089fc8623078c4fa93f5062228243f08507039a280c1e78519066a19a228cc3650fc21874319863f140a283439d83d70a3214ac4fc8539873e1e1c30f452b83c60edc1ed841c8a330f5c1b287e105de0bdc4f88a07074e1b24a1041cd8a0e078c31c81cd0cd10f3e4fa81e327ea0c4450487e113ee0fe44fc83650a0e280c2cb83cf14021c7459282030be64f4c50243cf941227dc501873f079e1f8428389f503c61854334861d0c7e28343af851905de0bdc4f88a07074e1b24a114519876e18540f181b122aa2d3c06181fc8623141c2d9877d08da1dec2a884390e024f445008a030a52281428c8e6d0405087e0a081df1d264a2409781310b22194432c85b70b56087c06e81bd0a560ba429c87630b620c441ae836519611d8e1f1820d19590c462d8876306221f8468e814d196114e61db83dd28010c461888539073e32c438e93a28ec732940a68cd08b6332240a68c908a57077c3b18c5b18ba30f4631871d06ca1f8459282030bfa317c62b83ef88f60aa629585e8843f067415441a5839e06bc028804d009e04440ef8013034a0d6c10f83ef14322c9c563837706fe06f45e185b117e90fbe1ad837506f60df452789fb13ce1db4541421f834a1044200835b039e06bc0a0804d009e04440ef80db00260054022821f104a27bc4f080dd037a037c5088a1d15560fbc1d183a9075a285c5098a0f06da0de412f8a15059a0b4c0a6867d0dce) (q (ReplayFast.packedGroup 6 0x1c14972460f8fca1fa466687e70be6333c302c7171e9517d638d8f4a8be71f943f48ccd0fd64d122ebcf531e3a173c79945b18d3a1a843378591881e101c2c8459383161e14741459187360c2a29cc6f10cd61bba295c09b002114660468474893b3c4425c8f5e87f31c1c984421384260fbe3f587e70d361aea1e9c523079f003446988fb0fe90f1e2f4879c874f19e4374438f8fd61f9c3f286a30dd219b43cf435d8cf611521add2d311a10cd6030885d0663248c406431190ce0ac69bb843484f71064203804100760b32109c2030fd61f9c7748f2101261aec361866b0cde1a7413a8f5f04b221bc3f988d104261fa43f284270a66150c79b812b0b9e146c72685530eb63d6c2ae8f05043f00fc22a42138fd61f9c35d869d1ebe3ba404986c304ea096443787f311a2109c29985431e6e083e2e7852084071fac3f386a10d75073e1ef81d2839b07341d283a115a5073656783af15ed06be3c781aa834b19543f28d16809f101c32a81d2809b0144026804f0222044c0ef80db002a01140d781cf034a078c109835b082a087c0e689ef1432037406f8a11143a2aac1078a1f071e164432886590b4e16cc5108a27029a080c50a8a2306da284c38e8b250bfa14ac50d420f8a0e10540f181410c2a16b433486391442053450a83c70c2a1044204840103c606c40088097067e0b320e6c21f08120d6c0ef810901b60dd41b7837d039a0cc40de81bf01be083c52b8a7b149e2a0c0a687e114fe21dc1888a7d0b361c7415883a7075628bc54287210c3609ea188c639082a078c30a85a504f61414334427b8812078c0d8827b1759083e1be836f06ea10541ad831107a60d7410783cf14be294c54f859b0e3a0ac41d38a33066a0e7c12f8a6e866b1044204840106690d761be836f06ea1044204840106b6294452d8a93151a1f842cd871d07f20ac453683a706ba28c21e9c1e30aa605341e78a5b149a29942cd871d164a1f842f985fd0b262964319852a86230df41b783750b5a0f4c1f7851914be294c54f87e107f20c4453743ef86fa0dbc1ba8a5114b62a4c3f083f9062229b21e9c5ad0c2a0df41b78375082a078c0a68a5b149a299428385b10cd2298431f8a690e7614e41888a548663036c1be836f06ea1044204840106b6077c4fd89f513ee28243f083f924720cc4500859b0e3a0ac41d389f106bb097c19ac2cd047650a414e433182120c4630a836f06ea10240f181b1175a107c13dc26704be03520e6c36f043e09ec51b888d039a03740a68a3b1486083e2d38518839b087c13d888d06de28dc1be8375082a10241ad81df13f627d450487e107f248e41078a010b361c7415883a713e207342d38a03066a2c920e6c507039a16c450182031409083e13d888d0a0e0dbc51b837d082a078c30a85ad0cd2073431f8a03141a1d7c3a0861506ea10240f181b122aa07f4061820e843f10541ad81df06ee0dec1b8837f043e0cc40df80df06ba2f0c5e48bf50fc20fe45ec813117da166c38e82b1074e0c445d3435d86fe0dc41bd8377082a0d6c2da813107a6141c2d883ef06ba2f1c6078c0918161f842cd871d0bea175a1f7c14d17a22f045e68bd50bea166c38e8b2487a70d6c6028bc517962ff43f0859b0e3a0fe41588bdd074e0c445d4433186fe0dc41bd837706b62c845918b330fc20fe40989239165a166c38e82b1074e2c74188c25f1759087e10f8b2701ba2ec210fc21f03be16d4098831101ba2ebc0a6835d17690c4628385b116662cb4598835d0fc2080c597421f843e037406f8bb2843f2c7c0708b2a842706940e7814100a2013402781110226077c08480db002600540228213043e27bc50c80dd037a06fc06f8a11143a0c4419887db0fce1fa48fe8a27026a181450f439d853207e2198c3bd03c60cc409a8a1f071e194432c85a7144205341018a1514460f8c20e82e707390f1e10c942a873b078c15481b1090e11ec06a43118282284c18887db0fce1fa48fe93a1144d0c465098a190a0e078c0a083310622287c1c785910ca2169c2d98a21144e053410183650e3a28545118b2507c617fc2fe8a2914360f1423d841d09d213b421d86e1057619c43868358871f287c28385b106ba288c1018a20862328642d6831086bb141c0f1863906b90cc628387dd0fc628ac51286e705da1bfa188ca131432141c0f181410c2a19a431f8639145628843ee814d142a0f8c188841d05ce283c1d38331144e0d949cd43318aa21df2188ca19073a0f041e28a0f23fa232420f8a1a843f05040ef8e93251204bc09885910ca219642db85ab164e2f0c5f68bf517de037c38e87e106ca080c5f58b2517e217f41f78be8842706940e7814100a2013402781110226077c0098015008a087c10989fb01ba06f451d8311026a1092188c2e903c6293c43f8311083a1f6c3f387e9150a4e845414311876e0f1454287df0ec621da109c045002a004c0898111009e013402881cf034a087c0f181af0282077c18883bd071e06f40df83310b22194432c86610b4e16cc2d6821305d210741f583dd07c60f3c1e98a5f154229bc9f6861f078e2a6a1e9c3eb07c622041de83c70b25084e06e814103be036c5ba8a43148e29040a687e1146e080c1098a448663037c0df81bd03be0f4c1988135093918162cd8604893b0ba4332865b0ed90f3e52e814d1531) (ReplayFast.packedGroup 6 0x200440e8095012e011420c8407017e031c4ec87f309fa047416c8c8307de0b4a0e0c7eb0fca1f9c6c286070a021f6c2cf81db11d619343148d6d112a20741d88661082a047408c804500b2070455283fd1d260d840af85b0900b23cc41b476b85b61bea22cc09d0c3d0eae3f587e90fca199433086550836106420a846d0846109425184b10a86049c3b58d831a62276c4408c25049a0eac22c8dab100a36ec34d867d145613a437448058fd21f9433286550d8a28c42738d5a88b31fa43f2865b0caa116c77e8ef90bd239942e88d7c875710643f487e50fd6360c332866108da34c420d812713b60b940ef84ff0fb6196c32a8f011b6e3ccc37d845900b2240c4838aa7100220140998131108e23bc6508b190756181c0d385e90c9a171c6be48818d2e246a3b5c6650cc211b42128543084612c42518a270caa106420a876b09d2139c34d8a2b049a24fc20a841914560934332841b024e198423687eb0fca36dc7a5871b135634b44df8bf9192622040998a8694571fac3f2867d05921baa4d5c7eb0fca26ac33c86eb13a703dc07c801093573ccc78087e50cc219542c28f4f0aba26aa3b5c6650832106c330846d084612c409384250a861fac3f28655082a1dac34d86e90cf219f42c2824d127e3c046db8f331e9e157469089ab93a6016c609476b944e1994330846d084a106420d84230962049c51684a30fd61fa43f387e5082a28ac127824d145e28d469689bf03be0b943b586cb18ca08441068a3709723c2438d8767192626ac7864a378fd61fa43f387e51e4a1c6c3b38c931e5626ae0fb89ab0eb91dae3f287eb1a5a13d43ed8f571e0a3c8437b871b0ed612dc4838c93100a04d44778afd0c0e193251ac7eb0fca1a4c4ec8a3508b628c46dd4a358fd61f947848dab0e36016464f8133154928c622d84b91b5d28be7808f1d09723d1a516c7eb0fca34546ac89cf0d2636dc7a580590e362a5c0998c9894571994330846d0fca24fc7808db71e3a3d1c25c8d15180e016c4e74a2998ca31c42158c7a83570ec40d546f18e361bc2513c6650cc215449c64a258fd61fa43f3872f135719bc35e493f8fd61f9449f8693135524fe3f587e5127e34b250fc419082a4ffa440c6951101286e3f587e70d7903c6332841b083203c40914a13836204e2508c64d106624744764a0f812a013a505c8051041055632a841b080e05540e84901920228264a0884e94030044017846c93ff174c2e78e6893fb249c48649fb883611540b380f5009d27de11e81fa93eb1fa43f285830eb527c60bb816a93cf1fa43f387072695271609389d893571a64610493f8d2a2fe2491c7e90fce04c409787369237016c6db490580b236da47ac7e90fce1f946c3873f1ae52366195813700d207ea464c419082a103c2038033007a5002457c7eb0fd21f946c18aa5184234b434c805d1b6d223e2a88426911b0d5c3af488180ae36da437c1db27f9209e35392ba904b19943308419082a01b459c47f38fd61f9c20c840f0d8620943f9820307f20a723f9c7e70fca1fa469f8d410e2e1fcc41287e70fd61b0c3f287e91a7e34f438e81f717f61a547a547f3904a1f9c3f586c30fca1fa469f8d41192a21dc38d871d05121aec34e869f0fe63d9238ec7e70fd61c7436148258fd61f943f48d3f1a7a028c413804510de209464a836510ee3d2c6c786930d2a34345fd807100e6271454582e50a06168c43fc11d10f7207c401883302e921de3f587e90fce1cc433786ba904b028c3f387eb0d86209c022886f051a1f943f488770d7619bc34e869f0e5e209409a8b0090ef028c3f387eb0d86209c022886f0fca1fa469f8d411a7a106c7a58d8f0d261a546868bfb00da01c40398011138a2a2c04a80c305ca0dac0278e7b1c462c0482881b9170521be3f487e51a7e1f9c6a0871b0e32325469b813502662c0454581db0c0e0ec40d585a306d605d442ec847126a20c2413c7e70fd61b0c14682990fd21f9469f8d3d083210541278bfb0d2a1aec34e869f0fe63d4a412c7e50fce35043ed865b0caa103c20381db0c0e0ec43d9893b100e21340d4839b0bda33840c58d3a901b201448347f38efe1f943f38d410cb619542078407073617b467087851a751c7620c840f04060a72377c461123e2424459461f80720042307c419082a4e2a2f9c03f002116c62d887e50fd233343f587e70d76187c30787eb0fce16c435d85f30fca1fa46668ccf0fb6196c32a86ef0e321c6c65b8c8b026604d4251841f14d22ba465981dd0c0e0ec438e8801108e24cc0d387b10bd2331c3c7c5d30edb175478a471d8fca1fac66584ff0fd233341b581dd0fb6198432a8831115e24640b8845d0ee205042b287390b1232fa377c5f30fca1fa466687eb19961f9c66787db0cca106c20c86ef15d2076c30383b10dce1ecc1fd836906d624cc49d8bd714d220044038903109a1bec0d584ff0a06028c65989ab00e6049a377c7eb0fce16c435d86bd0be61f943f48ccd19961f6c37787731232246c49088011006201c4998905106e1c7453481dd02ea011406689ab0e470b9428186fa8e3b1f9c3f28ccf0fb604c40978cb7191617fc378c3ab0f651bbe1b5836514d204bc64546e78762181c3b987b312321b8649a89328c3f166c2cf8cb7083e32ca066c6650836106406681268c1f1f9c3f4860f0c3b))) (q (ReplayFast.packedGroup 6 0x1f9c6c2860703b602fc3ed811d07e60d842d8815702ee2e84314864d038e044c0878d92823b24643f287eb021a327c3f48d83022235b42cb811d112a1f9c6c283b103b61f6c1fe88870ede1cfc2d8815717420f2c17d8d04823b1fac3f282e105be308461c8177143d04463f287eb021a327c44a87e71b0a0ec40ed80bf0fd2360c3ed8665083610640ac815f174216c41b083d107fa05dc09389d905c20b7c6108a1f1871043644a885110621f9c3f287eb1b0a0ec40ed80bf0fd2360c3ed86650836106438d8365023a2a940dc86470b2e166c2cf8d6d1abe34b40f5815902be2e842d883d107fa071c06d812313b2043408841eb8aa23942086c7eb0fca198420a83f505c2043461081c700e62e840ac8e9282231f943f587e91b0606e42cf8d2d0b2e35b43238831023a2a941b2889510a21f9c6c283b103b602fc3ed8dcd02b2057c5d085b107a20ff40e382e1022230840398d9283731f943f487eb1b060d943f38d850e361f6c48c87731062047455288eb0371070639f85b0837307043f387e50fd636143f48d830e360c340dc8e510aa21cda0dcc7e50fd21fac6c183650fce361438d830d0762181c0ed819d017e1f6c332865b0caa106c20c841502ee049c4ec80b10fe64fe4696893f0a02093c32681e9027a0c5444285431006212449b81a70f5e17340dc41c18fca1fa43f58d8306ca1f9c6c2871b0762181c05f8419082a3734437817703d2364c1278235184104761b281db0b4605c2064c1c1002102fe3f587e5017e1f9c08e80c90022503c0f5448d8fd21f9434083510e1a1d7208ec0c90fca1fa43f58d83017e2a941b585a303ba028c3f38d85063e12340088095093205d441888331002200c423881f03562c5c06180bd018a30e44ec87f305be13f408e44998fd61f94332841b08321054022824f024a308402b89d8891b1f9c3f287eb1b0a181c2ff8b17026a357a223c7e90fce1872220c91d10650ebe44b83fc8673106c50741b98efe17ac6bc41af9a0a1e146bc415d812e004208bc7eb0fca19ec4f440cf8072183a065c0570fca1fa43f58d8306d6168c0ee86650cc220cc0b9814108da003c3f587e50caa106c2039207007635646cb81d501be2e82064c7e50fd21fac6c180bf154a0dac2d180a30fce361420780cb07ee0ec41d78b1718721c8406487f313b213f40ae40cb8fca1fa43f58d83017e2a941b585a301461f9c6c281170c92181c3018b170fe6033c0658c3913b20b7c0aec15500b2015c6968825184105560ee887e822f02fc08b803b005e00e4098c6650cc2106420a824d08da22ba08bc1170fca1fac05f8aa50cc2195420d840703aa2e840988155028e35b40ae85870b1a1c2c99085430fce1f943f58d850fd2360c6af87191cf606d471141558fca1fa43f58d83017e2a941b585a303ba1f9c6c287db0cb6195471f817102aa20c438a880112661ebc3bf85ed1c5e17546bc4131822e1294098415d8fd61f94332841b0832111c01a84411ab2049469689d900b2037c6cb41318fca1fac32a8407083607545d0800f017e2a9420c8415111e05540a38d6d02ba123409880350082110412688ae82bb003c3328655088e04c427786a5092105563f287e90fd6360c05f8aa506d6168c0ee80a30fce361472881710e321c6c4188d5f193e200409a884703562c5a098c7e50fd61954203841b03aa2e843f38d850fd2360c33085870a4a357c38c8e7b1c4606d472841178fca1fa43f58d83017e2a941b585a303ba028c3ed86650caa106c0a08031006e00fc0b888311066200440188c511da013c5d081170c9a18943168d791ab213a423d846f09321fca08bc7e50fd6199420c841b024a276432a84f709fa3564a0487f2817f028c3f387e50fd636143f48d830fb6199420d8419017e06e40aa803102b6057401b8131174216c43af8d6d024a2c5c0ec836107a2165c314873f13b2181c1d89051035e045c6e041b9814602fc0a087eb0fca1f9c6c287e91b06106c0088095013207040278b171742076c30381ab1092200c46d8887067206e42d8815f1ada15442cb853b1abd221e3f387e50fd636143f48d830e321c6c6af8133193d22061558ec886731f9c3f287eb1b0a0ec430381db0fb6196c32a83d1067206a4422884d1016201c427893b03861ebc312877f0bda35e219cc3d10fca1fa43f58d8306c21f9c6c283b10c0e1f6c32d8655030e35e42f6877f0ff61ebc19c89311282221a0dcc7e70fca1fac6c283b10c0e106c0278ba102821fa46c187db0cb6195473d8e23030e06e46bc85ed0efe1fec3d78ecd12620d3c40585b1110e0d8419c41318fce1f943f58d850fd2360c09889231abe1c6444040bf883210542078407017e5002440c7e50fd21fac6c1815b02ba16c43af8d6d0e7e3d820e0c7e70fd6070205fc7eb0fca1fa46c180bf002201a40358155005e24fc5d088699c92207670d82dd836a39ca11bc5eb0efe1eba05fc41b0fce1f943f58655080e02540ea8ba1017e07ae58b81c1818a030c36140bf83b2025404b804501461f9c3f287eb1b0a1fa46c187db0832101c30383b10356211c4008869112a02fc61c81c118420da416e83fd07aa0f441e58c830b62341416681ff05f608dc0f58c9e83831f943f487eb1b0601cc0378d2d13b20b7c0e040bf8fce1f943f58d850c0e076405181ab108e) (q (ReplayFast.packedGroup 6 0x9945898af903222b02132c31516de061c67f40cb81960042086c7e70fca043208ac7e70fca196c32a85ed0bd21a74387879e8197045404d80ca822b1fac3f3811504ca0b8424186bc85c31fac3f386c284cb02843f587e70d421af208bd3970df5045620d86650832048c32d840f036202fc3f487e70fca195420a82e1013e099413181170512111c12385e90f420fd408a849907e62c6434a8aca893302fc3f487e513b61a544c743f588ce01e21f9c65b0caa17a420d804f0fca04541b083151ba237fc0858d9c86c302fc3f487e51a121a545f34315831606145ce411785c2027c32a866504c2045c2768419082a1a0c228822508ce0a2412742e181420ac634f932e83731f940dc8ae0846f0e2c12d41eb8cf61ba20dcc7e70fca321c63f859318a906ae0c58e8282630804762411d823a259c05b8996823b02c40598ad4822b195432d85e70cca106420d81230fca37a478e8db71c363ccc7a9810b0b9e275a065c7e90fce106420785510e6e2894195829c817f1fac3f2865b0836103c05f80cb03622c5a088c46700ed043634e87a0819702fc3f387e50fd636143f48d830cca106c20c8415081e101c08681410222049ca0089d9154a032c3f980b11b26015c610888f1be21c6c64f86c301e3080ca0240cb8fca1fa43f58d830832101c2078415021a05040889401154a0dac2d18665083602fc09389d90fce36141d88607022a1c646af80cb083e34b402c80f0822b045433280bf0fca1fac20c8407081e1054086814102225004552841b024e27640ce8dbd1be2016402b80af1a5a308461c841f143e04fa08ac665017e1f943f487eb1b061064203840f082a04340a0811128022a941b585a30836049c4ec87e71b0a0ec430381db0fb6198432a8715088e1ecc499880111d624643b787390b1235b42b085631bca36cc08a864c82231f9c3f287eb1b0a0ec430387e91b06011408e8d5f019604c455285a3022103c60ed80f08263032c3f387e50fd636141d8860703b61f6c44381a7109a201c49d87b28197032c08681410fd61f9432d86550836101c0e88ba1030e35e42a185e8823b032c08681410fce1f943f58d850762181c3f48d830fb6196c32a841b080e1c642cd811d03a22e840c38d790bda17a43bf85170f5e24dc40188db0a6d04763f287e90fd6360c2cd87e71b0a1c641d8860703b6069c08788488223076c1b580f182ea21740d340cb821a050405f87eb0fca195420d840703a22e840658d79030e18946e880f1154a1f943f487eb1b060dac2d187e71b0a0ec430381db017e1f6c332841b0832069c4238801106223ac0ba864d008a04544e240f18fca1fac2038655021a050420d81d11742061c44389e71cf5032e3f387e50fd636141d8860703b6032c0788aa5110e069c73d884d100e24ec08e40f181961f943f584070caa04340a0841b03a22e843f38d850fd2360c330865b028e05146b685b101e204446af85250bd6162435487550f3d04463f487e70a6604c2078c7e50fd61fa46c180cb0fce361407881111abe04c638c8e7b06461cda065c7eb0fca06ac6af84070caa04340a0841b03a22e840c28d05081e032c098809f0efe0e6a0d5c7e50fd6101c32a810d0282106c0e88ba1030a34140788111154a06d444380cb013a12044478e2281971f943f584070caa04340a0841b03a22e840c28d0501e2032c00841118fca1fac2038655021a050420d81d1174219840a381451ada16c429285890eb20442098c7e70fca1fac6c283b10c0e1fa46c187db0e32166c3d78937021f200c46d853a81e3103c20386ad0d520e6a065c7e50fd6101c32a810d0282106c0e88ba1036a02fc20c8415081e04c406587f3091e03c44ec80b11b9200bc01c94011b2609140878aa4819711bc3f587e508f6032c6ac4131821a06d40a0819d0cc2105409881ab1d26221c46c8e228357067491741318282106420a840f080e00bc01d8039280204c2088c7550ce1032e00c87e50fd6101c32a810d0282106c0e88ba1030a34140c18129036e06d405f8665083210542078111126224cc49b880b1002200c46588eb035600bc01c8127280209144ec8aa51842032c45741ab8fce1f943f58d850c0e076c05f87e91b061f6c332841b0832048c6e48e0313b2005c27b800d0c9a13143fe85970b3e0ac2088c7e50fd6101c32a810d0282106c0e88111174104761d886070fb6196c32a8715088e08da088c10d0fce1f943f58d850762181c3f48d830fb61bc43d98c9f05f6221c2d88145154904363f387e50fd636141d8860703b61fa46c187db021a2004423893302221ecc3d887191abe069c08e8c390d624cbc3bf87eb0fca196c32a85ed0a861e3c6bc411d8fce1f943f58d850c0e076c0868801108e24cc0d580bf0cca106c20c8275015e27640918127005e04740084111822202fc38e41af805e14aa0abc09f002104763f387e50fd636141d886070fb6196c32a840f080e026c04e86bd0f621a742f6839b035d04460f4810d1002220c3f387e50fd636141d887e91b06044418f8c9e822715f41a9875e82231c6c1b28314821f015c610410d8fca1fac0ed87e91b0620c40868aa50b460dac0b8410d8fca1fac0868c9f021e221c1918e50821f02fc3f287eb0cca106c20c810f13b205dc093410f8fca1fa43f58d83022235b42cb88eb10a2) (ReplayFast.packedGroup 6 0x2fc20d86650cb6195420c8173024a277410c801102b234cc3498e1b021637a40d180990b2e3cca0acc1590c3a01943f387e5002208643328419083605cc09289dd0fd2361c05f8415049a309c0fd81f90d2a04cc70d84270216031c6f44159883601a432a840702b210e40e9861d00ca1f9c3f2856b002208643328419083605cc09289dd13ce1fa46c380bf174605b41ab862902160374643820d184e07ec0fc8695026637a4063842682b301a4341861d0ad61f943f386650832106c0b9812513ba01944f387e91b0e357422a81590b062e8c06f86299c46386c3b38e268c3b01943f387e50ad608643328419083605cc09289dd00d219542038aa900b2015c6998c270c3a18a421c843d041a1bbe0e981648c53106c32a840703a6059a30ec7e50fce199420c841b02e604944ee821900ae309c20a824c8ad708643f287e70cca106420d8173024a27740ef8069085201943308655082a101c0bf81d515522e8c02c80571a66309c2b584391aba10f406f8dfb028a333c106831f059a004413387628ad71f9c3f287e91b0e168c1b589e71ae6051c3148e5102e220bc4a088df0ad61d9c724421982e601a43f387e50836198420a861d02fe0864554461d93ce36f43f387e50fd2361c05f8419082a36dc34a8767184e370412685831119086605f87e50fce199420c841b02e604944ee82e5080e05bc10c86c50c3a0b4c323c6a1266918763628d970fca1f9c3328419083604944ee8655190e10f415584ed1b4e0b76356932e82e705cc16e44fb8162350216ec04500d210a403287e70fca1fa46c380bf0fb610642038d3309fe1a4c2cf845f116a23cc4858e1b05ba277403c82e5047a1be476286c5055e191a16ec0650836199420c82dd0245068e03480650cca19540d18011089e114c04c867b09d90b7621180c10021068e03480bf0fce1f943f48d871a661a4c032857b00220ce4724417388ce01a2064c70b25dd01a633280690cc211b406487e50fce199420c841b00d204944ee87e91b0e02fc69986931c3636dc0858de881931f9c3f2841b0caa101c16e80c90cca106420d8069024a4e943f387e501922c6c05180bf0cca106420d8069024a277428182e50fd6196c32a84e91aba037c0d18e13030e06146bf8d0b0bda383c25c87fb0f36387c703867d0dd1032603280c882ab106c02740698fce1f943f48d87017e011403486930d2a34cc61386f100e601c455489dd06d6168c281817302a9086605f85030fce1f943f48d871552168c1b581dd0fb605d441b88f312161bda0b9c0a3017e1f943f387e91b0e01a43498d330d2a309c03889dd00e6106c32d840f1426028c3f387e50836196c207841f1a8202c40d88b1a80d3086437880bf0fce1f943ed841b0cca195420c8e1b1e021bbc03486f90a0613d427d89dd1aba3504a04812280d301143f387e5120e24240b98aa902ee01a20b9c835123e363478087e70fca1fa46c387db0cc219541b585a30ee205cc39c856502821872378c0bf0fce1f9417182e5184e01c44ee4219808a1f9c3f287e91b0e02fc3ed8d3309fe167c10c8aa91c363c0423088b511e6242c37786f925560b94613806f13b91bbe3f387e50cca195436284c109de357210cc21900d10b760e98ba2843302fc3f387e51a6613fc02287e91b0e167c0a081dd06d605cc41c889f116e1182034c7e70fca1954203841b03aa21a45d1406785ba3922032c7e70fca1fa46c380bf0fb6106c33286610caa101c0338d3309fe1a4c2cf8219008a00d401881d51746386c7808e490dde2aa4032806913ba309c17280df06d2357427786c50df2241c484891f0de21dc2377c7e70fca1fa46c3859f017e1a4c27f87db0cc219541b581471ae6163439c86ef0ee11bc639c85650c39086605f87e70fca1fa46c380671a661a4c20d86650cc2106420a812513ba086401f817f120a2aa2323c2d5190d086605f87e70fca1fa46c380671a661a4c33286551c363c0410c8f1d09d212ec6ae443d8fce1f946ae80bf190e1b2c3c742198fca1f9c3328419083604944ee80bf0fd2361c0338d330d26386c6db810b084612946f440678cca198410c843d08da086437886c5087a02fc3f287e700ce277428182e503be1fa46c387db0836198432a8407008a00c4036806b03aa309c5548ba30d2a0da42d186f9120e242448f88350ee205cc39c864684331f943f386650cc2357410c8737007e11b23c7c7e70fca35743f58c870a72038470f47378fce1f946ae821900ce277420d86610caa1054203817f03aa2aa45d180df1b2e015c4128c268433086405f84f50fca1f9c03389dd05ca077c3f48d870fb6106c32a8407008a00c403681d5184e2e8c34a80df0df2046c37dc90b07e723cc41140678836199420c80668433003c3f387e5017e1fa433086550832101c36286cb190e0b544648219007a00cc0208aa9199e278c1f946f18cca195421e84ee8c930b9428181188c8f051c30ec58d1ae50fce2c683f28bff39242af8f3286731f9c3f28339012a20745d145979e3a17a473985938ba235fa2b1c55f1ae50fc6667875f07e5068e0ef80df0c5a046440d882112822424427884b038a0fc40d1453788ce093a262c57b02cd1266233842287e71f9c3f288f507e635ca241c7010ce10fce0a48e52862b1fac3f3866b0d790b8634193ca84cb))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc32d86550bda4c3c23a88010356200e36686cb017d06ae3f581b90d8e313c56f87870355200673b85d51ebd1ec673b838b1ebd1e863398e228f373d0c33984471ec91bbe7418e730b9e19cc73784471cf50c5637787e50cda19ac3f3879f04c60c523c7c99d138203944ba47719d9208f46dd46ef8136199404f866b0fd61f9c3f286550dde19ec27485390e4b098435e46ef813e196c32a85ed0836026c027840f012e06c420c866502461f9420384ed0dde39a47978e131e421c9413382d504ca1a0439bc7bd1e551c963f587e50e4a1cdc75e82af134a267c36389a68e6f1f9434186811df23cac26087bd139d1c963f587e50e4a037c0708b4b0d8e2d32377c09f0cb619542f6841b0136013c04b84190cca048c20386ef0e6e12f425d8e771ebe3c142ea868305aa1d8e3b1897901ca268a3b1c0df01c22d2239bc7e50832101c70f8dff1c5612e42ea8e0f0d0619fc16a8e270f7a02fc3658c7e8ddf027c32a809b0cca13b432d85ed0836013c20780970362106409187e70fca1bbc73b8ded1c3e3d7c2ea8d511606354c4e48b870f0602bc06e8ce51862097c63446ef813e196c32a85ed0836026c027840f012e06c420c866502461bbc7158e83062a098413186f10e4a26b40c289608e4b1bc406e8adb030e31a2378c7eb0fca2e345c486c916891bbe33686ef0baa173c9dc8e6e8ddf1fac3f387e51a9a35446a986c90f0631a41338ce481eb19ac3f587e70c3a1aec25180a10fd61f9c33586bb09463b743778ee90c3a106420786bd053a19b43f2841b0cca196c32a81b101ea3ad434186811db2139c77884b90de21e7499185e88df30c7c09e46f19cc23b743f2865b0caa3bd42f685d50f7a354a07ac65b081e106c30e81b11cc21fac3f3866b0d76128c76e86ef1dd2125403f87e90cca195420c840703fe1fec1678ef5073617b42ea84771176249c45180f50f7a3bc433f8ee51db2139c01684b9086635343498d4e81eb1f9405f81b904ca1b2c07a8d528ddf1fac3f3866b0d76128c76e849500fe19b43f48419082a103c203867d1dca47a473087fb1dea175423b88bd122223443398eed088e1cbc7708533025a148230ec66b0fd61f9c25886ba8c0319ac33286550ac619ec274459b98b234543648d108b2f1a0c1674593825206d4011856b81da003498a88168ac71fac3f28419080e14e4374867d0599151639286708a6b0bc409144fb8d9e11d498188fc88bf311c9888c7682f705ec09d445d86960c2c1ef816487ef141453541a9838a213c4a0881b108a04641fb81a8887b142c305866885b70b6c37b43f18e5a184c3dc43658e1a14c219cc5a70c72141c334430f8d361bca10cc6830cf60b520dfc03701f906f60de89a705b627620dec2e505b2320a0d1c70502ff1514297412f9e8e0a9c76240c986220822032c06501b61f9c3f287e91b0e02fc3328661025e068c6b0859b01921a4c34a8d33184e11b40388073008a1bc44ee8aa903be140c08d836b10f50326064812f002201943f387e5083619943308419082a00bc01c80371b6e11b4126817f1a66309c02e8aa8834704bc0d18f01019201943f387e50cc219542a180111e6600dc72485870ac5068e064812f0fce1f943f48d87017e199433086930d2a34cc613846d00da0042064c12f00ca036c3f387e50fd2361c05f841b0cca198432d840f012a06c458d81db01921a4c34a8d33184e11b403880450de201cc4ee8aa90a060dac2d1887b023503263f387e50cb6019404a840f083606c404d84191bd23b940d18543027a0c7c750829d0191068e032809d1e3a39cc3f387e50cb6195479985e90b2504be03287e70fca1fa46c380bf0fb6106c32d8655081e10a401d812f1a6613fc349859f08ba363445888b3123a242447688dd25ba00446f4809d1ce606c478e8b1b033e19342e58d7f0bd2145c2a185351ac1056615f8272822b0454086412f88ce105420c87e50fce1fa46c380bf02b21a54613824d00ca00ec097841b0cb6103c96e81b10fd61f9c20a831f10524fe41a786bb0cde0c1a0acc0650076119c09787e70fca106c332865b0832103c18f92dd024e37a44ee81b116364fe427d412f80ca1f9c3f287e91b0e02fc20c8415081e093c61386951d42004496e809b1bd20a7477280c984f230ea034c67f019101960ac80651c06279c33b8e2280cb04bc0ac80690fce1f943f48d87017e106c32a8419082a101c0d18695184e093c038807313ba2aa403281d51746037406f8c871aba4aa421c83f080cb01940ac8419082a093c03487e50fce01c44ee8073048e1a0c20d8655080e004437792a9087a10e44fd41a393ce3d2c0ac81738cee3a82097c06908521f9c3f287e91b0e02fc69984ff0d26167c0b9845f1166242441a8d8d025e2aa41b58174825f1f943f381a3194602fc3f48d871a661a4c0b98d8d1b6e13fc2cf80690852117c458891d11da1f6c20d8655080e05dc099812f03aa39246b08b1b174606fc300864c834705cc05f87e70fca1fa46c38d330d2636dc0ac8d8d13ce3d2c75084ff0b3e01a4214845f1166242441a88b511e6226c03287db0836199432a8419080e0d941878175155205dc00881d51c920ce45d181bd02460ff417289dc82e71f9c3f28d3302b2106c3328419082a011409289dd00b6093c613415980ca1f9c3f287e91b0e) (q (ReplayFast.packedGroup 6 0x3cfc2af8e52927f30349af8d1a91ef1fa43f280bf127e23dc34b8d3094831e344948522947b1fa47828f471eb63cdc4df855d145a1cf4607935f1a3928a650787eb0fca28ec51c84b3085628a43638c60947738d42af8ec094734b24105886510ce239c44888a911fe10cc36786930d2e4bda507c7eb0fd2283a51bc6950d2e318a12bc66b0fd61f9c7808ec5005a10dc451892710da4be412b4a358fce1f945df8bbd0f022eda518cc8117721a646304a2d8fd21f9405f8d710d2a304a513c02b25cd284e3f587e90cc21954680873d0e7632a4679834f0b19283e63b8bb50d2a31d20dcc81d03712236196888c925f19b4185487590ea1e34448892e940323ec35e887104ea096a4fdc32d061527a621b89e7801a228c49387ec93c719cc33a8eed07f23a2a4edc92727e126fe3f587e9137e3324657869519612766432885f11ce249c46a886d0a46002c12e49c59ea63c04739802d07164b1496c47ff8ffe082a4e0c68917e926fe3f587e917a62f543498bc8935719ec4d3c0f5134b19943309342934719f44cbc0f5083210549a0824c931f1a5434980c892eb03d41198967a682365a4a0c03711b924ce65d8923979e1a5465e491b81261f9c3f28c7118de241e3c18781261924163648c031aaa1a646884903980630143498bea91ef1fa43f2893f184923d61538ed491bf1ef436848dd81ea004222fc7e90fca117a46cc7eb0fd231b4635869318b1232e3f38c1126be347a464c6550cc216343f587e51ebe3da4788849d1caa159445ecd4b0d92351222fc45f117a1cf439d8c44917b1f943f4845f0b621cfc63d48b7924e23da459c7bd0ddd22c69bc820a915f1a4c60748979ec2111c79f48959ace1e0c6b4488d8416221e42f892710da4be412c48858ce63c9433a83f91d2921be33685530aba14c478a48698aa610da427cd81183e1a64695484b81ea19943308a00862b19ac3f587e70d761af424a8275062921263c3878500c91bbe3f487e5017e1a2c3438c248373196c32a8419081e101c1cd85ed037206ac77a8edd1cc2175404886ef1dd2212c341867f059e2124778484b9dd23b743f387e50cca195476c84e7097220c64108d530e6f1e0c6a846ef8cd61fac3f487e70832105420784070cfa19e433d8ee523d23bc476c802d0d76125423b88bb124e228c42f820b040e4e1c2cbc68b1ae906ae32d86550bda103c203839b0fce1bbc0d58f2f1cd20e2c78e85971062220a2cbcf210832101c16782110d021cdc1b041ab8dde103c203839b0cd61fac3f384190126165c35d86bd092a1c8413a825910e6239c4608475261e06ac40085d5059e12e43418e6490931ef4441459781261bbc2078407073619ac3f587e708321aec35e84950e4209d412c887311ce230423a81ab0b2e1272377c67d0cf61bbc7978e691e3a3af477c838b011e00b412e886d124e217c103867326020fe479246ef8cd61fac3f3809310921aec35e849504ea096443988e711821bbc9874849812619ec33e866b0fd61f9c20c8415081e101c76a8f531e2200b435e827504b221b4493885f040e19cc11788479eca20d61fc94028373196c32a85ed081e101c1cd829f03723bd476e8e610baa20d477488031092211c67248499dd21fa43f286650caa139c33f843b1de21ef46948d7d0d1a3b92423c8030fca4e443c18d52906b1fac3f28419082a103c203867d0cf219ec29c8ee523d23bc476c84b3005a4d6c7708673088e3bb20dcc29f081e101c1cd866b0fd61f9c20c81b9106a024c35d86bd092a1c8413a81ab1182239c439825b108e0fe430ec61d053920d632d86550bda3cbc7348f2107160a9c4018ebd109e20863f387e519ca33b43c08cea837318740dc4807924e115c451843283730a7c3f587e50a7212cc33587e70d761af424a827503720c54797884b1cd10c560498bda83731064207866b0fd61f9c35e8849053903d6336866b0fd61f9c3f281b90f3a21bc0dc87fb0fca19b433587e70f3e0e0420c882101b6101c18a886905a6201c07a807f0fd61fa441a8f211d7a0aac341825d1e3a3be443680270982249c6358c6d11461a4c21948838fca019463f878518a921ee3f487e500ca1c5c64241b98cd61fac3f381b90d7911f636389a501be2d2a0dcc82101b60c5433587eb0fce06e423e8834837321ec33581b910ff128c24541b9881e0c54203839b0832208406d886905a6201c07a8f210142030c0dc487b8cd61fac3f3865b0caa17b4437c4810d7521a641080db062a19ac3f587e70c0211f42b1485d8ce63d5a427c6650caa19f4426c68309cd212e33e86790cf63c7475e8f2b1df219cc0168f2525ce111c78a447d88fa1aea424c3f9108f4d4c1c588399ea620de3398f64906b199432a860109d9208633587eb0fce201c41086bd013a025418a8419081e0a741fc8f1d106719cc79241b99cd23cbc1c5865b0caa17b43f381b90f7a3cac3408ebd054e20c6626878118a506e63f280bf03721b2c676482f924e0c2c42f8823865a082a410c8071c262076335932e900f19ac3f587e7100e1af240dc7810f0e337a377c5d50ddd205e6178783186d202e1fc8e02900f19ac3f587e7100e031e06386ba900f09d418a80f500fe19b433587eb0fce1f9435d8495100e1e7c3ce83810b724e9c12d4807881e0c54203839b08320a7433688148357) (ReplayFast.packedGroup 6 0x2aae066867b01ea4bf470f4a9387f22a3633a8ea494fb1fac3f48cc319821a545e84a618fd21f9405f8d7d0d2a306a523c65b0caa17aa51cc65b0caa17b24e0c7eb0fce02fc6bb878319f125d67418f430ba23cba066c1b90cda19ac3f387e5019a25061cc879e8e8710dc36788f9114903360dc87430cb61954066881d0bd9232e335884b8fd61f9c99c45f592ea29221b2c7e912ea24fa066c81d0bea25041b28759125e19ac3f587e7267219944a086790caa139c203841b0bea0d942be81d1109603322fac0f50fd2196c32a85eb0bea3c447808efd1cca174c307884b1381213e3398f088beb195432d85eb128203d43f487e50c1e17d476a8f43109e154c2af875f06a63952427c6791ebe3d4c42580f50cc2195453e88f70fd21f943af893f065a1b2436388b08beb03d4330865514fa17d22ffc8f7137e1b245238a811d82174c72e45f5909603d430786790cd61fa43f2875f065a0d4c46587c9092212cc2fa8273112a0a7c51d85ff152a298452488490d262a322fac7e50fd21d7c1a9832d0cf219b417d92b1152628ec51485ff0bea0a7c54a92b310ce224447f86890d9d17d620386550836074407a866b081e09bc51c87210fd21f944278aa70d92019447b8d7d0bea3272553c7eb0fd21f9c6bb8a81193617d46ba484f909e23dc73985d31e65213e3f587e70d921e044278b9f162a061c7394a938cf219ac3f587e715322a4c99c8aa58fd61f9452e8e731e66174c6398d690d92358a549cf371cee3d1c2e9935f1815232e20386550836074433284e7119628ec5148aa5053e2a4c9598867112223fc43288e711821fa454a89250d9e1a4c34b8c04954b199432a84e70199166e3f587e50b35232e332865509ce2a6454f8a2f119623dc9af878118152a7e3f387e51a92352c3c08d42819b03d4335826f020e040c01780cd08452a663f387e51a4234643c08d1e952b00b49c792b2912b1f9c3f28895109233dc3c08cf4952712e478a855f1c7d1cde3f386d11042212439b4a299e6e157c7264911945210da47cc91111f12a162e88d4292832504161868492832a144a08684950f080460949678fd61f947ad8f2b1e7e12e42e7896695072a1c24e8f2e9283195432d85eb01ea1fac3f487e50a72183c42584b309ba25047888f011dfa39942e989c09283195432d85eb150e25045414a91845e2fc2437c7e910de15747998e6f11ee175439d8a8f95023494546c697182d2a2e98e8478950703d430788bd15063b44513ce351d82289c72e4a879daa3da47a18e831e5e00b42e8935a950b19b45428531150e1a12544c7bd0f192a1e3f587e50cb61954161853909ba17b2542c0f50caa1984971858c95071fa401684371146249c45d892511ee2a0c3c08975109d2a0e49287e913832a044bac6870d162702492ce731e3a1e8604885d508f11d0e0dc80f50cd6199432d86550832101c7158e0f0e8619e416a8e1f09de386c1398dff12ea1e8449285ea8f43386c33692b10f41263e34c8d5492eb03d433587eb0fca124c70984b90baa259e9678c68924b19b43f487e70a4a1cbc3d047439c0e4c9c7078e2b0e8624947138e170aba381c71587eb0fd21f9432d86551c3637fc2f585d31ad2358c6b2873d131d22563f387e5112a33c2492ce2b0e8619b4335865b0caa14c499785ec921b1cec5fa47439c4e383c7039327037203d433587e50cca198432a8419080e154c2c2858d12ce0b5470f84ef04e61ef41c087430926384c25c8d530baa37fa3a1c0650aa619b43f487e70b7214943c6872f124a388c493890d0e2e1d0a4b3c7e91356386c4ba89670192268c47b873d17e9259e07a845b12cd22a621b88a51152244447388f910ca1b3c345820695031fac3f48d231aea1a6460a4a318fd61fa451847f9801a1fe44324a6181ea1fa4307884b17c2292434b8a5b8d2a335a522d335048d22c601688b0945322943de891111f21b424f1c8bd14c23c3245eca5b1489202e70d8675266a380a18ac7eb0fca22f463341b98372278c77241b98372106420383150cf21a0416787fb1c0e19e4340867f10161fec7648eb91d8a2a0419683530eb228ec5144a818cfe03d43f287e90cc219543af8a7da5c6161a482c27904b5202e3f2866d0cd61f9c3cf87fb1cba023c7648eb91d8a1e742dc838101ea1fac3f486650caa17942738ebd0c1e212c25c88f7120a4df218ac31514a2202a53dccb50e7a351a537c7eb0fd235ac39e8cba94d74d7c6074a6794b6298677e85611c75297647b8a0f0d9224fa52dc55d0aca391249fc7eb127d29661a7816c94af3c745178e7314a7024c9be4a5180722372405ce1b0ce6388c33a880a949b157c500c02b13d10c560dc80f5149a4bf418a48d38076237218ac66b0fca19b43f3879f0f3a16e45288a5307021fac3fd8e5d1da23ae404783151d7a1794760812d0aba148c50088d2862b12e418a4a5587f23a1a529c7fb1d9129463f2866d0cd61f9c3ce85b90f3e0e043f5867b0ff639747688eb914a2179426e8ec10a7204b42ae829f0a46234c47d887125b129463f2866d0cd61f9c3fd8ec50f3a196c32a85e9149f19cc2238ecc949b06e43fd8e06945303d43f5884b0c1e28a447b86c9127d292647b87eb0fd2213c3c18be11a021a6466a484f8fd61fa43f3884e948f1fac3f382010d92307c3c08c14948b))) (q (ReplayFast.packedGroup 6 0x195433280db09de106c20387e50fd21d7c1a981d50ac619b41c092b105f622f461f88d5269a3b6246ac4c1145122f69a68eec9103103c20387fb0735164651d8eb88ac7036c3f587e90fca106c332841918ce31d463d8c77168e1b1c06f8f471342283c349812500e23172171c0cd01b6101c20c81310cf20b5432a866509de03d4330865b10b217ac3e4886f05c61d642c389970ac61642171c0cd026219e432a866501b613bc07a865b10b219ac203841905aa09cc2f587c910de19b43f487e50ebe4ac4171835305f622046348c3f115f1db47b2488191023c141578eb8910328ec1578a2890df22bc5358f048b23195432d85eb0fd61fa46358c6d18d22ecc3b686951ea5158e32a865b0bd6199406d84ef0fd61f942b18eb91d923b0476a84c113fe4b3a2b1c6550cca036c27782af1e0a3d1c9688f2114fa12ec1008c0085c7195433280db09de1fa43f2875f06a60b8c457831485c7106c06d804f1cee4b4472681b5171d04c633086550b0a04c478682e30d0a03347688ef1054a106420380db059a009c33587e90ac63d3c2598591117a26ac4cb85f5946228dc5dd8693176116463f587e918ea31dc21b869526dd0b8e0988f0d019a036c07a86650cb6195420c840710b23da417184ef05aa17ac3e4896685c704c442c8f691da23c343f48f4f05c622f44d58997110221bc2fa8f4f10b23da479f866d0fd21f9c32d865504be0bec2f58e7f26e21cc42e98591154d21be42c8f691e7e1fa432d865510de3ab411785eb1cfe174c2c88a8091033d3c42c8f691e7e033406d80f50cd61fac3f487e50836199432d865504de14e427485eb009e39fc24885d317c62a042c886950d2e2b3a2c8cc170d262fc2171c1311e9e3c3433086550b0a0b8c2c889ab132e0d922c8c8591ed2033407a866b0cb619542c886e50e3212ec79585eb09251c6632d86550bd62a7a2c8ce53019a036c32a841b080e07545a381b51cfd0b8e42c8f691e7e198432a8585019a036c07a866b0fd61f9420d86650cb60a7c137853909d217ac0278e7f0922174c5f18b8f01ba2742098c6610caa161406680db0cd61fac3f38419080e0b8c16681310372117c1968591127e268c528808b110e4cb22c8c45f065a195433280cd01b613bc07a866d0cd61fac3f487e70fca319c63a8c7b18f231dc3638ec91e0a3cdc012820b0976219479088e7092623542dc851b0a661c643978f56837306e415282af1dd106e64408eb482630b8c06680db0cc219542c2866b0c02158c2598591135604c419689970372268c52882a5004a082c42f892710da24340fc80cd054a022c976490d8cd61fac3f3890d0d79294675c855d1d81268e770855d1db106e61b280cd1e023b1451388b0826326ac20c8407019a036c166845f1346289c4df81b90261289e77282a51d89164606680db05c619ac2b184b30cda1f9c3f28415080e0d642c8879d0b721fec75c8ec11cba009c9ad45918cda16424bac407081e0e6a491c43725aa21b2486c66b0fd61f9c20c840f26920a72457c4bd09823be2437c66d27dd2166336866b0fce1f944a042e38cd64cd4171438f866e39149738e2e86d32b543f28369150e289a1b4c7e915aa1cf45138201181d0b8e33086550b0a033406d80f50cda19ac3f487e70cb6106420a840714a20a7c16a86e5048e0b8c13883990bd61f241b4832d06b20bec4d58731071e21bc75c8f011e223a3c784876d045e1d9c60b438f819a21644578f011d8a0e3c78e48598caa196c2f58a9912ea34621b4c41b019a036c02786550832105412386610b0a19b41b4816913560c1c27ac13308490da653380cd06d23b147248f1d066e3c041c7c4bb11610da63f48a2d14de248c32a865b0bd61fa456a873d0eda3592171c419082a033406d840714a20b5412386e50d8a0a7c33086550b0a03d4336866b0fd21f9c32d827504be0e3c497832d06b226ac184830d152216e42f3848f17c60b8c1b484f51d723c047888e8f11ee08bc39d8be10f06308a27ac419082a091c3f4842b0aba3d0c7998ec11d322924117869318090da620c8415048e033433687e90fce22bc7808ec51e663a84013820b10ca217c473892711aa2164291851b000a14cc0fa872f0cee4bea171c419082a091c3f482e309ea157475c8f0106d23a3a27ac419082a091c3f48f331d823a641b4c8f7045e2432171c7eb0fd21f9c3f28d0f1a42346c68f8d1d17de33444dd84f50d2a0da417183cd074a077c9e04a9181ea1f2420c8415048e1fa45488adf10de3ae47808f111d1e23dc3b6822f0e76305a56fc895115e3d4a548c419082a091c0668adf10de3ae47808f111d1e1db4548486f90de2b862ae8f4295bf22546878f1109763cba56aced5066e395249fcf050aba3cda457c7e9127e4d7c4574acf96f2318c06e89bc94d712ec7904a518caa033406d87eb0fca199434285391017207427441b98fd223dc39e874114d504c63f487e5037223dc0988bf883731cf43a08d1c819b06e4335880b14a219b433587e70fca03343ce87fb1d8a293c32d8655155720742f448d399f61a545ef40cd819a03d455588d3159d2aae066867f01ea4bf471348d3955606e4066866b083210543de88d31c364cd412386ee95a71ef42d888f71d8a0cdc7244acfa5fa38aa565c6731ec12b061fc86751d591db64ff876d1cdd) (q (ReplayFast.packedGroup 6 0x23722b1c67b0262117c21f857b0bea3d1c5698f5288971fac3f2880a889316344d585f48383221c33d8739019a21640e08ec91d8a3b5422587bd087623da0e0c0f5110e1ce420a84070ac603d4335826f0262106c06680db009e19ec1578f470892216433687e90cb619544d18531131a17b42478be30381268e33d8131087e15ec4df83371c99263620d80cd01b603d4335804f02622164336865b0caa14c44d1848f0bd9112607a8449002124ae098866d0cd61f9c3f285e50f39244e47d8912921b19d474348878fd61f9439c86851017202c29c487b91f624aa405c665019a036c32a880a8b231d044df41c18b221cec0e04591843608045ad80dd1351086e59980dd131905560b180108263033406d866b0fd61f9c20c8407026219ec341867f05aa05542a9821b03721644115887b08be3b4477880250116221c103487b8b2204c433f8683082a101c4cb83588b23033409886830cf6086c0dc80db080e106416a867f01ea16442218f4e8c3b1fac3f48bb318da1a546354591819a04c4341867b043606e40aa855301b6101c20c82d50cfe03d420a845f0ac717cc1ac4445817e321434a8bbe888717d42218010843705542a981310d06106420a84450436093401a8467089d112e3f487e510060abc7628ed11daa1ef405f8d5b0d2a301a10dc1310436110c46e444581ea19ac06680db02621a0c20384190cf60b54139826f082a10ec224821b048e07dc994421b81ea19ac06680db02621a0c20384190cf60b5413981550aa619fc33687e90fce086c22282af0bea3d3c22f82fb10b21cc47a98f4b0f7a21ea222cec51da223dc3de93d71da9086e098867b02aa19fc3f48f5b1e6e3d1c47b873b10b216447af8e770ba62a3a0aac0cd01b604c4341867f0cc2195410d844502aa112c4cb858888970334341867b0372036c203841905aa158c06680db0d06101c20c867b05aa1f940dc8c7b0fd231dc3f58c750cfe10ec62e86930895111606681310d0619ec10d81b901b6101c20c82d501ea19b433587e70fca196c32a861d088a10fc2fa8ec51e8e243425e8f1d0926220452d490d8cfe3d3c33d8f470d063b1406680db080e106416a87e514cd187606680db0d06101c20c867b05aa19fc3f28c7b141e112e7628f47146e3d3a10dc0cd01b604c43418407083219ec16a80f50cd6105413782730436091c12681f7006a4ca210dc44b0435164642c8a46889704c422588dc8437086c06680db02621a0c20384190cf60b543f587e50b22200c63a86c718f5164610d80cd01b604c43418407083219ec16a8f47141e0394098867b1e6e033406d841b0cb6195442c8f5f0bd6013c73b85d3171d086e33581310d06106420a8a45019a036c0988683080e106433d82d50cfe1f9433086550436187421f85890b2224347628f4f055e299e6388a378f7a1fec7a9490d8b361fac3f4890d11ed1646341867b01ea3b247a38591120518763f587e917fe35146a383150d2a3d1a10dc0cd01b61a0c20384190cf60b5433f87e5087611141b28ec51e8e3d3c1578c7b0f7a21647a94131819a036c33086550832101c098867d0d02161410d82d3146e06ac46a89e313fe0aac30e84c11e1a117c10a89a70be9187606681310cfa1a0451b89ff0436235415581ab0832101c06d82d30caa1994277866b0fd61fa43f38661081e31ac63688d90d2a11b45d9823d0c3a1af252dc79f0bd528de06681310cfa195406d86610d02161420c840704360b4c51b821711b928de07a86550cca033406d867d09de28dc514866106ca29462368a3b8066004251bc6810cfa1fac3f487e51a8a352c6a383151eb63d1c39e8695196a08545ff421b8cd619543f2866d0fce086c32d8aab0f392436481890d11b128a678084c11e8d268e06680db01ea19ac137856317c627645c280dd138d086e098868104361cdc4d186550cca033406d867d09de03d43f387e50cb617ac3e4886f0eda20c210dc13101ea19ac4d182730436198432a86810b0a19f432d85eb145128c63f587e90fce1f946718d451a96351c6a48bff0d2a1e0c7a94a298caa199406680db09de03d43f487e50f9222544378f6914f6352a4ffc93f1eb5276607080e512ed268e32a81310d02199406680db0cfa13bc07a866b0fd61f9c32d85eb0f9221bc4c793390cc219542c287e70fca24cc6388c6f18d21e0439b498f8caa196c2f586610b0a1fac3f487e5053e24cc39b876d1a9e35346a9873b0d923d6a499c3150e323d7a2fac7e90be92436364898e92071fac3f4890291ab268c77848bd8fd61fa449948678fd2296c5f047379e222b847b442e394a23b4212bc28d04e106ae7808f4f0aba3cca098c0cd0cc21954098867905c606e40d585530eb2161c49789970702095c39b875f9d72130476447378cd6195433280cd01b613bc07a886f092616e401287371db23c0477e89d9040e08cc9a08daa8e6f033401280f509823ba479b8f4713b2081c2c8c233268236ea12bc0cd0372036c203841905aa195433284ef0fd61fa46358c6d17661a5412b8ee483570334098867905c606e406d840708320b5432a866509de1fa43f2841b0ebe0cb41a981d50ac61644012820b10ce217c448892711fe21b445e87e50cda19ac3f3879f0caa199406680db09de03d432d85eb092606ac4378ee90e6e3bd245ec0cd0cf2) (ReplayFast.packedGroup 6 0x199420782730136027c04b84ef009e2a0c0d88967112a27fc2ae87bd04ca39ba0d2c0670ce207dc3f487e50cb6195407a87070bd606940d5cf051e1a3c047888e651dfa3c243de87670ba635f20d2c7eb0fce1af401686550cb603d42f580670ce20c0438381f703fe1fac332826304be0da449388a308be124c25981a5086610dc307845713fe06ac39b85ff0be9117e32a865b0bd619842c281f70fd219942738a830eda259c22f898f145e200c49f8f570ece35921b4c6550cb603d42f580670ce21c1c330858503ee07fc3f58665119e158c24984b3034a183c2b38f5f1ed23d4c39b8a5d08be22f44d283688acf07fc2b38591888606aa2b3c60f0cc219542c281f70cca0044017846d154a28f22b1c6550cb617ac330858503ee19942738a830eda259c22f898f10063cdc49f92b51ced112608580ea888b4cd474744438ce619d499a8ea8871f2b2c7a742878ba6148210dc5d30a45085e033867083ef019c3f287eb0d4e1bac33286e90caa0b0c27486a7265d04c6473881882271c34966875c81eb1f9c3f287111281038e458838f15a901b62e992b480cf019c07a806d042e0042036c06701ea106420a806d049a033601a801080db044c066813100da21bc3af892b110224bc19680e280db1f9c33587eb0d7a04c406681130372195433280db00d904c608984490262033406d80f50cd6044c203841905aa09bc32a866500db13bc06680db0226101c20c82d500ce03d420a8247049a0fe40fb8c3f00223d2c03688d88263106c06680db01ea19ac089840708320b54027826f0caa199427780670fd21f9c20a813110de03840728803091e2f8c4bf897d048e0fe40fb8f570e3625ba098c41b019a036c07a866b0226101c20c82d5009e09bc32a866509de019c3f587e9082a091c126828702460044098806d04363b141578f468437086c06e89b90d26272a10dcb890d262dca098cb8b01ba2732089c0670cda19ac3f587e708321054203867d0cf2265c1238359060e07dc35e406780ce1a0c32a8665019a036c33e84ef022619b433587e70fca04c410d879f0f3a24ac1c085b910de0fdc7728f470556295a10dc067026210640898407019a036c33e82d30d06195433284ef0d021f9410d85f51e8e28a47a78f530f7a31c210dc0670cfa044c066821b1dca0aac7a3421b80ce04c434186550cca033406d867d09de1a04089841b081e101c47b83f701ca110c40187b11eb6013c1cd8a1317c21a5c5af40678436044c20c8407019a036c166866b0fd61f9c033867b0cfe06e47628ee51e9e00943fd808b111a158a071c0cd03721d7c012820b10be249c43680e31e2213047af40e38886103c203839b0836036c02780e30f620e2c2608e6488873b642608ee881c706e420c840701b60b343f587e5189e315459f86c701c609747744067819a110c08981b901b6106420382cd00cd110e10d8113019a036c3008ec5144e24ac772866d110227ec4e2421b8832101c08980cd01b60b3407a821b0cf606e4221421b8832101c08980cd01b60b3410d81b900cd086e08980cd01b619e4300892b0832101c08980cd01b60b3407a866d0836199420a840f009e0e6c1858359134e17d4222821b26820492222cef5054a3b5210dc5f50fd2292422286930d2e086a222ca4911ee1fa43f38445159d087601e801083831fc40064155894a123a089c1130d06195433280cd01b619f42778681026205547a78f0d1eb613041fb415590b2044c33e81551e8e3d4c3de80cd0d0619f451486550cca036c27787e50836013c7398b8d036a392401e88dc82ab044c09880f502aa087400841558836033406d866b01ea044c34186550cca19f427783f710de013c24787eb04de17d45f180e101ca25ec4b9869712d104c634180f50cca1984528411382263b14527813082271fec06680db080e106408982d50cf2055433d8f0d1e9e1b940e083f709762074795444590ce1a543c18bf682ab04c43358155266a3a8433b84471e9505563fd80cd01b6101c20c811305aa19ec33c86e501ea19b40e08203088a159c0aa830a8acf232c08944c38ece1d1a222c0cd01b6101c20c811305aa1b94098866b0ff6070447b83f70c5619e433d82030282106c02786c50a2e03d433687e90cb619541b285310e821cec2f689bf08de123c2c8827117c6111421584f30b2a130c2b388cd1212238a2c8c0cd01b603d433687e90fce106c332841905f61cc49a08125088a10ac427444596f2037c4de43f78fd6240c1fb86990d2a34421fbc7eb0fd2355434b8d12840723dc3308655082a101c2c683590b220d920e0c1310cf619e407a866d0cd6198432d865513561634298852d0bda107c2474113819a036c07a866b0fd61fa43f2841b04de0704089867b0cfe3b447a78f5b055e17d421d861d097a3cac2478be3009e11f4222411387ee070410180678caa199406680db09de106c02781310fd21f9434280670bea3d1c5148e730de206d40898e4880cf195433280cd01b613bc20d804f134e112430e806716891126066866b265e21ba101c7eb0fca198432a86790a723d3c224820287ef04c41fb8a4f1d89112e119820887ef112c06682af1e8e04c4223885c840704c406680db0cda195429883f7040507060e088871016117c2b1843f0ff617d4762480b8e7210542038359007e)))) (q (q (ReplayFast.packedGroup 6 0x28f625c8474946f05bc03d4a31897227a2516ce491c8e1072471c27511c5065e10e881d032d041e0e8810694530eec173841c944f19ec2284a139bca378c20e4a0f9cde39ac20e49ff88ce093246ec711063223724fdc91310c527d619081fa93e31fbc3b949e3865a0822449c0271125276e014820892e704ac4b949a5916a221c24a88cf08464b544d249738ac20cdc4b949cd8aba24724e5c50908a123360fe830904ea23324e2c5330a4126fe190830692cf259c46149bd88ea4c0c48a49ab853e09724d4c4cf1269269e094800c912712ec44949a588ae2472449c893086517862ed85e10cd1268e2a08426932f1c3c298498f88ae10824c6c47912ff4ea429048bd8ba222f24bec13110e525ee1e7851e92e700a40a9496f866e00a41054967a71209624a0c467084924fe1b586f0926b118c228493385560962497c4b9085d228e00a88a2925721541fe4927854a0094105491d805a10d2484c425084616943088668920705dc03d48fb88ae23ce299842491df14cc28f48ed870227ea3fbc7110fed23ae152825891d314cc28d48e788b610d2471c22b03f1238600d938291bb0e4c18448db8d4619f42ab48d58b6e04ea194c32903f923361c0825a919712bc21348c9805610d2463c55d0ac243c2462c55309661152460c5d108a2114c2598553117b11e49d48886916b174444393a9261d228e00e9382913f0b24112489d83a605b244dc71111330d3c185489582ee04e2449c4751123115c24a8422911b276c3f6487d804e21f2444c467006a01da443c5d1256921f625d84368fbf1bdc366c80d0c99076e3a485230f7616e43d241a983b606a2101c739040511f6366847c8dcf1f7c37342138966084a0d5c6c503551f7602788d485b71f8c16d476b8fc61daa1d5c3ab00c91dce3f08772834f076c0d347c58fba1f123e3c7dd0f8d1dbe3f0876e8f5b1f7c3d6411983be04620bac1dd02e905c60ee81708f5f1f7c3d747b38fbe1eca3d5c7df0f551bde3f186f690f323cc45a485591e62152006c8910019210e4488842905b2244416484191ce2102415c8e710552046473881090bf24244634859921221f241fc91d11c120c648e88da904f24744444821926a231240ec8fb107d203e493880e8c9b23bc326481991da1932405c8eb0c992026474864c87fb226c1fe47fd91320ff2006c7fd00191fb63f6800c8feb1fac03387e50dd1070e0ec81c2838b07640e2411b83be046a0e3c1d9038d0fc63f383f08fe31fa4a09453583ce14d2324c1df0c911c8e3f187228fb300fc97447d780ce27d20e7c1e1039d1f564019390824f079c093412183ce0482092c1e70249048e0f381228363078c0d841d583c207520e8c1e103a11bfe3f586fe8efb1fa43be47d38fca1f623bdc7e90ef51de63f487788eef1fa43bb47758fd21dd20e9c1e103a51f463f287d68f931f943ea47b98fca1f4a3b6c7e50fa11d7e3f387b884af025c12b472187821c823a3c09f0f911d060278ed88e6f19f44134719806227c2378c3fd0c9a202444e459391260ff22c8c3fd113e2272278c67b09c600ec22a44eb812a047c06a44458a420b4624a936a801315742e782d1000e002416ec47905af4ea429142d18aba173c168800b26c50b462ae85cf25e507de278865309d50566168840305ad044e044859281c706d45a240c9805a0322027c6a1009e3c0433a8444809f1a84033804f01c61c2c33840f581360562071c04f00ce1fa43f286610caa044a027c2dd01c6013c378866503ee1954273866101ea3da47978719093a1c4c2c8830b069e163472a88c90aca319c1068a308e33013c07a871901c61bc433281f70caa139c3a081ab0caa196c2f486610b0a3cbc7a18737150a3a0a3a0c6610caa161433281f709ce026c15f93d71e5e1cdc24e89328e33013c0fb80f51ebd1bc676a80f58d5603d234cc70f0ce1149e29384248c5300f452c460f8fd21f9405f8d5b0d263452300c02725e517fe3c688791181095e3508256835721bc25c8e12809f06ac02745918e26019c330865b0caa17b4298858d007a0d3c11482670021159e01384c126c508763fa800c809f1a8403386710b2217fc027809f0cc219542c2877f03ee1994383860104e60afc2778567043a278a2b3c77f0ace18a426087188c03027c0fb80670cca196c32a83010bd61f24277841b857e00e4114404f8cc219542c281f700ce106c33284e70c02278c01e834f045205b415f804e8c03196c32a877f0bce1f9454f84b91e561db43de8d688bff198432a858501c6106420a8ec51da20b8c3de8567145a1d9c12383f91d99164633086550b0a07dc7a38f5b13fe159c3b38a931ead159e3bf87e90fce1f9432d86551ade35c43c085eb1ac9158e410884908bd038e07180670e1a03ea1b4c0bf0fd61f9c1b4445f8fce1f94418436999ce1e0c6ab40e381c606ae03381a58e2603ee350867081c71a84033867103ee1fa43f2865b0caa03d438385eb035603d40d281f703fe1064203836905aa038c04d827081c707fc0fb84070832069407a836905aa0a7c32a865b0bd600b4330858504c2117c24984b301f203ec2b18f690e6e038c98988b08ac7069407a86550cb617ac03386710e0e19842c285911129117e32a865b0bd619842c281f71506225497189e286d3195432d85eb0cc216140fb87e50836) (q (ReplayFast.packedGroup 6 0x19cc1b48ea081731c1c10182fd10061f9c3f5866f0d76125435e80cf00ce128c2588f251e9637c404384751172204c2218ecd14b602e402084530eaa0c5205cc0671be209d424a8467083e36f400980bb017206740858e230076089450f813c88870a9c1c7c4431dd90bfe3de8f6485fb1c343f387eb0cde1aec067806705fe296c02086610caa105438982fd069e16242298467083e3a4c09d42ff8fce1fac33786bb019e0e3c38882ff00d2033c3f2865b0caa128c2f38c7f0bae13fe3f487e5190a02fc20c841509fd0bfe3f487e5071e321405f80cf0832105417f84ff1e9d0bfe388838f0fce1fac33786bb09460bfa27fc6950d262efc4ff8c6485ff1f9432d86550e0e1c4c2f38c7f115e1fa43f28c8500ca1c6c3b38c411ea60bfc441438f8e220e3a25bc6731d890e3e383883904061c3438387bd071d12d6626878318f9117e531814716b1046e20c8415081e101c705811b23d10eae77a87bd1de10da63238ee4862b0d3c33086550e26162216dc10b1305080e50581df9e8e06ae0d5867307f23d5a0d5ca8d1e8d046e15582a71c0d033e158866514161954273804f00ce1fac3f487e70832103c0678f1d1df23b74790811b1bc202140d586bd04ea0a740ef82a11d7a0a9c016825910da4b04103868f0d1632020efcef91e3a19943308daf08da116c2cd41b985f607f20d5c2b1019e282c7908f1d0cca195427381ab151e166a0d5c2b1019e06ac3588f1d083e289441941ab8562013c067866f1dba046c6f0808514163c8478e8ef90cca195427380670fd61fa43f387e50cc21b0c13a842308ae11b40d58a831d7a0a9c016861d04b22a4443692d5258210d410585530e7e1d6c79541ab8fd61f9c361940510ee20ca08dca0b0562013c0678f211dba3be4332865509ce1fac3f3866109621aec211869d08da3cbc98d8e1303560aac2cf40cf9416046c7a3804f0cca195415884e700ce033c70f886f06d2077c54181b90c39077e50582b110de013c77486650caa139c18a8f5f12360eac0dc40cf819e003c505811b1e8e3c140278ee90cca195415884e70fd21f9c3ed865b081e036c96e81b10406011416d84ff00e201cc54687710ff622047af88010f6217b422f8af119f633f453889b1096e12d430385a303bd13fe77480670fd61fa432d865515063b243fd888110021ec42f688d319f1127624a86c285b70ac40278a0b00ce0b6c7648a83075708f454642db9dd21fac3f4865b0caa1fec44088010f6217b467c8cfb0d26334a101ca0b0236003c0278f471e0a199432a82b109ce019c3308419082a101c2368dbb024e116c08281d1040609341a7822884073d1c77480670fd608947648a7b0ff622045f987b110cd033e505811b1e8e3c140278ee90cca195415884e70fd6198400883ab005e033c01b803908da36ec2fa82031d9229ec1fb88f708b60a8c5f984b527920b6c220c80d12890eae5058f470cca195415884e7009e387c4378369006606e446c88250c390da670f8f471e0a1994330841908da36ec092842308b612c44dc810b1bd90c56033869d0aae217208dc2b11416046c517880309721d04158804f1416196c32a840f080e3994171849d0bda0e6c2ea838b18990b8e033869d0aae213a08dc6650cc2282c32a82b109ce0eac2cd846d009e019c3f587e70832103c27f811b0d3a1aec35e84b1053a19c438787090b0a0c543ee82a705c60a8611e8a82823713fc3328a0b0caa0ac4273804f02363bd477287e90fca0da405f86871ab5046e3328a0b0caa0ac427384ff0cc20eac2cd846d008a013c15082ab088201c4039860502360da620784070d920e6c1b44441854e1f5403387eb0cb61954541812f1daa19cc3778ecd0d921e0422385e71a99046e3f487e5017e356c4e78a970a06046c1b585a3103e11040ba4605854e0aac02287e50832103c5528e2b1daa1b2498d823d1bee0a747588279186913fe3328a0b0caa0ac427387eb0fd231ac636868709fd167e3f38c6f0fca31c420784070f060e6c62544ff8fd2199450586550562139c63687e718de013c03384fe87570ac43328a0b0caa139c02780670fd21f9c22b8a9909720eac46c8c6f18da13fe772891b1ea61a742ab860487572a6425c86651416195415884e7009e019c3ea8a931dca04bc1558e1b007208941d580bf153e2a9a1d5c7e90fca13fc364876b1ab6242c2cf887908c201141d54aa79ea602fc3de848d1e9d2a963f58419081e3bd46e282ab054e38ac76a931b047a37dc14e8eb104f230ca54fc7e90fd6355402780670fce198432a869d0d761af42ab867109621c3c38494050b0a325c6a2871b0e763d8254ccf011527199450586550562139c5474a9190061fac3f487e519021b1c6424a8f8fd61fa4344868d1902200c6aa4a878d3a155a542c69f02ab02640aa4a83806608922cdc7eb0fca166c4018c610d8e3192540c08504b129f60108a4894f736ec7a382331d9129be5378db7045e368a537c22d046a3b12505c0670fd61f9434d86ea8c9b1a6c37443fb8d3e123a1b9c3730ef5077e0ef864d1032282c220811b07f605d2535c00f0246048417a807a94cf06c41de813a94bb027400848158e22205252dc0410451295e0ac82d300820ba41134a5187d2074a527c465084929264f38432948f0c241838381065a4b1a522c2eb024d) (ReplayFast.packedGroup 6 0x19413d801081e3024c032829f0fd61f9c969935504b203c410140b9856212cc2d88a2e80d319cc1c785d70d420ac408680690172013c32380670832105433887011eca04bc29b83608baf175c1c74069809e01a432d86550bd1167e106875c891b024c986438f821a0e3c03393ae878f12cc458438f821a019420c8407071d046e0328419080e046c1c7c69b091a0b3a10bc65b0caa14942f3411b8e02085a086c2b10fce1f9432d86550b3e145c08d869d021a1c0c1e3410d821a167c08d85f50d3a19cc1c745f581261a74032829f0fd61f9c3f286730d7a1aec13a849504b221cc981930f0b7217443ce87031cf50eae04983aa8237046c41b811b0832105420784070cea20d22cfc11b0b3e1e6a2d8c0670fd61f94326459f821a167c9c0869d00ca0a7c3f587e70fca1c0c50d86bb0f3e1e7413a825f092a16e4770930f0126259a2cfc69d00ce1a62086c11b05623cbc34e810d1065165e34d86708757259c23a411b823609443bf82b1147225d41d5859713821a1c2cf45978fd61fa43f388490f02340c3438d0687571dfc08d825112ea0ac451c8597017d0d862d88360818f1fac3f380c70d79098603280670fd61f9420c8407059e0b3434d84e30dd1046e08d80650756013c3508a1b04c2481c00887f505f90d861b0884914c1175e350884b00c916c63f587e90fce16c442487811a06341c34a8be48b631f9c4e0859f0d2a30643c18bde8b3f1fa43f3859b9af61e0c67d43ab8efe0ac43398eed0ac63ba41d580bf147225d42cbc6870fd21f946be88491a11158e34d80670a4f1c1c33843f980ce106420382d3059e00e4113412f80ca1fac3f386a1025e1af412f83f8825f1dfc158806500ce1fac3f3865b0caa1a8433886bd04be04bc29385e687f321243f387e50ac504be3f387e519a634a43c18d26823719cc33a83f90a2e225c08d84471d52191c776411b825e165c032829f012638dc08d43f98ce619d42cb877f0562196c32a85e70b36173c1fc8f3a8b371fac3f48d250d0e348a1fcc3f91d31165e15882fe8ac7336c3c08cd8825f1fa43f387e5025e1a1c69787831a6104be3f587e7017e1e0c695411b8562019414f87eb0fce04bc34380bf023634aa097c2b100ca0a7c3f487e70fca34bc698811b8f0204bc3de811b261d13fe032829f0fd61f9c049825904ba09d442482950d8512de1588f2b00ce1fac3f284b30c9a4caa24ec1b501d9110e7528ead11be3ac21b4c87504b90c5643d887085fb1064203803b00820b52086c0670aad02e603287eb0fce4ce4086406580ca1a7c05c821684270abc012820683bf00d422940658172019c07d806483571a84146809704dd04be04989068237125410940f184ea1272067c6e11015032e983887280cb033c05c80670ce21a7450587e90fca196c32a8419082a103c203806514b61d740658f471e3a3b947a78f531d8a04bc3de85b1066e28b497585e71e66173c63f40cb819e019c0328a5b0fd21f9405c875d0ce21a7407880cb1de23b441538acb1da23da432d86550832105422383f90bce0c5475640cb81e2033c033806514b602e4338869d0832105433980cb09fe1ef47b28ed507f23ac4123822f25ee1cf45d740cb80ca03c433987e900ce1f9405c875d019e296c338869d023606ac0658ecd07f22432065c03b054e3bb496e80ca83570eac3de88f481e3282c0d54065819e02e403386710d3a282c3f487e500ca01a43eb875b06a2154c19680f103be196c32a85e705fe1fa43f382fd26963d9217ec2fd0832105479d8ec11dc20fe49568e99062b091c1178a3485fb0cb43f487e70b9e0bf471a8e51257a1cc427f8c7d05f61e0c62642fd8256148c46792c10cea0bf44ed8a551d990bf63f587e90d1e165a0efc67301e33c747728f531e663924762812f0b9e04ac01487fe80cb282c0ef832d019e02e403386710d3a0bfc07883150ce60bf40328f53122a2a449818924862b1fa43f38443062a4d2c7a5431585fe1fa43f283151eca1ef405f86870d122a4469892071ab50c5633a87e90fce1f9432d86550e62111c1fc82fb0bce3a6475885cf0f7a27043438d7c85ff221478e40f1801e0cb406780b900ce19c434e831509662a4425e845108ce0194221836901e21a1c358841f017e289417f4369801e3d2c7a98e1b0f7a025406540658ce61c5c7a78f530f7a019218ac07f065a033c05c80670ce21a743f587e7062a1254361827506d219cc05d82fd1ea62454487930325a611e4424825a86d3033c24c800f065a02e403386710d3a282c3f487e70cca196c32a844301e23d2c7a98731088e0fe438e82fb0bce4b74276856281e31fac3f386c300fe19d425b8eed1eca3aa43de82990dde0da4078890f25a6233225bc6750fd21f9c39883f9143e22cc758431580fe003c23a88bb13fa0bf418a84439ec22b047a74315883210542078407062a19d41b487bd108d0da605f86870e890c567a58f530f7a1fcc25880ca85fb19cc7a78f530f7a019438b87448173033c03387eb0fce198432a8419082a103c33786bb0d7a02e40208a5b044a12c417e829d280a08f43868713069e16247498453083e04ea17ec0cf0fce1fac33786bb0946019c05c8041044a1af450586650caa106420a8289049e119c22881af09d9080e0498474817302e425b80b904060bf415380bb8cee))) (q (ReplayFast.packedGroup 6 0x160c0b546ef80821152142c6a1050a102c0fe83bf0ddd204e04f848e9007173c29148018eba1d942d4877c8fff1a0c52d42dd8b9e0b723edc09b057e00e4353867d0fb603d23fdc55d11791fd62f289968fe709cc1da826e8fd70acc17b82f3044a003c13747e98d4e19f437947e78a2a0be40d58122887b169c21e47e5897a11e23eec28d01a9128625084650a6d1f6e112826f07b61f661b787b083ab09cc3d8826e82c30f940b0863d03a91f5e0fb804107ca19040fb84ed03aa1a0c283816108a51f5625e86b188f24f7407641cf8d4e0b0433e87d5039e1a9c160867d0faa1ac41f281d28fab190432186f281e71ab407947b185de0ed420e479d8baa1e323cdc51108d91d5601c87548ee3079c0f280330ee109ee0f081e504f51dc611e80748ed7079c0f087548eb7078c0f2922e8eaf0e642f54755857e03f2307c67f0c1d1d1646b851e8e8307840f292d5258210dc4ed8149029a27ba39fc1e303ca04e239bc3bf0d660fc421347258a121b6c17686fe8e3b1a0c228471b8cd61bbe36086bd0a1a1bfa358c2c10cfa09cc00782288d2718f4a17469182a610dc41688aa8cd318e429b46658bca1242330c7110611196e3fc82088cab16a43bd464d8afa1c2c296464786fa1df230ec63b0c39187e082863d02c20f940e8461d87ce1d5c3e443fb89460fea2dac5a70b6a05aa18ec707063a0c12307c03f0b061152302c63d039d17d638493ea8bc312c421145d780464dcca0b80ed118a054a027c04f145116c602789088b3f013c2f0443d809e10f219cc04f0671158e02793d08a6f013c334441d809e1072293c6ff05da0a0c1374525809e09bc112822905060dbc20e44ff804e10ca25bc5b90966124a238c2a718a9111e42a888a85c70b8c5cd4443830e2bda217cc5318aa1e04626441989ae124a20acab7028a27aa1fac09107e9103e57f8b81030a3372203caad1676062c59b43f98a4a17a21fbc0df01ba0eaa1fac56111790fbe219889104050e3e1c5825c86cb17549b243618aca0cdc06442ff96462f3c0a38a1485fb115c21942e399fa061458842b18baa0e2c529427b869e059206ac09701a909862e88520842f01041134173a66e14820afc08b01d5046e3de8a40822b02240119374821b25f407640f78f022dba079c09f04e102ee04f827281732fcc5fc86c9176101a622b84bb004e4bc428c40678082114a032c0911181013e15882ff009e03cc05c80bb0ac63bb2027c04f017201a43f587e9083210543238737048e1a4434686891839013e02780670172138c70d80f31dca1cdc76280250c8e106420a82471d42023434d84b300ca0a7c3f587e707de1af424a8be3071e22ec960820714de00d41fa40f381721a6c02780670966019414f87eb0fce0fbc08a86bc81e3024c71b82028173019402782fd00ce19941588655017213b205fc22f040d019e034845700ca019c2d882fd08a1013e07b8f01009e0b8c788404f81ee3c0407880f30b623c1402780690fd61fa4339868d0d123c2405f8d5502361ef425b40f781e203cc2d8806908ae0ac407b8a2f085612e422d8dbb084612c408686b1151a04be11e81f8821b019420c8407009e03cc2d882d3007201a422b80670fd61f9c3308655081e1af4338829d047a0fe403d83650eaa057c2c640f780ca0a7c3f587e701ee043435e86bb022b09d424a83aa821b01a422b810d0d62108a086c69d0cde03dc04980f101e616c40348065053e019c3f587e90fce1f943618495075611d445d88b70962045413c810d03f208f4106875d025e3d1c13d8f52825f115c22d860f1b8a36ec3de8dc0822b01a422b8de9022a116c1fb8dd5047a364a08ac6751bd1043634e866f0b6201a422b8065053e019c3f487e51d42110c2cf83f681ef03c407985b1009e01a422b8065053e3b9421184b1092a376c0438ee90d1213ea079c2b10cca195427384e90d3628aa078c04f00ca106420382cf059a274c2d840b981ee0042034c7e90fce02e4034866f269501a615880691e3a03c477280930172111c7998065053e019c3f587e714361aec2ab8275092a3d4c12c85cf274d03c605c8067018f1a8429340b980d201943f587e71e96043405c86a10e4902e60348f4b021a0ac478e87eb0fce10642078ee501720984078869b0b62138c1f780c70d7a12cc70d84951bd20a741b0851881e3098403482b11e3a3b94086807f001e019414f80670cb6106420784071e8e0b4c04a80f701e639cc0d88de908aa11442a984671b6e004c078812f116a3ccc3ec8e49003a04a400681c111864b4c12e84ff070204547a9412f80d239cc1588f1d0fd61f9c3f2840f080e125423884270d761a747a9839b042e099436389c081e301a408680951bd20ac478e8ee50fd61f9c0b98361025d02e60348ee51e96043400782b11e3a019420c8415081e101c78080b901e2229429b85b105a60b3c079842f0866154c0158a59145914de15880650cca195407b84e8821b0ac40348f1d00ca0a7c3f587e7021a013c05c8ee50a6e1a6c1f786bd092a12c413a82031bd24c145404537809e106420382d30c3e0b3a086c10d04a202ea1c7c2b108ea3c721b0c06900ca0a7c03387eb0fd21f9c3f288bb118622dc9c48a8104ea1af40fc866f0d361a741068f471ea61d7413dc8df1e9d04be10184950d761a744928f52821b) (q (ReplayFast.packedGroup 6 0x12f415583aa81ef03dc3c28783173903de07b8b66836f0a7c0f381e10966040c0708dfc833f1d9c7384171836e140c17286f107fa067c1f988050c9206d40b841b785ca06ec0db83fd100a05c23a6c1e116ce078c1ec83d104ca1d3465343c983c2078c1e483cd16ae1d3413248198cc6104c3bd474d8cc6104c3a6877a8ad3206441f856894ab07840f1819103161e1455f49f983c2078c5b5818715e9110e0f081e3088527960f081e303ca27940c389f894a72c3c0c28b98947306143038b9a940b07840f181e5140a06144f641c7828a0d7c49581c6946b07840f187870f060b8a40dc1e103c61e04221c44316d9103e0f081e31036103a517c6570cce026c04f84ec94571a8c33e93ae945312940aa8491115e158c2114a25941200b44558432925f12e4212842708ae12549f4892e91d7022c4754a1f857e08920a8c12902a11b3e15586ce90271ab4409454d86f21cac3be45478a8e153429b4a1b8946124250cc6a7058609ca505c08f00192826016800c93ff008421b48bd812222f2358c4bd055e1ac241ec3c305ce0a72086c10d04b9086e10d85d3107927ae248850509251e8e34e87030f6a1e8a284c6d30a121bfa4edc299277612c435f89d38e6e1b020efc46703bd272e00d84bd15151f664618478890b0f6c0fe87d903f50d9604884b906ca4afa0b9c6a5092503e61fd86330921029e01d80fe8017197432b80a70a2e17a424280a70b7203e425989cb0a6611ec00580070846115c2198173114d272e99d80f89383158408d49b7860219c2242c0f908f601fc24289b70106398a4dbc1e703c6034c6ee448581f211ec24288af136e26e64dc80810112373a4dccdc7010637f24dbc1e703c601fc069464b8cea38c21d3c7cb074d03e603f80f90c951bb633e82c10dd903e60f381e300fe1ab423f86a512fa034c07c497d83ce078420b8405020603fc01c82ce81f303e46ec808b1b8d25d60f081e519762e440a28a9c923707840f28cbf172a051455047dd82ca05a401f8584851f00dc07f40f9810a020470440b983ce078499240a792360a3c3ee86630cae104c0f381e10cce105c0f2807f0172373c0408dfd12be1d544b380f9049a11b4731897d014e11ec07f803712ea3afc6d88f310b0e39041198bef132f28640a38b2692eb105c209824d0cce1bfc32b84050bca1f447388e5b1cea366c119897492fb39c422d8d9a814f079c0f180a7136e029457d42fd9b62116c79840f98fba02e448d8dcf010206bc6fe40b992361f7414786570826079c0f0840d0cce105c20281e5000e01fc04480831b8e284c4af87550bca37746eb89671bd61f4437f897d096602e407e829f01f22634115820710ca01dc9bf82fc931b079c0f2807481f3020c6eb8ddd1bce198c20981e103c6199c20b8d91049a11b4119845b158e060c59340b99bae37746f386630826199c20b802f01f23644126846d0466116c05c497d9bae37746f386630826079c0f08667082e03fc0178d91049a11b4119845b12eb2fe45f586c717e5259e0f381e105861374081495f83ce078401d84d701fd251622b80769237131414747dd851e079c0f187dd011e02149d28dce8fbb1f7414740d183ce078c06847dd9cbe020c6ec84c583ce078c9d2428f851e13143ee8093011a38223eecedb01163842262c28f03ce1f747088081098a377a3eec28f010e02346e381e7098b12c43ee428f851e079c0f1807f01a62514262490f9236243a147c28f00fe00424a2c091010e373a262cddf0106399a239c1e103ca1312147c4950cae197403f85b9007200bc01d80370bda249414786ab04e209cc16184731cce020c1468dde88e7104c0f381e3082e001c04380911c5a373c72d8d9b1cc639d49d984b9048a395c239822d0e8222ea147c9250826079c0f081e3082e001c03f828f010e02447168dcf1cb6366c73180d12766097c1228e57020608b42598741117611ca147c92503ce078c03f8e6701060a3c6ef4925924a3b6c0478e66924b02440498e5e9237024c0428dde921f37640438eda908b069c0e18a09108924362098417049e00cc12347af87621eba485c2331d39242633186570d021a0c2c649078e0e0c1a054c7970fa1029e0f381e3014e02a44af437186e2089a1fcc37506da089a082c6090c620fe2081c103001e041229ac07500f6144c29a48f79d760cdc71e48f5804e12ec4f4458f80f601d42d385130a6d162e2c786510b1523662d385848bfb13f42fe881891a700c40b648cd804a006c7df41618e26058418593db07be074c2bb88cc82c31c4c1f2816103a6233631b8530850f04b414348c5894a108a460c5ad0b4a114a45cc2970522107219cc4d109c20ce429b846508a522ce30f8454877f0efc1f848af813a135c247433988720ce421186110849227e41b89cb0dfd225e1768725106e1c72445c0390cfa227a442c68127f5220e35284dd091d22062d4877490f3157c28f48778a26049243ac8a5086521be1f6864303a5219e35683e307b602ea1f3c63f07ce1f2219cc3390c7210942d2853690bb109c24884230b5a18cc30485070a6d213e35688130e8e114422a843d8c6210f2425c2890d81212631e8a50908f173c4c6483983fa0dd40fc4243848607ea38ec0410e3920de28886fe906b08f44124833807219f41648228904b07e41dd81fa903f) (ReplayFast.packedGroup 6 0x21544a393c70e721de4238411d833e3a0432b840d0cba10143e8883f0ed21d7c0d3811d037a10bc3c381a8837b39d432b841303ce07842068667082e10141558dfd0206192473384e70b9e283c0dbc70b0af1047673a8e7d0f7a04740d4c42f0f0a321a08ec1e103c639d473e87bd04a2104c0f3840d082e10140db82ab054e37f472d81030c9200e437b8e67124a08a407e82250b9e0cb404a8a0f1b9e1c4c29883090aa650143a4811d1379069e73c8e750cc6104c0d38e7d0ef21ef46be87171afd069e73c8e750e1a069c63f82a706160d4472d41a79cea069c15584b4834f078473a87c10f8636240eb81e5034e10bc5b38a7119fa0b6415387a9038e396c1a88ca6834f39d4372878318fa094c36488171aee1abc9d7419f84a23a04206865d082e101419d87690ebe06f40cf8787035239d416987bd01b6069a0d4c40d0cba0cec3b4875f037a3a040cf87870f06198c20981a90efa35ea0d4c6c5081a197419d87690ebe06f4740883f033e1e1c0f2878315460e141c48d8903ae0dac0d48d7705ca140c9cb853883530784206865d06761da43af81bd1d0220fc0cf87870f062e6c73c86db1aa239c406f8767034f069c73e419f9cf20944331841303521de40cf87850e2e35f20cfce7d033e361a0d4c70d082e10140d441bd86761da4206865d0ebe094420b8405037a342c36f870d03531b8c0d447bf8d364faa36fce790cc6104c3bc86de837b3a043b48e79081a19743af8663082606f473e877908e21e043df47df89ba05ca238c19f1a0d06f60f081e31d020cec3b4840d0cba1d7c41f82511b12075c20b840503ca1c340de86230f022bdc53b8b6d07b21b8c73a82d3059e11c406d93af06a2296c65582df075a071a371c69b20a506f619d883f04a2105c20281a701b606f4169869b275d1b7e38b8d088677195c20287c90cae10143e886df0dc64eba0d3c73904a20784740840d0cba105c20281e50ed21d7c0d383890f062a8c5cd862f038a214c42a8827128e4f1c36282cf03fe0d44662835f0675069e0f081e31cf22d9c5788cfd07b218bc30387a9038a21449e181a68f7f33f438b8cfa8ed31c1c738867506120c8472b46e583ce07846fe81030dee1b9463f46f79cea195c33382a70c92213472d46e583c239d40f38dfd020619ac32b86670f7a39f433f84e7013a286a2ddc417080a0b3433e82d28a730b9437b4471882e101436287bd059e1a0473e41bd83c22d9c20b840501b6037c06e8ce5189a1b9416941a9859e0d44185417f907e09447408413081a105c202870702fe396c0de84710c461e042dd8539035219c434f869b1cce39d416785cf054e1da462945399cb6094420b8405127e39d416782a70fbd06a633581e103c6396c41f82511d02195c3338417080a14e473a82cf054e1f0c3de8c4f167e314c56b8e7d0a061b1c33f8c4b09ce13bc06d809d0352124405786b9185114e633184130cf239c43bd85388b77078c7408413081a105c20285fb0b762bdc3b4c3f1141d14e633c8e7d0d8a20fc6c481d703ca14e453a8a730ed2171229cce5b107e094429c86c503c23a046c486630826075c20b84050cf619e473e877b0f7e275416680db14962dac68081c505ca140c48086f69497198c32b81d7081a168c39d85c519e6340c1f8858493ab313c4ea8c508a731a6c362883f1d023624331841303ae103420b8405053e06dc15285390dd637f427186790c92398c73e877b1cce002450783f11a0e340c4eac5a30b8924fe34d8e5b03ce078420b893f0fbe0a946fe81030a1219c249fc6d50ce11f7e62986b50d66275461444719b12198c20981e103ae078c0f28b6f15f229e431285fb08e21b1434d86710cf21dec68485a30b8a341436986d519da06dc62a45c585ca140c3ef44719cb6094420b84051cea0b3c23841bd82fe396c740883f0e0e09446c48413081a105c2028389070a1e1c3c28a63141e16ec2e785c51cce1a7c3388a6f1cea0b3c53082a703ca292c331841303ce075c33384170dfe320c0de8503127e3214394877b0ea20c12537c405081a104c20b8a0f0cc6195c0f381e30cf619e473185851cfa157458593a50946373c0588d3894c73a043c2878702fe396c3838413081a105c18483f10642395c7388247045e309a530ce5b04a2105c2028e75059e0a9c643417f9d0220fc3838a6107120e143c3817f1b12198c32b841303ae10343338417080a079450785bb0b9e1714733869f0ce21a0433e86831cfa1dec37f8e630b0a15746b68d7115420b94281893f8b4624fa530c7070826103420b840514c21a7c73385cf02fe283a530c6630cae104c2068417080a298450786710d0219f43418e7d1cea398c2c287bd0aba33da530c30b0ce214c41a7890894b70944209840d082e101434f869b1cce249473a85cf04b6283c436830b13fa14c419683510aa639f452cc7bd0e91277634f8099095212424eac27503ce078c06c8dcf016602bc576483f9d02079c206865d107e1bc43af870713aa0c224ebc69f14352756206865d1d02079c41f86f10ebe0c844dace57136719d4738483f9d02079c206865d1362275c3c189d50ebe2016383832306110fc618483f10a5d1bc637887850f0226d2378c9b30f0e2772324c09d03ce078414f810301fa137401c8e75054e396a16bc2d708ed0fce22d8e708377)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fe33184130ef6079c4d88503033e07845b381e3014e103c3d184b504ca18bc3a687390e021efc1ea868b0d122f7c669817f0cd61a7c3508579278e110429c457983c2078c05382650cae199c20b84050d921b1c6268ce5059e139c10684390ec905fe20787010f7e067c0f08b67014e078c57881830302079c4d881e514e21e8c33886810cfe1d3c3a88cf102d2276c0bf81471c7a38e47198e4b1b9612e40558a2487ab029c20b84051e8a1b24626859b0ce21a041ea82ce833f07840f180a7081e1e8c25a8265033e19d440c87010af216fc3df867119f2166e34f86a10b3516fe33384170e021efc37f419f83c2078c053840f0f4612d41328471033d166e7a88f451e323b8c36486c7056115e620b8667081e1c043df86ff19f2079453881e116ce104c340874f0ea2091c678816917be051c3458e46896b195c20287d10f921d2c34d848288e3078c0f2842f8e4e1ca409f419f8826198c171877b081e1c540f18af10c0e0ec43d98931283a24f40f08b670c5e362c053874d03ce26c40f28a710826075c33384170e724f1c74e86c50dfe33e4172868b0d9216445ef8c4d06be091c106819e881f198c209840d0cba10bc3af840f08e20b8c38b877d038f029c0e38cfa85c7029c0f081e305c511c62078673081a1974217875f014e11c452a8f5088e3103c206865d085e1d7c05386630826110c38b877d13f1103e206865d085e1d7c053865703c2078c2028f631e9219d47538471081e175440d8f2304ca1a7c25187d109161b5c35d44719ec6103432e875f014e195c0f081e3080a0e2c51a8eeb04ca1a84144826d0fa21b6435e440f9e9219d475384130cc61df42178f63081a19743af80a70cae079c0f081e30cce105c20281e515e229c44d88cfd19f60ec430386870b460dac3d98cf9126e1bfc3f7869b0ede276c39c8def0f9202bc0588265185e1adc207442f885e3d242178675102a3a9a1eac28907a910be33b8673102a3a721eac417080a09c4136809b05a90cee144826c838f07840f18a52833f029c0f081e3194e2d4c0c38ae482ff195c3338a1b09460274277848a823b026424841118d0219c207ac29f0205029e05387a31cf219cc73840a781ea029c72d40f5823a397c350817f023a397c35080f50cae10140cf87c90826079c333841703ca071c160867d0fd202ec136827309d20a2400782250222093a0e3c1e31bfa195c202819f0f9239f408e8e5f04ae373c74081e70cce39d43de81c711be23f4981833b1cce13b428c89cf01622c120e3c4b3097a06a63a38e66814f195c202819f0f92078408e8e5f1d02198c20981e7081a105c0d48dfd0136286473a81c709661d1c05380ff1cce173c01b803b141e1c4c2c68530838f047472f86a1013609c41448e571d02067c73e8a191cea09cc14f82571b9e071c46f88fd2606104c2068417080a021c23c84750b9e19dc24a8a0f134639e20d4c1ff0cae10140cf87c91cfa047472f82571b9e3a0433380db0676399c1ea84b5085e11c433d8e6309d212ec0d444b59cce036c0ff82571b9e1a8432b841303ce199c20b829f055e09b41398e750512003c33d8e57048e26347388e6309d208bc6cd84bb02162622238ce670b7e172406d8e7d1b12198c32b841303ce075c33381e5085e1b1433d877b1cc613a425d84710f0e312c6748a6d135a1b542d185c519cd11c636281e703ae079463889cf152e356c36a85a30b8a3562217ce6701b6195c3338417080a39d416a84ed0f7a12f463843d59d020cec7338405023a397c3508413081a105c1ea85cf141e1c4c33843d5823a397c35083d502ff0a7c0bf43d581b60cec7338025023a397c12b8dcf0102067c0ff8657080a1f2435084171366395c144826d05aa07f40fc822b040e2194981847908ee12cc24a89d30dd10cee08e81b71cbd067e371819e836f1a8404f8a1a833f047472f86a10cae101473a87d1033e029c51781b7038f286c73341b7823a397c3508e750cae10143e8819f014e28bc13882891cae199c23784e70cfe120c33b8e78814f078408e8e5f04ae373c74081e70e8e399c0d484bd097237f4731809b014d06a60f381e31392354c6728b030f0602bc0588d5118621ae469a419f880a078473a819f053e047472f86a11d02104c0f3840d082e07940d48dfd013603d41388e5b0512395c0e38e670b9e283c38581b701fe02e401b803b1b3609142988e2d1cc608b42a984b9143a2cac0a288b0836f195c33381b709cd071e08e8e5f0d42026c50d41a99d02195c20287d1033e047472f82571b9e1a840f3840d0cba105c06d82d50d02120c3af8e790de2042c6cd8771035107160f381e1170e272406e8c68837b008c545419f823a397c350817f84da0a244da411d8ed205fc74086630cae104c206865d080a1d7c73c811d1cfa1f243bc8e710ece166c6be411d8dc604720bfc40d0cba05fc3af819e82ff047434d8657080a05fc3e481a78cf2120a0cfc11d0cae10140cf81bd107d067e08e819f1d02195c20281a7037b1b8c3e441a98cee395a0d3c6c5034e39e46c48663082606a43be82d903c2075c0f281c707120e143c28aa91746361c31280dd037a07120e3c2d903c2075c0f28b6f14f2342c684862501ba0f540e287a9037b0dac49541a783c239e433184130f761e1c3118781085e2db41eb80dd038a) (q (ReplayFast.packedGroup 6 0x9fe283842284fb130415788b08233140c08c86fb0a7109962f8864f0bdd075e33e803d057608a20e3c00f02ee1c64302816483431a041ab8228833f1c341a9830683171c1c399417f87721e443af417185ee142208bd0c921b612e4867410f8cd6127c2118507091d03de1618102819f1c249e540a7814e079c0f081d703c6079420787150f4605fc07b81c70fc2067c08b8b6714e226c40c585a304ca18bc06783ad075206841d88c2f191a33f439686b919de337408785fc819f03dc0f0811716ce078c053840f0f46062c13283d902fe071c0f28a7106d6168c0f389b1033e1f8438a81d7019e30bc16f80af075e1ff43f788590ee619d413f40cf81ee045c0eb80a703c22d9c0f389b1033e0794538817f038e1f841b581e3081e1e8c0c5826507b2168c0b88cf90c5e1c5435a86b705c6337430387b309fa033a08bc19f02fe03dc0e387e1081e1e8c38a80a703ce07840eb81e30cce105c502818507460dac4bc818b04ca0f3408b83d504fa0b8c51a8a390f5e24c449e86ff283a164436282d90f8e2d243158725170d09f605380f703ae05fc0e3819f074628141b581e703c206144bc81e3081e1e8c0c58265079a045c1ea87e10d661ad45c0840701b202c416f8df50ffa0e2c42c827c822f1f8434382e50a06045a0cfc17f01ee071c3f0840f0f461c5405381e703c2075c0f181e515e225944f68ab90b460dac0c582650c5e067c1d083a5073e2b445888ae30d721ad43968aff07aa2c1c2fe868713e1067e0cf81e103c603dc55c80a7081e1e8c0c582650c5e2bc41e5817f038e07944f6836b0b46079c4b287e10e2a075c1af82df05ca0c4c56883d505c61adc3d68aff0dc213f4301880a86bf1f840eb8667082e0ebc2c987ef283a1dcc3e386870d8a0d7a0cfc1e103c6029c20787a301ee062c1328af115720f2c0bf81c703ca27b41b585a30fc21c540eb8667082e0e1c51a8707033e0c4c1d787ef0ee61a1c1afc6ff07a90c4e0f181e712ca2bc405382df05ca2b4435a83d4833f1a6c05380f703c62bc40f0840f0f46062c1328a3502fe071c20984170ce21efc33d867d06261a3c3438ac907aa067c1234313814e03dc0f18af103c2103c3d1818b04ca28d40bf81c70cc6195c2068f4d07e21cec2c28b088317195c202831281ef103c3d180a70cae07840f1840501ee062c3c3826506271f443e481cd8e021efa0c5c0a701ee062c0f081e503c606444ef817f157a168c0f38957081e1e8c38a81d7039a2acc27e8313157e3d4420981e103c6103420b84050cea1a1ca01819f15750c4e2fb87e1070624e449d885f11e2172c24b41cd83c207940f189df157a0dac2d18715039a1dcc343868d15760d7c55841cd83c6079c0f089571232247c370880d07062afc3598abb0d0e1c8a07bc17f081e1e8c38a80a703ce078c4f289f90b460dac07b895d039a0c4c57683630ee6246448f86e1101a1c8c57986b308860e0e2fc87aa86c7078c38a89f906262bb4343868d15e62bac1afc4a3083e1acc796872f0ba21c147a0431383c2078c557862503ce25744f2836b0b461f8420981d7081a105c20284fd0bee23c4490893b0ee61eac33a86870886500c0cf8af2839b07840f180f7155e18940f3895d014e27940bf89f90b461f840eb85d50b86073457684fd1016208424b41cd814e170c0f081e301ee2abc31281e712ba27940bf89f90b461f84207871503ae0c4c48c89210dc223c42818af30d661adc22181cd0f650c4e07b80a713ca05fc4fc836b0b46103c3d187150cae07840f184050ede1dcc39c86870f922bcc13286b3103503de05389e502fe27e41b585a30fc2079c0f081d7030e17ec4b880f708860c4c2ea85cd06be2d843598b690d0e140c366872286bf13f4058880b1042126a189c1e103ce25c420787a30e2a029c0f183130ee6247c406872316d21acc35a80d916c2101c0598df48627104c0f0840d082e101433a868728062da40cfc6b50e6e07f207bc1e103ce029c0c389710bf627940bf89f906d6168c3f0840f0f461c5432b81d703c6199c20b840507621ecc3738931126e24ec343941d0fde2da43b786ff0e721b143e4826501ee188c3e388f107ae13dc59f872516c505fe20787a30e2a029c0f081e302fe0c4c4f2819f030e17ec25a826508e2110c40d87ab126e20c42a88b650b3a14ea0cfc0a706261e8c38a81e103c6079425a8265085e07840f18aaf07b2189433184130886206c2fc819f0f550c4e3d18715014e198c20981e103c6062c0c884b504ca1e1c31183cd08e22afc1d287ad033f24c4a0e87c50e721dea0bfc66308261dec053817f033e0f543f18a05081e1e8c38a81e703c2075c0f18363030a0e8c4bc83c905ca12d4132835f146a1ca41898b5086bf07840f180a70f46061425a826507920e8c39c8a050e2a075c23882e314721ecc498893d283a16443e2835f0c4e2d5c3a98b8e86c7103c39c80a702fe067c1ea87e3140a1e8c20981e703c2078c2068417080a259455c84b505ca0f2c132862f08823d443e2867512862524a0186e106c60e841c18ad105123bca1b1c71503ae078c3d6859116220d8c3948ae2888307840f180a70f4612d41328ab90796281438a81d7070e28d43948ae306270d8c41d8b770625067e0cf840e87ab07840f18b0d030a2e5a0bfc40f02fe33e40cfc5bf1031) (ReplayFast.packedGroup 6 0x24c6386830a8c37186c0d8492b8e1a1c443dc4921807a0d3c110491f8e1a411a17cc2f902450a0614081f892331214184472f8b661dd21bcc7030e6a1cbc2d983790ef5240635f86bb07870f0c47ec6130ebd23d638285410a5917be2d285ee91e3116c53e48d58c1216943188536887b10f4212473391aa1cca3c4c5cf0f11238e44393a90b4510f6213843d0a5d23362e9873688930abc22448c9a0e611223dfc67f23b112de45588d7096d171634085c4867300ec19c4743825a1efa300c08d0c01187e33d861e8db7009c36d40bd8b4a02f2358c08d0d610a8601982a08943027425041d581360752345c6810d151a3601d87428c9319f43244623811a188a27bc6ab0d1903e634f80f8875f19fc27b43a3875e00e41d1427b807a09ea459c2a5215d224e01d8a5c90f300e42954869858219f4112485f8d52221215ac28905690d1e26a8a2683ab1a0401c82bf07460d1c0ea46bd89aa0d721aac4b3091506760ce813684e33a4c32c81b083ab0f3415f835503a905fe04f828904e21afc35e84a702fd21763da941490b31ed435e485389720fc23d9c02d0a3e4d6421a47178e061eca1e7c02b079d0d561aa82c5045117e62e784b90bf10f3e04883cf0e2d1c062ae811a82231c040884237811e08da428c5d324a9213630685ea907f2194109483b8f6a1aea418c5610a05209e3de8788902b158440a4821a68e07d240dc5d125fd20660da821a824b0bd409248178c761db240ac3370a451886310851e901b1ef41b4480b86424eea38dc29f071d0ad6335826f056a1c6a404c07b00ee0bd412347fd84ea1afa3fdc02501121fe499647b38f6a1cd2396c7b310e5175e0da85d68a47173c52c872d0a45112e00f844a8fdf17a405347e98d42120a3f1c28903f11f8604290088fb7024404490cc8fb319dc7f547c78cba17aa3e1c1b503351f0633b92968f7f17444bf85a28f674cf414347af855609723d6c09308f11eae9c487408f53173c04689ca8f23024c8bb478786e61cca3c2c86504110e3e047838e8f070e2c9a647818c761f423b7c089004606d43b7821c8ee70cb40b446d781161b5a39bc089004606d439b821c8edf4e4c0a942a18ee20a82250c36309ae1284457476b854e096447182068ed31c449ea47558d524d42173c71127ed0a8641a82a1047a04bc11381fb05ce0f8c1fc841c8ea70cdc10447518e6a1cbc1bc86548d331aa434c4113897a044a3a7c08f257200a49c2474d845e00943a546d7804a1b5a0cec19d0329044e15581128e971fe4109474589c2134429b47438afe138422a47418ba2235c46188870aa6115425992fe8b8b0acc2e246df810640222e2c2bd0b891b5e9c186de8d8f008c363461f89e2138c164883311161d0436b861e8e8313c427182c91066222c30f807108a11cde40e819a8e5b4cf448a472987c60b32393c493091e11ec38e843d06bd15c62b884528e4708cc10345a38122168a1efc09109761b543ec41d187be0742300c4bb0c01131e40493ab098d1c5e2af8886885b10b444347158056279c3324475a5e211d2372c1b50dc91c2e32081d08df712cc43446f781024252378c66526b2167203cc45700f11bbe040938281d34dcc074455b804e156c2194175942205d2376c4c1055e044a374c02b21d91b9e25984108dcb15940a946e18056130415581b50219042601680211f8101e608480788dbf21cc47546db855613043a146d9804e02249c146d785ea1a3a36ac0270d8d1b369b0851e8d8f02240064347868e08a235cc55f27be199235ac22f26651ace11789e28d5f157421a4691845601d2347c22504520dbc12744b58abe12d2292c02b0a491a361cc8270892f174404884968d170d4420d468986a21d82343c55f005610da334d183011e48f2292c55f26c216721f4c3e903a114762e8852511ae1472332c55f1191193e19f82288c930b04114462b8aba10da313c41d26ae198c2c346238126024484b46078aa60d7a302c35302d502f600785ab0b4e04e405e80768c070de43be45fd825617e62af802b26c517de1a882228beb0f8c02744b5805612d22f8c79307721d7a2f7c49313d619a22e6c3dd0451171620e83470b89172601985c58482089a2e1c75f0d8516fe0f281e3026d0a6e1f587d085270a6c149841c8b47174423b459d825621e22cdc351060d164e1a783068b234c0c97f4579854e02fa2a6c38b257114ee1cc82568923182430884908a7308bc28145258122269a281c029066e08244fd84c2896f10dc25b852289fb1744048931e89ef160c01f8452896b0244094888c894310f4249449b825600ac2af8a0b0e89125e1e7852088e71a842924471854e291a221c08d1125110604688f4821b022c086442f805a1d02208c02b0d21103e04c8a28880f00ec45943f181221fea10dc12d04350f5e23184a085cb2174247427f8a0a09fa08cc2e5023103e625180f887ab1a8c2fa433b8d420cea1e6c039143d0f2e2a8842484971c4c29842498496104412443c9804e23321d8c6a70dd90e9e35183a6875f1f6c41943a58d5219921d1c09b0ed50e8604d8754873f1c249f24387805a081a16fc6ad05bd068601e81a0870716bc2a6436b807e11ca1b1c09d12bd0d7e34186ee80cf1a0c03340bb8d5a02ea1abc71306150c4e389830885c70a240fe42df813e124216cc4a30931))) (q (ReplayFast.packedGroup 6 0x4e9420b840d01661d6c14e40b383ca198c32b81e10fba105c202827b059a29e40f381e301c238146eb80b308f6121c008934102c636840858963132a02dc4e140b384f6079c0f080b3090200449a081631b42268408589d9138d038653d81e50cc6195c0f087dd082e101413d82cd14f216e40dc8167002216142408489090e038470a8e091bfa4ad446792c113fa1d243dd8205054e387433d86f2840b079c0f2820b040a007c34840e18166378c6ec8dcf124e03769d892b48167079c0f081e301661e3c06e8c2b015e2b6206ec0dd01c22df20dcc417080a09ec1668a7903ce07840f1803f0062058c0dc8e091bb236944d0810b13b2258c4ca89c7016e11ec4e141b983ce22c47068dc71b2a2684519899504a609e44d781b91c0128ce0f28a7d1466016402b80c894fb078c1298279015e38040dc8aee9343079c0f18add134202bc61648b183ce07840f182a515ba2d1c4d08c2d01be02bc4588ddc94f709ec79e8eef1d9e38944938865267a16e495a8e7c94f3195c32e8a710bd129de22b88f694eb3adc4cfc99f26991dc63b88e8d0cea3bfa52aca551d7529ce74886751e3129c60f181e50a8604e2082c105084929be22d8ec289d34efc07542fd9c2a36c475f84290cc6195c20981e703c2078c33384171e620bf4236824d0466261c593810b01be378c5f593a509d129b60f381e103ca00c449b816700ea0cb42a9894492c3258479c4a5f845a395a47bc1e703ca23da4b5c96b1b2928fe25184229327297c6ca496b898236e24b0c6771d2d255e01881669213097c068457d9b7e15f46d840e583c2079451f40b383ce078448480b312ae02dc4b580e51321255e0f381e103c6256c0728956816707840f180b301be02c4556490992c202c4484496183ce078c4c980b712c129a62af85651e79298e3398e4694c319f42cb4a5f88b6386252eca6514be1cec5344a5b901e1fb252cc4e7059e040a52ac4bb1c09294e2098417049928fe1a98164842b1d6c10a49458826079c20b81e5045609344a280c8940b0a9477349f391d6267e96189268ee700b40f081e525aa4b0421b92b30aa61dca4ccc149029a27ca484c1e103c62b6c06e8ab491ef00c403b47ef9886266406f8b3c8ec709340fd46918d22365223ecebb1d7e174472d443f8826103420b8405133d085613a86570826079c0f081e3081a199c20b840503ca0a743f785e101a6003c04a8a1b140a1a7433885bb042a1d8c1228a47087e19fc33d843b02ce1bfc3e985150f6a28fc529899f0cc6104c3bd847d121231ac5d98c6d0d2a36d223ec413080a0d640f381e1097a11f479388f71891294e75186751e89291e331866708d928fe5238e00933f0aac15791e89213079c0f28a3f133e015c5d947638cc6199c9f3846c842b079c0f180d3012a286c34e8a050ce216ec03f800f0bc2115c331865708260784333841703ca119c03a84e9048e1a0433e82150ef61bfc49b85150f6a1d8c7718f191ce238647a28e470556294407147638cfa1a0432b866709d207843b18f1f1c3a3c0c7ac8e4b1cea3d5425d8767036a2e2a3b1c9090d02195c33384e90b761d8c52984c114a23bda529c68114a613fc76b8f071e160aac3b38c6c94a722949698a5312663b6a529c8a526aa4b4c23c85b9014e0e0412d86731dd51d8e32b866709d238447068e251bf2388452887670aca351a0e2c1e703c21d8c0e24a51897212f470640cb81960962525c67f0ce1286e32b865d0bda286a3f7c417081a12c414e42638cae197413187ee948f19dc7104a299452395a51cc4c1086d28d62098417048e2632514c1291c610a3e0f381e1051d1cde0948736944f08d41198e84944b374c33a8de6919b04ac4664a1f89ba0b3a50ec2a5070d286e053840d080a0e6a50ccebf1dbe3cd4720874f1cd528462dc8381014d281632b840d0cba101438887130bce0e6c05349f981fa040c01d84e687570a9c25c83aa93e305e42a58138919727b44658a4f0a6d27b62a4854f0a6d207e01f881e93cb1c3418349e385de09324efc02f14b927561f0839a937f1c1c4df49d38c7216224e7c66d042a0c1a0c5c5510315272e0bb824e93931a049d645f78d0217da4dec68106a226ca4dac2290066093a4d9c22705d208a2301c3b9073516a638692af128e16a4301459b8e1a166a4bfc03d12fd26b617a8126926f00c40b2466187261982428c93722d221449264937926e497c2ea916a926f17442e791749233026400845158cd61aea178c2f105390f8e1f183db126d0be628a82f891e71c1c19089188ddf009437744ab8956108a2cec8f30b3919962ce88fb0cc9056e0ad801086c308cc22d836090ab04b49c1479f854e081a2fac36d09ee17d49eb46358f6a1a743d1879f0c6a18242f4434386860c5c1834535806205dc29a43fd8c5a0ff442a81c2934f04dc09d861503612626383830892ff164c1a7866d044d1f0e04481290f851fae353867d0fd61baa4bcc97122ae45342e7914a92e34f8c2ea85d3237d1f5e0fb87d70c8229443ff4965918e157c8dd495f869208824aec2f703f12526389852e8bdf12442f7484b8d42212a326c64d0afa0d4c0cf813302d1251e38683510d021d924a1c8bb11bf22dc46f493f89660fea140c23905011c2e07e870b020124f62998742927715848e649398e260c1a49bc6a104e5) (q (ReplayFast.packedGroup 6 0x76c12980e11b22005c6cf42539bba005c74641db80be025c0089341007e36a2070c03f04f628d2064c1e103ca032419680e10cc6195c53887dc8193076c13d80c914e23afa064c1e503c203242a98167006e094c02281db04f629c417e40c984a6076c064822d14e21d6c74b433194e21612129c1db01c210a453882018cc6195c0f081e50b0a255c6d841db81c210a413d86630cae07840f285170b0a1f740b3832d0062076c72d8d9b1cfa15741fb80c883b707940f086630852195c07085170b0a059c01b80190fba0cb413d805f025a0cc40ed855d04023b3c04483670fda4b04225825286cf079c0f18013002a37cc9d98eaa83b70cc409681e503c2198c214865701c2145c2c28167006e006400787dd065a09ec02f8435114e22ac99b891326f60eb438886ab07324f5c0ed829f04163b3a198c1e503c2198c214865701c2145c2c281670062003c3ee832d04f6017c6d08dbf0aba273445388ab266e4dec03692b3277a370a070c05f03c2079439c83530e1a05a449b830b0aa60e641b388a7266e03846cd857d00da370a070c1e10c9a067c070875b06462582070c1e10c9a07941a981690aa6017c386830b07320d9c45393370752228442b83311156039401b8019001e067c18683ad1bfa0f440708dcf021601841fbc75b14bd03861e8805f03ce078c9d980d11cae09d407043d180be079c0f18013002a373c9d98e56875b079c0f1812d00da38a436a8013002a37d49d98eae875309ec72d8ebf00da3b4a1b3c6570cba017c0f0864d06a61c3418583990bd607940b4855301ca00dc00c827b08622474259874714a90c46959802d06210b3601687f9070d0ab625e881a80eb0b0c273405f80be029c0f081e500ea003c0b18164816700941e9407584f601d4059821500be029c1c085f301a237746eb8ddf1bb20f449718dc6854708bc6da41bf9d0a19d4761407583c2079403a803702ca017c053816385f616fa03ac0b30146243c1b3821500be029c1c08141082607840f18417080a01d40b18d951c02382413d801304f20b341228e0504b608b400f887310d62eac58e8ac3174a4e0c42b8625031e17ec15181f5075221120b1c07506ce02cc10a805f0282104c0f381e103c6103420b840504f60b34122816323d23694744822d0216262c4ac8969130626042fd83ad030e1894156884482c7105c1b3841300ea09ec1228405059a10fc059821503ce058c7428d9f054a042c0df898282c7079c0f081e304f2058c6d082a513222cd456680b107ed058e0f381630cea0a94761407586ce104c0f3841703ca00c403a827b048d10fe1b380b314e50f4625d82a5269a1dcc4364367816608540fe81f900be029c0f081e506ce0bec0b243678826105c01e933e816702cc007805f13ad0cf60df8a271d85094e77f8f4d0aba3cc2059c27b00be029c0f081e502ca0bec0088099094602cc1298417081a0a74053840507361aa424587550a121afa129c413082e1d8a059c05f014e1014206839b0d52128c24584b303c207940b2832d02ce154c072827b01660e04331865703ce23dc03a8457087216144a4854104a60cf453a8ed6867b251427f8ecf1d863b2c45389130985094e7028a6d1c1908160f381e51111070e75b8a6f1b4106fe116890a8167079c0f08417080a00dc04e81bf01fe137413d82ce80bf079c0f08417080a09ec53c805f006e02740df8a1f01fd017e538827b03c2079402f855302d2059c1a9803f01663afc767855d1d6d02ce0f281e100be154c0b38031007e05a41a9832d04f629e405984c50402070c777855d1dad0806712855d1c19070e00581e503c2154c0b38031007e00640b48353065a070c6df8df31cfa249c432801310a9070e2ae89271bba36a47318865002604b437740b3882e1014166800b03ce078c76f8e151b620a94493886125a609749d280b282c7042c13c89908167104c0f381e103c6103420b84051c2a284c50782a50216256c0c2896c80bf09ec53c85b90cc6195c0f081e501660cb40b487dd02ca24dc2c1819f00be3afc0b188a7266e06e6474873e82c73adc00c830d098a058c9228a391d8d017e13d8a7903ca198c32b81e101660cb43ee893702d2160c0b28019033e0c3426281630e1a0c2c1c0805f1b4a36a40dc8437248a25aa0dcc8a525a64d3202fc27b14f20794331865703c202cc19687dd126e05a42c1819f061a105c20282cd098a058c0f3866700be3b5c6ee82a5021606e4236899a8373079c20b8405059a07944a8841300ba09344c1405f84f629e40f286630cae0784059832d0fba24dc0b4858302ca00640cf830d098a058c02f8437123a130422d92451e89017e19681e50cc6195c0f087dd0e1a0c2c1c08a79082e101413d82cd02ca131400c87390016079c455937b0372042c02f845b1dc60a941c3805d12a106e645292d3269a376202fc8a520e6228419888ab0282079c0f180130216003402f806106ce080407380eb12b618b41e881810386111c19e41639c0a38246e38d951c1a004c4c9891d1142215c3ad8e0104f2038611681f4816709ec53c800b03c20794059835301ca1c3440f8937061600641c080e11c0a38249228e1d054e4b6a070c6630cce11b420b8405059a108c070847b0cf2058c21f8a051d8d058e0f381e10fdd03869d7847f084502ce53c81e703c6) (ReplayFast.packedGroup 6 0x105c37f83a10d56104c4c6805b048e0a2425186be80af128c1d2404b8096079c0f08049005e03f41618667082e1bfc1d086ab0826263402d82470aae05fc9e7404b840a01260f381e10742015c0df81e703c20e84024804b00760d8c07e80572616011c209840d082e101402e864b1459017600f833d053e017478c8de7010e004c1038865270604a4738405d80ba19d46e9405d80ba19d4748405d80260a7c00f820710ca011c04393830cea28a202bc417082609343f1404b8092079c0f083a1008e104c0f1840d082e10140258a4700ae38cc1268a2d08b608cc4c38ac700ba38c49d982891b9602bc5d3405d882e10142098047081a015c33a8a2c80af0124025805708b600840f381e10742104c20b824d0386017413187e31d3a0054738812900ea1fb4005818303122cc203ac1e703c24b042178207096603d202ec413082e09343f1833c80af01d4523804903ce07841d08413082e093402e84f700ae02cc144833c816707840f2899680af079c0f289bb14fe015c5f7405d808e198c32b858700ba1d64173407583ce07841d08413080a011c1ac805f8e220e64185405d87320d5a029c0471c5a159473e404b8092011c71c81e703c20e8475b802907324f5c73180a7053e04a4005804b10ca081c1198efe8097011c71c88a303e901260f381e1074236840258d9b07324f5c05380490b7217946d680531b52079c0f083a11b420a7c16192b31b72219425c859080b7195c0f381e10cce03fc03a80fc80a7011c6cc802903ce078401d80ff01fa12cc14f820b27c24bfa025c1db1b621aac32b865d1b3617a41cc80471b320d8c6d4855f03ce07841d08da10b7200a4139829f009203741054049808e36641968337126236fa023c0490096014c01280470166115c02f809b11ee3652024c04903ca0784029801902ce154c025802d004a011c6cd8d951b520a3c26b836b096636b445e8db080a7011c02f865703c219740f2805306a61934072870d103e05a449b830b1b62003c01b8da90aa6366c1cc812d1b2a17ac6e185d326c612cc4b584bb00b5014e02f80530732029c02e80b308ae017c0f081e5001e027c082816680bb012402f84f7008e36d433a82891b3d014e02380b308ae195c32e805311ee370c12980b308ae23dc02381e503c2059c01b8d95007e36a46df8d9b03ce092c10085d325ce15745c780df13a1014e331865700a600fc198405b82e636b2029c55303c207940b2832d0096011c059845703ce07940298209045601f43ad82a31b3d014e0238865267a01246cd8dc300da29c46d8404b84f60172024ca770165011e05981e703ca011402980490096011c0c2894e80a709ec029805b00bb02cc22b875b1d0a0f2c33b8eca80a70114059827b0826079c20b81e500a6014402a894f0eb6091202dc05b01920fdc02e40c981660dac064405d80b602cc02e80c987e6398a02ec05f1cd602cc22b81e103ca00fc1d7816702ca39f42a9832d04122194431933d12261d2402e85b9014e0e6474087bd0b9e39d41a38e6680bb06e4735405b808a02cc0f081e501920dac01f8165065a016c0c280e104c6060402c805d13dd098e0f381e303ca256402c89e0830b09ec529418181920dac02d81e103ca00fc0b2832d008a09ec20981e7082e060412689688303060402ec1830cb5016e059805f0cae079c0f081e30cba079402d805d129625340c3818512aa1d5c4a9425394e217aa0fac75b1d19032606480b30eb63a3422d8e9c81930114059827b0826078c20b81e503d208b412280c9001607d402c89e10312288a0fac00b03ce078c4ac818913150326059822d082e09ec209804503d20914070805f0cae079c0f081e30cba07d402c895912d24e0c0c28187130a03244c541f580be195c0f081e30cba07944f089ef270606140c38a17144603261cc85ed0d5a027c06440e183c2078c0f280e100b227840c089ee81c3079c0f081e312b206044b440c980be198c32b81e103ca216c4328209040e0cb414f826f04ea07d4186819f12721f72059c05f01921d6c05985bf0646057401f8e8d0cee3c1a059c41704f6104c05980450eb6091406481e703c2078c07080db003626e413182fd1bba3adc1298e8d021608b4030895912d2203c0c087ec85fb098c07080db137202cc00d875b04f6104c0f0840d082e10140f2836b007e059419682fd1426375c6e9812d045a005432d436794b6018217ec0e10166042c00981e103ca00fc0b2832d02ce154c1b5826300be036c4dc801b0eb609ec1b382fd1d7e04b410e83d3266e16e40ed83a885fb08b417e436783ca078401f81670aa60dac02f8e97025a0f4c2dc85d3014e0e6475742fd866a0822131c0b301c2006c3ad80c904f607840f28e5b1cc6373c1e88e57007e042c116816500c20cb4408878481c303241318e6301c237f2131c6630cae07840f28263006e03940b380e10661098e3ad80b3019209ec0f081e51c1a26e46e38e051c020dac01f8013003e08b470a816510aa0cb43c241db8732029a070c03f0a56017a059c0c90cc6195c0f081e5016636a401880e50662059a059c0c903b607940f0803f02ca0dac02f86570cba055c00885e904c6029c17d80b303fa0382059c05f007e004404d807f02ae07940f081670aa60dac13d8d9b1b6236846d68d95025a174405941db8eb6)))) (q (q (ReplayFast.packedGroup 6 0x414057405d80ea195c0238663008629c42c481e503ce222420981e10cce105c1d0868300820d7c127868f044e0b042768a2f0d5a01744db8172828f195c02386630b1207940f388890826105c2028359048a051c07ec33d1b6a367c1178da080eb195c0238663008629c42c481e503ce22242098417016603f412287f700e9051e05781e103ca0bfa082c105029a05248f54105815e07840f28a21028a2cba03ac413080a011c1ac8657082e1f4c1678199035201d410c81bf0d92041203ac66308261dec20286570fa602bc03a891b188a32f45e786c90d2a3d1203ac66308261dec20286570fa6078403a8b3d16ba2d6c364873b1eb101d633184130ef602bc0f2814700ea297450a86951e9906a605781e103ca06a422f89748333199c20b86fe820b02bc0f081e5020a06620dfc0af037e3b1a10cc0af03c2079448d814d029228320dfc3371eb106a605781e103ca25d40a68149140d041605781e103ca266207eca710166034638882e08167103420281be808729c406880af0096010c73580b307aa041407e8e62820b078c0f393a502fe0a24057802b0abe04144f4417f9b9e26e404280491cbd041673a84b3098237f4024809d12f902ce0218e6b015e012c06882890cae19742f48e67014e0f541cc8e75124a02cc731802b0abe28c2059c04301a2195c32e85e907aa029c1cc8e5f124a0e04057804b0512079c0f288891b3600740dc829f02fe396c1a887fe808702bc02580d10512011c331865703ce19740f28043016617a478980a707aa02441c083991dbe286434083510352161c44487ff043236c2059c0d1016603f633f87548167010c06886a907aa3cd4057804b0512011c20b84051df6221412f8ebf059e2864376838105fa3852021c0d103ce078c08293a500fa0f54021407d811e020c4dc80491bb1010e0688105082e1014059885f04be0b3c021836301f9010e06881050166217c057804b04d6011c33186670eaa19fc03e846d0086108c240801080fb1c343ad8289015e01f422b87151e06098c75b426b851202bc20b84050eaa19fc12f8ee7059e3acc76b80fd0dda382212fc6a9082e10140248399013e0b5413940b381a2041435480af0096029c1cc8755014e0e0414480af03ce078420b84050d0219fc167818504be02cc7598ed70abe27a437684b30206382212fc289015e079c0f28f451e06157c38a89e908ae116c2598db90926070e007807681670a24057874f1d6e1c5437081c301663812082c0af0096034432b81e703c2199c32e8417080a17a4053838107320f5406786810cfe0b3c2738103020a384476d8f1f0dc23bda10cc29f003a06e20d4c3510cc6104c4e489470f2e155c3be4105815e029c1c082890ba21cdc0238413081a105c20282d31c1238743a78e0506a21ffc3138a511c1a157c6a140d18e1a0a24057865703ce1034333840503ca29c4025817307020e6c48f80d1275e4f3c134826b051e13b408282071c2a38441e78e0d1112086427e82d1092d04167408e6b1cce04146fe40d1880a103453881730736247c32b865d0bd602bc02582890d0219fc0c282b51cd639d4731855f01a227a425984b903510346202840d07360e0432b865d0bd601fc4eb8331051e399c12f808701a2373a15ac185080a10341cd83810cae19742f580af0096079c0f182b50122020c1ab83ad274a0ea46ee43ad80fe1014206839b07020cc414789091bbd0ea6057855f03ce078c9d287471bea12cc2e9936286af104c0f381e3081a105c2028f13274a284a15ac185051202bc15a87ed043a003496a933711860d5c75f8f311e6a3d043768e1506d63c4c3a384b311e206bc6d8436b89721e821abc0af0d0e157c259806d0e8e3d7495f8f2c856b0d5c4968289015e3bec7878eff119a174c706878b0cea026c3d382b51d190d5e1449382868f128c34f86ba86630a24198820701223842198ce67011a37f217ec0a701fb079c0f08103013a03f423d8a4708450a8e057802b003a36a2147c65703ce078433389f88513078c0f38289274a0856258821485131d6c51280171d3a19cc0648ea6816700bc4c689df016509ee2b2850280fb079c0f2807d121a01da137c7bd1235086605781e703c200a400e82190742368210cc219015d03f60f381e1005e03f2052c0af0abe04ac0f381e3096611ec5008b09014a27420cccb47028a290a0c1c0af0046087440e8182816f02dc0cc421583ce078c06c80d3012e0852131c12900521d3c15387ed070220ba129c8230615060e0da81951422060a10cc01d00463652104ce110baa38a2103c0af04123c4c1038f40841302bc39b88cd0ba23cb2103c5d50e6d08162af83d28403027444141f58ac20f4a0e2c5b90bf906fe1cd817283734e0c96b41978d364f620c2c0af005200ac75b4183804606d40cb4181896627a20bfce5f054e39d20b9c0a70cae1f1a082c6570cba145c2e785e70389039646481c081c31a7c36040df8cae103432e84050bd6029c16f839a81bb14cc4c740af808e02bc72780c9864616fa05cc27904b102ce32b841303ce07843338417080a07941268889035e2962024c09b009102be0238a6280eb29940a38cbc80bb012420b840527ae0864173404b825604a4735404983ce0794024802f0172012c02e843b00ed01760f381e1009200bc07e82c30cce) (q (ReplayFast.packedGroup 6 0x2a0216bc613084d053e014814e85ab1aec14ec2f3053904de2a1825e818705dc09b80c30782269a168c02512de06d4925420b8052082c9ca815283ab0b4432183ed03aa0e8c3e942d18c860fb415ac6ab0d4e1f42154c4bd128611e2151c7bd07160a9c1b4416782ee059a120c38b06d108fe11f824102850a4e33a8677052645ec03f91830546109c2128a4f1282125425184ad0a163e9c8bb8145002a0aa415a91870b9e11dc461800d0256439c307870706461e1c18342b58d3a1c0c3da8a4b06f10aa600e801f21ce45742c0835e854719d433b855123050a4e8c1828f8e0a150412f428988120dd44d34273804a0a94086426fa14a46848d6914726ba469212fc25f0a5901a62138425092a01a2135d379070d002e00588f284bf002c21e4245801627b210cc00b1195085600585ee8413002c2fa4207801623520f3c00b0e4d079600585c483c7002c3a241e180160a4a0edc00b0a8d06fe005840e8353002c19c4199801622e20c4c00b0b1d061e0058484830b002c3d8418380160f5a0c0c00b109d05fe00582e482e7002c239404f8016013a0b1c00b0b610536005859e828f002c2b14145801614da0a1c00b0839046e0058105091e124c20f88d508990416231849f084503f6005803b013a113c46a849281ef002c26984d50a6e184c35d86c101bf0bcc41b40c98b9e0b5a059c353126102c604e87de815f0a444ae40a791f24b4c26082ab0d9e096437a87fc814b027407c405d811a12ec02dc02713ce13fa029c35311a5012e90b8673241d012634093ae808f1a7444240438946109a005c289015e011c33186570cba0794021805d0b1a012400585ed014e0e04125804b00a63c2c7318f0f1dee214477d80910ac2086c1e981431535014e05786570cba012400585ed0086198c023805d0b1a029c125804b0702286c14481e703c200ac53480531d0239f47338e6b0b9e002408d83d3096639d407b833080a7195c32e8049001617b40218663008e01742c680a7049602bc53481e103ca014c54d8b8f028a058c65c40538016017432b865d009217b40218663008e163420280a704960e041448207015e29a450d841303ce07840f181e504120e841ac8053082a2b9a029c00b00ba195c32e80490bda010c33180470b1a1014053824b07020a2410382091436026c02d802f03ce07841d0847d08260d640578a69009607940c48187020a2d54501897700b20cdc6df400b94e2010c0f181e7274a002c6f9805d1e1639f40248f670cc6011c32b858d051219742f58f3d01be02cc3a385d30149002e02e800b028e014c02e81e303ce4e940058ddd010602bc094828903824b4c064805d0092002c7878053081a19743af8f070d3e128c3608275046e3b5c42586771d19002e057805302520a240158565016202bc015812903c6079c9d280490086198c023865700ba1634005808f010637641d4824b1bc5014e0f181e7274a195c202804300921f24331804700ba1634057841303c23a047318dcf00a603f44dc80851cbe0e844b3835904de39d207ec04300ba398c02980af005601241448a71009602cc735800d013e1ab425b40b1911a01f622b8a3e809302c4021805d1cc602bc01581e303ce01249d2807d0cc6011c32b858d05121fd40258e6b020a087422b93370b3902c60f181e700924e9403e80430cc6011c32b805d0b1a0a24057812901621fd407e8f3d1e16157c0158181029302741fd40fd8086198c023865700ba163402480b10fea0274057812903c6079c9d2807d051203f4534802b029903f60218663008e195c02e858d009202c43fa809d03c6079c9d2807d015e3bec2b080fd028f06143b882a281fb3bec057812905120f4c2dc89d68163017402481e303ce4e9403e80fd028e02c40b980af02520a2436388d714e23bec2b0814882e702bc0118129051215940a6c93f13d102c605780fd036a04a40f181e700924e9403e80430cc6011c32b805d0b1a0a240f08f0b1be6060c5388a6912ee02c42518b7e828f02bc0f180490086198c023865700ba163414481e5013e1fd40a38f0b1dde3cf409c85330935051e0218663008e195c02e858d00921fd405780fd02520a240a38efb0ac21b1c46b814991de1cfa0a3c0430cc6011c32b805d0b1a012404f80af01fa06d4011812903c6079c9d2807d0512078420b84050aca27a44ec8b470b761da416940fd815e04a40f181e700924e9403e80430cc6011c32b805d0b1a0a247068e25005615943f6821d25aa4cdc3fa8e150a3e14cc05785650291012610a804880eb12ec28c404994e201f403a853300ba010c33180470cae163414480af03c219740f2804b0bd201247858efb1cc63bdc2b0851d0ba22a6c0a18b8e80fb01f40bf4049808602bc534802b0cae19742f480a70702012c14493830fda087443992d5266e03f428f80af00560a240f381e113d212cc43e8e150092040c4d58ede81fb147c78940758086198c023865700ba163403a80fd015e079c0f18147029a3c2c77d8e631dae3bdc6ee85610ba222d44e880b11611053649280af0096010c144802b14d21fb496a80af029300ac95b414780ea076a082c289015e00ac534888c81fb1c3c294407580ba010c33180470cae163432e82a880bb1d6c0f281e71112010c02386630cae104c20b8a710b120174122814701fa) (ReplayFast.packedGroup 6 0x16b6010802d1f55159e0da85668adf12442d684db028914a62b785288c270e2c30945578d52155a385c5d3050e24a441344d989b20512349c2f50e1512760448023093915c623285708c831a4ca17864108a90dc61bd8370885f10bc34744af895e10823bec4bd11791dce200824e8ee31eac11b4721857a050a09fc721027d1cc62ec814486e71cc439a85af06e51dbe33f80410e67166c1a8859d8b3a0c2a254c0410d060c9e0ef846704fe12a4228427f84fe24d20bdc32702f50b8604282e08c6b18d432546e580561b922a5c54b0e650b4604482d081d3004c0744763811a1f52120c08f04810e8601683a08553023415442a3811e0a8a07ec4d701f916a61a885a88eb700ec2954759825627023abc14112c91d4e094876e8e2b04ac38a46b982561ae227ec12d09f9125e09684968e471c8c0fe474f8d524f6205cc08701710ee62a883b88c3f00e430f46b1804a1ac2317c0290ea50f6631783d8844300e41104487807e121a3a3c08b12651d1601088e682cf00c40b3473f8126096239bc67b1351183615987ea83170c8c0c545f18c1a17c2346c67f0d19073e1d181ce8c771d8431d875c8e53024c54541258bc212c414c839d2776103ca05872280e3144c03881248e4f225c112472383f2109c21183bf0d861b0434d840e8e2f00f41a7816a866b008419a83868def023c3c846e188ae178236ec6ad02a91b1e00f87228d2b093c124836f0ffd048e1b7824680ef048c03b46918cee3e3a135c6772441032e04980ca831300b41354123828a16ac091812105ea0622178c7b705e11a2633b929e8ccf19dc7f746638cea3de2167c40b059d19868ce867524190d5e1ab866123ee157c90246618ac215948f8465d8a66192a255c4690955196e2dc92f48caf19dc942464f8cea4032179c2f30dfd193633a92568c970c8c38b46438cea44ca316d123225e12ec84945438a861c4c12f40a9807e0d4c38680b30cfe02a433842d1855e0b42313c6a90bca122a312c4a3278a28fa310c4a307f603e430741f5825607d22ebc0890bad184e24282ab11be21b2307c4270846141c122411f805e025408f870a8c0b0a944758025273d08960208683044913260108013270511ee3cf92c301750fa62b2833704f9070e26984c9048a11ec0c18426814f1304013807f0d3e28fc2518457014e21d206fc7b50846217406f86ba820305dc0e140ff81fe0fa408045f98aba4d8a2fac01511c117be4da82468bdb17ac24545e9845a08bc7e645e7845a08bc7f642d785ae1d7a1ecc3d90f891736329865f0b0d1716268803b08c6113a2dfc49526d116ee24f81448b6f130429245b1825617e2052c0a5013a076c26683fa8b3f1d843ae83e10f0116764d9822907f20fda2c8c31b0cc1163e2ba853f0289163622989d308a104de38781368b0b05dc49b433d8e3205dc262833d11b210920c2cb43007a0d3c18f818482ff02640bf457d806e4b7217fc4df05fd159e09585610c4225ca2b1c54f0275151e1cd83028a3f157428f45378646241a176c6a3074e1bcc176872889d30c7c38684e9063e323a284c3070a120c2228cc32313120c1c284c381065a267a282c1ad105113fe18f84f7861213a60c38306876b18c42f6421186fe04ea106c211041a0fac5a182bb02860ed41fb81fc842313dc274821103f113a627b83eb12562d0c27487d10f021ee43288689273a1df2274c20d07d613a427b84fe841b0fac5a1820d125613dc1848319028613fe17481f8841b0fac5a182bb02860c6427f820d060513fe5a182bb104a050a27bc3eb16860662274c3930732050c5a182ce89cf4dfc981844289bb02343f240e98102006c08580e90fd9117e388845e86830d0418b8302899f06cc2a9816c8833027420c44c58e1a0d0c019859b0d020d444de830b07ee08a2054c66f0cfe11543b2863f07c21b7405441d583aa21ba25bc12b0fd912a631c81628937003c30244898a6612543a144878b02134c227422185720882242c08b0f5d120625d84fe88bf0e64027c309009e0c2a10dc089036a157c10d43b98e0e1cd44c483b9027903ce4ee8a850c6612a451f827f084e16b45a0814481770a9c540404f86da02ec0798867009d085e3418216843f19ec22f821f08ca16040a2447f86f6093223ec4a3040111ee21184250a0a09120f5c5dd0f2a051428881ea88ef45a404c902688e700c4481445f807e1142225ca670271111e09680830026087210ac24b042a252221fc12b149905860b0864c887b0d3c3ff42eb85d621da1dcc3b90c3510c6206848a83cb00cc0f2442f87fe102c169441f87d61ee20dec4bd011a06f220ec53f084d105e35d883d0d7d105626a86a5020a19ec29f853d0236051400785750d79104e2d381448017002c4df42038406024c98e440f85ee20da206c63703a50dfe1bf85b71d2501ae0359288880b16dc1bf877887ef0ecc1ee8142830b07f40fd8303139e17340c243f38cfa193a1f6c3fb13ae051c51f43d78a7a05120bfc6a5094a05fa1e8c4b9054e12321d7c55d0acd0eb609683d28753020c37b43a189820abc274425d8f1a09743dd829f061d0de6283814486d319cc7dc43638c7a16121acc6751fb10d5e88091070aba440a19ec63d126e162a19cc675247d0cc633b924685ff133c0a242fd8962109a172c67521bd0b8613c8017270a))) (q (ReplayFast.packedGroup 6 0x180c30b86950c07181c38383da8b0300541ae441b8cea459a1aec01d03e9086610c858106b90f8e2e78a8a82e71a8401c82bf0136106c3f983e302e5114e545845307a506f609585cf037917fe01181f48b5f00cc1cd840108060f7412785f68b4f0d4402f43e78bfe1eb2102c02b0409033e06783e6876b082402f4387a5824b543e586a3005a4ccc1c3832d053e0e7c37d86f2819f033c35e40ffa2da461c8c085b121cd033e37b86d301fe18ec18980cf076a19d42d3406b8e1a0d0c1e583b90b5e04ec035815c87b715440c58323100a0f6c30187348e0b154417e83b88b4f145c189914922ae25e437180c722a2451c2d885a707a10ed602291870b9e0ed237bc3270da71b4c09186168da7453c091860c8d7b185c34ac60d229d18fe14786168c7718ec30b828f0c2118ee8a68633a29e0a3c306461b908e11e429988bb100e10922d3c381016643922cfc09b25c5152e386859f0615094e1c0825281ff0f9c07f861b22a9107e22b807a876b0f2c22b8fa722da04ec35c90e681ff181c07f851704ca0ed4189841f0c2d04069a085850e3201ec2d3836280f7040403d417b8e0e1544091818b0646152c0bd877a883f19d48c385cf0b9a031c8c091670f7a0024153916d064e09247d3822d176e107c60d40ff876a03fc30b407b8b0a1c6431e807a81ff181c1da80ff0c210ed6303831322ae0ed48a7860d0e0e18cc8a480090b2e4542319c3270245002625c80088c63048c09d81748c5716c48a443b58c0e45348a7860d01ff150447a81a301fe0ed230dc6752309181e3038a870c2f19d433b9182864f00d419346118cea45ea306c67322a5181e8a78673150e454a083c7bd020d0c9619281010199173638385968b0f08bc8154583812e4d02104c39904120c22239c22b08e50f9e8ae837d8cea4512077c02501dd0ad6160867d008212a41f382250c1a1a520b2c165109205aa14dc1250d36276a0d0c3510e1a1a040208217137a12a4024824f08120fe41be82b50609058e340875d0ec218ec14d81a10b9a161c0b1457f8e1a1cca229c4b30c0d0ef6195939d079601cc09f413b82ee4d042a88427112a04ec1de80c484ff19fc233803508a609fc2bf8162856b18ec15a40a98b0602a22d7c551064604ea17ac46705e904fe2a8813f084d11ae47d89cc86ff14cc3d9415b89820abc0c4413d92f623ec4464123831614dc19188050aa204ec09e83b7084e0dfc062815a82030404091847285eb0404239832502470bd40914325819a1c642c2858100f5061e18f818685170a2c1364313864a002c18943258f6245e2189d1770cea452a15ac75d07c21e5c15a89d4830f24e40c3831284870c94121437988d60de20e2c4b30389101604d9094818b186406281b087b710042d783db13ca241c20245af8802323c4028405880a1de42d7813a822f045c305927909764982305c4c1097a493a209c6310825182633a8f8a8bdb19d486d45df8c7e1db22eec02d26f24cca2c7c675230d15d6016845b271e1b1a2b6c2ab037108e611c81b889b31bdc91344d3804e18aa265c2790c090d7626f835c878b0f1430d44a19f823fa41178fb2859f0f74167839a890f1a9424584cb09b111a62888a3e883b1a7c48041e7883a079a16fc09907d9076e40982df0c66132c0ed44639026051c16f41eb8a7e07ac0a285bb0a61107629e84650841079e231810503ce134c20e4463889a19bc213842308c611a429843d78c220f5a027c713009d11a629e81ea889b15d42b6823b089a15d42b6823b0b1e109a0f3c10503d6122a0c0c6ad013e06040f3803504911136231842281ff1c143a88617134503f635481050076027420c84d7115e128407e863102aa121c4a080fe86f311a40a24127847614fc31383790845041e153844c81ff03fc0938a450806041a21cc33704150d562dc8354840f1a7c02184a3020a081c2458439147d16ee31886390915168635d86d30ce1107620e81448b1322bc3058418890f00fc26b8487093e113c2b981448aef1504325414d8e1e05140a685770a6104ce01a8467128204cc404450d8abe180226ac66d094f4dec9c4861c891f119c1e54415810241321d9c5d3025a0e2c0368a4111a21eec969871b0de50c1e18583b3060d0e3681c8673206907ae2ef87308237128c0f5811b09aa1a94247848b001e1af431885ed0c12010a11dc4a70b7507ae20a8042823713540f5800f00ae00fc1c685dd0bc61a94247823b028a046c527444d866e25bc4fd8748874f0cdc3a9423b8cf6197c286850b074e162422641eb89aa1a943a7887f09aa19ec22886bd0b4e1a942f181ea8473022c0479098823719ec26a86a5001e046a108c6752521077611c823b028505d61dc855103160c8c970821080b316840ee850100b205d23d8c67322ed199645288d10cc9082e0da82a504151ebe2ae887c87770e441dd826c89370e440a1424782ee126a10ac09f042903be046938280f705dc018810100f60bd407782470802074a3d5c1b508210ee619183b88c3b4d34476892687cf18741f384548f2b04ac16e4791804e130449184848f1f12ec0044787836616122cec59d060d01be1bd806f1d250fde1ba83f68b0f169c2c3469388061a4a3c2c08b054a4c5c3f641d1897a0aac2464103a632040c01b81d08baf04a415584850bae21b23c0c5330085) (q (ReplayFast.packedGroup 6 0x1842388519062e04cc1b48fb48b1f009442a818285b301840ff902f234e0b640098fad064e119c4a083250cfe14cc877856723590b6608d91a9004a04b42c7823305b23eb236bc061236a01841dc86638ce646e22fcc6732161177619b85650bb917a615284d7098204c424e447d894a05540e2811c872f12cc2dc85f880c30184354847c869b1c441a683970615018632d806089af21cc43282a7257223b4959406185c2018207ed37f267a11aa030c2f900c2135c32780fd0bd219d438890d50bca4ee22f4c279002e00b40968855141221cc33a80bb21b618fc92290de89af19d4860406180c219d41dc82cd8cee41da0c1c86510e6187203cc4a309561894213854f048a178c243406180c219d407e82f9059a04b409383b90c8d01860c180fd00c201e219cc677247901e609383ac80c30be419c8017005a0be409687ed101e0f5403c85e90dee135c0308fce80f300b409687ed26e619d491d86ed09820abc2c7910f149203ac115803100f10d561aa852080c3042c22d80608c7f235c455812d08d50ce600b812d1412235c455833908d711ac28f463b8cee48d2319c0a707d90b3600b82cc8c1300b4260892301750b3615281ef0599071e1a981c683df07bc36b45e7865a09f21d3c565074d0eb633a9230870f19e41c341bf86a6071c05941478aba0eb207ec14701fa0b840df458f81121d2a131c01f04c51626131801f0c11098e047863a837f098c0df814689af022431f86f6899719d486e444f9fa243142c7924284c7051c07e8262830719d482640fd8d5210642f1858909ae22bc01d80fd0306113a131c633028e046c13182f90bce1bec2658017002a198a37dc01f004a1822265c12d10aa2194439867509961e143cf90da8bcf098c0968147023618cc17c86750ded132e11685e709963de237bcfcd2182163c91d463385b2051a307c0170ded0be6041808f01124012178c2f90d7e0bc428a447d894a055408e85e30c1d118e25284631189051e0a38a8703b719dc33a9262828f18cc0a380170af1051e0a3847d0cee19d493192610946076c325447d8c66098c096847d013a19d482c921d21921bde13c86d688fb051c1f6867508fa498232dc09d0c41051e0a386770cea029493145798cea4162052c0a50c95132e13c80ba828f18cc131814705c3027c1f64147828e04b426582e1004a17d2170c2a7025a215417088650af2416231dc85510ca21cc3cf81ef2661051e0418089200d043e08781468c671aa4087856e8be700943c2456f8d52051a265d21d0c7e42f20a3c8c5094a05540a3811c821f0264462934f02aa043c2b742638eaa19b409386330cf617cc04e8099013e19d403f81ff20d64a2c91890d5002e09e413184cb13e644cc11684a1065a18ea2f9c1bf08be19d433f867b20d64a2c947923104f202ec153886d258225bc2f991328c8f19dc946463f81121d320dfc6a9037d18ee0e3830a8c67049c32645f58cea4322125c67524c1049e2f2824b1292169435484a30b76049a2c7c22d0bea20fa21cc67521a9101633b9292841304a421c41a5803a082407fc0f1003a0c4c31d840501fe06942c780090cea18fa0d2d157001218ca07fc405085218ec18986c501e200740ff8685034a19d421486c5230e03fc2e786470cb6459a379c087002e2a2a32dc06b0c2d0696362801d080a10a40ff8685062603c41e68979034a191c8a3914f00d61832323c3d1070202ca202c01d080a191c39c86750c0d194615782a88c8f05ec30b406b80d6048a2d9c5b3231219f48b1463fa2ba1a048c24633a2aa1a048a2462ba6061eb2303d16d0cfe4612301d15b0cfa45f215ec2bd22be1a0c8b740f18a1603c22d9c6810cf2457a078d14f0c1a007407891450d0205ea2a5c4b101bd142e30b84ed8aa2192a078c0f108971c1430b40f1803a03c4104d1510cf2453c0bd860c81e3112c8a483cd229a07fc00e866d06261b1425c868501e208241cc886501664dfc34390e481e30c4c8a783cd003a1b143069149097219b43359147054e18d41c080f1092a037a225c4050c2e007433f817a880b453c339870522a50f361e686750c650f3631f914e863b19cc8b042bd8cfa19ec8ac42238aba09f2104c05f065a08249968404834723d422581a283cb19dc2bb9170803b180c00e82230fd2185a0b1c70d06a20e0c0198229044e01240b182bd03ca09a418e83050c8e16a432887d087070d444f2854b07061094213850b0b6611b2111c01d0c06453c33987e922a506968ab914d21ca18ac8a841738e3a163431c865f09d9033e1278222803b00743038603019e0c4c0d281730cb60f348b9918d21d645fc85086d38b9e14321e6c6f30799196e01e834f0452089c4d9816506e2272a1e6d1572292453432d80090746454200ec327019e180c0d283cd00821b4c00e86f3818e185a15ac041056a192200ec6070c060c4c8aa8fa5212a43948a68979003a02340fa801302ba408a369c041087a0d3c1598165042e1af61b8824e834b069430143cd80820f3415f809b064e1a3c21e86928cb7455c8aa9149212a1e3c8a644eb896213aa23ac67521cd0f2e2a883cb084e115c24a84748897154c32d41ad89721b34299892e82f300f42bf40c587961544008813b084e142c236865902f227c422581ad01891a5601c92dc8193032444886b88c07) (ReplayFast.packedGroup 6 0x4e4c960845724620ed41cc805f001e02cc1969133266606d40a7822b146e106a0c6c2a503264dcc076818d031e12320c9c86d1176064c9a64191854a1ca419b819104710d2e0f28057056e079c25d87db005a1c441a58475075a0e6433a88050c8d0d2e388802d0fda4e0c33a92c103064a3c91883a70d560e6402f913306120cb41b6834b0ff64acc945829f01e60eec0a14475854a060c098930301da063c23c42b783ca0adc02b82d50cea00b423a444f8b8e16f42798599098d0ade0f28057056d0f7e33c93ca873f19dc94042b78e2219d415b83990cee0e3431a927a871b04b42e883de856f022409686750e221b5445586d9071a060c913923b08821ebc2a9855f247e443c1a9839e850719dc939419383261eb20f2c2830c9a079411d428385060adc02b844f012e0b542fa80cd0cea3e2c00f84758cee125c32e90dc889f0adc14184750c4617d425884990d3a04b43fb80df089e16242f6444fa18219cc227447580ae0a0c16a444d892e14cc213849509f90ed638883b48507009415b8057050612c42138533092e02241c6867508331fdc93c4283825a0224012885510ca1064258828288330094927822f017e1e1414f81ab24310a0e1418426871b04b4012800d11862154156838c856f0adc20c441b83fe08b42504419877208ee33b823a856f015c03c82b70c9e04b4012800d1186106420d82ad0fee19d483a441b804a215409687f7071a418a20cc02520aa125c299864b07b341743399058856f0adc1ebc4ed072719dc26542d58cea433a0dbc64b091206da15bc2d5025a015c03c8025001a230c1c982ad0c1e1bbc43287f7077219dc94c82b724850e4e0968392874b1c2433f93ca87271bbc3fb838d0cea49e21c6c7110e9a1fec0c1832d00be489a16ac12d0c1e00943778865077219dc9109263056f1acc02f429d8e0618d2141c533092d08ee33a928c83cf19d493741e58e2214dc1918a870f6a19fc1b941b78e2218d454387b510ba0e641c9829d0a2902c634e87a30f6a02c442e40f38d3a0e6414182b704d902c61c9839905a901e604880890dbd015e093805701e601e48a64061804a004c085845b04660d9a02bc1e500ae1a6404e86a90bca124c26d8419016227ac1d2870f03fe1a141eb85290475015e2b7806101e6015c0db41e581e6018430840578c22015c147838c80af1c3c2f2846f054a079429880570946154c22684770c4e12cc2c3818883cb1c3c2f282790cea0794298852f0aa61694304853f0946121c8c041e583ca128c0f341b780c203cc1ec85e5036e106a1ecc45f22c90c962ae87b281e703cc32d847507b20c9484a83d9064a1c448a785090646183223ac32507b2117c8a344738cea44721ecc3250772185a1c6c677213d0dfe33a921c86d304ac23a433781160094152856a866b022c2b643258a2e01e2178d0f70ce643ea16dd0b10ce642b2139c4c10f22133c139425589820abc54a855b065a1e1a129c663236906fe0418089200504863df91b481fb40bc0098fac80f3196c03c40bb802640ea05ad2e321e902ae1538253037101e62b78061024202ac8e590ab20661c4422f8089234a02d400980bb1f6601e48e640b580c2469438891cb01fa474405a83d5239902d637680b521e903f603091a50e2240cc1d390f5016a473415280610946189451f842708ae153c24385e306f23ecc119810b066902d61528089005a130426b857526fe04c47d9843701da154c0d9816681570184192845f05f21c44096812100c20cdc1c683d908e602ac81b82db0aba0dfa055c121066e0e3400980610e22117c17c83d908e603f41b4838d0026117c17c871100c202d405581bf07aa3eda055c84102620a94096802d0abe06d410580e7065a02ac1858381032906fe38893cb07da19e40df90f8816b0a940ff845f0e221aa44328873124e0cb4185838107aa09540ac80b5015a1d5425182f113390da68ef80791f7503f619b812d01fa0da21bfc4a3147e109c22b837e88e70a94260857508e602ec81d8f7109820a9401685e909ae403c9bf8131086e03b4029c5530366014a05dc4d709820a94016937f026210cc07580ad08f602ec34b886d116e1b3a239c4c1054a04b42ae83af02b61b6c3c881910d2e156a1ecc71100c21dfc81a801305b23ed48ea83d907aa47621ecc2a5085207fc39c855d041243dc188d34100f6040422b832d06210e3622f82f9005a21541b4c86510e61c4430e433788be0be403086a9205e469c1b491a9071a004c1dc8fad23560cdc1ec4461836a1b9a19bd1a7025a10a42ae83370986245448b937f10564dec4e686e52666115c23990ee866f1ce40ff832d066e0404877438d80c21aa48d38369235201841c683d987aa46b21c6c12d141218fa1b4c4c1055e15d47d684a3095628fc21384570a66091454a86f10b760cb438c90ee862f08cc7d942db87aa40ea16cc2a5025a00b426084d726fe04c436c84d3086e10cc07580ed0aaa01442808461115a50741ec86d1094e23fa090c45f00c207fc16c91cb215640cc8d991a5020a1c44012811b054a05648e68471062e04cc7d98249024208cc16d42d98dae0be403082d9064b42b41dc85f885b31c4403082d90b1e0c94022801302460e32192c11b00c207fc1b48fb7064e119c4a0867f064a14cc8ef856721f10da6012871103fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfc2df41ed8cee41ea0ecc67720b902ae3fc80aa80f701ec51e4083811e020c82441d381360ed20cec08103c9065609b9230819b3fa406692568327422405990c683231a7442e8859092a1bd427d405980ae0164078418f8dea1b3a0c4c67b064d060e33a92570fee4a2a0adc4b91035056600688c31035053629e814c829f19d484741338ce6432a098d08f0ce6424202cc13700b103b63fb8675226d02fe33b927a80b301641eb40bd89720cdc26b407ba606135a03ac467084612244a0405980ea01640a78015002e01ec29d8f7680f7053c00b805900ea015c03d80bf017a0ed402f8097065a41ac35a80e389ce219205fc1ff0e220e6402f830906da04ca05ec53b20ad01ee29d905e80eb01640a7801500ae02f403a8fcb1fba1c44273818280eb015c0a78059017a000c00080bf01c601ec03a83d5246d01ee02c80bd00ae053c05f80e300f60a9427380ec80f712ec214805703fe48c411785dd221a4d040ad807b065a115c999936d0901038e02b814f00b202f405f8003000206240718075854a074c2e585c100ea03b643288730322287203ac4bb26fe04c4981887d0902127407680750aa613e42ca81b303b215a40b38e4281c7016405e805703fe056421481f7031202fc25d92372466071c1a6818f055e4f34071419183da1cfa0c4c42903fe1ce434281238e224f2a05fd26f0e0a19cc93940bd80b2053c00a80bf0d4602f47eb867b26a102f602b8123031200d423380cd0cf61cdc22880a103be137c05e8145048a12ba0c4c3d524b9048e02b87390312193401a8467019a19ec2c680a1017a077a05fc057029e016400a80bf02461f6205fc1e703fe06540ce819303ce000415784bd03221274839937310c221b410980bf03da1d1c918419da6820bd40e3925c832b06240ca8193832649620cac4bd05a206460c9911a831307fc9a0813b05ea03ce92b867324b501660a78015002e00040c880590976174411c935b031214340ca80f3076a067404b8f6c833b0ed41cc809701663dfa079c50d01e61c441da809707be407a079c17700621c441cc859108ba0d040798142832b06740ca853b1ef5067629d901a832b00c40ae81c720f906260a7819100b217440e9850d000212ec9ad8239002a06240ce819507aa3f4a0c4c1891f9d074e25d82a5074d06761ea9114832b12ec214805703fe4d040ad832d00f6115c2408a9511560a949bd86b5038e48fa0c4c5d10a1a12ec0ff8195031244420cac4bb268201ec22b8481114a4d5440d41898e220dca02cc05900ae053c0c88015002e06240ca8711076a025c1ef9066832b015c0a78017002a01640e98191031215740ca819c83a714ec7ba419d8aba0ed41cc8097100a418480a853920c90656355803102ee057438883990b22091c22e8341053e050c13682ef0a6906260ca818903a606747f241898a760622104c49d06661a1a0c4d0150abe06220e9c03102ba419c0cec35300bd06562ae853b0313418c2f3805e82b74d0438c813b0b0a028405e886f0c7a074c1b184010e1219e4400415180ae19d4913410183e607c4302405980ae053c00a810102b601641ea8fe480b3015c0a781910202056c0ff8005002a0824152819d0d461c4412380590cf21f2c0d3834310020cb41e382ec80b30a94002800300023ca4897927d036a082c197822f017e0cb40c48865061612fc9bf8131105621041c0843501ce05440ca819b0bf60162123c3d5048d06762a9855f07aa44bc38886a3000a000c00083d502ce1c640bb927d036621bc1f2840d017e1e94432838105f621040ce42098d4648b47e48711068619e43e581c7034e09f4400910b065a1184176415b80ae053c0c880150aba056c104824b02b60a942ae873900ae05ec12386772259091e21481ff0621056e39c8057244e05ec339922a8203015c0a78191002a1dfc08083bb02b63f8438882d882b7015c1dd8005048e056c94181c72256082c1968537073d071e05981c72681056e00084c102b610dc0f688a525a61d1a123c0570aa6157c1f49283048e44aa1f4c55f00061dfc1f4870905b10fa602b81ff225e09569a0841f04a90eee00a9229245a3f2413e815b045e489a13ec5530abe442c123c2472681040600a80570aba040413e8fe08203015c2ae8101041209f4895813b073d09f60f8815a82031ce4214805703fe48a41f4827d22160cb408043a781961eb40f688bb258228721b9c62b03050b66001867505b10ade33a8f9c855b19d4932424b8cea3f7a0f2c67520c1064e01a8467002217840504191829e06441ea8057032608e41d2824a8323053c00b8057032207941da809707321c4431a87f707b107960a7819103ca0adc156434b8cea3fc219bd30310350ade2e88711000a4f2c26a88d7118611142d142ad8e224f2c33d921d031a19cc91041918e22005400b81ff03ca174411c8191076a0e6402f809706120db482d81331ef5064600a80170322060c981930f092a19d493084991fd9064690f904f03223f3a11cc2ad11764b040f8821283cb015c0c9c015002e19d4830924f1fbe064623385e0829f0adc0a78438831b1c4419185370f6a0dca0a7c34b03ca015c15b81e709761f6c016814f025206341d683990166190a0c7d10d033e0c8c31d414f8696079402b82b703ce12ec3ed802d043a1fb433a805d0322) (q (ReplayFast.packedGroup 6 0x18403e805723c20e2c04e90af133e0cb429b833c80c33edc22d86b921f2111404e8099215e018481b4445888a4b8c459426f80ae47848a8809f04de01f62e9934121f201f435c426f80ae47848a885d3025a3edc22d86b921f2027c9718fb7215e018423190368293114402b8115029245248de84d323421534439933d0f020a1a0a4c451022a052432d805704de18cc85a426f87da128c0538427212a14cc396854c8293114408a81490cb60b8402b8517228e42948d785d3098209bc2fe81c721dd052602b851709a2027426a86ad0292136c2668527068e21344eb44d5813a015c8a391af1f5a174c22d86b925c643ba268c4d109a7027c31044d1a14a12dc7d644cb802602140554445927e15d208ac115088a46fa08ac115236646d4339828f2371045608a91cd0cb642ac1f6809f014e469205ac1290169045608a84508987128c4d14115822a05868ea828f0679045632d871300ae130c8a791db215a130408a90f702c21a148ec8613279e469a261c4c30cb600440ab828f098f0d340538342822b0abc26087130229130e00783ed005e12fe00783fb0c4a506451f4115822a17a48d34115809e08541c085b9022912de26082af0ae911468c9865b08a112be010845b11191146228800f07d911468cc91912146055c00880a7231d0a5610785cf0a660a5421340eb8aa20bf203bd3dd01d500d623380350a86077c03b8450857b007407f82bc80ef18e42c6865f00ed114e2e784528553173c15440778b56196403b44a181da01648e5449fa32a127633a91fe8187030c9a044998e82210c3e14497a3f219d48c9431d863a4572246c6731fc5122683b86772069120640b85df08a90c3e3dd830e88ef024c047831288eb477433991d483070cdc0c144738f7a1e72238d13121fe02e481040b1807602c20dbc343036d11ae14f82b088c347b433991ee88bb02040459024889f48ac3399226888b470414780a2887319d48fc40bf8cea02fa21bc0a3238110be93f8673250d107e33991fa883726cc10b877314ad10660da85d50d6110362068015002e3daa206cf830026400a1fbcfa90ce63e9a1f4d03d00263ef21f2d1ab0ce6469a1efd1e50ce6476a1edc86510e61daa1b6c36d21c10f3e0fd89e303f9030601a846709322224008850f018229aa1e3d3e126590eae1d586750d110ef617883bb8cee19d489c43aba3c619cc8ec43a7881610ba1d2c087011a024c802438785561d8a1b6c67321c50d36339867521610d0e339867523550d0633991e4867b19cc33a91dc8673428c33a90b6866f19cc33a919a866712cc3d041eb8a7a07aa197c69b0b4101860408060864704ac40a431189da0f6a0f7c1f103dd0bee251841c85d30ba4349420582560812144c37b051101ae035817a827f04fc9ce42f5893e109a176c837147d0b66340857e85a30ef44fa40e18946038210ac6ad04290b3633f857082f31a040bc427d85d20fda02cc1e900b103de28380f684170d3c19e40df8d3a037a0f3c12b0a39060e0c19196836f0ce48d341a785560aa20cac6772541060e33b920a82b319fc3a04151812204b40ac40b7816e096a0a6cfb3002640ca03dc4d7041601ea076c0590ce613b48e740cd8962178421384570a660c92058c4d11269028e33991c480b3028c2a1814102a2016433a81750c8d028e09b81510c86033407680a30cea054494586a302a219dc94681a70319028e33a805902a2028c2be906a8147054402c81d324620a9c25c80a304f20eac06584950b7202c432340ed82a2015c0f340cd819a060c0ca80ed032a1c3c02c857b029a14b20cac6750329060e06681510305033602b80f10cea03320a6c70f2596176c2bd85c50299033609b80cc832b15dc0db40cd80b205440e9819522661c4492b81ff04fa007c06682f51fd109f623883230c8d09b62b0862f2762221a131c69d0a9508761cc829c836f19dc931415180b2074c0a88675002a005c02c82cd25c213b43334151836e016402b81510cea08740148057089a03c210ec711025600a413184d9025600a425b821d01564b5499b92790dc611ac93e42638e22493c01d92dd20c20214055826c82a306dc02b81510cea098c90e827d012203c213ec55f025600a409e4263805219d402c805700764b7482680f1010e17440fa83a5247d091e09583ce836f01640e9826305a219d4016805900ae09f4078824701261c44016805900ae04b42e880bd036e406489b92e11f3a08b400a81470fda0e1c89d41b78afa19dc0db424780ae03c400b824684fb443c2be827d209a005c04380f1025a051c0e0923f26aa0f540ad923a85a3098c33a805901b6015c91391290afa418400b808501e23c6c78b8711005a04b450580ab1156235c93c83d524fa15740a389cd0a3e113c21b426384c6074c02c426384c60b4402c803b00224c2c00a8017062207fc33a82f51ef10b461318015002e0164168857d0af10b4680992e11f31098e16882d904c60bb20dbc517036e41da131c26305f50c4633a901885f719d427686772271098e33a8262859b13b4166426380b200ec0ff86770fee13b400892990c2e0bd41318fee85db11cc02c80570afa19dc07886750a2e06dc93142d98cea13b419c42d18cea015c27680be84fb1744078426d8832493a123c02d089908e633b9112845f04ac2af813c8417) (ReplayFast.packedGroup 6 0x44214807f0136025c07f8979025a07240d1820b017507164eb81c507f50dce0ad80fe86c71b84219432f84be25e42fe42eb802640c2076d1cb01da465206ac4b10bc20a340d582eb01a90ac6043801315150a3e147805081cb0204072428f813e1ab4027415782ae014212fc4b9098242a212ad1e70b62471a0abc03d02ad068e0d1855d017a214c8544221a1fa214c87941e7897205420e4c3af0229068e859838d238d05b60b691e7238e42cc25c816f908e01a6299806882db157408a84b72392058612f9192827743d487e90ff001243ca08ac2b1215103762e892f481931ef42ea8396817b009c26089e8813b1a7c241407b9f660cbc7de40638aa600dc1a786290e2e07240b78063045625fc110822706ee19b4183814280a301ec028816080f701448e691a9022a470c03d809d21f245442af85d10d72224445a409d827611d203dc051235204548e18fb722a201ec87c855f013a40dc05b90af0d2a26948cc40b78ba2143204ec55f0042004c27e84b503ce125406e407b8ba2024c03d91df0e1a05e405991990702027481b857d215e12ec1b9409d8ba204b401080930026111c26484fd103a21cc05b407b8ba200842ae81470c02004c857857d206d01562af812b0b9e0322029d2d50e8a4752028c07b00a2469414781b680a3014408a807b234612e407f8091025a056c2e883f11176230c8d692d50d0e43bc0bc80b3231e0e040168a09276e014c97a405180f601448d281150345014603d8115234612e405e807b022a468c7d68021013a463c25c849301fe056c2e883f102a222ec97a92d50aa610cc0b6805100aa0e84852409d8972027405ed0ef0d0e22949aa815b228d027625c817908a101ee2a1809d022a095405e80ff06c64654016807a86c703fc01982d923a20d8c87a802b0aca0f9c1b291cf09da474a105c34f00660b6410544439156230c22143d18366154c31440bd8972131c07f815b025a174445d88bf25aa207434383d10e1a02f4876809306a602cc1c0878703350f4625c83f10ba2467405e83d10e220182263c4b900660d8c07f815b07e222ec96a868705b243f21b1c03308520b641a7820b8416161438c854906c50ac600490b484ab027412a84c680f70a9c04984b90562474c388807a898f3ecc010809309720f2c261d1cf07cf19cc8e5439787160f9a12ac09d012612e408a82550b5a130c07f815b0ba2054445d92f525aa4b042af84331f260e5c87644c38b5a024c25c80ff02b617441f8815111764bd496a92c10aa610cc0b684c30e1a02cc05e838103a2428a261d19d1f760e5e02a879e82db00dc2be80bb06a602cc0b6838103664eda05dc0bb1f75095604e8093097204541cb825501fe056c2e888bb25ea4b542af84331f26116c87b44b78aba06b21cbc115097205e41cb80ff02b604b42e883f1117e42cc99b89c500d10e5e0bc84b90afa03fc09685d107e23eec81d8021072d027608a809c84131304155820887cb1304155891083473eb401083e52346068c04883cc8927023404390a50afa40ba248c027005a428a101c4b90405039600980e488c7157c0d64451a35a0fc48a344458122186a101c09304062244524439780261ca21c1c3f101e10cbe7d880091f750526013802102910c9600984ae84e70084139413d8aba04f2139c013027909be2148030820f1594083425f805a1304157891084ab00840158f92842b00b43744115885211bc08a803083d71a041c141158a86116408a8215239647548d3914f215a476409681ea842b05ec22c8621098e0cf20f5c027014e01f20a4cfb713be42ba08ac3510d021c3416c811513ca0c2c00780390d52155c2d487990f9a124c4f584ee822b0d4438682d9060e16bc18540f987022262066d3590a3d013e25189d701f217ac2488426806300c48da86730e0a46e2018c031009e02768e086730e0a4712027c04f0133465c3828336809f013c04e924523b2128c51f842708ae14cc04c914e813b19cc92284a30e0a28fc21391e322a6115c2998099825a0c9203ec9d7072e0fea030d1e707164552027c04f0a86472a027c04f232a130c19b404f8d4a013c03086730e0a473a030c71304be128c25581ea809f013c03e80570a86474c8a68fb3071608cc030865b2155013e027867300d6473a027c2150bb2013c389809f0132150447a82f50826128c21040998be2128c19783fa80fb4694147834280c34d349618a1c8063114408a8061236202648e191c1013a05247d882a704a20c4c09690a9098201f487993410062028406691c701660d4c1c08272829312dc854809d8ce618c48e24099a346470c18991c101323ec404e81af215102768e0831301323ec426082af011201f412a90f28133145c22d84b72152026c04c86b903a625c204cd2e321e501f6016855f1151018608a845100ae01848a791b523aa476c2e9807d234e0a9c2a6838b05460904436887310e247643dd92c1267a21ec38692b300da0a1c3c5832d0aa61c7c3b291d70cd6043c1dc407d80ae00b48ea809f23b6453c2e9807d268243dc2fe84c113be42b203ec09f229e174c7da807d25c643dc2af85fd00da12cc99b86dd088e40d203ec09f229e174c09690ad09820ebc2fe936323b243dc2a980b306a60e5407c84bf113901862288057022a05248db915123c204b42e9826f2352))) (q (ReplayFast.packedGroup 6 0x47c174814306361412031c0631126099408a81ff08520af443c861f00720b64341848102f612a40b5833f069e0d2403280bf0e824e2405c829f071e06da05cc5d30d0602c498581b70c3e038c341803901b6089434789ad08160bbc1cd838b19fe313461789b119f209e4364811880cb00e425481ff08520af498580830d0610bc2e880650e8208cc944938902720a7c23880b9210616047c0413980721a0c03284650c3e038c09c411580c6224c08a803905b221e430f81ff08520af43418741271201940bd84a902d60cfc1a783df08ca4a240d1829f071e05248d441a38c3e00e407184a90d0604e6058930b044a1a3c4d682ef080e13840f1824502720f1430c86c2822b018c449861f10f204548e1406388b20aa40d1806310660d3c33e82c910f200e416c817b00221a5403f81bf0392076a0ead2210ce648720e4c2070392015411c41c98482015433b901c837f0cb412f81c9037e420c10a9142839341a48988017033700ac117406390f200e416c817b00221a5403f81c900c609ac198867724560024921406380720b64031819b0cee49aa0cdc1d902970e2c2e9812d002e05a4439887110824cf442a887b033601b454481b30296154c314911e80c700e416c8315048207b483e806303aa3dfa0f6c241044607b218ac38b0cae174c0968701073d072612f81c90465097e33b926c8393097c0e48677254d07262ae83f10392221c25c8ff9266e41fc01084468347007433e81a285531164132803905b225e4154831510660d3c2c58833069e0bdc01c82d910f205ec008807f062e46848d1805521dd0c5e419834f0cfa0e2c18b91bb118e0cbe67883010b2d0c5e419834f059200e41f9867d0eee067c2af80551aca471c8e2876723810c5601c82d900920c3e0bd825285ef03fc00e867d22a10aa60bd83de851f05a418a8a888107024404142418716005c0b4824110e509f602491b284cf17541c587bd0192203425986cb053e1c746bc840f0449097e33b928684ab09e441080b884830244981933d10aa10b43d042338cea4902111c4b90191088607f86030039085600b8246840f173405f41eb89660c3a0eac38b0ba204b425c836b0b620b7433a88bf0aa620740cd913b03660d3c46941c98aba0fc444384b3097223449698675253a0e3c11b829f04f24c6c83a40638ba204b4010801502a21fb412383d3097210ac4078063227d06fe2ae83f1110e12cc46789fd061e1d220d1c0ff0cea46020cfc5cd077905b68859115222e0024888416b8072089c11489b3049e0b1420483f90a8d05a60428904811f174c1c5808f1019058625e802502a102ae00f80aa82b7023425e85610f29055e15582a8829304b4020868305b246b40db87070b3a0cb41a785230ac243ba09dc0410d060d3c20d843c822b010416c88932392468c8e380ff12f20e2c3de82410eb20a7c21e90f281ef00cc48c40df8946037a071c0410d061c9c17b889e81bb08cc2f940b58d5202ce0208683040e128c021835f00ce230407b407780821a0c1b88573068a05aa02fc01b01c9014e2a1804880a306fc1d49022809301dc8e680510092470c05990f90256157c02990af0976023416e91e100be0cb43d5915080a7157c095805103a6026c96f91e11f6e200c02988ce8167470c02880b5215e03748ef835300be454409680b281bb15743d788a7266e221c8a8404980ee4734214846f01ba43e4095803100a21ab40a480e30092477a071c051013e01f206ec46f0852055c01840b3a386023425d816f23c101ee04880dc80ef014403b807b03a60ed402f845f04be42ac04b832d01fe46fc81980b321ea06d4094841101d215947d991d1098a03b2059c32d069e038c8ca407b80ee01440e983b500be117c12f807f065a03fc096807b0056157c06e8411036a42a203dc45f01fe017c19681d300f602cc1a990f3210a43b41e3815a8167097c05983f102b646741e390b2816742a48c98223238d01ee22f80ff0732169c44d822080ef01dc8e9828f237e02cc87a807b215604548ca841901fd038e071932c822b02cc87a802b237e474c09d800f05b2045209dc429016628ec0f590f5005646fc8e98115a3a215941b280fe80f702cc87a802b237e12e48e9805101364b7c7d980ff00f60dac81988bb25aa0d8a059d1bf0972474c0288429016a07dc8558115232a0abc09d91d1033e02cc4bc826518d2099c13e934118020c5c8e5413b92f2194208ac027237e12e48e9817923a21ef407f897904ca0d946a9855303aa18a205ac59f00a101ee8df80ff12f202d41584077851e01dc2af802b00f64afc452935506e501ee137828f00ee014403d868b065d01ee03b828f00a221e412a812b12f2072203bc28f034601dc87f90f3042a12e42e780ff025a111203bc07700a20a3c0d1842906a602cc1c080ff12f201ec007807f0136124412f803102a2037426793b680f70d4c07f80b30702067c9a085ad25c6097c137815102b602449db88bb25ea06cc96a8553086605a422b84f480ef068c1478051027605b49a0807b0b5a0ddc12f80d5022a471c8f3919d216640ec04385cf055e042c03b84dc822b097c2ae811513fe058445291c9233e40f4839808708910dde02892e302db01fc04d80ff092204b40b641618aba00240b041a3851e014421481a30d02058a0d1c13b007a) (q (ReplayFast.packedGroup 6 0x73c01380890882051c4f485d3096644c41d881b50fce05ca074cfff04663f9202ec03505c2063c0ef82e501aa06fc1a58429033a154c10886290366017483c929b0c1603a202ec16908b6017483342118abe099c046821083bf00d40ef8675040f08e486741eb804210a44f484af022d077e2ae81bf01aa06720dfc12d01fd0676220819d00ed063e1cc889b01fe063c0df80890122434a0dfc12d085208442af843f0e2a07ac08b845b1f21063e1cc818f011208820c7c55d025a01dc05ec29d072501de01380bd0882223411b8fe0806b01dc01a818e833f158440c418f831e0054262835882c71a0448f82e702c5063e0bd81da82e727645a34157802a0d6201ac4a900ee1a0c00a8035029719dc33a85cd1fdd027e0d08559056900d603b81a1002a027c06f8034813f068400a818d006b00d433b86750e0a3fba027c09f009d03e62e6839280ef01dc04ec705072500d60208683006a119c0ef891902e501de03b809d0cfa03e2089c03d1232128c20b84690e4a122c51f84311682104c31440f98b9a076a068c03d069e1922027c6a7009d01de04e80770cfa173411d4077813a034407c81130cfa0c9c0cf843d069e0aec10b824f0cfa01041fc83710e6e01dc2b18190827717340db4113811a008c095845281f3027433e811b040d034604e867d01a2031e2e680b8813b031c06880f90d0202740b1864d02f2044c33a924f022e487488e85cf004604ac3944113a44a49a492a9125022645d204ec0f90d02031c04e81da81f304ec06380d103fe19d40ed926724ae4994930924f022e1c1c04685cf08f217fc45f82bd223a21ec07c84728277031c06882ad05c219d49339257243a0b7c0459059029645b2063c1a102760344063815702b71c1411d415781be055c254867524fa44ec94d92a31fe204ac3d4415781be19d42548149065a055c0c79279226e4a742e785fe82af056c894913d02ae443a0adc1ff0ac21d4c15e40c782b61a0c063823a82b71a0c0ad80c70755056e0c6813b0d06034406386770cea02fc05c83bd02b64a620c7c1ff01120af20c6c0410d0610f41a782b302ca085c25486bc827703440df40df8d060c9c09d40d181a21fdc0c640d181be034410e82bf0cea493c0c79260857f03440ed421d83b608741bf40df8ab2037c05a81da855315843a940e1868e11a4070428fa5ce157425983b28467009c119416f897605ba143d1a3235e469436990ee80d312ec01380688507479c87e855f05b901a62ae80690d99068e31281a284ef005c27682738cea1222135c0a7209616dc80842678abe157489741a38946109c29981a280b7009c00688d7147e1a7c02d41118cea1a84170926f017e0894088927c80b7128c22b842700b614cc1aa425f80fe02241f680fe84bb0be422e40a5802a005c0028003000202947bd84b71efd089645588d7044908e687090d50012436a11bc45b24f108d604090488467023425d83e282d3116c0b4415585be1032093c2df0149047625286a9024e055408e8fcb096624642dc803d0bfa3e5a117c67d0d4a19c20b4c23502d1089635788fb0a3d088e335810e8443024416a421581aa005400b80a51eea02dc7b640ff83fe03c400e8313079a03fc33e85b3044242743c7918a83d71b54455808910fa07aa108c42922763e8c31688f083db130402f41eb817a4a0a0f1c03d1231076604987e0837f1a0c0df4169803602040b441c981aa047a0dfc0e303771a7c2518043068e151420e41a38a42153c2dc848683230bfc10f418f8d3a12f4155808b032209d43a381bb10da125445b818f1075063646d81da82d712ac3da80e082d3042c1b340e58216006c04580e504b2039c13b83fc82930104341841b0ffd04e61758fb082470a2412740b98cee19d495040638122175405c403980c6034401c411f802e00547ba403980c600e415f809b27ad00e608f803904fa018c09c823a814b005c00a8f76807300e409180630272076a03dd23b00f6489a01cc0630ab2048c03180a500720b6409c83ab0272157433b8675017e4a6425c88bd01e1029601c82d900c602941d5855d0cee19d430b86690d2a277c096907704e63fba091c0630246094c09cc03905b20632091c053023f19f40918062823301248d040e181c20bcc1a341158126015206dc28701070d6c11b40658aba157c80f40638072018c032930b0c3e036c08a852b03fe088416c81390d060b64240808304ca046408f86770292099c0bd9292829305ec94a411982f61f0208ac1ff00c6036c110826500ca187c341803923a647348df82d910f2024424091d104ce469206dc89300cb21e408a8063075a018c22c81ff0442045401c8119059220cc1a7888b07e60d2403282110cfa036c926814920ad036e0ff806308b2088408a803905b204641648833069e222c1f9834900ca08441c5858b0cfa099408f85d5029241c406d9016829317541c5816910e621c4981887b0f4207ac3c6411980720b6408c81398cee05ec91a4119823200e496e838b05b204e492c905710a20a3c92e413987160b6408f8149027205a20a4d06d044641c209cc87326060dac0bd8404823f0b640bd828282331a541dc87c0822b07fc03184590442099401c91b323a609f44bc83a30cfa20cc8d2838b05b20d3c8e8858b21ea036e2b2832e81730ccc12e4065812a) (ReplayFast.packedGroup 6 0x10404e82f701c6037c0a483a70c820cb41a4833f014a029c03387f100f605ec17880b31276477a059c1b50046175c1c593cb12f20e1c8e440a78aa6195403dc18b05e201ec9e582fd096207842a785c2814b1c443838301077a25e413281b516ce0e2c1ef409d81c61a0c05a81ba80cb00ac029806509520c3a032c02b00a60c3c032802b013a0bdc052835f09661f5c31480a7234a468c8d683f521dd029e34180fa814b00ac2a980a5234a46a43be91a2814b154c020868300560634053832d067e029432a818a814f010434187ff042e26cc338824f04d20dd418240a5877a057403d409d80821a0c032802b123201e404e91a501fa451c8d6814921de0cb4154409d8d064f3a032c02b00a61c1c03284a904a5019638387110056014c03282f712f2022404e91b3237646dc8de91b9236204b426e84bd0f7a211c45f871f10f61e2204ec09d0e220194132802b12f20bdc383866d008212041af80670fae1cbc31483bd036a2e745cc83ab0e762e3a04ec02b0e0e014c129870711021c4440b855300ca0994015897905ee02743ff8149109206341d580a5036a0ef2052cb9d16ae1cf45cc409d80821c1c336832d069e0ef403d815d036d01ee01181290ea606d40a6813902a620b43a0406580ca1c1c015805304a6070c1af40658e0e00ac029806504a619b410b814903860602032c66f069e02cc2c54047858e033a015c543005500d61c5819e805700d40158047098a00d4015807b00ca05ec11d4065808e0194262809d07ae031a032c01700ca19f42e686e304e617842588457084e14cc1d58005800a000406686ae80cb011c26280470852029403285e10962115c21385330de2082c0e74065802e001400180010852079425d820b00ca06b416e907e814b011c214827704c617842588457084e14cc37880bc80f700d40158047002e01ec05280f720150296262842905c212ac1f684a305be1a7c312842720e2412c83590290a9e091410583b9014e16ec80b906f0eea41b42b281b50ece121c31b8b9280f700d40158047002e01ec21484a305be28fc21384570a66082c378900080f700d40158047002e128c16f8a3f084e115c29986f100f60174139407b8a660b7c1f682e10852082c135901a808f00540018001008e3e2403d8fdd09760f2c3ec407b824e011e00a80030002011c0aa8f8700f63e3433e85cd0d2101ee25c83cb0d21011e00a807b0d02052c03d81790e1a1a0400a80050006029402380fb01aa07cc221816f27123fe43a38fd481ab005408f8fe11f360bf429985b6814b01ec340842910be058c0b8407b802a01ec33e814a80f700540028003000201ec07c80a5021a03547f2816f1ffd03562ae80691fc2051c7f340a581aa02940e440f9802a005c17080f905be0fb40538f7a81f3005400b82df1ee501ee00a8017000a000c00080f901fe0434088810f1fee01ec7d14111802a00140018001021e3f942318ff6821f01a4125410d9f9e3f4c25b8fc881ff005c00a80f90732226c10a80fe81f3117c07c810d021e01ec15b410f9ef6078c7cf410d8d5211f47bd82091edd03e608e8f7281d319f42e6807680f70aac260802711360e0408683d10f2100ae015815a80f30d3c01e89b30246089a015c035005619f453085cd0e1a01e407c810f075501e633e85cd07da01fc07c805b025a185a019c0330c9221a416086a7069208fc1c8828a805700ac019803500f603a408881130e721a04386817906a226f42e48229044e0a7c169822b01fe0fac1ee92af10020c14186872b084e109422b84b100f21c540c9908b04aa4002089c11101d210a433a811721be433c1f8909a82231314074867501fe043c1c6927c821f009c07f825f025a04f2074c4c501d2043c25180e1084e1e9c299867521b6437c870870b2135043e074816b072503a612f805b025a112a05ec20b077901ee01a842902c60b8407f807b017a031e33a820721bd02f61cc80bc80f704b401386d5071a0442015c02b00f61c34530407b8056027401a802b00f619f42e683ab14c21c4433e85cd017e1e3c063409d8cfa03e203dc05d0852156403bc4a3084e108c312879b05f50176383822e8057017401a807b013a01dc0748179029e00ac2af812b05aa024c0f581ad1f1903a68618f85217e12e4010815101fd01de04e8179085201dc0458675022e10fc0e7407782f203fc0968089071a01dc2af910a813b1a0442f817080f7017401a80e9021e0274089807a828f009c1f24113811615740df807680f7009c2ae867500f603fa074c0e9021f1c141d540e9821e00d402e8429022604ac0a7803d069e128c07480e08227017401a8429097e128c0708147029e0d3c074c0e902e219b40ce40e9869e0b7c251869f0e224f2ca06889b158a044c3c980e91241051e01581690389043e02e80350852051c0b9866b0cda043c0c7812b097e128c07081b3039f1c141de41b3869e06762c983bf08420bd42da846c831f009c09e8675011610520b9c14702e312fc34f84a301c219c41d3870705ad01f603e816980fe04f20a3c0270d521d54087825d027a04b428540e9891605c4a0286be80bb00d42148163006a10a402e855901a2013c2c580ff028e03a48698247212503a60688559025a1b5446b88ab01d208443a2806d2545051e06885590cfa03e42ae812d0582)))) (q (q (ReplayFast.packedGroup 6 0x157c02a90cf21a6140c86840658c0a04c202ec31f053602ea014c31f03f608ac0fe829704ea13a400584ff01660a6c03c805d017a12ac1218199134e06c4428817d00e61be40a284230a66125435b80ad00524c3c45d80652582446c317925c80cb01943a1867322d902f618f80bb83fe019a05bc093005a0f6c25c937f26060fba014d11920aa4944014847a816b494c339924e81670a6c0ff831f03fa019c18f80c280bb017409990c8815b19bc33682cb0f9e1baa052c29b03fe0c7c0338327013f19b427b409d86da01740454097874a08d485f408d807e19ec39b81911182293a045d2410ce64922030c02b0cb600ac01b859f00c2022c13e91b321ea472c015809b123e4b7c8e883611f65022e01b802b0b3e022c0308175011a07fc018408d877a094c02a80910349022e01580370b3e026c8e991c921fe04ac03091bd00a6157c16181ab207a021c8ed832525be3ef2030c02b0eb600de015865b006e00ac0ba803700c2022c26181b703fe00c404983bd00aa094a045c06112f2130c0db81a5005600ec046869b0cf6138c2788553076500de030802b0afa25e41dc8079006e130c0db808b00a6094a045c1a5086e094c4d2855d0dc60eaa01bc02b034a00dc04584c3011b06dc21b84750a9a0a8c9c481590755022e01b84e30e6e087a030d1d3235e47248ed834101d6022c8de8053039a0182045c88f092a472424781a51f7a0fa400f84fc80d70c7c033c06703f500e6168803880cf0a241e74065a24245c4136926a80c3479c2ae89a522ad00e69ce89f500720bbc23f405d83fa07ec13a822b0c0901460f48272809f00cc24f40498116076201cc32b027d00d68ca803380720012015c70505b600cc035802b006900ce2a1802b0066130a015c04900d600aa024c0330055011e0969144805700140c18705005500ce3838310805700cc129802b008e015c21b4047808e00ac02b80490fee03c42e8802500ea017419e8673055e12f481c805f1f710126015853b0056015c07880470e2206dc25382fd11ae14cc13040478056015c024402b87be00ac027805100ca11bc0308047011a0bf42998847097a11d2030c5cf00660184095808900ce0cf43398343077a069c05491e2811303040bb83bc80cf00940db848923aa3ed4152810b097a019a030c5cf011a0094030833d0ce60d0c15784bd2072032c1f180ad00cd01960158051009e11bc0328047036e12c42138533041e23440d2807ba5a61e0a032c07b004a173c8d582a5207219ec1938fb90216019c259801300ca04ac87d803f0e6e01e410f406581ba019203dc6730b9e019409580790cf60c9c01281b709123ed41de82a5021600fc03387370966087a03cc4ad0a9e109a033c0670f59019633d83270b9e023401281b709123a7c74d80a71f6a0a940dc85f30d3603bc3f6844d070a0e2411893af10e64dcc072835d075501461ef804f0056173c028806523ba0abc32884dd23c622ec13f92c11f721b1c8eb4065806600ac027805100ca00f6350803c80cb11bc339804700c3173c012805d23aa0c9c328812080bb47542448fb5097a0ac2028c02b009e1a9c02e803d207219ec2378025064e3ee4009805080bb1a9c01e802b009e009433d832708de19cc0538051889a0692027c03304a500ae21b802b009b046c02182fb05da038420588fc8067001401984290062023425d80270795012609680f0808f04b40d24041811a05ba019c0330a860014076800503060014019805704de12ec02983d507060eaa01ec0970962095c146842701ae1b0430a83b70ebd00d62a184c2806700cc371805280670014214854300620eac019867323961e3c8ed4033a39e1e3c8f2402b80620016019802b0a86001438681a1214e298402940338056150c00281a1006600d40b18118806b150c002870d06a20684015803300920c2c1c084c51f5e05e48788023006a04ac8db808b0556121419a886d009a4dcc07381b5229100ce2a18033000900d6386876f236500ce1a8870d060e0c2c48f8a2b0d020e6c2008403058e17bc2fb400580f60194002802b0cfa01e2002c02b008200148dd80650cfa4554044812d0066471c25d855923ce0a0c01e834f01a208a423591ac806700140159155025a022402091bb004e019433e855923ce013c8d68061043643f401e834f123208a414f820b017606e2002c04100ca00ac0028559006a011c1058032808f017405e40358056019402080050ab219f404f8033007a0d3c0eb82270452093c1bd8164806743c487f878f21e5001602080650056050404e80470066001417b8089014a02dc14380352391001601580f700a202940cd84a3147e109c22b8533000902968a491a1006a46f2023c09d008205042c5802b0eae019433e80a505ee25e413281b5171e4f3420084030692011a052c09d0082027e0748064813b1564032404180ca19f4015804100f3472c33985cd239d010604e84a900ca19f4015804121fa029403c40418056019408d809d238e0bdc2e8809f235a19f402080b300c21262059c7f700c9029e7da801320690276032809f0236010433e802b002205ec09d80a1013a0ef4052c0410e6e086204ec11b05ee022401a87f707bd0196032807b805642b40bd834c80cf22ec9b9815e80cb00ac03384a900c9019e029830e80cb0194128802b0d06) (q (ReplayFast.packedGroup 6 0xea03fc28100fe0cec142872080ff0b0419d407b804204f203cc0150ed1019e43c800480cb046c03b405b83ba06641944055968606640974015803219f4032818309da019433d867d002a008e8f980178cea464200ac0670d8a19f433c801509460804032802b002e157433d866b00f2223c21184270c4a01dc22b83790a66121c2dd86f10b7218dc28d8167119e4b5401140178446411485d80170102016c09685b2802b019403386790cfa01ec02a866100fe3f0c8cb8021002a11348ae407f80fe19d48cf407f86fa157403688cf0cea4b543a28faa80ab019433c867d0cc2019c03d80650cf619f403f920f0b9e1e3c85b8183005e0224820808700aa031488240898bc215f422b86b9220901fe033807b00ca19ec33e86750056467c2e7833700fe40b42f0857d08ae1ae4876407f805600bc0438055018a43b203dc0650cfa125a011c357004610d203ad1f90072107a039c8e322b901ae8f9800b00d501c68f9806b8ce647d2033c01900ce00d433e806a80df0064035d1ff007219cc90140678cfa006424e4065863e027a011d1010046008484389df1f29008e01380232201015e0498056806311bc0184063853213ac02440619fb2004c82c405f8946038421383c30e4501661c592d326aa23940314057810a4152024c049053500ee1ca849a805b269c1388828804b0a24126401f833207e200cc019026e006402c803b0056074c016803b0032128400c805900ae00ac0d2802500be13b40968075036e1c443fb930b08ea01843398fb9003e40e2030c0a701563ed202fc01900b2015c8e084ed014500b601d802d003201642768252803f007c2654043838604143548043094609142f1848a80bb19cc7f540518ce63fea024c4b105320e7441c940b015e093201ec6731fb500b600c802d03a6006402c803b03fe09bc250801909da016402986e300ae06dc1d5855d134a069201dc029003100de09a807101b100b600c8059005600a638884fe8033150c00c402588ee02448d140198032009400ec31f05c5006600c84d3004900663828037005a00740148061004a006433a867701724a6402881af0852022419380750646181a00cc01d00520184012803b01364bf400880190cee00f40248051877a16c40ed40498cee19d494c403da54a4504936803d0256118c0439080807700740148061004a19dc01d83930b9e19dc33a929909ba230c9bd8213045a07c40de8fa080774a948718ffd228200f415784bd0256017c840401d806e0074016c23b00c100760308675004a167c014806103fe00ec214802d022e01242c181c70d0a007409685d126b61bcc83c404983fe0924214811703ee06542e7804904ca3002024c22d0ccd00ee012859f0052018401d805d03b500ee0ca85cf007619dc1d583930ca24a6201dc0a922da4984864815702c100a63828029006f02fc03040298e0a018411d8037004a018401d8029035e247c0374029807a173c48f867707560144014878f010e08141c9859f077500ee05c8060806f1c14030823b006e01840c481da806f0184012891f006e19d4333403780c2009400f801500f200f405c81db075601442e7808d010e07d41dd4029802e00547be4025804a029414d81ff063e00a40fe81fb147e0a5c0338073134d009638281b70e0a00dc03c8025094628fc213841d0076038441b840b0ebd00ee3828a3f009a18942518427083a11a4236869f00f205142dd84870c6e059c32d823b0076068c46880b9072601ec30b403b825a0da2012c705006e0194012823b0e0a01e402486750cee02fc05c80512532173c13c82a7019612cc25c81db25fa00ec1d5808f052500ee346803b0cfe0b34058814480931c1433a8677017e02e40288393253212f42e78279054a032a012c705006e08ec0328037004a1c1405f80b900a209e402481db0482185a024c67b09c600ec97e87710525009602486e30e0a01e405f80b907260eac080878f0b9e00940fa81db011a073a032c705006e07fc032806b00fe08ea035c2fd0a9212c42f0870525c2025496e806b2832194c289851101a6240409a866f06120b3c081407f80ca1c1401b86750cee02fc05c83930c2e4a642e8838b03a1019617e85490bc212c438280370d361b8c48086fd00d6019411d80bf017201be1d5878f0725019601b85e105fa152438284b10d36240437e806b00ca08ea035d30b25c211b2032c70505fa12c434d89010dfa15242f0807900ca119c0ed40658dc611b40c8867b003a04b40e780bf07560e4c0f7826c80bb05dc06040298166002c274831f03f608ac014805d00ca4434918923504f648da032c00b016613a418f81fb045600a402e81fd052e162c14d807903fe113c03584ab0486066403292df015a01fc0b68055011501962278097013a0154844878f222901768849221243a486c4189222805301e4005831f03fa0a5c3af81fb04560a4413a84ff0cde13a4059858b053600a402e84ab0486066403292df015a01fc4d381b10dfe05f403786f90d7605142998495039602ec05e80b724ea49dc0839270816f02dc9458673252502f689380b7226902ee05d86650a4a4b4c25980f504b102ee01680bb225611ec80a40bb816e1d0c874406580ca181486a908d21b209ec86b40ad84ca269c0be8145039613943e7864480cb18141b6804900ca) (ReplayFast.packedGroup 5 0xec00581d4800b002c23780050052017a002c0190a86001403a8033003b002c05a40058096196c00240178a86006402a801d0066005c2a18055003a00cc04780190a8600cc0c186750b9a014a00ec019003a009402a401d80aa0074017800b0079007602a865b003a00bc005848c803b0154017801d0016014200ec543003200740278055005e157402c885307e212cc339800b1fa23fd42ac869b002a0ecc7fe4059805e002c1fb405580aa00bc2a1804f0032007432d8075011e45748f691f3241a1744429855d256a4824468876900b2009a02ac0191f86013c00c801d0cb63f6402a8fdf1f9a3fb4419834f0ab23e7408a8ff280ab3fc47ef88531f4d013e2a18019009e3f047f485430066002c2a1805c805f150c0178032809f013c0058066805f090c017805480cf090c017808b00ab08f441a805500ce257a045c543011502062a1803306a202042cd40878a86021c0194097812e150c0198b430136061418f89f703fa20a41e081250059026e04b8543006600541508b43030a0c7c0fe8829078200dc016409780321c142304095855607b202fc06500bd01c6064915c806f1a5401b406785720b140a1403b80320076033803b0039019e033801d8e0a0072027c543009d012e3828070804f009c8cf800b0095009601c8024812319cc8ae408f802a1a12046d03f1016022a03cc02300c7018c01b40499f56465c25791908083006403a40278cea483a012c6730011006e33b870500130024908801b012201e200dc08d242e006c8fa800924221b8c90a855d0a2e00540128fc50d3600748f791610ba60a3c95a802711a201fc02c89df00e9009600d91f5004a466c0049211008a008402490430026023c0328040812300940c3919a811f0094014919a80370024908869b003a47bc2a1867b064e065c9018fc5011e006c03f84e309e2154c8b083b30e22485a047c009242219ec1938fc5004a466c02490430026046c020c0750a86480c2269160804b19d49054009830600a4046808f00ea485c020807f063e13a427f81fd03f6485433682ef001247d4193930b0049023e020865b00fd01060208543240604b48b04041808202362a192028083485c00e91ef00823f1400d808d066a0e2c8b04041a42e00748f7808f00ea173c02081a723ea09fc90a408f8d8a017a046c6c500260494821401d803a060a03ac43900ea464a045d203011319cc8ff408186320c8438685a901020c2a002c0870009016e5a1819900b607e203fc07f00160ce200fc1dd003d00de9dd839d0bc212c414c803705f9021e18f89f6810308341f081dd0bed01fe85c8673216d00ee5a1807f0502))) (q (ReplayFast.packedGroup 4 0x11c01a4003885200ac0008045002d000600f8019000e02642a18019003e009400e801f00060004006822527120c7c0fd81fd04ea096c1c0830306de0f3a006c019003e3f1c0098022800f007400c801f005a003401980071f8e484c0108063208a025403f865b00ea079c8b14007803e00bc0188041000e01f2019c543003a007c7e081092402018c81f809500fe196c1018074801b003400ac543003e01ba006c543003e006400a8769004e002c21480331f8e008401b81c1001a4d5446b829500ee010201bc01d003e024c042804102fe4112019c543003e00543b4800b005e01940204031803210a400f807b027a005c1e4807e805f007400c8429003e024c034807b002e01fa016c01d0a860064214801f006a46742ae802d00ea024c024402d8852007c01840259f82004c046402380c6411200fc5430066016c1ff8b43010e0c7c0c293bb0059007601d8096800b150c00c80050066008a002c005005e002c1ec4005803201ac00e802f010e007c0058081004a001402b8037009e00f43398fd924ce49942e7835d009500f60178087003e002c0408025000a015c7ed926d24d6173c1ae803c809f150c00580f28097061488e403d830a448201bc013005e3f6c3398060803f2d0ca0688dd003d0076002801c805f00dc00c8078804b) (q (ReplayFast.packedGroup 3 0x362a18019003e0222003c01d003e006401384270a660024391827501b60242001c019003e00040028041092a001c008803f0005001e0008005000e007c00c8041092a12cc004808b0ce612b4906800d032e48240078027279610ec8ae893d0849003e038801c801b00ec00f80630cda06a405040078002001400784950032007c004804109fe19b422a8553011619cc03940038012022c339920d22ba44142b088e28003000c00380010032007c005808b0a86007400c801f08520c7c01481fd004e09d40618357001a020c036400d8032007c005831c800f005400c801f0072002409680908007150c00f80030032) (ReplayFast.packedGroup 1 0x6400f801b000613a400040038032007c04c40018e0a0064000801f0305000600080050006002c021804c8007002c00f80190012000c0068029000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41774 : (runProg 6 (evenMask 217) (s41774,get4 s41774 0) p41774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h66 h74 h77 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,Z6885,(R u1 Z3 1)⟩,⟨Z941,Z4930,Z7614,Z941⟩,⟨(R u96 Z1644 96),Z5392,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6114,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,Z7035,(R u1 Z195 1)⟩,⟨Z1122,Z5016,Z7812,Z1122⟩,⟨Z1906,Z5581,Z1906,Z1906⟩,⟨(R u113 Z2616 113),(R Z6346 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z349,Z3826,Z7323,Z349⟩,⟨(R u89 Z1293 89),Z5164,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2048 48),Z5747,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6580 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z619,Z4784,(R (R Z7475 u77 77) u116 116),Z619⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨Z2233,Z5869,Z2233,Z2233⟩,⟨Z3108,Z6730,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,Z6931,(R u1 Z92 1)⟩,⟨(R Z983 u81 81),Z4946,Z7657,(R Z983 u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5414,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2403 48),Z6158,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z244 u77 77),Z3642,(R Z7080 u77 77),(R Z244 u77 77)⟩,⟨Z1152,Z5046,(R Z7841 u116 116),Z1152⟩,⟨(R u98 Z1955 98),Z5651,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6380 u116 116),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z401,Z3863,Z7367,Z401⟩,⟨(R u89 Z1342 89),Z5195,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5778,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨Z681,Z4820,Z7503,Z681⟩,⟨(R u32 Z1521 32),Z5309,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z5978,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,Z6776,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3447,(R Z6965 u116 116),(R u65 Z130 65)⟩,⟨Z1023,Z4972,(R Z7677 u116 116),Z1023⟩,⟨Z1800,Z5520,Z1800,Z1800⟩,⟨(R u112 Z2436 112),Z6266,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z277,Z3668,(R Z7112 u116 116),Z277⟩,⟨Z1187,Z5072,Z1187,Z1187⟩,⟨Z1996,Z5698,Z1996,Z1996⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6424,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z512,Z3881,Z7396,Z512⟩,⟨(R u89 Z1389 89),Z5225,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u98 Z2170 98),Z5816,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3018,Z6650,Z3018,Z3018⟩⟩,⟨⟨Z744,Z4868,(R Z7540 u116 116),Z744⟩,⟨(R u96 Z1559 96),Z5340,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2304,Z6024,Z2304,Z2304⟩,⟨Z3225,Z6811,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z164,Z3501,(R Z7010 u116 116),Z164⟩,⟨Z1071,Z4997,(R Z7783 u116 116),Z1071⟩,⟨(R Z1844 u34 34),Z5547,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2482 112),(R Z6304 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3719,(R Z7162 u116 116),Z310⟩,⟨(R u32 Z1218 32),Z5114,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5724,Z2021,Z2021⟩,⟨Z2829,Z6468,Z2829,Z2829⟩⟩,⟨⟨Z557,Z4760,(R Z7420 u77 77),Z557⟩,⟨(R u32 Z1420 32),Z5259,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z5852,Z2205,Z2205⟩,⟨Z3049,Z6704,Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4905,Z7563,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5369,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6072,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6859,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z6893,(R u1 Z9 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4934,(R Z7619 u116 116),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5397,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6122,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3575,Z7056,(R u1 Z205 1)⟩,⟨(R u118 Z1128 118),Z5021,Z7817,(R u118 Z1128 118)⟩,⟨Z1917,Z5588,Z1917,Z1917⟩,⟨(R u50 Z2640 50),Z6354,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z353,Z3830,Z7334,Z353⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5178,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z5751,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),Z6592,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z627,Z4791,(R Z7484 u77 77),Z627⟩,⟨Z1481,Z5288,Z1481,Z1481⟩,⟨Z2238,(R Z5895 u77 77),Z2238,Z2238⟩,⟨(R (R Z3126 u53 53) u57 57),Z6741,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R Z6939 u77 77),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),Z4950,Z7663,(R Z988 u81 81)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6166,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z256,Z3649,Z7087,Z256⟩,⟨Z1162,Z5056,Z1162,Z1162⟩,⟨(R u118 Z1960 118),Z5659,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2724 113),Z6392,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3869,(R Z7371 u116 116),(R u1 Z417 1)⟩,⟨(R u74 Z1350 74),Z5199,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2130 u97 97),Z5782,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2985,Z6623,Z2985,Z2985⟩⟩,⟨⟨Z695,Z4846,Z7508,Z695⟩,⟨(R u32 Z1531 32),Z5319,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z5994,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,(R Z6790 u77 77),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z150,Z3454,Z6974,Z150⟩,⟨(R Z1038 u116 116),Z4977,Z7686,(R Z1038 u116 116)⟩,⟨Z1810,Z5531,Z1810,Z1810⟩,⟨(R u48 Z2462 48),(R Z6272 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3677,(R Z7139 u116 116),Z287⟩,⟨Z1193,Z5083,Z1193,Z1193⟩,⟨Z2004,Z5702,Z2004,Z2004⟩,⟨Z2796,Z6436,Z2796,Z2796⟩⟩,⟨⟨Z522,Z3886,(R Z7402 u77 77),Z522⟩,⟨(R u89 Z1397 89),Z5230,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5826,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6662 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z767,Z4878,Z7545,Z767⟩,⟨(R u32 Z1573 32),Z5353,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2309,Z6032,Z2309,Z2309⟩,⟨Z3236,Z6821,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z175,Z3509,Z7015,Z175⟩,⟨Z1083,Z5001,Z7793,Z1083⟩,⟨(R u98 Z1857 98),Z5561,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2487 112),(R Z6320 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z322,Z3758,(R Z7303 u77 77),Z322⟩,⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z5729,Z2025,Z2025⟩,⟨Z2834,Z6480,Z2834,Z2834⟩⟩,⟨⟨(R Z561 u73 73),Z4768,(R Z7453 u77 77),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),Z5264,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨Z3060,Z6712,Z3060,Z3060⟩⟩,⟨⟨Z883,Z4913,Z7570,Z883⟩,⟨(R u96 Z1606 96),Z5373,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2343 u77 77),(R Z6080 u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6863 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3357,Z6920,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z969,Z4938,Z7627,Z969⟩,⟨(R u96 Z1652 96),Z5406,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6138,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3613,Z7065,(R u1 Z212 1)⟩,⟨(R u118 Z1134 118),Z5031,(R Z7822 u116 116),(R u118 Z1134 118)⟩,⟨(R Z1922 u97 97),Z5611,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2644 50),Z6370,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z359,Z3854,Z7339,Z359⟩,⟨(R (R Z1328 u10 10) u25 25),Z5185,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2073 112),Z5764,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6600,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z634,Z4799,Z7492,Z634⟩,⟨(R u89 Z1497 89),Z5299,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2242,Z5954,Z2242,Z2242⟩,⟨Z3138,Z6746,Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,Z6951,(R u65 Z116 65)⟩,⟨Z997,Z4958,(R Z7667 u116 116),Z997⟩,⟨(R Z1787 u33 33),Z5483,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2428 112),Z6238,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z262,Z3654,Z7092,Z262⟩,⟨Z1170,Z5063,Z1170,Z1170⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5669,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2770 118),Z6400,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3873,Z7376,(R u74 Z498 74)⟩,⟨Z1370,Z5203,Z1370,Z1370⟩,⟨(R (R Z2135 u73 73) u97 97),Z5787,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),(R Z6630 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z721 u77 77),Z4854,Z7531,(R Z721 u77 77)⟩,⟨(R u32 Z1535 32),Z5330,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6002,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),Z6798,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z154,Z3462,Z6980,Z154⟩,⟨Z1042,Z4983,Z7772,Z1042⟩,⟨(R Z1814 u97 97),Z5539,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2473 112),Z6284,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3701,Z7149,(R Z294 u66 66)⟩,⟨Z1197,Z5097,Z1197,Z1197⟩,⟨Z2010,Z5711,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),Z6444,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z534,Z4737,(R Z7407 u77 77),Z534⟩,⟨(R u89 Z1401 89),Z5242,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5830,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3034,(R Z6670 u116 116),Z3034,Z3034⟩⟩,⟨⟨(R Z773 u77 77),Z4889,Z7550,(R Z773 u77 77)⟩,⟨(R u32 Z1578 32),Z5358,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z6044 u77 77),Z2313,Z2313⟩,⟨Z3258,Z6826,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z186,Z3522,Z7020,Z186⟩,⟨(R Z1093 u81 81),Z5007,Z7799,(R Z1093 u81 81)⟩,⟨Z1873,Z5565,Z1873,Z1873⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z6326 u77 77) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z333,Z3762,Z7311,Z333⟩,⟨(R u96 Z1241 96),Z5143,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z5738,Z2029,Z2029⟩,⟨Z2838,Z6488,Z2838,Z2838⟩⟩,⟨⟨(R Z588 u10 10),Z4773,(R Z7458 u77 77),(R Z588 u10 10)⟩,⟨(R u96 Z1445 96),Z5268,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,Z5861,Z2223,Z2223⟩,⟨Z3077,Z6717,Z3077,Z3077⟩⟩,⟨⟨(R u50 Z899 50),Z4922,Z7598,(R u50 Z899 50)⟩,⟨(R u32 Z1627 32),Z5377,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2347 u77 77),Z6092,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3321,(R Z6872 u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3388,(R Z6926 u116 116),Z88⟩,⟨Z979,Z4942,Z7652,Z979⟩,⟨(R u96 Z1656 96),Z5410,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6146 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R Z7075 u77 77),(R u65 Z227 65)⟩,⟨(R u118 Z1140 118),Z5036,(R Z7837 u116 116),(R u118 Z1140 118)⟩,⟨(R Z1946 u34 34),Z5631,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2648,Z6376,Z2648,Z2648⟩⟩,⟨⟨Z377,Z3859,Z7362,Z377⟩,⟨(R u89 Z1338 89),Z5191,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2084,Z5774,Z2084,Z2084⟩,⟨Z2958,(R Z6606 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z643,Z4814,Z7497,Z643⟩,⟨(R u89 Z1510 89),Z5304,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2253 48),Z5966,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z6770,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,Z6956,(R u65 Z126 65)⟩,⟨Z1016,Z4968,Z7672,Z1016⟩,⟨Z1796,Z5505,Z1796,Z1796⟩,⟨(R u112 Z2432 112),Z6258,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z270,Z3661,Z7104,Z270⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z1989,Z5693,Z1989,Z1989⟩,⟨(R u118 Z2780 118),Z6416,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3877,(R Z7385 u116 116),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1381 u25 25),Z5212,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5806,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z2999,Z6642,Z2999,Z2999⟩⟩,⟨⟨Z738,Z4860,Z7536,Z738⟩,⟨(R u96 Z1549 96),Z5336,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨Z3207,Z6803,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z159,Z3489,(R Z7003 u116 116),Z159⟩,⟨(R (R Z1065 u17 17) u53 53),Z4993,Z7778,(R (R Z1065 u17 17) u53 53)⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨(R u112 Z2477 112),(R Z6296 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3708,Z7156,(R Z299 u66 66)⟩,⟨(R u32 Z1209 32),Z5106,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,Z5715,Z2017,Z2017⟩,⟨Z2822,Z6460,Z2822,Z2822⟩⟩,⟨⟨Z545,Z4752,(R Z7414 u77 77),Z545⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨Z3045,Z6694,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4900,(R Z7555 u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5363,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,Z6054,Z2326,Z2326⟩,⟨Z3262,(R Z6850 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3528,(R Z7025 u116 116),(R Z190 u66 66)⟩,⟨Z1101,Z5011,(R Z7804 u116 116),Z1101⟩,⟨(R (R Z1897 u33 33) u53 53),Z5575,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),(R Z6338 u77 77),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z345,Z3821,Z7316,Z345⟩,⟨(R u96 Z1247 96),Z5147,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z5743,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z6572,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z595 74),Z4779,(R Z7465 u77 77),(R u74 Z595 74)⟩,⟨(R u96 Z1452 96),Z5274,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,Z5865,Z2229,Z2229⟩,⟨Z3101,(R Z6725 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4926,(R Z7606 u116 116),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5381,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2351 48),Z6106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z6880,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,Z6887,(R u1 Z4 1)⟩,⟨(R Z957 u17 17),Z4931,Z7615,(R Z957 u17 17)⟩,⟨(R u96 Z1645 96),Z5393,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6116,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3564,Z7036,(R u1 Z199 1)⟩,⟨(R u118 Z1125 118),Z5018,Z7813,(R u118 Z1125 118)⟩,⟨Z1907,Z5583,Z1907,Z1907⟩,⟨(R u113 Z2617 113),(R Z6348 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z350,Z3827,Z7325,Z350⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5167,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z5748,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),Z6586,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z620,Z4785,(R (R Z7476 u77 77) u116 116),Z620⟩,⟨Z1474,Z5284,Z1474,Z1474⟩,⟨Z2235,Z5870,Z2235,Z2235⟩,⟨Z3109,Z6734,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R Z6932 u77 77),(R u1 Z99 1)⟩,⟨(R Z984 u81 81),Z4947,Z7658,(R Z984 u81 81)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5415,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2404 48),Z6160,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z247,Z3644,Z7082,Z247⟩,⟨Z1159,Z5049,(R Z7842 u116 116),Z1159⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5652,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u113 Z2718 113),Z6386,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,Z3866,Z7368,Z403⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5196,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5779,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2976,Z6618,Z2976,Z2976⟩⟩,⟨⟨(R Z692 u10 10),Z4821,Z7504,(R Z692 u10 10)⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z5980,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z6777,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z139,Z3449,Z6968,Z139⟩,⟨Z1029,Z4973,Z7682,Z1029⟩,⟨Z1801,Z5524,Z1801,Z1801⟩,⟨(R u112 Z2437 112),Z6267,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z281,Z3670,Z7114,Z281⟩,⟨Z1190,Z5073,Z1190,Z1190⟩,⟨Z1998,Z5699,Z1998,Z1998⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6426 u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z517,Z3882,Z7397,Z517⟩,⟨(R u89 Z1390 89),Z5226,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5823,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6652,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4870,Z7542,Z747⟩,⟨(R u96 Z1560 96),Z5342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,Z6026,Z2305,Z2305⟩,⟨Z3226,(R Z6812 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z165,Z3503,Z7012,Z165⟩,⟨Z1076,Z4998,(R Z7784 u116 116),Z1076⟩,⟨(R u98 Z1845 98),Z5548,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2483 112),(R Z6314 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z315,Z3721,Z7171,Z315⟩,⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨Z2831,(R Z6470 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z558,Z4762,(R Z7421 u77 77),Z558⟩,⟨(R u32 Z1425 32),Z5260,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,Z5853,Z2208,Z2208⟩,⟨Z3050,Z6706,Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4907,Z7564,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5370,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z6074,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6860,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z6894,(R u1 Z12 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4935,(R Z7620 u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5403,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6124,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,Z7060,(R u1 Z206 1)⟩,⟨(R u118 Z1130 118),Z5028,(R Z7819 u116 116),(R u118 Z1130 118)⟩,⟨(R Z1918 u97 97),Z5597,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2641 50),Z6356,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z354,Z3831,Z7335,Z354⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5182,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z5752,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z6594,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z628,Z4794,(R Z7485 u77 77),Z628⟩,⟨Z1486,Z5289,Z1486,Z1486⟩,⟨Z2239,Z5899,Z2239,Z2239⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6742 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3428,(R (R Z6940 u77 77) u116 116),(R u1 Z103 1)⟩,⟨Z989,Z4951,Z7664,Z989⟩,⟨Z1770,Z5422,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6168,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z258,Z3651,Z7088,Z258⟩,⟨Z1164,Z5057,Z1164,Z1164⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5661,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2725 113),Z6394,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3870,Z7373,(R u1 Z421 1)⟩,⟨(R u74 Z1353 74),Z5200,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5784,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2988,Z6624,Z2988,Z2988⟩⟩,⟨⟨(R Z697 u10 10),Z4848,Z7509,(R Z697 u10 10)⟩,⟨(R u32 Z1532 32),Z5322,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z5996,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),Z6793,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z151,Z3455,Z6975,Z151⟩,⟨(R Z1039 u116 116),Z4978,Z7687,(R Z1039 u116 116)⟩,⟨Z1811,Z5534,Z1811,Z1811⟩,⟨(R u48 Z2463 48),Z6278,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z288,Z3680,Z7142,Z288⟩,⟨Z1194,Z5087,Z1194,Z1194⟩,⟨Z2006,Z5704,Z2006,Z2006⟩,⟨Z2797,Z6438,Z2797,Z2797⟩⟩,⟨⟨Z530,Z4733,(R Z7403 u77 77),Z530⟩,⟨(R u89 Z1398 89),Z5231,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2178 74),Z5827,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3030,(R Z6664 u116 116),Z3030,Z3030⟩⟩,⟨⟨Z770,Z4879,(R Z7546 u116 116),Z770⟩,⟨(R u32 Z1575 32),Z5355,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,Z6038,Z2310,Z2310⟩,⟨Z3248,Z6822,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z176,Z3517,(R Z7016 u116 116),Z176⟩,⟨Z1088,Z5002,Z7794,Z1088⟩,⟨(R u98 Z1859 98),Z5562,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2511 113),(R Z6322 u77 77),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3759,(R Z7305 u77 77),Z323⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,Z5730,Z2026,Z2026⟩,⟨Z2835,Z6482,Z2835,Z2835⟩⟩,⟨⟨(R Z562 u73 73),Z4769,(R Z7454 u77 77),(R Z562 u73 73)⟩,⟨(R u32 Z1432 32),Z5265,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,Z5857,Z2214,Z2214⟩,⟨Z3066,Z6713,Z3066,Z3066⟩⟩,⟨⟨Z894,Z4915,Z7571,Z894⟩,⟨(R u96 Z1607 96),Z5374,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2344 u77 77),Z6086,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6866,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3372,Z6923,(R u1 Z36 1)⟩,⟨Z970,Z4939,Z7628,Z970⟩,⟨(R u96 Z1653 96),Z5407,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6140,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,Z7066,(R u1 Z213 1)⟩,⟨(R u118 Z1137 118),Z5033,Z7827,(R u118 Z1137 118)⟩,⟨(R Z1923 u97 97),Z5616,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2645,Z6371,Z2645,Z2645⟩⟩,⟨⟨Z360,Z3855,Z7340,Z360⟩,⟨(R (R Z1330 u10 10) u25 25),Z5186,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),Z5765,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6602,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z637,Z4805,Z7493,Z637⟩,⟨(R u89 Z1499 89),Z5300,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2243 48),Z5956,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z6765,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,Z6952,(R u65 Z117 65)⟩,⟨Z999,Z4960,Z7669,Z999⟩,⟨(R (R Z1788 u33 33) u51 51),Z5484,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6242,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z263,Z3656,Z7093,Z263⟩,⟨Z1175,Z5064,Z1175,Z1175⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨(R u118 Z2774 118),Z6402,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3874,(R Z7377 u116 116),(R u74 Z501 74)⟩,⟨Z1377,Z5205,Z1377,Z1377⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨(R Z2996 u114 114),(R Z6632 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4857,Z7532,Z724⟩,⟨(R u96 Z1546 96),Z5332,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6004,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),Z6799,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z156,Z3463,Z6981,Z156⟩,⟨Z1044,Z4985,Z7773,Z1044⟩,⟨(R Z1815 u97 97),Z5540,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2474 112),Z6288,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3703,Z7150,(R Z295 u66 66)⟩,⟨Z1198,Z5100,Z1198,Z1198⟩,⟨Z2014,Z5712,Z2014,Z2014⟩,⟨Z2819,Z6446,Z2819,Z2819⟩⟩,⟨⟨Z538,Z4740,(R Z7408 u77 77),Z538⟩,⟨(R u89 Z1402 89),Z5247,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z3035,(R Z6672 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R Z774 u77 77),Z4893,Z7551,(R Z774 u77 77)⟩,⟨(R u32 Z1579 32),Z5359,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z6046,Z2314,Z2314⟩,⟨Z3259,Z6827,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z187,Z3524,Z7021,Z187⟩,⟨(R Z1094 u81 81),Z5008,Z7800,(R Z1094 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5572,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z6328 u77 77) u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z340,Z3763,Z7312,Z340⟩,⟨(R u96 Z1242 96),Z5144,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z5739,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2839,Z6490,Z2839,Z2839⟩⟩,⟨⟨Z590,Z4774,(R Z7459 u77 77),Z590⟩,⟨(R u96 Z1446 96),Z5269,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨Z3078,Z6719,Z3078,Z3078⟩⟩,⟨⟨(R u50 Z902 50),Z4923,(R Z7599 u116 116),(R u50 Z902 50)⟩,⟨(R u32 Z1628 32),Z5378,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨Z3322,(R Z6873 u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3392,Z6928,(R u1 Z89 1)⟩,⟨Z980,Z4943,Z7653,Z980⟩,⟨(R u96 Z1657 96),Z5411,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6148 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R (R Z7076 u77 77) u116 116),(R u65 Z232 65)⟩,⟨(R u118 Z1141 118),Z5042,(R Z7838 u116 116),(R u118 Z1141 118)⟩,⟨(R Z1948 u54 54),Z5643,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6377 u116 116),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z378,Z3860,Z7363,Z378⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5192,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5775,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2959,(R Z6607 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z644,Z4816,Z7498,Z644⟩,⟨(R Z1516 u77 77),Z5305,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2254 48),(R Z5970 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z6771,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,Z6957,(R u65 Z127 65)⟩,⟨Z1017,Z4969,(R Z7674 u116 116),Z1017⟩,⟨Z1797,Z5508,Z1797,Z1797⟩,⟨(R u112 Z2433 112),Z6260,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z272,Z3663,Z7105,Z272⟩,⟨Z1181,Z5069,Z1181,Z1181⟩,⟨Z1990,Z5694,Z1990,Z1990⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6418,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3878,(R Z7386 u116 116),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1382 u25 25),Z5217,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5810,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3005,Z6644,Z3005,Z3005⟩⟩,⟨⟨Z740,Z4862,Z7537,Z740⟩,⟨(R u96 Z1556 96),Z5337,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2301,Z6016,Z2301,Z2301⟩,⟨Z3211,Z6804,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z7005,Z160⟩,⟨(R (R Z1067 u17 17) u53 53),Z4994,Z7779,(R (R Z1067 u17 17) u53 53)⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R Z6298 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3710,(R Z7159 u116 116),Z300⟩,⟨(R u32 Z1210 32),Z5107,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z5716,Z2018,Z2018⟩,⟨Z2823,Z6462,Z2823,Z2823⟩⟩,⟨⟨Z546,Z4754,(R Z7416 u77 77),Z546⟩,⟨Z1413,Z5255,Z1413,Z1413⟩,⟨Z2202,Z5836,Z2202,Z2202⟩,⟨Z3046,Z6696,Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4902,(R Z7556 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5364,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6056,Z2327,Z2327⟩,⟨Z3264,Z6853,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3530,Z7031,(R Z191 u66 66)⟩,⟨Z1116,Z5013,(R Z7805 u116 116),Z1116⟩,⟨Z1899,Z5576,Z1899,Z1899⟩,⟨(R u113 Z2613 113),(R Z6340 u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z346,Z3823,Z7317,Z346⟩,⟨(R u89 Z1281 89),Z5148,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2044 48),Z5744,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2866 u54 54),Z6574,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z605 74),Z4780,(R (R Z7468 u77 77) u116 116),(R u74 Z605 74)⟩,⟨(R u96 Z1456 96),Z5275,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨(R Z3103 u116 116),Z6727,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4927,Z7609,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5389,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z6108,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z6881,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,Z6889,(R u1 Z5 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4932,Z7616,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5394,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6118,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u1 Z200 1),Z3566,Z7054,(R u1 Z200 1)⟩,⟨Z1126,Z5019,Z7815,Z1126⟩,⟨Z1911,Z5585,Z1911,Z1911⟩,⟨(R Z2626 u116 116),Z6350,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z351,Z3828,(R Z7326 u116 116),Z351⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5171,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2058 112),Z5749,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z6588,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z621,Z4788,(R (R Z7477 u77 77) u116 116),Z621⟩,⟨Z1475,Z5286,Z1475,Z1475⟩,⟨Z2236,Z5871,Z2236,Z2236⟩,⟨Z3115,Z6736,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,(R Z6934 u77 77),(R u1 Z100 1)⟩,⟨(R Z985 u81 81),Z4948,Z7659,(R Z985 u81 81)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5416,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2405 48),Z6162,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z249,Z3645,Z7083,Z249⟩,⟨Z1160,Z5053,Z7850,Z1160⟩,⟨(R u98 Z1957 98),Z5653,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2719 113),Z6388,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,Z3867,Z7369,Z404⟩,⟨(R u74 Z1347 74),Z5197,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z5780,Z2110,Z2110⟩,⟨Z2978,Z6620,Z2978,Z2978⟩⟩,⟨⟨(R Z693 u10 10),Z4822,Z7505,(R Z693 u10 10)⟩,⟨(R u32 Z1523 32),Z5313,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z5982,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3157,(R Z6779 u77 77),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z141,Z3451,Z6969,Z141⟩,⟨Z1036,Z4974,Z7683,Z1036⟩,⟨Z1808,Z5526,Z1808,Z1808⟩,⟨Z2453,Z6268,Z2453,Z2453⟩⟩,⟨⟨Z282,Z3672,Z7115,Z282⟩,⟨Z1191,Z5074,Z1191,Z1191⟩,⟨Z1999,Z5700,Z1999,Z1999⟩,⟨Z2787,(R Z6428 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z518,Z3884,(R Z7398 u77 77),Z518⟩,⟨Z1394,Z5227,Z1394,Z1394⟩,⟨(R u74 Z2172 74),Z5824,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6658 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4875,Z7543,Z748⟩,⟨(R u96 Z1561 96),Z5344,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,Z6028,Z2307,Z2307⟩,⟨Z3234,Z6815,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z172,Z3505,Z7013,Z172⟩,⟨Z1078,Z4999,(R Z7785 u116 116),Z1078⟩,⟨(R u98 Z1846 98),Z5550,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2484 112),(R Z6316 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3733,(R Z7293 u77 77),Z320⟩,⟨(R u32 Z1221 32),Z5127,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z5727,Z2023,Z2023⟩,⟨Z2832,(R Z6472 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R Z559 u73 73),Z4763,(R Z7427 u77 77),(R Z559 u73 73)⟩,⟨(R u32 Z1426 32),Z5261,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨Z3051,Z6708,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4910,Z7565,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5371,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z6076,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6861,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3351,(R Z6895 u116 116),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z967,Z4936,(R Z7621 u116 116),Z967⟩,⟨(R u96 Z1650 96),Z5404,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6134,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,Z7061,(R u1 Z207 1)⟩,⟨(R u118 Z1131 118),Z5029,(R Z7820 u116 116),(R u118 Z1131 118)⟩,⟨(R Z1919 u97 97),Z5603,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2642 50),Z6366,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z356,Z3852,Z7336,Z356⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5760,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6596,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z630,Z4796,(R Z7488 u77 77),Z630⟩,⟨(R Z1488 u25 25),Z5291,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2240,(R Z5930 u116 116),Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),Z6744,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3430,Z6946,(R u1 Z104 1)⟩,⟨Z992,Z4952,Z7665,Z992⟩,⟨Z1783,Z5425,Z1783,Z1783⟩,⟨(R u48 Z2410 48),(R Z6234 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z259,Z3652,(R Z7089 u116 116),Z259⟩,⟨Z1165,Z5058,Z1165,Z1165⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5665,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 Z2726 113),Z6396,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3871,Z7374,(R u1 Z424 1)⟩,⟨Z1360,Z5201,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),Z5785,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,Z6626,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z714 74),Z4851,Z7510,(R u74 Z714 74)⟩,⟨(R u32 Z1533 32),Z5327,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z5998,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),Z6794,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z152,Z3456,(R Z6976 u116 116),Z152⟩,⟨(R Z1040 u116 116),Z4979,Z7769,(R Z1040 u116 116)⟩,⟨(R Z1812 u97 97),Z5537,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z6280,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z289,Z3684,Z7145,Z289⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨Z2007,Z5706,Z2007,Z2007⟩,⟨Z2807,Z6440,Z2807,Z2807⟩⟩,⟨⟨Z531,Z4734,(R Z7404 u77 77),Z531⟩,⟨(R u89 Z1399 89),Z5234,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u98 Z2179 98),Z5828,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3032,(R Z6666 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R Z771 u77 77),Z4880,Z7548,(R Z771 u77 77)⟩,⟨(R u32 Z1576 32),Z5356,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,Z6040,Z2311,Z2311⟩,⟨Z3249,(R Z6823 u116 116),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z177,Z3519,Z7018,Z177⟩,⟨(R Z1090 u81 81),Z5004,Z7795,(R Z1090 u81 81)⟩,⟨(R Z1869 u116 116),Z5563,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2512 113),(R Z6323 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z326,Z3760,Z7307,Z326⟩,⟨(R u96 Z1236 96),Z5139,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5731,Z2027,Z2027⟩,⟨Z2836,Z6484,Z2836,Z2836⟩⟩,⟨⟨(R Z564 u73 73),Z4770,(R (R Z7455 u77 77) u116 116),(R Z564 u73 73)⟩,⟨(R u96 Z1440 96),Z5266,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨Z3068,Z6715,Z3068,Z3068⟩⟩,⟨⟨Z895,Z4916,(R Z7572 u116 116),Z895⟩,⟨(R u96 Z1608 96),Z5375,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2345 u77 77),Z6088,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3319,(R Z6870 u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3384,Z6924,(R u1 Z38 1)⟩,⟨Z971,Z4940,Z7630,Z971⟩,⟨(R u96 Z1654 96),Z5408,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6142,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R Z7068 u77 77),(R u65 Z221 65)⟩,⟨Z1138,Z5034,Z7830,Z1138⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨Z2646,Z6372,Z2646,Z2646⟩⟩,⟨⟨Z366,Z3856,Z7341,Z366⟩,⟨(R Z1333 u10 10),Z5188,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),Z5767,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,Z6604,Z2946,Z2946⟩⟩,⟨⟨Z639,Z4807,Z7494,Z639⟩,⟨(R u89 Z1503 89),Z5302,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2247 48),Z5958,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3143,Z6766,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3436,(R Z6953 u116 116),(R u65 Z118 65)⟩,⟨Z1005,Z4966,Z7670,Z1005⟩,⟨(R (R Z1789 u33 33) u51 51),Z5487,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6244,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z266,Z3658,Z7094,Z266⟩,⟨Z1177,Z5065,Z1177,Z1177⟩,⟨Z1978,Z5681,Z1978,Z1978⟩,⟨(R u118 Z2775 118),Z6404,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3875,Z7379,(R u74 Z504 74)⟩,⟨Z1379,Z5208,Z1379,Z1379⟩,⟨(R (R Z2158 u10 10) u34 34),Z5791,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z2997 u114 114),Z6638,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z735,Z4858,(R Z7533 u116 116),Z735⟩,⟨(R u96 Z1547 96),Z5334,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6006 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),(R Z6800 u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z157,Z3465,Z7001,Z157⟩,⟨(R Z1063 u17 17),Z4991,Z7775,(R Z1063 u17 17)⟩,⟨(R Z1817 u97 97),Z5541,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2475 112),Z6292,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3704,(R Z7152 u116 116),(R Z296 u66 66)⟩,⟨Z1199,Z5101,Z1199,Z1199⟩,⟨Z2015,Z5713,Z2015,Z2015⟩,⟨Z2820,Z6448,Z2820,Z2820⟩⟩,⟨⟨Z543,Z4746,(R Z7409 u77 77),Z543⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨Z2191,Z5832,Z2191,Z2191⟩,⟨Z3041,Z6690,Z3041,Z3041⟩⟩,⟨⟨Z775,Z4896,(R Z7553 u116 116),Z775⟩,⟨(R u32 Z1580 32),Z5360,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6048,Z2315,Z2315⟩,⟨Z3260,Z6828,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3525,(R Z7023 u116 116),(R Z188 u66 66)⟩,⟨Z1095,Z5009,Z7801,Z1095⟩,⟨(R (R Z1894 u33 33) u53 53),Z5573,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6334 u77 77),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z341,Z3764,Z7313,Z341⟩,⟨(R u96 Z1244 96),Z5145,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5741,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z6492,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u10 10),Z4775,(R Z7460 u77 77),(R Z591 u10 10)⟩,⟨(R u96 Z1450 96),Z5270,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z5863,Z2226,Z2226⟩,⟨(R Z3099 u116 116),Z6723,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z904 u17 17),Z4924,Z7602,(R Z904 u17 17)⟩,⟨(R u32 Z1629 32),Z5379,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z6098,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3393,Z6929,(R u1 Z90 1)⟩,⟨Z981,Z4944,(R Z7654 u116 116),Z981⟩,⟨(R u96 Z1658 96),Z5412,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6154,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R Z7078 u77 77),(R u65 Z233 65)⟩,⟨Z1142,Z5043,(R Z7839 u116 116),Z1142⟩,⟨(R (R Z1950 u34 34) u54 54),Z5646,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6378 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z379,Z3861,(R Z7364 u116 116),Z379⟩,⟨(R u89 Z1340 89),Z5193,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2105 u33 33),Z5776,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2962,(R Z6608 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z671,Z4817,Z7499,Z671⟩,⟨Z1519,Z5306,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z5972 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,(R Z6773 u116 116),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3445,Z6958,(R u65 Z128 65)⟩,⟨Z1018,Z4970,(R Z7675 u116 116),Z1018⟩,⟨Z1798,Z5511,Z1798,Z1798⟩,⟨(R u112 Z2434 112),Z6262,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z275,Z3665,Z7109,Z275⟩,⟨Z1185,Z5070,Z1185,Z1185⟩,⟨Z1993,Z5695,Z1993,Z1993⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6420,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3879,(R Z7387 u116 116),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1383 u25 25),Z5223,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u98 Z2164 98),Z5813,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3006,Z6646,Z3006,Z3006⟩⟩,⟨⟨Z741,Z4865,Z7538,Z741⟩,⟨(R u96 Z1557 96),Z5338,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6020,Z2302,Z2302⟩,⟨Z3222,Z6805,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z161,Z3498,Z7006,Z161⟩,⟨(R (R Z1068 u17 17) u53 53),Z4995,Z7780,(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1839 u34 34),Z5545,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2480 112),(R Z6300 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3712,(R Z7160 u116 116),Z308⟩,⟨(R u32 Z1212 32),Z5109,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z5720,Z2019,Z2019⟩,⟨Z2827,Z6464,Z2827,Z2827⟩⟩,⟨⟨Z547,Z4757,(R (R Z7417 u77 77) u116 116),Z547⟩,⟨(R u32 Z1414 32),Z5257,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z5837,Z2203,Z2203⟩,⟨Z3047,Z6698,Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4903,Z7561,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5365,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6856,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3531,Z7032,(R Z193 u66 66)⟩,⟨(R Z1119 u54 54),Z5014,(R Z7806 u116 116),(R Z1119 u54 54)⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨(R u113 Z2614 113),(R Z6342 u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z3824,Z7318,Z347⟩,⟨(R u89 Z1284 89),Z5156,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2045 48),Z5745,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2869 118),Z6576,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u74 Z606 74),Z4781,(R Z7470 u77 77),(R u74 Z606 74)⟩,⟨(R u96 Z1457 96),Z5277,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,Z5867,Z2231,Z2231⟩,⟨(R Z3104 u116 116),Z6728,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4928,Z7611,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5390,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6110 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z6882,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z6892,(R u1 Z8 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4933,Z7617,(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5396,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6120,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3572,Z7055,(R u1 Z201 1)⟩,⟨Z1127,Z5020,Z7816,Z1127⟩,⟨Z1912,Z5586,Z1912,Z1912⟩,⟨(R u50 Z2639 50),Z6352,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z352,Z3829,Z7330,Z352⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5173,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z5750,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6590,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z622,Z4789,(R (R Z7478 u77 77) u116 116),Z622⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨Z2237,Z5872,Z2237,Z2237⟩,⟨Z3121,Z6740,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3425,(R Z6937 u77 77),(R u1 Z101 1)⟩,⟨(R Z986 u81 81),Z4949,(R Z7661 u116 116),(R Z986 u81 81)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5417,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),Z6164,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z251,Z3647,Z7086,Z251⟩,⟨Z1161,Z5055,Z7852,Z1161⟩,⟨(R u118 Z1958 118),Z5658,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2720 113),Z6390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z3868,Z7370,Z405⟩,⟨(R u74 Z1349 74),Z5198,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2115,Z5781,Z2115,Z2115⟩,⟨Z2984,Z6622,Z2984,Z2984⟩⟩,⟨⟨(R Z694 u10 10),Z4825,(R Z7506 u116 116),(R Z694 u10 10)⟩,⟨(R u32 Z1530 32),Z5317,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z5984,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R (R Z6787 u77 77) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z148,Z3452,Z6973,Z148⟩,⟨(R Z1037 u116 116),Z4976,Z7685,(R Z1037 u116 116)⟩,⟨Z1809,Z5529,Z1809,Z1809⟩,⟨(R u48 Z2457 48),(R Z6270 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z283,Z3675,Z7116,Z283⟩,⟨Z1192,Z5078,Z1192,Z1192⟩,⟨Z2001,Z5701,Z2001,Z2001⟩,⟨Z2795,Z6434,Z2795,Z2795⟩⟩,⟨⟨Z519,Z3885,(R Z7399 u77 77),Z519⟩,⟨Z1395,Z5229,Z1395,Z1395⟩,⟨(R u98 Z2176 98),Z5825,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6660 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z749,Z4877,Z7544,Z749⟩,⟨Z1572,Z5346,Z1572,Z1572⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨Z3235,Z6816,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z174,Z3506,Z7014,Z174⟩,⟨Z1082,Z5000,(R Z7786 u116 116),Z1082⟩,⟨(R u98 Z1848 98),Z5560,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2485 112),(R Z6318 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z321,Z3756,(R (R Z7301 u77 77) u116 116),Z321⟩,⟨(R u96 Z1229 96),Z5132,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z5728,Z2024,Z2024⟩,⟨Z2833,Z6478,Z2833,Z2833⟩⟩,⟨⟨(R Z560 u73 73),Z4767,(R (R Z7428 u77 77) u116 116),(R Z560 u73 73)⟩,⟨(R u32 Z1430 32),Z5263,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨Z3054,Z6710,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4911,Z7566,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5372,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,(R Z6078 u116 116),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6862,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6918,(R u65 Z24 65)⟩,⟨Z968,Z4937,(R Z7622 u116 116),Z968⟩,⟨(R u96 Z1651 96),Z5405,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6136,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u1 Z211 1),Z3595,(R Z7062 u116 116),(R u1 Z211 1)⟩,⟨Z1133,Z5030,(R Z7821 u116 116),Z1133⟩,⟨(R Z1920 u97 97),Z5610,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u50 Z2643 50),Z6368,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z357,Z3853,(R Z7337 u116 116),Z357⟩,⟨Z1325,Z5184,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z5762,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),Z6598,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z631,Z4798,Z7489,Z631⟩,⟨(R Z1489 u25 25),Z5298,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2241,Z5942,Z2241,Z2241⟩,⟨Z3135,Z6745,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,Z6947,(R u65 Z115 65)⟩,⟨Z993,Z4956,Z7666,Z993⟩,⟨(R (R Z1786 u33 33) u51 51),Z5459,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R Z6236 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z261,Z3653,Z7091,Z261⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨(R u98 Z1968 98),Z5668,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2764 118),Z6398,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3872,Z7375,(R u74 Z497 74)⟩,⟨Z1368,Z5202,Z1368,Z1368⟩,⟨(R (R Z2134 u73 73) u97 97),Z5786,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z6628,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z715 74),Z4853,Z7511,(R u74 Z715 74)⟩,⟨(R u32 Z1534 32),Z5328,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6000,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z6797,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z153,Z3460,Z6978,Z153⟩,⟨(R Z1041 u116 116),Z4981,(R Z7770 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1813 u97 97),Z5538,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2472 112),Z6282,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3699,(R Z7146 u116 116),Z293⟩,⟨Z1196,Z5091,Z1196,Z1196⟩,⟨Z2009,Z5707,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),Z6442,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z533,Z4735,(R (R Z7405 u77 77) u116 116),Z533⟩,⟨(R u89 Z1400 89),Z5237,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5829,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3033,(R Z6668 u116 116),Z3033,Z3033⟩⟩,⟨⟨(R Z772 u77 77),Z4882,Z7549,(R Z772 u77 77)⟩,⟨(R u32 Z1577 32),Z5357,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R Z6042 u77 77),Z2312,Z2312⟩,⟨Z3257,Z6825,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z184,Z3521,Z7019,Z184⟩,⟨(R Z1091 u81 81),Z5006,(R Z7797 u116 116),(R Z1091 u81 81)⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u113 Z2515 113),(R Z6324 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3761,Z7308,Z328⟩,⟨(R u96 Z1238 96),Z5142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z5733,Z2028,Z2028⟩,⟨Z2837,Z6486,Z2837,Z2837⟩⟩,⟨⟨Z565,Z4771,(R Z7457 u77 77),Z565⟩,⟨(R u96 Z1444 96),Z5267,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z5860,Z2218,Z2218⟩,⟨Z3075,(R Z6716 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R u50 Z896 50),Z4921,Z7575,(R u50 Z896 50)⟩,⟨Z1624,Z5376,Z1624,Z1624⟩,⟨(R Z2346 u77 77),Z6090,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3320,(R Z6871 u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3385,Z6925,(R u1 Z41 1)⟩,⟨Z972,Z4941,Z7631,Z972⟩,⟨(R u96 Z1655 96),Z5409,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6144,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R Z7070 u77 77),(R u65 Z226 65)⟩,⟨(R u118 Z1139 118),Z5035,Z7831,(R u118 Z1139 118)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5628,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2647,Z6374,Z2647,Z2647⟩⟩,⟨⟨Z372,Z3857,Z7342,Z372⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5189,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u50 Z2957 50),(R Z6605 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z640,Z4812,(R Z7495 u116 116),Z640⟩,⟨(R u89 Z1505 89),Z5303,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2248 48),Z5960,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3146,Z6767,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3437,Z6955,(R u65 Z125 65)⟩,⟨Z1010,Z4967,Z7671,Z1010⟩,⟨(R (R Z1791 u33 33) u51 51),Z5501,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6248,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z267,Z3660,(R Z7101 u116 116),Z267⟩,⟨Z1178,Z5067,Z1178,Z1178⟩,⟨Z1988,Z5692,Z1988,Z1988⟩,⟨(R u118 Z2776 118),Z6414,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3876,(R Z7384 u116 116),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨(R Z2159 u10 10),Z5801,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2998 u114 114),Z6640,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z737,Z4859,Z7535,Z737⟩,⟨(R u96 Z1548 96),Z5335,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z6008 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3193 118),Z6802,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z158,Z3488,Z7002,Z158⟩,⟨(R (R Z1064 u17 17) u53 53),Z4992,(R Z7776 u116 116),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1818,Z5542,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6294 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3706,Z7155,(R Z298 u66 66)⟩,⟨Z1200,Z5104,Z1200,Z1200⟩,⟨Z2016,Z5714,Z2016,Z2016⟩,⟨Z2821,Z6458,Z2821,Z2821⟩⟩,⟨⟨Z544,Z4751,(R Z7410 u77 77),Z544⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨Z2193,Z5833,Z2193,Z2193⟩,⟨Z3044,Z6692,Z3044,Z3044⟩⟩,⟨⟨Z777,Z4897,(R Z7554 u116 116),Z777⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨Z3261,Z6849,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3527,(R Z7024 u116 116),(R Z189 u66 66)⟩,⟨Z1098,Z5010,Z7802,Z1098⟩,⟨(R (R Z1896 u33 33) u53 53),Z5574,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6336 u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z342,Z3820,(R Z7314 u116 116),Z342⟩,⟨(R u96 Z1245 96),Z5146,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5742,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2864 u54 54),Z6570,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 Z593 74),Z4778,(R (R Z7462 u77 77) u116 116),(R u74 Z593 74)⟩,⟨(R u96 Z1451 96),Z5271,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R Z3100 u116 116),Z6724,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z920,Z4925,Z7603,Z920⟩,⟨(R u32 Z1633 32),Z5380,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z6100,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,Z6879,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3394,Z6930,(R u1 Z91 1)⟩,⟨Z982,Z4945,Z7656,Z982⟩,⟨(R u98 Z1749 98),Z5413,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2402 48),Z6156,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z7079 u77 77),(R u65 Z239 65)⟩,⟨Z1148,Z5044,(R Z7840 u116 116),Z1148⟩,⟨(R u98 Z1951 98),Z5649,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6379 u116 116),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z380,Z3862,Z7366,Z380⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5194,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5777,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u50 Z2963 50),Z6614,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z680,Z4818,Z7500,Z680⟩,⟨(R u32 Z1520 32),Z5308,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z5974,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,Z6775,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3446,Z6964,(R u65 Z129 65)⟩,⟨Z1021,Z4971,(R Z7676 u116 116),Z1021⟩,⟨Z1799,Z5513,Z1799,Z1799⟩,⟨(R u112 Z2435 112),Z6264,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z276,Z3666,Z7110,Z276⟩,⟨Z1186,Z5071,Z1186,Z1186⟩,⟨Z1995,Z5697,Z1995,Z1995⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6422,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3880,Z7393,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u89 Z1388 89),Z5224,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u98 Z2167 98),Z5815,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3009,Z6648,Z3009,Z3009⟩⟩,⟨⟨Z742,Z4867,Z7539,Z742⟩,⟨(R u96 Z1558 96),Z5339,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,Z6022,Z2303,Z2303⟩,⟨Z3224,Z6809,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z163,Z3500,Z7009,Z163⟩,⟨Z1070,Z4996,Z7781,Z1070⟩,⟨Z1843,Z5546,Z1843,Z1843⟩,⟨(R u112 Z2481 112),(R Z6302 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3716,(R Z7161 u116 116),Z309⟩,⟨(R u32 Z1215 32),Z5111,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z5723,Z2020,Z2020⟩,⟨Z2828,Z6466,Z2828,Z2828⟩⟩,⟨⟨Z548,Z4758,(R Z7419 u77 77),Z548⟩,⟨(R u32 Z1419 32),Z5258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,Z5849,Z2204,Z2204⟩,⟨Z3048,Z6700,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4904,Z7562,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5368,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6857 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3533,Z7033,Z194⟩,⟨(R Z1121 u54 54),Z5015,(R Z7807 u116 116),(R Z1121 u54 54)⟩,⟨Z1905,Z5580,Z1905,Z1905⟩,⟨(R u113 Z2615 113),(R Z6344 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z348,Z3825,Z7319,Z348⟩,⟨(R u89 Z1287 89),Z5160,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2047 48),Z5746,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2891 u116 116),(R Z6578 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z616,Z4782,(R Z7472 u77 77),Z616⟩,⟨(R u96 Z1458 96),Z5279,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,Z5868,Z2232,Z2232⟩,⟨Z3105,Z6729,Z3105,Z3105⟩⟩,⟨⟨Z936,Z4929,(R Z7612 u116 116),Z936⟩,⟨(R u96 Z1643 96),Z5391,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z6112 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z6883,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41774 ok41774)
