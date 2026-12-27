import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s17367 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7822320302841473335342) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524441) (lf 1107976775717404708) (lf 12416524441) (lf 12416524441)) (lf 6376087583) (lf 3318163)) (node (node (lf 10330573028833030774806) (lf 1125988427595989014) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056831) (lf 1126035154961088548) (lf 1056831) (lf 1056831)) (lf 1135039063399415980) (lf 6198817656675055681552)) (node (node (lf 127005875364007) (lf 115454224138248) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 1071986461069115460) (lf 113813078204559) (lf 113813078204559)) (lf 69827377979483) (lf 7822131141761518780444)) (node (node (lf 11879702701) (lf 909809593067274262) (lf 11879702701) (lf 11879702701)) (lf 9076798001593970114710) (lf 3293455) (lf 9371729702649489375262))) (node (node (node (lf 1216014783430770703) (lf 9298140900131284402234) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015911276699) (lf 1062947375842476068) (lf 105015911276699) (lf 105015911276699)) (lf 17114587295) (lf 3482023)) (node (node (lf 120409073901723) (lf 115459526115364) (lf 120409073901723) (lf 120409073901723)) (node (lf 179225630408775) (lf 945849385739649066) (lf 179225630408775) (lf 179225630408775)) (lf 140203773452495) (lf 6862972500923845558288)) (node (node (lf 163831125213227) (lf 135247849619464) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436448785) (lf 129756465823826) (lf 5436448785) (lf 5436448785)) (lf 68727732084797) (lf 7527055294175667142684)) (node (node (lf 12483739827) (lf 891795194289618966) (lf 12483739827) (lf 12483739827)) (lf 67626206978075) (lf 3211559) (lf 9297996769550045495326))) (node (node (node (lf 679959) (lf 91270269943816) (lf 679959) (lf 679959)) (node (lf 4094074909) (lf 13288128548) (lf 4094074909) (lf 4094074909)) (lf 892997) (lf 3342715)) (node (node (lf 52228882915351) (lf 945853789087875122) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663051) (lf 909824986230325298) (lf 1663051) (lf 1663051)) (lf 1153054011597390000) (lf 6862891440528599253016)) (node (node (lf 103365905588394) (lf 134148203511820) (lf 103365905588394) (lf 103365905588394)) (lf 14363033811) (lf 115457138711704186634616894) (lf 9297996768450533867548)) (node (node (lf 93696104730989123407757334) (lf 84666959036442) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122610245066907) (lf 3350935) (lf 8043744273325080887326))) (node (node (node (lf 3691192343) (lf 137449758998540) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 1108000964973576228) (lf 4228309023) (lf 4228309023)) (lf 16846282987) (lf 5829855753602429288464)) (node (node (lf 1318945) (lf 16375881844) (lf 1318945) (lf 1318945)) (node (lf 130306155323595) (lf 1126008766681628740) (lf 130306155323595) (lf 130306155323595)) (lf 136905775440087) (lf 7527091320773662916632)) (node (node (lf 131403384971407) (lf 9529753614) (lf 131403384971407) (lf 131403384971407)) (lf 65426780905495) (lf 2105599) (lf 9298122869240100470812)) (node (node (lf 7010591510958326464662) (lf 1071941381092048922) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820749) (lf 3244363) (lf 8855364989270316662824)))) (node (node (node (node (lf 1188989886728896521) (lf 8043618184630142189620) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 67624059232283) (lf 891806189405683748) (lf 67624059232283) (lf 67624059232283)) (lf 8523604047) (lf 3473761)) (node (node (lf 972878685320454294) (lf 88521021358106) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564857) (lf 97867675353126) (lf 1564857) (lf 1564857)) (lf 62129856700463) (lf 7379409277394614468624)) (node (node (lf 126456052433063) (lf 135247849357320) (lf 126456052433063) (lf 126456052433063)) (node (lf 122609439662223) (lf 1108016358136594500) (lf 122609439662223) (lf 122609439662223)) (lf 1702428837122097210) (lf 9371657643955939688476)) (node (node (lf 11879686313) (lf 1071939182068531222) (lf 11879686313) (lf 11879686313)) (lf 5973385289) (lf 3424537) (lf 7379517371482252951582))) (node (node (node (lf 113261375783055) (lf 7896161336625625464904) (lf 113261375783055) (lf 113261375783055)) (node (lf 102816351084699) (lf 1125997771565187108) (lf 102816351084699) (lf 102816351084699)) (lf 1827025) (lf 3277175)) (node (node (lf 119859250954395) (lf 141304022384676) (lf 119859250954395) (lf 119859250954395)) (node (lf 117661570236615) (lf 1098971775351947306) (lf 117661570236615) (lf 117661570236615)) (lf 8855513644349823500462) (lf 9297978747454954586128)) (node (node (lf 102266259734699) (lf 1126008766681628680) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448521) (lf 134156391448686) (lf 14027448521) (lf 14027448521)) (lf 114852675792889672658419772) (lf 8043591149838238384156)) (node (node (lf 134702591025331) (lf 1071939182068793366) (lf 134702591025331) (lf 134702591025331)) (lf 67626072694859) (lf 3326247) (lf 7896107270340352737310))) (node (node (node (lf 1234031381231910934) (lf 1318920) (lf 1234031381231910934) (lf 1234031381231910934)) (node (lf 8389107741) (lf 1126008766681628708) (lf 8389107741) (lf 8389107741)) (lf 565285) (lf 3441021)) (node (node (lf 86441664369572614550798358) (lf 1318980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 181425459019851) (lf 1071954575231582258) (lf 181425459019851) (lf 181425459019851)) (lf 136905641074869) (lf 6862900447727854010392)) (node (node (lf 61026049810471) (lf 557068) (lf 61026049810471) (lf 61026049810471)) (lf 64327135158341) (lf 140204578889951) (lf 7822320292945868685340)) (node (node (lf 101717107859607) (lf 1071941381091786778) (lf 101717107859607) (lf 101717107859607)) (lf 120410684874907) (lf 3506497) (lf 8855419026968287068190))) (node (node (node (lf 47832447000599) (lf 747686058359308302) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 16375513124) (lf 12819325111) (lf 12819325111)) (lf 16846250155) (lf 7526956208386795044880)) (node (node (lf 270353) (lf 78067741605896) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 1107996566926999620) (lf 1695823) (lf 1695823)) (lf 140204310192311) (lf 8043618169236979400728)) (node (node (lf 7010555477762724118670) (lf 9530015758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804250415315) (lf 3219847) (lf 9298140883638609985564)) (node (node (lf 3825655849) (lf 115459056353306) (lf 3825655849) (lf 3825655849)) (lf 8389369885) (lf 3391821) (lf 9371900844932887904296)))) (node (node (node (node (lf 42334217707533) (lf 9298113876334496874550) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 1098971775351734308) (lf 67623924949019) (lf 67623924949019)) (lf 14967070927) (lf 3211631)) (node (node (lf 50029859676187) (lf 1157540563290570778) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 111061815083046) (lf 1515697) (lf 1515697)) (lf 140203907735783) (lf 6346436645261274316816)) (node (node (lf 101166882300070) (lf 93463052107784) (lf 101166882300070) (lf 101166882300070)) (node (lf 8781587041621250719886) (lf 111063962566726) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204578660539) (lf 7822176177757792567324)) (node (node (lf 16174686377) (lf 747680006079299606) (lf 16174686377) (lf 16174686377)) (lf 14564384969) (lf 3391773) (lf 9297978755151535980574))) (node (node (node (lf 44533509398537) (lf 9298122893429356281928) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010609527555859234970) (lf 557092) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1810593) (lf 3473785)) (node (node (lf 51131384569883) (lf 891803996489564198) (lf 51131384569883) (lf 51131384569883)) (node (lf 1646665) (lf 9224263843047671382058) (lf 1646665) (lf 1646665)) (lf 111225898279995991998988336) (lf 7822320286348798918672)) (node (node (lf 1417261) (lf 15972810760) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 139105067245805) (lf 8043600157037493141532)) (node (node (lf 16443187381) (lf 9224263832052555104278) (lf 16443187381) (lf 16443187381)) (lf 104576584825608357357961242) (lf 3326251) (lf 7896125284738862252062))) (node (node (node (lf 14295670937) (lf 91270269943820) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 1071967769371164708) (lf 16980091067) (lf 16980091067)) (lf 16577781959) (lf 3359103)) (node (node (lf 122606218076303) (lf 134151224066116) (lf 122606218076303) (lf 122606218076303)) (node (lf 128656686547147) (lf 9224263847445717893170) (lf 128656686547147) (lf 128656686547147)) (lf 136355885252788) (lf 7822131139562495524888)) (node (node (lf 97318524510351) (lf 137447141310476) (lf 97318524510351) (lf 97318524510351)) (lf 14564368595) (lf 9445881521099734106334) (lf 7600977378459460927516)) (node (node (lf 135802505322675) (lf 91269800181786) (lf 135802505322675) (lf 135802505322675)) (lf 8191345281055680184474) (lf 3162439) (lf 9372080983420424912926))) (node (node (node (lf 118209782161559) (lf 891801246435426318) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 1099008059235991588) (lf 12819292335) (lf 12819292335)) (lf 7584194637) (lf 9297843639466133225488)) (node (node (lf 1319057) (lf 10066509832) (lf 1319057) (lf 1319057)) (node (lf 61028197523471) (lf 1098993765584617540) (lf 61028197523471) (lf 61028197523471)) (lf 113643749955258445950812216) (lf 8855337958876459368472)) (node (node (lf 8781505959233624260750) (lf 134149948997646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804116164807) (lf 3514795) (lf 7379454321087469649950)) (node (node (lf 8120639513) (lf 91264028819492) (lf 8120639513) (lf 8120639513)) (lf 14832853149) (lf 3277139) (lf 7527055302971760164908)))) (node (node (node (node (lf 43432789811215) (lf 8043735281518988918842) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399648923) (lf 891810587452260388) (lf 103916399648923) (lf 103916399648923)) (lf 17114587351) (lf 3309935)) (node (node (lf 6107160603) (lf 93469293232164) (lf 6107160603) (lf 6107160603)) (node (lf 5704884293) (lf 137450094542886) (lf 5704884293) (lf 5704884293)) (lf 140203907735727) (lf 9297915697060171284496)) (node (node (lf 12349472937) (lf 11945787400) (lf 12349472937) (lf 12349472937)) (node (lf 1712209) (lf 134153707094086) (lf 1712209) (lf 1712209)) (lf 1135045110511911098) (lf 7379472334386467536924)) (node (node (lf 102816619602099) (lf 8707628897198181531670) (lf 102816619602099) (lf 102816619602099)) (lf 16711885013) (lf 3440927) (lf 7896044219945569435678))) (node (node (node (lf 936845490254913678) (lf 9372081014206750490710) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124085) (lf 135247849619492) (lf 4094124085) (lf 4094124085)) (lf 9445732885817342951584) (lf 3219847)) (node (node (lf 990895282853224602) (lf 93469293445162) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13960290502) (lf 134151828045866) (lf 13960290502) (lf 13960290502)) (lf 132507057660081) (lf 5829873772398985314328)) (node (node (lf 59926403964941) (lf 4563697676) (lf 59926403964941) (lf 59926403964941)) (lf 1728595) (lf 9445872513900345000124) (lf 7896044218846057807900)) (node (node (lf 65424633258023) (lf 130851950936086) (lf 65424633258023) (lf 65424633258023)) (lf 121510733373595) (lf 3359031) (lf 9298086841542593069086))) (node (node (node (lf 1745077) (lf 108862456250380) (lf 1745077) (lf 1745077)) (node (lf 1564735) (lf 14093533220) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 3473791)) (node (node (lf 8191075032088930599054) (lf 1126008769299300422) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336231399437) (lf 129754318340146) (lf 42336231399437) (lf 42336231399437)) (lf 1684415537855774774) (lf 7527046284777389129752)) (node (node (lf 105015105904807) (lf 801718802353258510) (lf 105015105904807) (lf 105015105904807)) (lf 1761367) (lf 1056895) (lf 7896161312436369653788)) (node (node (lf 105015642742935) (lf 7305712378589747757082) (lf 105015642742935) (lf 105015642742935)) (lf 9224371956382669815962) (lf 3293511) (lf 7600959370658021179432))) (node (node (node (lf 963870386419859607) (lf 765700457405693974) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 1108016358136594468) (lf 17114325167) (lf 17114325167)) (lf 139104396091565) (lf 6862891436130552741904)) (node (node (lf 161631833489447) (lf 93461307228168) (lf 161631833489447) (lf 161631833489447)) (node (lf 131405666967751) (lf 15972810820) (lf 131405666967751) (lf 131405666967751)) (lf 136905641107641) (lf 6715326497336932417564)) (node (node (lf 7583703087) (lf 765694402843934742) (lf 7583703087) (lf 7583703087)) (lf 8191327264458147414166) (lf 3178765) (lf 7379481342685233922078)) (node (node (lf 16711622839) (lf 11140382756) (lf 16711622839) (lf 16711622839)) (lf 14832738461) (lf 3359063) (lf 7896161321232462676012))))) (node (node (node (node (node (lf 40133852274697) (lf 8855337970971087274030) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622825) (lf 1125991174495322148) (lf 16711622825) (lf 16711622825)) (lf 6376054863) (lf 3375457)) (node (node (lf 84628054252200188107210760) (lf 88521021095962) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056829) (lf 765703200681836582) (lf 1056829) (lf 1056829)) (lf 1135037413930401964) (lf 6346391609265000529936)) (node (node (lf 100067236446375) (lf 294920) (lf 100067236446375) (lf 100067236446375)) (node (lf 122609439694991) (lf 1099008059235991620) (lf 122609439694991) (lf 122609439694991)) (lf 69827377979451) (lf 7895918118056491204636)) (node (node (lf 11879702697) (lf 945838390623109142) (lf 11879702697) (lf 11879702697)) (lf 1777753) (lf 3440913) (lf 6862999530218191224862))) (node (node (node (lf 113811198828687) (lf 9371927876426256826426) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001528610995) (lf 1071954575231434788) (lf 138001528610995) (lf 138001528610995)) (lf 106390194915959185433296928) (lf 3506545)) (node (node (lf 102265185861787) (lf 1318948) (lf 102265185861787) (lf 102265185861787)) (node (lf 179226167279687) (lf 11409063978) (lf 179226167279687) (lf 179226167279687)) (lf 131407143362735) (lf 7379481334988652527632)) (node (node (lf 163831125229611) (lf 137447141310472) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436416017) (lf 134154512400466) (lf 5436416017) (lf 5436416017)) (lf 68727732019261) (lf 7600842270470639566876)) (node (node (lf 11363716799950966136882) (lf 909809593067536406) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 52232909905947) (lf 3227943) (lf 9371783745845017919518))) (node (node (node (lf 417819) (lf 93469293232136) (lf 417819) (lf 417819)) (node (lf 8389107765) (lf 1071965570347876388) (lf 8389107765) (lf 8389107765)) (lf 892965) (lf 3375485)) (node (node (lf 34636696870927) (lf 11946696754) (lf 34636696870927) (lf 34636696870927)) (node (lf 1486237360290627659) (lf 945853783786160178) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 2007157) (lf 7526974227183351070744)) (node (node (lf 129754989985965) (lf 135247849357324) (lf 129754989985965) (lf 129754989985965)) (lf 14631469267) (lf 115457138711704186097745982) (lf 9371783744745506291740)) (node (node (lf 101717107957927) (lf 909811792090529818) (lf 101717107957927) (lf 101717107957927)) (lf 138003676356811) (lf 3375425) (lf 8855401012569777553438))) (node (node (node (lf 5838675991) (lf 725162012908371982) (lf 5838675991) (lf 5838675991)) (node (lf 8523341879) (lf 1126015363751493668) (lf 8523341879) (lf 8523341879)) (lf 16040943819) (lf 6346364587667236257808)) (node (node (lf 270367) (lf 16778535034) (lf 270367) (lf 270367)) (node (lf 130306960629963) (lf 945866977925742660) (lf 130306960629963) (lf 130306960629963)) (lf 136905775440055) (lf 7600878297068635340824)) (node (node (lf 105015105872015) (lf 1071934784022020110) (lf 105015105872015) (lf 105015105872015)) (lf 103367511432038939215151126) (lf 2105597) (lf 9371909845535072895004)) (node (node (lf 9076653869361651925158) (lf 1107970178647883802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369941) (lf 3260747) (lf 9298086847040151207976)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618185729653817398) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 67624193450011) (lf 945849385739436068) (lf 67624193450011) (lf 67624193450011)) (lf 6375989279) (lf 3490145)) (node (node (lf 1269787) (lf 891801247240732698) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 11140628518) (lf 1564849) (lf 1564849)) (lf 69826438094895) (lf 7526983229984559317008)) (node (node (lf 1384489) (lf 137447141048328) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 1126030756914511940) (lf 131405532684431) (lf 131405532684431)) (lf 1702429936633724986) (lf 6346436651858344083484)) (node (node (lf 11879686289) (lf 1098960780235407382) (lf 11879686289) (lf 11879686289)) (lf 5973385241) (lf 3490073) (lf 7527091324072197799966))) (node (node (node (lf 927837191354318991) (lf 8855392028460266979400) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001260109995) (lf 108856349327396) (lf 138001260109995) (lf 138001260109995)) (lf 1826977) (lf 3408249)) (node (node (lf 119859250970779) (lf 765703206922960934) (lf 119859250970779) (lf 119859250970779)) (node (lf 126457663258823) (lf 1107978974740906026) (lf 126457663258823) (lf 126457663258823)) (lf 9372026984762365821102) (lf 8043618164838932889616)) (node (node (lf 128654538801323) (lf 13556596744) (lf 128654538801323) (lf 128654538801323)) (node (lf 16174948559) (lf 135256305746036) (lf 16174948559) (lf 16174948559)) (lf 114852675792889672658288700) (lf 6863008536317934354460)) (node (node (lf 12685058227) (lf 1107967979624628246) (lf 12685058227) (lf 12685058227)) (lf 50033349713947) (lf 3195179) (lf 8855337962174994251806))) (node (node (node (lf 1286297) (lf 88521021014028) (lf 1286297) (lf 1286297)) (node (lf 12685107381) (lf 945866977925742628) (lf 12685107381) (lf 12685107381)) (lf 16577847527) (lf 3473789)) (node (node (lf 86441664369572614550765582) (lf 2105412) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410416455883) (lf 1098976173398458418) (lf 120410416455883) (lf 120410416455883)) (lf 139104664330421) (lf 7379409281792660979736)) (node (node (lf 61026049810447) (lf 130849266237452) (lf 61026049810447) (lf 61026049810447)) (lf 12544308438262711230546) (lf 140204578889919) (lf 7896107269240841109532)) (node (node (lf 135802102669479) (lf 1098962979258662938) (lf 135802102669479) (lf 135802102669479)) (lf 138003407855771) (lf 3522881) (lf 9150566932148176764958))) (node (node (node (lf 3691241495) (lf 765700456868823054) (lf 3691241495) (lf 3691241495)) (node (lf 12819325103) (lf 16509747236) (lf 12819325103) (lf 12819325103)) (lf 15772246187) (lf 7600743184681767469072)) (node (node (lf 1319071) (lf 82465788182536) (lf 1319071) (lf 1319071)) (node (lf 61028197556295) (lf 14093533252) (lf 61028197556295) (lf 61028197556295)) (lf 1144050661371723990) (lf 7600959361861928157208)) (node (node (lf 8781505959783715651750) (lf 1098956382189158414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441748119) (lf 3350935) (lf 9371927859933582409756)) (node (node (lf 3825655833) (lf 129752707727386) (lf 3825655833) (lf 3825655833)) (lf 14832853205) (lf 3359055) (lf 8855401018067335692328)))) (node (node (node (node (lf 42334217805837) (lf 9298239977124063477814) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924883483) (lf 1107978974740693028) (lf 67623924883483) (lf 67623924883483)) (lf 17114587355) (lf 3244399)) (node (node (lf 3959660571) (lf 10805788698) (lf 3959660571) (lf 3959660571)) (node (lf 1515681) (lf 129753513033766) (lf 1515681) (lf 1515681)) (lf 132507192058063) (lf 7379454313390888255504)) (node (node (lf 11812544678) (lf 909820588183601160) (lf 11812544678) (lf 11812544678)) (node (lf 8781650092566125297806) (lf 115462009143366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144052860663447770) (lf 7895963154052764991516)) (node (node (lf 16174686353) (lf 91269531746326) (lf 16174686353) (lf 16174686353)) (lf 16711885015) (lf 3490077) (lf 7527109338470707314718))) (node (node (node (lf 82209907429036952849072140) (lf 9298239987019668127816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9224227824150620029098) (lf 129749620391972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1777873) (lf 3506553)) (node (node (lf 10478164998020239958042) (lf 945847192018108454) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 40136939708425) (lf 111062083518506) (lf 40136939708425) (lf 40136939708425)) (lf 13577380161132323012656) (lf 7896107262643771342864)) (node (node (lf 33538124898341) (lf 82465788182540) (lf 33538124898341) (lf 33538124898341)) (lf 14027432081) (lf 139104664527069) (lf 9297978754052024352796)) (node (node (lf 16443220149) (lf 111060741341206) (lf 16443220149) (lf 16443220149)) (lf 121510733439179) (lf 3457325) (lf 8043699237328807100446))) (node (node (node (lf 1482909) (lf 93469293232140) (lf 1482909) (lf 1482909)) (node (lf 12685058221) (lf 1098989367538040868) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 3383707)) (node (node (lf 105014031999119) (lf 137449758998596) (lf 105014031999119) (lf 105014031999119)) (node (lf 128657491853515) (lf 111062620389426) (lf 128657491853515) (lf 128657491853515)) (lf 138554908508340) (lf 8043492068447412797464)) (node (node (lf 97318524477583) (lf 13556596748) (lf 97318524477583) (lf 97318524477583)) (lf 134705007206611) (lf 9445881521099733975230) (lf 8043699236229295472668)) (node (node (lf 100617327796375) (lf 8707610884998695272474) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956933029675162) (lf 3211591) (lf 8043555127638289121320))) (node (node (node (lf 118209782210711) (lf 945844441963970574) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1108015258624950308) (lf 12819292319) (lf 12819292319)) (lf 7584194605) (lf 5829873768000938803216)) (node (node (lf 1368103) (lf 84664811470856) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1108000964973576260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872528070710259286072) (lf 9298059816646293913624)) (node (node (lf 1450033) (lf 693636810550755350) (lf 1450033) (lf 1450033)) (lf 118211661586583) (lf 3547567) (lf 6862963501421172195358)) (node (node (lf 12416639157) (lf 891803990382395428) (lf 12416639157) (lf 12416639157)) (lf 14832804045) (lf 3375445) (lf 8043618180232095678508)))) (node (node (node (node (lf 43433863553039) (lf 8043744288718243676218) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393267) (lf 909824986230177828) (lf 138001394393267) (lf 138001394393267)) (lf 14967038111) (lf 3342703)) (node (node (lf 50031738740763) (lf 10805084196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 801734196724121642) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 132507191861423) (lf 6420241635954756255760)) (node (node (lf 1400875) (lf 557064) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 129755928952906) (lf 5436465225) (lf 5436465225)) (lf 1144052309766652090) (lf 8043555121041219354652)) (node (node (lf 102266796671155) (lf 97866601611286) (lf 102266796671155) (lf 102266796671155)) (lf 16711885001) (lf 3490079) (lf 8043618172535514284062))) (node (node (node (lf 114361021759633) (lf 137449759055994) (lf 114361021759633) (lf 114361021759633)) (node (lf 4094124077) (lf 137447141310500) (lf 4094124077) (lf 4094124077)) (lf 1925351) (lf 3244411)) (node (node (lf 1302559) (lf 891806195512819754) (lf 1302559) (lf 1302559)) (node (lf 14497161414) (lf 135251339690026) (lf 14497161414) (lf 14497161414)) (lf 1153054011731837136) (lf 6198808653873847435288)) (node (node (lf 90673421238059478307651596) (lf 115454224138252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1522266157846528083) (lf 9445872513899808129212) (lf 8043618171436002656284)) (node (node (lf 65424633258007) (lf 134150485868566) (lf 65424633258007) (lf 65424633258007)) (lf 138003542139035) (lf 3424567) (lf 9371873817837565493278))) (node (node (node (lf 116560313417880) (lf 115459526115340) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 1062964968028782628) (lf 4228341815) (lf 4228341815)) (lf 16846266603) (lf 3506559)) (node (node (lf 8191210140627843104918) (lf 945866983227408458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928551710733) (lf 130853829984306) (lf 59928551710733) (lf 59928551710733)) (lf 140204444672231) (lf 7527055291976643887128)) (node (node (lf 96218744414351) (lf 78069889269774) (lf 96218744414351) (lf 96218744414351)) (lf 65426781003847) (lf 1056893) (lf 8043735265026314502172)) (node (node (lf 135802505322663) (lf 97866870046746) (lf 135802505322663) (lf 135802505322663)) (lf 6241869901) (lf 3342663) (lf 7896107275837910876200))) (node (node (node (lf 117659959230615) (lf 10805755926) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325151) (lf 1126030756914511908) (lf 17114325151) (lf 17114325151)) (lf 132507057627309) (lf 7379400270195359711248)) (node (node (lf 161631833538599) (lf 97859890610184) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912858267791) (lf 16375513156) (lf 114912858267791) (lf 114912858267791)) (lf 1153058410315055288) (lf 6862900449926877265948)) (node (node (lf 3288702993) (lf 801723200399769622) (lf 3288702993) (lf 3288702993)) (lf 9076798002144061571222) (lf 3293453) (lf 7527055295275178770462)) (node (node (lf 12416622761) (lf 1062940778772611108) (lf 12416622761) (lf 12416622761)) (lf 6376087639) (lf 3424599) (lf 9297978763947629002798))))) (node (node (node (node (node (lf 40134926016521) (lf 7896161322331974303790) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622809) (lf 801734195516096548) (lf 16711622809) (lf 16711622809)) (lf 8523604055) (lf 3408225)) (node (node (lf 10330573028833030774792) (lf 747686059164614682) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 93469628776486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1135039063399170220) (lf 6420178585559972954128)) (node (node (lf 126455515512999) (lf 130849265975304) (lf 126455515512999) (lf 126455515512999)) (node (lf 131405532717199) (lf 1108015258624950340) (lf 131405532717199) (lf 131405532717199)) (lf 68727731871803) (lf 8043492070646436053020)) (node (node (lf 11879702673) (lf 10066624534) (lf 11879702673) (lf 11879702673)) (lf 5973401685) (lf 3490065) (lf 8043591150937750011934))) (node (node (node (lf 95668115996815) (lf 7822347338732888768584) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001528610987) (lf 1098976173398310948) (lf 138001528610987) (lf 138001528610987)) (lf 1827037) (lf 3539313)) (node (node (lf 119857371906203) (lf 2105380) (lf 119857371906203) (lf 119857371906203)) (node (lf 179226167328839) (lf 1062942977796112426) (lf 179226167328839) (lf 179226167328839)) (lf 9372026984762366017742) (lf 7527055287578597376016)) (node (node (lf 102816082665643) (lf 909835981346619400) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965201) (lf 130857722298476) (lf 7583965201) (lf 7583965201)) (lf 68727731888189) (lf 7895990175650529263644)) (node (node (lf 11363716799950966136868) (lf 10066886678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 52232909840411) (lf 3260711) (lf 7600959365160463040542))) (node (node (node (lf 679963) (lf 108862456250376) (lf 679963) (lf 679963)) (node (lf 4094009373) (lf 1098987168514752548) (lf 4094009373) (lf 4094009373)) (lf 958533) (lf 3391869)) (node (node (lf 52231030431771) (lf 111061479538756) (lf 52231030431771) (lf 52231030431771)) (node (lf 181424653697099) (lf 11945934898) (lf 181424653697099) (lf 181424653697099)) (lf 139104933028053) (lf 8043483061248158040088)) (node (node (lf 1433647) (lf 137447141048332) (lf 1433647) (lf 1433647)) (lf 14631485651) (lf 115457138711701987074490430) (lf 7527172387765978988572)) (node (node (lf 101717107957911) (lf 945840589646364698) (lf 101717107957911) (lf 101717107957911)) (lf 138003676356763) (lf 3408193) (lf 9298122870339612098590))) (node (node (node (lf 30238650343447) (lf 725164211931660302) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243487) (lf 15838576676) (lf 4228243487) (lf 4228243487)) (lf 16040943787) (lf 6862873421732043227152)) (node (node (lf 270365) (lf 91262015340552) (lf 270365) (lf 270365)) (node (lf 120960239378634) (lf 13556596804) (lf 120960239378634) (lf 120960239378634)) (lf 136905775308983) (lf 9297978751853001097240)) (node (node (lf 131404458746023) (lf 1125977980355772430) (lf 131404458746023) (lf 131404458746023)) (lf 103367511432038939215052822) (lf 2105593) (lf 8855419025868775440412)) (node (node (lf 9076653869361651925142) (lf 1125984577425801242) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820701) (lf 3293515) (lf 7896161319033439420456)))) (node (node (node (node (lf 24740957921293) (lf 9298059833138968330294) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439015923739) (lf 11408850980) (lf 32439015923739) (lf 32439015923739)) (lf 8523603999) (lf 3514795)) (node (node (lf 2080612379) (lf 909815645750247450) (lf 2080612379) (lf 2080612379)) (node (lf 1564833) (lf 1098969576328691750) (lf 1564833) (lf 1564833)) (lf 1648379043718479918) (lf 8043492064049366286352)) (node (node (lf 22542605918217) (lf 765703198936973320) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 1108019656671526980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204713140459) (lf 7379454319987958022172)) (node (node (lf 16174686381) (lf 1107967979624366102) (lf 16174686381) (lf 16174686381)) (lf 8120901657) (lf 3522841) (lf 7600878300367170224158))) (node (node (node (lf 113261375897743) (lf 9298113886230101524552) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001260109979) (lf 111055641018404) (lf 138001260109979) (lf 138001260109979)) (lf 1810649) (lf 3424633)) (node (node (lf 33537051025421) (lf 1157518573862993958) (lf 33537051025421) (lf 33537051025421)) (node (lf 126458200129735) (lf 1125993373518823466) (lf 126458200129735) (lf 126458200129735)) (lf 9372026984762097385646) (lf 7527172381168909221904)) (node (node (lf 128655344107691) (lf 1071967769371164680) (lf 128655344107691) (lf 128655344107691)) (lf 14027448465) (lf 114852675792889672121417788) (lf 7822239228152575868956)) (node (node (lf 134702859460787) (lf 1125982378402545686) (lf 134702859460787) (lf 134702859460787)) (lf 67626072694811) (lf 3244331) (lf 9298059819944828796958))) (node (node (node (lf 1482905) (lf 10804822028) (lf 1482905) (lf 1482905)) (node (lf 12685107373) (lf 13556596772) (lf 12685107373) (lf 12685107373)) (lf 16040911047) (lf 3506557)) (node (node (lf 87421577519247) (lf 129753177489476) (lf 87421577519247) (lf 87421577519247)) (node (lf 129207314800843) (lf 108863597101106) (lf 129207314800843) (lf 129207314800843)) (lf 138555110105300) (lf 7526983234382605828120)) (node (node (lf 61026049777679) (lf 134148203773964) (lf 61026049777679) (lf 61026049777679)) (lf 12544308438262711230532) (lf 140204578824415) (lf 8855337961075482624028)) (node (node (lf 105015642841255) (lf 1107970178647621658) (lf 105015642841255) (lf 105015642841255)) (lf 138003407790235) (lf 3547567) (lf 9298140884738121613342))) (node (node (node (lf 5838725143) (lf 801729253887852558) (lf 5838725143) (lf 5838725143)) (node (lf 12819325087) (lf 16778215460) (lf 12819325087) (lf 12819325087)) (lf 9224444023324234301610) (lf 7895891089861657165840)) (node (node (lf 1319069) (lf 82467935666184) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 1062964968028782660) (lf 43435743043599) (lf 43435743043599)) (lf 1144050661371592886) (lf 7822320290746845429784)) (node (node (lf 8781442908838841073806) (lf 111060204470286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122609976631495) (lf 3449251) (lf 9372080982320913285148)) (node (node (lf 3825639449) (lf 765703198936973348) (lf 3825639449) (lf 3825639449)) (lf 14832853197) (lf 3457359) (lf 9298122875837170237480)))) (node (node (node (node (lf 1207006484530069517) (lf 9372080996614564446262) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 94905178124558541550665754) (lf 1125993373518610468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070879) (lf 3260783)) (node (node (lf 50031738724379) (lf 1098966830100152346) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 130853024677926) (lf 1450145) (lf 1450145)) (lf 132507192058031) (lf 7600815242275805528080)) (node (node (lf 12349415590) (lf 11408850952) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125265038) (lf 129755660517446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144052860663447738) (lf 9297915703657241051164)) (node (node (lf 1466419) (lf 8707610882799672016918) (lf 1466419) (lf 1466419)) (lf 14564384921) (lf 3359007) (lf 7600896314765679738910))) (node (node (node (lf 82209907429036952849072136) (lf 9298122900026426048596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9224227824150620029082) (lf 130849266237476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1777825) (lf 3539321)) (node (node (lf 10478164998020239958028) (lf 1098969579348983846) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118761216090310) (lf 115460130095146) (lf 118761216090310) (lf 118761216090310)) (lf 13577380161132188794928) (lf 8855337954478412857360)) (node (node (lf 24741897609229) (lf 82467935666188) (lf 24741897609229) (lf 24741897609229)) (lf 16174948553) (lf 139104664527037) (lf 7527109337371195686940)) (node (node (lf 1098981675520925874) (lf 115458787917846) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 138003542139091) (lf 3391797) (lf 7896134291938117009438))) (node (node (node (lf 1745053) (lf 97867339808780) (lf 1745053) (lf 1745053)) (node (lf 16980091061) (lf 1107996566926999588) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 3408255)) (node (node (lf 122606218043535) (lf 945864784204152902) (lf 122606218043535) (lf 122606218043535)) (node (lf 128657491869899) (lf 8707773027779420438578) (lf 128657491869899) (lf 128657491869899)) (lf 2023543) (lf 9297870665461944008728)) (node (node (lf 131403519221927) (lf 16375513100) (lf 131403519221927) (lf 131403519221927)) (lf 16443416787) (lf 9445881521099197104318) (lf 7896134290838605381660)) (node (node (lf 135801968418983) (lf 765696603612069914) (lf 135801968418983) (lf 135801968418983)) (lf 9224371956933029609626) (lf 3227975) (lf 7379481348182792060968))) (node (node (node (lf 100066162573463) (lf 10805690382) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 1126029657402867748) (lf 17114325175) (lf 17114325175)) (lf 7315497005) (lf 6198808649475800924176)) (node (node (lf 30239724216359) (lf 10334978056) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300615) (lf 1126015363751493700) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710125068344) (lf 7896161310237346398232)) (node (node (lf 3288719401) (lf 8781343815899115896854) (lf 3288719401) (lf 3288719401)) (lf 135804116164759) (lf 3178761) (lf 7527046288075924013086)) (node (node (lf 12416639145) (lf 909818389160312868) (lf 12416639145) (lf 12416639145)) (lf 16980353237) (lf 3424597) (lf 7527172396562072010796)))) (node (node (node (node (lf 43433863667727) (lf 8855419042361449857082) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399583387) (lf 945853783786012708) (lf 103916399583387) (lf 103916399583387)) (lf 17114587343) (lf 3375473)) (node (node (lf 6107389979) (lf 108862456250404) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 7305712387385840779306) (lf 1630279) (lf 1630279)) (lf 140203773485263) (lf 7379472327789397770256)) (node (node (lf 1342104577880981547) (lf 130849266237448) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965263) (lf 130855440597066) (lf 7583965263) (lf 7583965263)) (lf 2072701) (lf 9297933718055750565916)) (node (node (lf 12215287987) (lf 8707664925995200561174) (lf 12215287987) (lf 12215287987)) (lf 16711884953) (lf 3522847) (lf 8855274911780210950174))) (node (node (node (lf 221207) (lf 88520215609352) (lf 221207) (lf 221207)) (node (lf 4094124061) (lf 909835981346619428) (lf 4094124061) (lf 4094124061)) (lf 1917158) (lf 3277179)) (node (node (lf 17044242358287) (lf 97867339956274) (lf 17044242358287) (lf 17044242358287)) (node (lf 118761216090310) (lf 9076861027243566923818) (lf 118761216090310) (lf 118761216090310)) (lf 9445818464107209818288) (lf 6346382606463792283672)) (node (node (lf 130304007577771) (lf 294924) (lf 130304007577771) (lf 130304007577771)) (lf 120410953392339) (lf 9445872510601273245884) (lf 8855274910680699322396)) (node (node (lf 65424633159703) (lf 9224434968838395494422) (lf 65424633159703) (lf 65424633159703)) (lf 122610245066955) (lf 3391803) (lf 7896161313535881281566))) (node (node (node (lf 1237015) (lf 141301337702412) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 1071972167417741348) (lf 4228341791) (lf 4228341791)) (lf 15906726091) (lf 3539327)) (node (node (lf 8191210140627843104910) (lf 13557309514) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928551661581) (lf 134152364916786) (lf 59928551661581) (lf 59928551661581)) (lf 140204444672215) (lf 9371729699350954491928)) (node (node (lf 131403384971431) (lf 909805195020763150) (lf 131403384971431) (lf 131403384971431)) (lf 47834326425623) (lf 1056889) (lf 8043744272225569259548)) (node (node (lf 135802505322647) (lf 8781451904489196240922) (lf 135802505322647) (lf 135802505322647)) (lf 8389369947) (lf 3162443) (lf 8855337967672552390696))) (node (node (node (lf 117659959279767) (lf 17248206870) (lf 117659959279767) (lf 117659959279767)) (node (lf 516153) (lf 1108019656671526948) (lf 516153) (lf 516153)) (lf 139104127393965) (lf 7600761199080276983824)) (node (node (lf 100617059377319) (lf 4563697672) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439695047) (lf 16509747268) (lf 122609439695047) (lf 122609439695047)) (lf 1153058410180837560) (lf 7526983236581629083676)) (node (node (lf 7583703081) (lf 82467935780886) (lf 7583703081) (lf 7583703081)) (lf 9076770979996205891734) (lf 3211535) (lf 8043564129339985739806)) (node (node (lf 12416622745) (lf 1071947978161569828) (lf 12416622745) (lf 12416622745)) (lf 6376087631) (lf 3539287) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 40134926082057) (lf 9371900848231422787630) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 93463052107812) (lf 1531963) (lf 1531963)) (lf 6376054815) (lf 3440993)) (node (node (lf 12416393367) (lf 801729254693158938) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 801731997700866086) (lf 1564861) (lf 1564861)) (lf 1957999) (lf 6862900443329807499280)) (node (node (lf 126456052383911) (lf 134148203511816) (lf 126456052383911) (lf 126456052383911)) (node (lf 131406606491847) (lf 1126029657402867780) (lf 131406606491847) (lf 131406606491847)) (lf 69827243499579) (lf 9297870667660967264284)) (node (node (lf 16174686383) (lf 1062931982679572502) (lf 16174686383) (lf 16174686383)) (lf 5973401625) (lf 3391763) (lf 6863008537417445982238))) (node (node (node (lf 113260302041231) (lf 8855365006862502707272) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001528610971) (lf 1107983372787269668) (lf 138001528610971) (lf 138001528610971)) (lf 1827033) (lf 3252619)) (node (node (lf 981886983952629915) (lf 137449758998564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 127008023109831) (lf 1071950177185071146) (lf 127008023109831) (lf 127008023109831)) (lf 9372026984762366017710) (lf 9371729694952907980816)) (node (node (lf 129205167055019) (lf 13288128520) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448525) (lf 135255768875116) (lf 14027448525) (lf 14027448525)) (lf 114852675792889672658419804) (lf 9297942725255005323292)) (node (node (lf 12416622771) (lf 1062931982679834646) (lf 12416622771) (lf 12416622771)) (lf 67626341195803) (lf 3309863) (lf 7822320294045380313118))) (node (node (node (lf 679987) (lf 115459526115336) (lf 679987) (lf 679987)) (node (lf 8389107757) (lf 1107994367903711268) (lf 8389107757) (lf 8389107757)) (lf 958501) (lf 3416479)) (node (node (lf 34636696838159) (lf 115459526115396) (lf 34636696838159) (lf 34636696838159)) (node (lf 181425459003467) (lf 1062947375842623538) (lf 181425459003467) (lf 181425459003467)) (lf 139104933028021) (lf 6198817661073102192664)) (node (node (lf 25841409253391) (lf 108856349327372) (lf 25841409253391) (lf 25841409253391)) (lf 1744981) (lf 140204578889967) (lf 7600959364060951412764)) (node (node (lf 135802102669491) (lf 10335059994) (lf 135802102669491) (lf 135802102669491)) (lf 138003407855819) (lf 3473729) (lf 9371909846634584522782))) (node (node (node (lf 47830836387863) (lf 88520215789582) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 15972810788) (lf 8523341855) (lf 8523341855)) (lf 16846250187) (lf 7379382255796850196496)) (node (node (lf 270361) (lf 4563501064) (lf 270361) (lf 270361)) (node (lf 129757137731789) (lf 1071967769371164740) (lf 129757137731789) (lf 129757137731789)) (lf 140204310323415) (lf 9371765728147973521432)) (node (node (lf 131403384938639) (lf 91268994875406) (lf 131403384938639) (lf 131403384938639)) (lf 119311441748167) (lf 2105585) (lf 9150566931048665137180)) (node (node (lf 9076653869361651826838) (lf 9224263834251578359834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3342667) (lf 9298113868637915480104)))) (node (node (node (node (lf 42333143965709) (lf 9298086854736732602422) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949035) (lf 1071950177184858148) (lf 67623924949035) (lf 67623924949035)) (lf 14967070935) (lf 3539297)) (node (node (lf 32437673631771) (lf 945844442769276954) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 108862791794726) (lf 1548449) (lf 1548449)) (lf 1648386740299874350) (lf 9297870661063897497616)) (node (node (lf 101166882300070) (lf 91264028819464) (lf 101166882300070) (lf 101166882300070)) (node (lf 8191291231262545068174) (lf 1126034055449444420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139105067032763) (lf 7600815248872875294748)) (node (node (lf 11879653521) (lf 1125982378402283542) (lf 11879653521) (lf 11879653521)) (lf 14564384981) (lf 3375389) (lf 8043600158137004769310))) (node (node (node (lf 9346855575561) (lf 8855401035659521736776) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260044443) (lf 115454224400420) (lf 138001260044443) (lf 138001260044443)) (lf 1810641) (lf 3449251)) (node (node (lf 51129237069837) (lf 91270270189606) (lf 51129237069837) (lf 51129237069837)) (node (lf 126458200178887) (lf 108863060230186) (lf 126458200178887) (lf 126458200178887)) (lf 9372022478413690945710) (lf 7600959357463881646096)) (node (node (lf 128655344124075) (lf 14093533192) (lf 128655344124075) (lf 128655344124075)) (lf 14027432137) (lf 114852675792886373586534460) (lf 7896026204447548293148)) (node (node (lf 16443154611) (lf 8707754997987748134934) (lf 16443154611) (lf 16443154611)) (lf 67626072629275) (lf 3309867) (lf 7600977379558972555294))) (node (node (node (lf 1745049) (lf 17247272972) (lf 1745049) (lf 1745049)) (node (lf 12685107357) (lf 1062960569982205988) (lf 12685107357) (lf 12685107357)) (lf 16040911015) (lf 3539325)) (node (node (lf 122606218076311) (lf 130852689133636) (lf 122606218076311) (lf 122606218076311)) (node (lf 119860593524939) (lf 8707755013380910923826) (lf 119860593524939) (lf 119860593524939)) (lf 138555110105268) (lf 7600770210677578252312)) (node (node (lf 97318524510375) (lf 135247849619468) (lf 97318524510375) (lf 97318524510375)) (lf 134704738771155) (lf 140204578824383) (lf 9298059818845317169180)) (node (node (lf 105015642841239) (lf 1125984577425539098) (lf 105015642841239) (lf 105015642841239)) (lf 9224371956933029675210) (lf 3178821) (lf 9371927861033094037534))) (node (node (node (lf 47832447049751) (lf 88520216051726) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325179) (lf 1071986461069115428) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 8043465042451602014224)) (node (node (lf 1319065) (lf 909809593067159560) (lf 1319065) (lf 1319065)) (node (lf 61028197556239) (lf 1071972167417741380) (lf 61028197556239) (lf 61028197556239)) (lf 1117028512710705334) (lf 7896107267041817853976)) (node (node (lf 8781505959783715651726) (lf 129751902421006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 122609976631447) (lf 3482023) (lf 6346436652957855711262)) (node (node (lf 3825541145) (lf 801731996492808228) (lf 3825541145) (lf 3825541145)) (lf 16980353243) (lf 3195219) (lf 9298239969427482083368)))) (node (node (node (node (lf 25840603766799) (lf 8043699252721969889338) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916399648939) (lf 97861098684452) (lf 103916399648939) (lf 103916399648939)) (lf 14967038159) (lf 3285391)) (node (node (lf 3959676955) (lf 91270269943844) (lf 3959676955) (lf 3959676955)) (node (lf 9445588753034933305504) (lf 134151559610406) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203907735759) (lf 7895963147455695224848)) (node (node (lf 101166882300070) (lf 909824986230177800) (lf 101166882300070) (lf 101166882300070)) (node (lf 8781650092016033906830) (lf 130855172161606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144052860663316666) (lf 6862963500321660567580)) (node (node (lf 3959873587) (lf 93468555034646) (lf 3959873587) (lf 3959873587)) (lf 14564368585) (lf 3408159) (lf 7822257243650597011486))) (node (node (node (lf 82209907429036952849055752) (lf 9371909876321398472788) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9224227824150619963546) (lf 134148203773988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1712289) (lf 3187075)) (node (node (lf 12684861595) (lf 1125991177113255974) (lf 12684861595) (lf 12684861595)) (node (lf 118761216090310) (lf 129753781469226) (lf 118761216090310) (lf 118761216090310)) (lf 132507192107185) (lf 7600977371862391160848)) (node (node (lf 59926403964965) (lf 97859890610188) (lf 59926403964965) (lf 59926403964965)) (lf 16174948497) (lf 9445872513900345131196) (lf 7600896313666168111132)) (node (node (lf 1499191) (lf 129752439291926) (lf 1499191) (lf 1499191)) (lf 121510733439131) (lf 3424565) (lf 8043708244528061857822))) (node (node (node (lf 14295670941) (lf 10805084172) (lf 14295670941) (lf 14295670941)) (node (lf 12684992669) (lf 1126010965704917028) (lf 12684992669) (lf 12684992669)) (lf 1108016365720617126) (lf 3441023)) (node (node (lf 7010483411371519295630) (lf 13288874054) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1679437) (lf 115460666966066) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 9371657641756916432920)) (node (node (lf 131403519221903) (lf 82472901722126) (lf 131403519221903) (lf 131403519221903)) (lf 1098999269854716114) (lf 9445881518900173848766) (lf 9298086840443081441308)) (node (node (lf 135801968418967) (lf 7305676349792728727578) (lf 135801968418967) (lf 135801968418967)) (lf 9224362949183415074970) (lf 3260743) (lf 8043618178033072422952))) (node (node (node (lf 117658348617879) (lf 1062938032275816462) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 1099009158747635748) (lf 12819226783) (lf 12819226783)) (lf 139104396091597) (lf 6420169578360718196752)) (node (node (lf 161631296618535) (lf 91262015537160) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912858300559) (lf 15838576708) (lf 114912858300559) (lf 114912858300559)) (lf 136905775554777) (lf 6346391615862070296604)) (node (node (lf 3288719377) (lf 747680004066017302) (lf 3288719377) (lf 3288719377)) (lf 9076798002144061571270) (lf 3293449) (lf 8043555122140730982430)) (node (node (lf 12416639129) (lf 945847186716147748) (lf 12416639129) (lf 12416639129)) (lf 14832803997) (lf 3490133) (lf 7600977387255553949740)))) (node (node (node (node (lf 1216014783430656015) (lf 9150566947541339553850) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105015911276715) (lf 11945787428) (lf 105015911276715) (lf 105015911276715)) (lf 14966972575) (lf 3457393)) (node (node (lf 120409073885339) (lf 111061479538724) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 97867943788586) (lf 47834058006599) (lf 47834058006599)) (lf 131407411798191) (lf 7600833256674315042832)) (node (node (lf 163830319906859) (lf 134148203773960) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465169) (lf 134153975529546) (lf 5436465169) (lf 5436465169)) (lf 68727732084845) (lf 6862972507520915324956)) (node (node (lf 12483723443) (lf 8781451902290172985366) (lf 12483723443) (lf 12483723443)) (lf 1794139) (lf 3162407) (lf 9150422816960100646942))) (node (node (node (lf 417815) (lf 88521021014024) (lf 417815) (lf 417815)) (node (lf 8389107771) (lf 945864778902454308) (lf 8389107771) (lf 8389107771)) (lf 958573) (lf 3309947)) (node (node (lf 34636696870935) (lf 909824992068845618) (lf 34636696870935) (lf 34636696870935)) (node (lf 14497218761) (lf 891810587452407858) (lf 14497218761) (lf 14497218761)) (lf 1153054011731607728) (lf 6715317487938654404632)) (node (node (lf 130304812884139) (lf 130849265975308) (lf 130304812884139) (lf 130304812884139)) (lf 119861130461395) (lf 69827243729007) (lf 9150422815860589019164)) (node (node (lf 93696104730989123407855638) (lf 801725399423025178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 138003676356819) (lf 3473723) (lf 9298113863140357341214))) (node (node (node (lf 2080579607) (lf 1318924) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 1098993765584617508) (lf 8523341883) (lf 8523341883)) (lf 15906726059) (lf 5756068777307456864272)) (node (node (lf 8191210140627843072142) (lf 1062960573539254346) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114947084) (lf 13288128580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204444672183) (lf 7379517368183718068248)) (node (node (lf 105015105904783) (lf 945833992576598030) (lf 105015105904783) (lf 105015105904783)) (lf 65426781003799) (lf 1056881) (lf 8855401011470265925660)) (node (node (lf 135801968320663) (lf 10335322138) (lf 135801968320663) (lf 135801968320663)) (lf 6241869853) (lf 3195211) (lf 9298059825442386935848))) (node (node (node (lf 1253401) (lf 1062938032812687382) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 1126034055449444388) (lf 516145) (lf 516145)) (lf 1135039063399416012) (lf 8043483056850111528976)) (node (node (lf 127005875314855) (lf 111055640756232) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 16778215492) (lf 131405532717255) (lf 131405532717255)) (lf 2056315) (lf 7600770212876601507868)) (node (node (lf 7583703057) (lf 891795194289356822) (lf 7583703057) (lf 7583703057)) (lf 9076798002144061472918) (lf 3244303) (lf 9297942726354516951070)) (node (node (lf 16711622837) (lf 1098969576328445988) (lf 16711622837) (lf 16711622837)) (lf 8523604059) (lf 3539291) (lf 7600959373956556062766))))))
set_option maxRecDepth 524288 in
private def p17367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ae17985eb09652f6e30b85a497b315b427a4bd7808a277a5e4c35b054518b63168542802b04e400a448d85620d64156447583c601d2239cbc90bcd11c6239847108ea123408f856b0c352f5628c851504ea15821d8c40107612f4e1da83bf08712f460238a1e979f0a2c14881e4979b16042d74bcb830a05aa30cc1bd01f511ce16286190bce11cc5e4c56b023d2f1e012832d06192f160a5811e97870ba431c4bc1828e03ea5cccb33023d2e5e221844114612e160a3811e96fb0334012421b8436067a549c27301bd232e0178014914b06bc307457b8af616ba3d2c1670209191e0e981a08c5f074c5c9462188c22df2307c22d033d18362218a928c130bb415246078962108e2b784228763038c1d846058ab6229205ac0e50169164e07285928c070e2c5cc45ff8abe17fa296c55b0a5918060fd8b8489eb157427a44f38aba13ca059c0e5016515062ac85408a8715642a144f18aba13c2294c55b0a5112d62af84b4810b039c042408181ce0202041c0e7010514ae2ad852a8a5f156c29745278ab6149a258c55f0961166e306859a8af718042bd45778c0215da2f6c6210bd916ce31085b28bf718bc2fd45f58c5e17d22ddc62f0b75012632380488bd3191c2f445bd8c8e16f2211c6090845172630384228b8f181421145878c06108a142c5c90509159e2e382848093161c02440c981c6032201ac0e90069032e07180ca8ac315845cb403381d200ca2b2c55f1195158e1cb87a4807703c401d403981e200e205cc0ed0171037e07580de81b703ac06d44bf8ace12fa25ec567097912ee2b384ba8a7b158c29e44fd8aca13f22abc5610aad13ee2b284fa81b303ac06c40dd81d603722aac5610aa9154e2b085528aa315842a8453b8ac614ea29cc5630a7114de2b1853687f3095c1fc45cb850a108c30785ca9637110c58d45c38b860a122e6c2850b9a172a18bc0cd004d0c461ad83a9168d05c618b8429062105b60b6828b02e12efe0ad802c8c7f0b242f2c50b0c7e17925dec15b02112dde5bb80fa8b0318042c04bbb86c20a92314c1b7040e068230bc6170c5118f630b863c9773013c03b4bb7845206825dac2a5167a16aa5d7c2a5091a184c2ea45d38ba603ea313cbaf0549184e3138612976714fc2854bb1875e0b225d7c5d5175b14fc3138613091d048609a81209757074c03e4ba983a604640814ba787920d12320c0cd00f9170606680aa8b6316c428585c10c812e965ce819e974714fc247404b809601d231cc0cd0059184631c861097430ba41644b9f96b603ea5cec05301450b6e16d813916d32da409046a58d4a1adc00e868a97371de43574b9981ca07bc0424619891a0b145a58618972f104c2ab411d8372083c07d8b3102390aee0e781a104da01d215cc2b908660aea5b5c32f07da10e2259c55f096517fe0bc84b08a5b0924296459d88462e5c06543b181920ec42ff859c90470d541a145a98b5203e23d1c15b025d16163068584806705fc19280328ed70dcc03b459387d2092429780b30c9a18342c94743857e0aa22fbc5f70ed61d0c04d87088bef17dc3d1809110452136224884c8f9f06bc0cf45738ae61672329cb6b096917de04a808f0f9d162617382ce806f039c04280370b07162431785828ae315c42fb45b98ca616e22c5c60d0b1502260388088972f165430145ff8ae617fa30fc61d0b2b194c2ca456f8ade187a465c17f064a12d2452c24907d213d4297862b0c8b191c322458d914a112446544ad8ae61632255c4ad087612aa5cac22903352e4e11681a0972308b40514b59889a0aba3ffc0cd014918de07b859f8012167c2bac6370ae916a62d48b5905451c760c481188e2f1c5c11f823b0e391c5e38b82470e811e9619782b6822f108c2a086510c0503f60c180fd022d13062b384c08b8b171414247798f4a006c00c87788f4b1e9400b87fe8c5b2e44142460f8ae6183a2b6c56d0c590fe607683f90171182e2b8860b08452e462e186518ca6194252bca630756295a2dac6470b692e3e22d8482909f088c0e681a0909b213c4268296971b0624454c2530281229e45388a9052d16de31785b6971711a421e4b8988b62e1e22a843c970b094c0c482969707116c21e48ad915622b414b4b4d858a2d340904b8188c2113c21e408981de022206bc0eb04da035a2bec57d0c72177a31fc6010c7d2dfe2d085de96fb113421e4b7b88d610f25bcc46508792dde01085a30aff189c2bf4b7588d60b525b9c44b08792dc6234822b025d2dbe230843c8b23113453345458ab2151205ac55b07d20a1405a85c50c8e16425b6c55f09662dae142861f0c42171a31dc6270c7525060d789408bf3194c2fc45eb8c3a194c2f54b69969a0b1a2e9c5d30541176630085d896cf05140914b65828e048a2b5c56b0b612d8e1648b61969a048a5afcb4505412d762b585a896b716a41528b598ad6176a5abc6390af92d561b9807c8ba7176430085a68ad3174c2b485df0591178631385e08be3185c2f84b538292047a5a8c14d01f515e631b8578969f2d2c1644b4d8b5e2d2e30085e496930bac5a3c2c9054a2d1659e85de8b9f18dc2e74b43809e01ea5a0c1b701f52cfe5988122967b18e42e945ad8c4e16b259dcb3302452ce61b98344966f052459acb2d166703ec598c5ab0b4318e42d04b2f85d60a92596c1490245) (ReplayFast.packedGroup 6 0x1aac410873b0dd2206c405855b07d209241c3840703d60984260881d02fe0c942e5403189fe10ac146855309aa1554218828f0a7603ac07080ef07420eb41d3827d04fe147c2ad803101220a045fc8799070e17242fd83628063156c07580ef00f203c407080ed0df619e4395873900ca07ac130838706c621fc2fe85f90a4612b42e185870062020a13ec0eb01da125a105cc9d08620a3c27f853b01d603b4105827d092f026c04a85050e0d09f627f842b051a154c26a855501e203b4312827d09e20a040488679064a0c7c39e84970e6d13c613f838d03e210c414784ff0a76147c2ad83a7074203c407080ed086e0a543058633098213c429085cb0932024433c817f0e79126607880eb0d0e05fc3ce427d88620a3c27f853b0a3e09fc215828d0aaa121c2a984d5093209f2312c0eb01da1e7c048873e8a3f03ac0768740893303c407682810122099433c871f064a126439e428181e203ac3438325063e1e7424b879484ff03ac07680ef0d820244364427d84fe09f414083a7074203ac07080ed086e0a541c6860b0c66188c26084f10a3e12c43ce80910e79082e27f842b051a32742aa84870aa61354218828f0a7603c407580e1086e0a5407784c11952082c3cd86ab10421ba440f881d0ab609240f8838d02fe0c9431284ad0b9a02fc040420b81e203ac070820904161b4c04787cb0f9a1a3465387c8995303c407080ed01de1cec3b487670cfe1b143b282090416329e2ad81f1071a05fc19285cd0c4b18d431284f10a3e12c2652c767011e1f2a651c08f07d21f32369c0eb01da03bc369808f0d8915b62ae81f1071a15b42794ca18982207264fc437052a130264ec0eb01da17dc218828f09fe14ec281850101d61e6c64dc0ed011a1cea281c0eb01da141c2818c068a0303ac07685010e831d043d045e584220ebc5d8853f0bc9326610c819e992f0afc19a832f090932560ad810481730fc405c407380e6106c06d4c9383fe132427e4c91831600ea5acc46502c204ba42ecb59186a2172194c1df18850ab61568329055d2fee5fd8122991f0b4c19382d4991b116c29885188927124c19584be991708a46124c898842154a643c15f02a20a5a60ac19f03e606823a1c42708521d0a2b4c2eb0ad22cba5eec32717ba0d1460a8342990b0d441b5833e9907118c16a41d1844607440d04c8186b201da468c8d1088e226a63cc44910cd235663c88d498ff03c4075802698fb03c40758c7b8602009a63cc3c9111531de44582b3107d227e224889e98eb22e4224889898e71124457476b81d603bc3b54c71889222822c7c0f101d60092059c0b3019216542c74c6f849214aa636c449110531ae1498295021d31a60fd81f3020d319e14b821903c931960ad81630461160e0ce824b03410e060f8838d010600d62c1803486fb0e04213837c87c30c841f085c881fb07d407e4c6398ca068406bc0d704da03741b78c6298cb09cc61480dd18c710541a24c61872e0e3c15644e9884a10bc189427584ea1064274855698bf0c0416844a9855e12a425584610d391e9622787a498bb114c21e4c5b88c60c1416841d983b2042262cc01f0afe17541504c5784f6108406e43ef87de14ea62ac32d0075314e20985110aa53146235827904de04ba60fc46b04e2307a20ec41d04ea154a627c46b05a22dd415582af186b103c61a4c4d88362f92625c5ff0a553126232812a988f11ac612812b04d6060c14b4c45871e0dfa621c44f02ce0422620cacd05662b1261fc327062508061008074987b11540844c2d82b611942278c2d0f4530ee1e38344987304bc126812a986f0d045f48344895f119422784ae986b0e445b54c3385de0b2230ac6170c2930c62358c2f88aa04bc616c105025609a40fa8c22985704bc611812a985309cc039841b01bd309e17782c90afa0082612c46b0259308e0c4824d052d308608281030876307e134812e97fb03ac0778bfc983b03ac07682290145306e07880eb0935306611583d28937056c01241878656126c0c384be982f115415544838876120c2408331097d30561c78c13882e10e2608c26d082a028406d4c0f807606140954c0d872613ea38cc3750681080e10184fc8d3b106413a84e90aa515ee2bd800f00261a722bdc719002219ea0c9c1930075005609c80150af6047a605c3c705a52f761f683f3068516362c68bdc97a716345e94b6b8b1a2daa300c58d0c0110e62c68438852f163414b44bb897e12ec0c38c09827a04aa603cbff0f991d060488740980b118c21e4117881a099c08b4c0384ce150a35fc6f900ce1afa3bbc3cb01491dce37b8777012a1dca239c019002e11ca600c213024515a61d7856897ff2084047876897fb074c03a456d8ada17225fdcbcd00412fe63cc878700d21b225fbc2ed16bf2d7c1624bf585d22e7a5f9c459087911ce23982c497e302f401045b18b62048a5f7c14d01ed0d261a4833a8c3b117c21e45ff8c8a171a292c229025d05e60bc85ff0c3a188c31286510b9a182c2928542894b11642524bed83f213ea5f5c24f01712fa61f583d497cf05b40b78183020d2f9613b80dc97c70f2c1a14b35833e067410381b716692f86016802710fb061401d487b90fa21ec14b447185de052c2384bdf87960d125eec25303020a5a42ec44d0555216e42e885b052d2246448888f052d)) (q (ReplayFast.packedGroup 6 0x130c018846f01c2031431586330c8a182c192873d08ee11ec28f87170a5d031601b827f012a18940f8838d0182130c27a409b806e09fc04a862503e20e342ae803108de03c407580e101220f7c343809b0a3e03141d783a701fa1e4c23b879d064a108c2b240fd8642003c2e385e905bd031607580f10d0e00c40608c8d098600dc23780ed09ea18c42b785650f3a11dc23c87930ee60044430409b806e09fc04a862503e20e3401880c1098611bc30240958062030464684c3006e11bc14980eb01da0a3c14a828d01fa025413f809b01220f7c06285f70502147c28082490a4e19242db85f503461e5c1c5834d0892229a0d1c4c301d613243c181ed034a1124469409b806e02540188c8d098611bc07580ed01de03142fb827d01d603b437d8267080210d4149851f0a020f740d18526812b00c464684c3006e11bc21a829301d603b404a809b018a17dc28383ff04be0a04383823f0a52068e32186510a82135427d40fd886a0a4c27d8037040603f4105855f0da600c40608c8d098603c407580e101da090c047823d0d1a096c0bf80c50bee07ac2818211098e068c3c241eb81d603b401b8031191a023c06285f704b608f426a86d3098611bc07082810186328c29786430c9e19442e6854103d610143c784e50f810a0607680ef04f9090e0608037040603f4105855f0062323407880ed0cfe05fc47180eb01da00dc0188c8d018a17dc382825d0da6130c07082090a0608442638729034707b42e285b5034503f607e8030841703ac0768765011e1f2207ec0fd0415080e075879b193600da07ec437052a02b425f40c588560a342aa855309b62fca05fc037017e207a061c03701d603b460340c191c2111446440bf81d603b465240bd81d603bc03b40b586e20d12057c305190502b622c8b72814f05fc258409382fe0c9430340658a7e1362018c031006f03ac07680a7112500c6018809d006d00c607880eb086e0a540328687015a327c01b827f006218941c680e101d603b403286fb07be024c05785f707fe182c311863303e203c4343879d09ea10fc2b240af806e09fc018862501d603b403286fb07be10ac070828d015e02d42ab84d50ad902d621b8295098203ac0328487012600dc13f80310c4a0e3407686fb07be0384057860b0c461e7424c84b2815f00dc075806507f60e941d183fd0f321e54057849d094210f2057c42b051a155c2aa84e7015e119c21e40af885610dc186837111b500c604980eb00ca00dc07680af016a00c41fd83ff0f320d8c2fb409381d6019421b82950abe024a05ac0eb00ca03b437d803704fe10d4149838b070e1e5c3cc83630bee327c24c80bd09f613f464984e5098a1e0c3c3851f048607b413180b4817b03ac078868701da1bec21b8431001e0b9c3c940af81d603c43438437052a02b61928092806300dc07580ed00ca1bec1ef80e10c161934018409389821e72018c03701d603b403286fb07be00c421a82930126130c27e409381d603b437d828f086203bc63787a104fa14f2032c099006f019421b8295006e3282040c40d180500de07780650dd2024c40f838d03e212b4076873b01e21aac075879b0526038414a817f064a020401980ad006e000408c87d6810303bc37480f10d5603ac3cd80c3017e099413083810ffa202c00080fd0fad00ce060832502fe172c14280af0b0a162c01980bd010103060bf80c501820a142c58080812712b403280ef0dd203b407886ab01d61e6c01884350502125c0f781eb03da1f5c4058809193e024c40e85f7064a103410180ef0dd203b439d80eb0f36038426184c9098e20645ff83e50716312a256c06501d61e6c01880ed086e0a542af85590ab620ec40e85f717fe143425e84910879125e03284df0502125c07786e901da1cec07886ab01d61e6c01884350526038414285c50b16191426e87d70002180c40c84ad09f9137603284df0502125c07886ab0062327c26e83251039137e075879b01da099c13085f70126202a140c0ed00ca1cec075879b051e10c4120824910120a045ff44dd81de1ba4076873b01d61e6c21a80e1050a17142c58645040612b440c83e50716172c0608080895b130c2628bff07d214aa24bc0f10d5605fc64f881c86c710d414984dd09f5096e07580ed04b6097c3c780930bed0a06263853c841710d414984fa812710d414984df09f5019604980ed051e10c407780650ed214f4105827d898e131402d420b88620a3c07680650ed214f4075870504ba1b4c21b82950ece13043b2820b0476050c38d420b81da03c433f817f071a07c42ae84c3037f0384041c5cd0c6a13d2032c0eb01da1c1412e86d3047e01943b3851d03e20e3404185170ab603b4078867f0856038421b8295051a13043b2817f064a173431a84f316da13542438556810700c447140658a3a00c4032851711c5019628e842b051a01942ab855308c21462032c23f0ab6147407580ed0e0a0974078867f0da600c40708437052a03bc26a84df09ba1cc403c806503d622042a38519097a11a43b2887902fe08342e185b9037d00c621580eb01da0a3407784ff193a154c2aa844b0416137c26e80790062020c10986d30502023c3ae873100de09f2140c0eb01de01e43c787c100d209f65bc8878810703ac0778431051e13fc29d80f101c203b421b82950f36) (ReplayFast.packedGroup 6 0x273c4e283a913850eb652b83af075a292a1c7c46b043e0564097427f84fe0e3a2c5c46b025516161ba81d700f9159e0e18567033915ce2ef856d8c222e8a12bc2570145159e0e281fd00e90df61be837b07220aaa2aec27303410f5e01283d70051050e0a1845f025d154e0e981028a8b08a4094454389a613341cd81ff09f5091621d824505a50e3e1c782008a770fac1c7840f087114be16c82c68a5b0cd423f44f989f20e7403d807704e6078a102c39d040a13ea295c45114d511a6159810d0b510f7e22683de8127157c04941178ab2045a12dc46704b5058e2298162870311a41c041bf983606fa0bcc55b02f114a6010839f040e02ec055424d849a08c2289c5310a25072e229815b1836072c64a815b02c630aa11fc301047d148e18082ae8a4314c45c7451f83722f0207ec0fd0051147622489848a2314c4240450d889229021f0c46707c10e9e23383a683b705245a0416383b6058c084450588c62dca281c441159d11de31d84768a0314c423f44fd8892271a27ac445139513ce2248a1e827f117c09f821d025913c622284491449139e5ed806489cb10642a842fd88ba0bf2241c531191a1454241828b0ac1137e29f85b089bb09ec2ab44c9889229b2263c44514f90fee29883fb1919131629884d2897b06e45a844b3873e3232258c45d087912be22484ad888a29a2254c44514fd12762228b1e86af11042248a64836b10d42188357036912662248a588773052c09142fd85ea0bf421c82e307720b4a24bc2d9026a2da223ecbed09a111ee2d380f888f306dc03c423f855608fc15744778a3a1422211c61700c9082628e84d282bb057423282088197151406585730cb908fe63e8301047e317a1ffc469025d0ff6634858c87f7144c137855687cf07fc60642df88c60b7a09bc137023d0bee18482fb08710f861e682d2836b03bc14780ed052606d402d43df8616059c3d283a100510f761088ab0837706ec03243d985da2d1a1ebc41f01b5095e12b812c874f0f3416a43a582960bc45d743a3821207d408243a1831e0e320e5c1cb02110e36082810903ea04621c5c2b305410e1e0ef8106870308ac0964185830a0a5a1b5c1c302110d8e1ad82a4869b075c5c9433784e21632190c2b30545080616a8c8f182507260e48201020d09de13b80de85cf0c3c208841706890b7e17f82d510ba0b4214cc1d303390a160ea819c8503084c596427f87d60fcc169427d86d60d0212fc22b033d096e1e381a5048b2f7416a4243873e0d12120c229033d08fe61a82d4847b052459a409381d2024a11cc26918cd045e0718116841711342544209985e30f2101c46116e507c60ac8c2083db324460741eb986230f208ac55b0b25029e19280a6822704541488112837f30b462141a588ce302a0d1c15d095d064e11480aa830f0fa4296403784de00da039c27300e505ee1cc8c9282ef1154157413b84f6322207ec337032503861378c52818b11ac09740c3873e03061ac8344817f0f6421283d68163113c0aa8108813705345a8848f0c26168a04ac45303be0422041c1d7033900de28884130aa900ce1f4852e806300dc01880f101d6038407680ef0182130c6468095013602fc2ae80fd02761e6c37486ab018a0e342fb840d0066091412080b104921fcc4048821099611f440c881705320f842fa834c8067026c075813b0f3603b401b80310182323406285f704ce025405f80ef0dd207c41c680f10d56157426180e100661fcc0bd80828067026c09d80e1006e03ac3cd80f10d5603f407786e9012a02fc2ae81f101da00c40608c8d018a17dc133838d0066207420684c308de11e423d80c3102e0fa429783210bfd04ee07e8095013602fc2ae803101823234261803708de03c407580e101da10dc14a86d3011e08f40f8868d018a17dc12f81a3041604ec0618503194631bc321864f097e19442e6848702ee150c3be8409030e1eda09dc03701360384018846f012a02fc07e823d0da607c407880eb011e1a3407680c1191a03142fb825f0346082c2ae847708f21ecc3b9800f02f621842b382130b6604ea0d1c55d02fe0c9432940fd812a026c05f855d0062030464684c3006e03c407580e101da03bc39d867f0d8a1c141c681f1018a17dc20680fd047608fc11c871b0ed21ca423e84cb0ea61d6c5ec83e081fb068c07580ed01361c1401b80310182323406285f7081a1cec12e8095017e03bc36281f1071a03c433f855d098611bc07081a502f605fc07e871b0416030c23d85290ea6191419083e70b8d06962ae81be834703ac076803700620304646809b018a17dc39d870504ba025405f80ef0d8a07c41c6855d098603841048503010603f607680f10cfe1cec01b803102f605fc38d847904150316215828d01f9026e01880c1191a00dc21580eb01da0a3404d80c50a0e17dc07ec555015a154a062c03101823234471409b812a00c406084c3006e11bc07880ed04fe18941c681f1013619e406280fd0e6a13d431586310c8a15bc2b2873d08ee147c1ee852681fb03ac07686fb080203c433c827f03e20e342ae80e106420f6c07e40c581d603b404d86fb080203c433c803704fe025431281f1071a157406084c301c20e840628735064203f6305863309e9031601b83a101d603b404d86fb080203c433c827f012a18941c6855d0182))) (q (q (ReplayFast.packedGroup 6 0x3b40528c7f061611e4174889d026a043415242cd852a0a3415e816b01d603bc0b48075036e01dc1ac8293051e22b4185847911750af6075857b02d10a96018820701e203ac07687d30ede1c2c348800f01222d344464169859a04041528295051a2ff40b48431086e0b942fc842b05ce0c3c32483128203012401882a501d603bc03a81b700ee0d643188295051a04045fe8169086a10ac076828f014a08dc23382d305aa0af417f83770686208c63585630b92212418a88b5088e225a18ac0f101d60c542d486930faa1dc400b8870862b043445142bd809200c4146828f01d603b4052823708ce0b540778077020210ac21b8315054e10f2152c049006203ac076828f051a02941184101809200c407880eb01da0a3c14a828d004a009c182816b17fa0294632404981e203ac14a828d02de2ff41528049004a1734013404982de2ff4152804906721dac1e383c9051a0a3c11b81a1036e040415e80bd069220f4234c86708d221ba1a4c04902de0af405e8bfd054a0ce43b583c707920a341478237034206dc08083c9051a0a3c1e38237034206dc1a48843113211a445c4349828e2f042d385a30bb216b415188e3180231dc44442bd82de01245fe82a5078e0f24146828f046e21a44558885116e210410980f101d603b415e8687011a19e215ec02f10a1040645d88d510e2236410982bc809303ac0778c8102de2ff41e780eb01de01d40db80ed18ea012441e8847028e2f04022883f0146081c59f404981d605bc14a828d17fa05a407880ed051e012410380a30202011443281470282220c425802f026a1a6a080c29301e203ac076828f052a0a34439885b1122051c0178677011e1a12024c0eb01de01d4318810100ba0a4c07880ed051e0a54146834910e6216c0a3802f0cee1a1435080e10d4e0234024840d04ce165c0644349836e0e7c07580ed094601140cc81af014622244418895093e0d22251c39f01da03bc02d8347067617bc2d0849f1782219a24fc5ef0b42043407c43cf98e6225a173c0f101d603b430586a505861fc400687208587005c00d87ae854b05bc21580eb01da10c415283d117220f3a152c8dd0ed617e40b78bfd073e03ac21b8295051a03bc15288bb093e0b9c0b4886b0946320416144a38c16214a24fc28d05260a3c0b78bfd052a22b43b588bb01d603bc03a81b700ee0d6423cc0f101d6009423c8026854b05bc5fe876b054a0a54146858f02d631fc24f84a3087915ee0788024854b1dac0b785f917fa0e7c21b8295051a0b9c0b482cd054a22c405e83d8854b1dac1cf8147054a15ec163860b10b115ee2ef85e70b4211d62b5830d978218a45b242a5873e0bb416482a50bbd0b3663c886e857b22c40d1c62516c902f61ac80bc82df230c080c64f0ed611d407880eb01de19fc03a816f061a009c01282cd020210f20b7c64f08ea05bc1e48043112505be327876b034605bc2158437061e10d415a80eb01da10c42e482e50af6010c44980a3024a0af20b7c42b086e0c3c14a828d02de0af22bdc57b10bd068e327876b0b9219fc327876b085610dc18780bd01d603bc03a8435056a10c442f82e50af62e042fc869d034515ee07880ed0af61d14356800d0fe9049e093843c88eb0a3c0188195051a1a34118864f046a0d141ba84750ed610ac21b85c516ea0c5433f844f17151716327828d051e0654018868d046a08c41a2837508ea17145c54475832a0a4c07880eb051a03bc24d84748b8b193c3b585c9086e10d415a868d08560c3c33f80eb01de01d408085c500862192346c0eb01da0292161c2ed0c122d14161467f8c9e065414980eb051a03bc05e807506ea078a33ec2eb16bd197608680f68c9f011c3274653836e01d2327cc71118d192621580eb01da10c4226876b0c9202945b783ce8c93188430145fd885603ac07684310bfa00c224fc42b01e203ac21b830f093e0092318c0eb01de18c2305c0f101d6182c324864f00261a0c00e869a8c9f03c407580ed0cee0074339464981d603b40088019001e1bda305c649001e182a324c0f101da1a7c009867c8c870bbc0a58ba28c6b113c5f94633807e010446042bd886a10dc15e85c90b8a21d2318c1d700e917262e488c88c572e14312cb31178111e60a28bf4854b03ac0778b3d0b420a9407d835908f1188e07580ed0145182e07580ed0e46005c37f460388560a3c218828d0c05181e2268bf28c0b0a4c1478295051a21ea185c0f101d60c2c0134603846e0f5401845fd81460f422fcc295051e05022fbc42b01d603b421880a5014608bc1e745f585e20a922e2c0f101d617122f4c45108791736182816a8b97051c07b45c990920acc46b45c58ef21714351801d0d11171607880eb17350c3621580f101d610dc012802702ce0c3207fc0ff0339170e0d0828b04d62ea22aec26d0ab914f61cf88228a6f104c1a243f58a6e14f41da83f50685158608381830211082e22d8bd482ab05540828191041510662ab856108320d122dcc18f0075130625f80ad098109ce109820f137d0366139807b01b116de12a85388b6b01ec06d42f3853e0bca2d9c43b08fd061613881848b270dd45ef439583320d0c02b80a886a70d4c1a1438183ee0e52044c1f701110cde0a480f683b307cc1c0833716e1071e0e381a7033905960b281d8872b0e5404443ad875a) (ReplayFast.packedGroup 6 0x6ea10ec21d18c6161217dc1d318790be60cf8c15011d0bce5c9816b0481036e13d80da858f101416341c18a8e118425340f583d203d40e040cb881a007424580ca84930c742f5408588220c4a01ac0350109061e1aa83408067092401940e581ca0fa42ff8186856f0adc184874285cf038c18f80190816167216fc26d01bd036e21080da85ab0fcc197805e859b0ccc64842c789ae1502161c40305e502ce203806f016509ae125826b00910af6227836a854f0cb42dc42a5819a01d214bc33d09a50a5617c805e81b3036406e429388922a6a147c441140d0a365088445140d09fe1e58b93072a183a12dc1df06ea2d0c38c425788221d0a122c45502ee0ab4208805e8473033403b421d8b0a0dd401580a10689080620a841b068907ae10e825683c30bbc2b982c883b314fc10981490b61000e00183fc830b000c0c241b5800609fa0d2c003040105be001824482d7000c0ec4169800614ea0aec00302b904e600182fc824f000c17d41258006096a08fc00305bd043e00182388203000c64340f180062f72077c003185503b60018c4681d7000c61140d18006313a048c00303d5023e001858c811b000c5e9406380062daa030c0030c01017e00184388093000c14b402b83ae0682013c0d117c1004e22d8c5c80230bac5d8400f87520b1a001c003004e023c0078101008231c2001c431086e0b94001400f886210dc001809105c900361aa81af09a5000e080800d000600f444440038006003c07580ed1721003e093800d800600341f08101034a0122006c11f000603ac076800d00220182006c1010bf2003c009805f0019004e2fc802b000603ac07682d905ba223446f85210eee03ac0768b91036900463bb85f6801f0044007400d81da03bc36180f101de1b640068668802303c407580ed00221bf4006868a802303c407580ed0026004433940038006009e01588928007009c0018c1d18e900ae01e8100804f00ac42b802b0236018c07880eb024a180c462808d004e21ba046c11b0bf200ac031808d001e04d444d400f81e203ac07687750dee003c341408d820203c4077808d021e051c0a58017115e233c227813900be198a09cc13917e62332046c10101e203b40778019011a017c0b48662824b00ac048c101008200f4463808f111100ae031811f024a024444f811b0c0617e416c81e100560b140b785e702d615ac5b3402b81e203ac174828d0d1a00ac1cf814516c214ba146c13510cd078608080eb01de1b6402f877482df03c407686b70fee00343a8416b81e203ac1748b4d027200942158437061e0c4c30388768123049408f811b0bf2227c07580ed05b20242087c10101da03bc0918bfb0b56017c5ab801f02d60044087416b81da03bc35e800f0db105a6009865e824b0404020803d18da023c63840278d1a009c012839f05d205145b1411f85260a3c14a828d109902460468091011a040407680ef00be11cc087c00d0d85023608080f101d603bc345805f0cd1018e103800301d603b4051819f035e2344030c101007a31b2001c10f0202000c030808f007e22fa030c6330201000e0018101007e2152001c10f023e188c0938003052603c407580ed051a03bc16c816900c2079403186c30d9a19a400686d9024a023400b86da80c7040402f80f101d60b640b4849b0582188c080842b01da10dc34586fd001a1dd4092877b011a0b0c18780630bee0dc43d8408d81e203ac24d808c80c3049c16c806082d3000c149828d03c2018608080eb01de01843c5805f0dc1018608080eb01de01ac03086cc824f040401f88bc823f0a3c146823301d603b4051810f8202043c01e8886821f00fc080c0030c0902f609a811e81231bf40068774811f0f24346408d8006218c01f886c8093010401e888e806308ac0d040038062000c024816f183a20fc02288470ed61722001c04902de2ff40188c1d011a2214001808f0ed60242001c049052a05bc5fe8293021e00c460e808d00062212048c8b1056622ba046c101009202f43b5808d011f0124018816f183a10ac07880eb01da10c40778005000e197c3308091011e19bc60c8664817b02f444e80490566226a05ec049021a023614a816f17fa0a4c087800381d603b407780bd00061aec04686c6817b03c407580ed0549012614a816f17fa0a4c093810f009203c407580ed017a05a40b5885911622274017810d054b19d4046868082d705a4149828f052a0a343b5816b008a216a0b5c0bd024e00bc07580ef02de01d40db876b02d22ff4152816b008a22ca0b5c10d02d50a963b58045114105ae2cf80f882d3049c05e816f17fa00c460e80eb01de22144258883005e043403a8009036e15dc23d40bd809200c40b78c1d02d2222c05e886482d30a540b78bfd0526049c0878049086a03ac076843702d202f4458889d021a0adc386808d0ee105a602488710ed601144394127809221143b5816f0062307441f8045108d02f607580ef00ee1dac01880f118fe00941538c7d024e17f2024c0eb01de194c0b78bfd079e02f4424804908d210d414e8849020203c407580ed086e0adc42f802f0cf602343444101806205bc60e8892809303ac077865308f100c642f804900620a3c146868d04622ff442483cf059a0a5414682bd02d60a4c08780eb01de04040b48075036e01dc1ac85f90092)) (q (ReplayFast.packedGroup 6 0x1e4145813d035e0932037c49f079a08c200dc4c50a621334034825303fe116c23f84f700de006c024854b00f3131429884cd03fe116c28a806904a60124112814080df0b84171805f0786152424f401b8a62133422d801b050a1452031c38503a9006e22d843d00c6006c0348189030214c426684f709aa116c23f846f098613fc26d845109c6138424f8079044e0eec04f832701160b9418c806f106a20c441c82470712045a037c0e3022a1c4c3a587550e5e1d643af87250ec607a41c4840b04c212240bc4063803614c426684f708b611fc23784ff1706136c22884e1093e01e411383bb0142027c19382e50f861ed438187c70f521f143de83190abe10241c480e4803714c4266845b08fe0d64113828500d214c42668be30116062c0c4818102e613dc22d84d508fe11bc26184ff093e04441dd83c5013e017c19380630632006c271843c803703d41c280b300de02e40d98263058e195432c86450bda09643d6877f0f721a3c00d848b058501be1c280e3080e01bc0ea880d101e1fec40986a9102a0a7c2458017049102ce1c280b30366038c20381d5101e1fec2a08814836706cc37c40b3816602e413182c7080a0e1432a86570c8a17ec1b282590f5a0a7c3dc425987c6149a05cc7d1022a1c22059c38501c6101c13081d5019202e42ca83e501660a0c2c340f584b2101c13c806f04c203242cc859b0b76196c16387e901ea201a13cc72d022a204212cc701022a1efa0eac55b07c60752113c531099a116c1a0843d044e136c24f4231885a10cc172407980f20cbc296422787da0f4421482e483ab171c322852682eb09e4047411188b614c428a849f07da105405083d081970fb4207805e80f30e6c15a4069898a06bc2908079093e0fb4034845b0a621204198805f099a13140ff84fb078a080c28a824b046102e63ab876d0e0e1c9c3998263019501a626281af0a6213345c18079093e131422d8515049601a402084f7072614841f6845b0a62120419882e5079a08c422784f9008e266a03cc52108b614c42408331099a131403c83ed0826017c27b83070879020622489a080f3148422d853109020cc40ff8c8d049609bc02484b700f20a141fd406988b601a421e4079884e151a034c45b0a62133403485190a2a136c18340698a62133422d84810a420cc4262824b035e01a41ce820509b6080c24f83ed02ea017a034c08106b20d04262824b0a62133422d84810a420cc40ff846f09fe0444145826f044e09b42608493093e13ec05c826906b201e403489b4822313140d7824b0a62133422d84810a4207fc02484b703aa044424f41d58662116c1e7823080d30e0c1cd81d500de01a436786cb0d7206b436a41d58d7e06cc20380670ac61b7c37186e50ab20c6c07241b38f1a1e243c881ad88060c6c2ad80e482eb0f14118411189b613ec21383fa8103116c29884cd098a07fc04083830222127c14284fa82230204290845b0a621204198838307da06b402f408183aa13140d781b30a42116c2988481066213340ff846f098613fc17c83ed00be0e741c984f7087a0c1c28a83cf0462121c22784b7092a02e4088804904b209b40ba8081048f0f941f18760810302041a54175900a153441a87bd106e1f9437a87f902ea091c20681ef0a7502062f985710ca2193429387c5010220e2118c4bf051612ec11843cf87da0f34172430788b614c424080e10922120a17cc4c50366116c2988481099a07fc24f8c8d04de012425b8557050b136c21e41d58a42116c29884810662133421381d50a8e127a0eac4250a42116c2988481066206b61e182e4806f075c1ba803682f70a140ea845308f100de0ce8345068205ec01b416b806205ac12f419b8452149417c812c816f074c066856700ea02dc0cd822100920f3c0a9818f0049066e026819a816f02dc10c80a2835306a40d6804880b706bc0cf818706aa208c02d830707e22faa2b6c3b9029615b42d5457b88822652166c16102560b34014457388aa04122b5c56b008600fc4ba456b933e00f44ee4337866e2cc45a945638dce01bc36b454d81c6039c36845478a92153427d8291097d150613280ca82230644088453b8ab218b2289c6410b69143e086891489df11244d444ed942e135e0238a2e851f2adc221828e8947074c23d4379885210cc1bc444b873205ec5f6819c806f068427784ed089600da208c411082a00b224fc45b0a2511ee0ce847988f2068220bc3bd0852109417e834508ba105c2c441b58702016c19e81b488f315840848c6904d5107e0d5821a860f0cf404f805a852f143c14b427788922442011c41f004609da14ac307052911ce0d7808288d306bc0ce4461835e10e60cf819d040e10de0db81a2886b0e7c1ec4431888a241a1eac40f07a902fe20a843107a602fc01183ed05a110c620a8be4885711441b8834508430d0415782ad08220fac630805e87fb16f410a43f388be3022193c411064e017a1e7c1530205070622581c0872b0bb41504377845607ce0cf81f303410dae1a1834107660da402f434988362e9a18fc32d00bd0c5617782d9058907ce0f980c5184a307c047419983322f52083c455020d0c3e01282a700590b7e05282df015108be5f183cb045e0154054430b86aa2f8a184c15d132d0bfe1e3834285fb0d140da834283772eec1b085d70c2e) (ReplayFast.packedGroup 6 0x318c4d98b1d06e60d0403b8051047a097c55943e987d2188449343e987d2249c498803d0086022c17783e7013a143c48c88f104be318c1b9834100a201da1f4c03d0086022c492891711de318c1418373089a0d0403b892d00a208f412f891287cf05341778bef0b4e16045a58021013230ca1f2c447163d0f8e5a88b7f18650f862818abe87bb2d3c18643db835e11a429880e4813b051c04e8b570042025c04c8b62813b16ac2ef809d16c90f562218ad4813b027416443d18c422c921e6c44708922bea1d3c44915c90e762238b02864f11a40d78b830a62114407240f1824a03c41ce8a5881e30e742248327079a0e9c1f080f115d50c9e1ce8327024a27a21e7c04112fd0ec6023804112f50e761ce805307622f421e2c047126d0f0e2228a76873b0e741d889c6877706dc13243b1808e0ec4029837087630e7416640b9860a02e462d439d86720e721d0c52b14810e76193804514b10e6e2228a44871311244b443858892110c4d3433188920cc21c1c44315b10de6224844316090dc62248ac486d7111c57d4365888e2ca21a5c5af0b4e0524596862901f50d1e2248948866f01141734331888e2bc2186c5a70b5e0c32193c449008a04945754323888e2ae218ec44915450c6e2218abc8633111c55443078892110c57b42f98892111c4b542f5888625ba173c44915d50b962248ade85c705846244251829a0782105c00d10461f3c105825107dd0b760a68ba28417003441181870a660f52003c823000e061a018c22b041600c216ac341000e0d0a169c15b0211001e1ac8006859b11244ef42cb8936056c1d08c948187030c30442c7857608da162c2eb0621069629f81a484130d1c104850885872eb42d142b789fa277a15ac39f068501ee03a8c4d00f50a7e21185d6850f0d6c19042858352067a141c37304f7108459c42798af62642137c449159509b610781e4827704ec253421b826a086a135c449141909965ad80f884c7112456040d981b201da130c10d1475097650589791672282212cc63917960c5a12ac36b077a0d0a0b2c2f702c906360c68c5e8423063c199803a831b10ec29140ed81da2a741ee89d681db0634076821315a106364ec820f13cd03b6108820d156103ae0f9818d042e087c07580ec834b05241134139837a068a073c23108ba05a407382d08197032c22e813905a1032e22e82e305c2032c0d240e785ea039a02fc05f011a0dbc1a2423b828e2e645e081a316ee08ec2d3825d16960b24162840107b603241d88597008e0ff2071c4550682038c1a2424d88a602d41b880e3068109265ae8474848f0f240b74245888a2a5a073c3bd01cd08c617182e100bd089e0de861917b61362112c441087e110c51b421b82922ccc5a9414384e209a41458287028604a20afc4431641054662d80af060a0fb431c802d01aa0f4a047c15102be023c135812c840b053c10b804883ff0ba40a2863881530fd412a821a80a708b430783cd00a602a20fac3590c8107be077821f0f4507a634e841d055d06ae0d58c9883cb0bc45da83b883bf0bb418841d58372083c0d141b386b210d20d6c44512a906360fa81fb03390446145811082fb029c0ce417985de052c5b1417585e22eea0b9c1c3009105a664782d305c6017a0b2c30300bd055622089868283111452f413d947211045394117842615b208acbcd003d04460c783d6821304241d1838d0516079207ac289023103a62358b75177e30443d140e78766017a072c4cf09a60e645f640dd81ba01e203ec1df00f9038e1f58c610489037621482b681b7073c2e140b988ca0b32013c429004d02ce2278154814f07ec38e409f865e00ea049c3ed064d01e61cb82d480df113c0b2406988b6120a031c14f07e500e61bc8168802b0b7400a4035946200ce2208a64803b111c595401b826a0cda003c39f1691000603484c504a614c426681ff00020634024845b0036153c003401b80d2000426282530a6213340ff818d0092116c25f843309f6152c003c515044a22a2002c41504da028406e40018a62116c23f84c500d2094c26681ff08de130c27f801b09f608141f385430866109c1c1806f02ea01e4049823118760e9c1fc801d0002001401984870aae0a2c6288140800b01846288b8c80030fe40008005000e24bc0238918800b027c002892f008a23d2000c3f90002027c37686f30dde1bc437580e900c500760c58039009209ec016400181ce0fe400e80a7000210f422784dc803b039c1fc80a7000209ec06d8c5703c6144a000c00110561ac44148825105a20043d3855f07d20072000c3e500021ad44178833104e200c3d5855b003b099403382e68003157c00086a30d5e1a2418e8265003a1acc073840300ce1672000c17d03de00043bc83250069029e33d874d0e8e1d2c3a780630e91024e0d784c480c70c942018062806702e401986930fbe1f6c3ee87d907d2024a019c0e301660c8c2ad803301ca192c2b780a70fd6100c3f040e38d2e1a540d6869881731c3c38686750e221c4c38a8403063603a40ea40b38fce1fb43f187ef07ca024e2018092813f19b432f866b0cce06b433840798a62006c26284cd03fe13ec22d847f00f21464165823080f301bc29884cd098a07fc00d84fb084e09bc2ab84a117e501be2628531099a07fc034845b08fe006c27d851500de)))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc112413d86f204f2053c20b0f9e11a402d822103ee079a006c823001a06ac1f7401d814e007453540a783320b0401883cd0c0e029c22f8181056e091401e8084848b0dcc121cb390682095c5f440a78486111451a8a3b014e281a121ca7714fe029c508419985720664228828306ba0efa112cb97060e29920ccc2b90332088e1c489608333000414e8223089a08942c8819907410896224803f134a2ce41cf8af915fe094457e422381660a0c11183bf050600042248afd007e26a44d6853d04a1088e5f9803517e60a0c0008443087a1194593803f133207544de419994da0bbc0a682c3097902ce1e683ea811b00fc042c28f130901de17c896080630894018839d146500c6222844914e1000604280011712090c000808504fe2e5c22a828313d600f44db400188562a2c15f8085048609e40008373167210ec13a8c6300ee0d041cf805104be067c1038967152a05e4542400184f210ec15f808504860b7c1228531000200c4225834f099e06640d08207044610640d4849f073e023425c85b301660b5c098844916d227b216fc243010a0afc13c843b05be09d61e58bdf045a2e4c13a851a85bf264c01e844113a509e61218283010a2e0c13f8279007a274215fc44d16de0212155c14b184d09ee1aa818706ce09ea14ac465030109ee23481af08f9090e121808508aa0a0c13d899b007a276c185827084f71154141803f16de2e2c5c3845b12ae26e44cb8471136d09c656e84451589090e5448043010a09c41b98bdf13a1086622a861c8307086451d40a7814e052c1ac824303c104460c18110840b0564102416988ba05a206ec39701b9095e207825682bb11ac17e40b388b6144201cc33d007102262298386810b02cc1ca808905820dcc1f38455010a05da044c0b301121134141827102ba00fc184427186e22a22126c36b13f105760ae8a9e8433111c587419b88862c1a059c08901660f9a0c0cbb7033609c429240b388aa11ec0718c29094607a40c082b7016606220f4c31d141906061148b9d0481028e1148241176e015c54980a2811309ec04483e6814f0bbc05386290ad9022622a84a301120adc0c08189807a26120c0c089056e115425180b3889200f44d2408988aa11ec0db80e306ce0d64126808914da258453580a714ce02cc14a835307d502ce22a847b039a070c05981ab0091029e03286150c8502260f480e308aa0db41b384a302360b04044818905290226071836708aa11ec126836d094613a41898c3f0656029c044805a814f073422a83f10302067c2db80a7090907a6126845508f607a407183670946046c16082ab01120afc19a82df00b6086216fc455094a0c1a10cc1cd08aa0fc415f842f065e0cd40c0819f0b6e325c053c003014e15ca0c4c3b705be0d0a0c0c1c30432043c29c84850312060408243f188da2e1a13dc39504f60f9a1f5c4ad14610fa651d82ad888229d213dc37308aa09ea042c2ad010a0d121f3c9f907a31124545439585720e541dfc03f13090e561ae82b886e300fc4c9436b8892111c54642df87ee0b7a1a9c3b706a50ae61b88a1e838301044c441578092055c25b81c0852f112457e400b8572002c02182b7052e0f2c5f1826506bb00fc158434d807e26d21a3c043056d0cde1ac8186822700f415b830b02250c8e13f8319807a0ada17ac3cb04ca2f8a15cc371052e112400c836a852f0b9c023804106e20a5c158c44913490a5e2248297172e2bdc22383db15f50a5e1a6826e851f111c4dd426f808a0ada132c0550ffd08ee003811283670d6419040d788862c9205ec449159101fe1ad835d135501a62218b0080170e24034800b056e01fc1a38147017a011c01f85ab0b42147c2248afd15d6164c4d2407f80d2002c15b804700fe08bc173407f80160adc2248aa106160c62034c06907060bd400582b704fe057c078800b056e2e4c0db8b1b09fe06cc06b844300fe0f4458a41b380160adc179828e80d30dc40d9806900160adc11684470f9e25c2034c00b056e2e4c0db827f05e6116c27f823b156a051c06b8b130bd20bcc55a8b93036e08b422d8b990262111c310843d00d22c8a11dc00b056e2e4c0db822d05e613fc11d804101ae0bb44cb802b15760d6c28782648477002c11d82b7045a111c31087cf163108ee15b8b93036e08b4179845b09fe08ec015826f00fe17a458b426f8082265a11dc2b7172606dc30782f308b613fc0cc8531064601fc1b241b381e2098c078800b056e25b45c981b705e62acc315813512a5044e223826e81af0bb40a3823b173e01b45bb407f85de010411d400b80160e2200cc823030e1f3c0d78296802f208c0d9818680170cdc04580f101e6010c005807f021a006408982b1077e0a7415c8c41072a17442ed857516ba002407b8017028a1dc406b83fe877f0bb404e804305250ac6158825f035e0f32158c2ed013a0c7200cc0f10086098c0788337001601fc04580f318c6044c00c825f035e0f9200cc10d053a0ae455981470b96169c2ec8ae505660e2c3b880190c6d01fe021891912560bb404e816b04ed002e01e8043066e022c07883e9021a0fac1f382e5001601fc310856a80ff0a0c2268ada80170434005862109dd002e0458c6316720dcc5aa839f077e03640db807f01f2169c2bb8b4b00160ac45d082a887d72c443108ad30116) (ReplayFast.packedGroup 6 0xa1e175838b0baa178416482b30cfa0b6422283a904b2280c53f846112c909664a0860e83c3014c51880650655076e160832b02f618bc0ed8901050e242a0edc2eb071617542f086130592076c531895f0c8629820edc3a914d9019617581e100ca09642ea85a3165e0e2c1ac88f703b6190212cc5ad0bc20b241cf85c1040e08b4091814913ee0ea450141e1816e019648182b30cfa0b641e2893a80a7014c03281dd82820c344c1803d138905064be8041145d0196029829d00ca28bc4e28043143a078403ec1d308d20502032c29d008a011c4e089bf04a2074c23484f480a7014c5168a4b11fe0acc03e895d00ca0aba03ec2f10542175402385ad14360ee40d6849c80cb014c51688ff0566292c03e82a3088a011c5298a1b016e06bc23484730c1e06dc032407d819a0d641ad807d0c8229544fa81b703ba05242e982e904b101f61ac835b00fa2952029c053043a296219ec4b1130d0cce0d78084865f0ec450e803f13050c36020851c80a70c4c1998195053a014c12841ad840e1f3a029c053061a0cbc0e9817b08d201dc178814b035a242c484835b0c4d06b61c585d50afe007c01781ac861b24e447e8a3b12b600bc178814b003e0be42c0817b061a27c2032c5d70bb6185c5ae828313ee280c0328a00866b118421843338626065414e80b704a10cae197804711f624dc1958958865f240449d895f06570acc01782f102963162189ca1f008e2962184c30f020907d60db81f485f30be43138a3885f328bc1ad8a3881270ccc049831685bf02dc317817b12c629ec0ef8a7885bb011c52e42d7840e0792052c375068900e601c837f0836029205dc0bb06b22eaa161c2130c7d0afe02088ea855f01044c042a985e2052c313428f841e14fc31f428791fe0b14484406586b60192141c14901f509ee1b081a4829b0bc40a68626822f0bc408b42798492186c13ac2f105b90976178836284a329041288a4d057227e412e80f10a0a29ac13a8a6d12c228c405784ad073e240c3e78469035e0a1c10380e508ee175213aca31095a11843e7826b04bf08a4121425d8572296451884ad04af016c0c3838108d109461138a4c848701144e3423f808a272211cc0451381089e0f08227057108c62358180844f28c4256803508ba10f422b8473043b01044c241f790fa0c5a0f1c04112f9078652681e114b20f2417e845d044907865268a4114b20ae40f08a6701e2271c536896105e200f44c2821d08ae29ac08b8a0d0c3a00d20f0ca31095a00d422e82fd087a0ecc1de845702ca0da41a7834082cb11740b2823105a106f60668346831b011c02f416d860e2e2457f41438892246a09cc1ff01f5049e61982ef029614a41dc41078afa007a071c3a903c103760058a58816b011c15c405f80be000424c405f95d6000600080b506e60d0402f8301031a0374154405f816a0dcc1a0800101c602d41b9805f0485038e0668bb881bf08e432081f70286078a02fc10700be037c071410780be01e2071c0b506e6038c126405f800202d41b98345076a0d041a7812700be0aa4197828308760cd42808224816b10ac05a40df801612b206cc153022215ca05ac0b508920e54222827b14d102d61ca827b00f30f3451840678a3a269202bc45d047d013e57e844914d5000600080d912c1000600080d9009e015c1e480b514d5015e03c800101b2095c027805700ce037c0b6898d0272041c509416d81b201e410e89848273263412889cc80cf019c22880cb896200d2033c03d1399015e027800101e2036403c8a81043a02d44c783c9007a273a027c00104ae03c406c807901be013c1e4834302ba0d1405283670196015c00684390519013e03c8001023e037c06c82570272019c027898480cf03c426a824500ce00f44e4413984ae000407880d900f2037c0b683c902ba2ce40558a15131e081c09c416d81b2000407889cf007a013c4c740df98c615741a483c91672037a033c1bd01e6053429f8b51044e168c1ac863b068a0d041cf850b040e067c0f9805102da1b74033878084af03644fc800101b2088401a40d988920362128cb55042610da122c4e50a6e1542105c3c905f9036600080d9060e2bf422e85e8820f01e4000846b0302013a06cc4d500f209ec1e640018002041c526407980f2000406c811f149903660008079023e181c58d404f809e0a0a03cc2b900f200041058a51007e26241418247009f05bc1de837301b2013c1a0420b80f2039e2248af880f301e44b0838900f310ac073803f041604941228a6d14d605340dc84bd0b461694309861717460194174835905520abc21d816f05a20d041de8078848b27e422a828312fa11044c3822188ba2e1a105c0011499039e01f810705620dcc141816f06820c1c1e683bd069e039a083c44900022b9207ac561020e03d45f340a78032029a04dc53f0135027631a8034803b117c0c040018002007400589610416000400e824504a20914110801d04fe318c00082b700160ce414e82ef013a05ac4bc825d16aa0e7c0db83e284a3002c4c485910505091600e8323044108be1178346844700fc50b42218002082c00e82210016088c4c2837317be0adc0218a0514460bbc04e4223845e0adc02182b8844300fc15c420b8c420076215801c81470f040514199840e142a00ec223033209ec00e41e7889a)) (q (ReplayFast.packedGroup 6 0x7ac0b940e98452191a071c35f034903660a580e2804f11540bb802706f903164be84410679027e22a81d301ea0bea04dc17b08aa148c1808c1708f60e440e9807306f6036463d840f013e0b3a04bc17b08aa148c1808c1708f60e440e9802706f502361038bb280b3000452040378c820dd45234033841e0a3c0ff84de802307dc31c400594ce0024029816b003a00140088033056e00f4003c007010900ce00e8009000a014c0c0845f0119004614e8005058201640b882eb003a00240298037048a00cc63182b7018a00442ef8b3d0c22025c1c5809b11d223dc13a890881372eac1ac8568812f00442f1863d075e0bac51c853f1766025c3dd403385d606045db845f036e074c1f4809b0302117c019409b92b628e404d89f080b3016408a800900a6060422f803480b3014c00282eb0582002400e8037018a03a415b80110bbe2cf43088059071615a416a835912120d145d18be9028a104202cc0110bc618f41d78a391766081c16a8059033d03a611480cd174903160628a3a800b00240ca829d000a0942061c2890185036e1cc84ea818b016c2544005818a293400e800900a6057407581f30792001408a85530ace0812062c00900a603a4526406182b606045db82410a8a10ec0e680611929023e066814c8013299c00e8053001208bc50f408d800e00c2004c009011a28c44b0893d12060b641598bf68013023c14e8251011e24dc046895905e2014c50d8a31003a23ec23582b3071600bc2e885d50aea15fc004801f021605140628c39020a07c41238234811f00d45268a31003a014c04780cf808613f2047c2470c39023650f808f146200740468a31011e036c0678a31003a04f41ba8187095904f6518801d00a604f4484894305660b6433e413d85d60b0414e85e5056e037c066835906de189c0a28bc70c71036e02980db037a0532047c0531462007401a813d149a12b422f8823030e0d541d983bd02ca10cc1c984d10362023c062812b1822324401240d381a608d209eca31095a014c00e8035027a29320a6c15b177e126c187832d020a10ec0f6413d8c3a05bc1d983bd0282059200eca67003a2962061c291038a019200ec14d0186014c0bc804500820adc114801d0f9e021200ec045056e08a40b5802b003a04f20bcc14d008a014c11889c681d311ac1c7817902b603a42c5852507ae0bdc648414d829a29620c4c29f165d04f61568441027a0b14527414d8186011c27940c3946a135c0298a2f142e030c516816b14760104162897d029a28e2061ca2f03c6014c26b8a1705820a740c4895b05e2089c1bb8a3b08d605ec17c81450a4a030a0c4c05309ae285c160829d044e05e61c7815b03a6162c2a98061033905360eb8bb704dd030e11c8a2e80e309241ee85db0185016e234818700e2016a029ca6700a628320a0c34f04f904560c482b68133026404b817880ab0e7c1e58179041a0ada029c05500a628c400384ac811b001c04684f081b70efc50f404b819a17043ff824f046609a402540cf92160acc33e82d91289032e29f83af058502961cf816880ab01545264077868631141a2405580a6033c03b80a50a3a00f427e403986860d1402a8351007103060e98bab03420d6416b40a5848e032a03bca4d019e014c14e8077032a030412884a303a60a641238c6300ea014417f80a4818304940d480a50182036c08a8149024616ac2d08283036e06740d08583009a0b1a08ac445088227fc4fd8469035e1f3c0c3845d039e06d4127823681b7081c10987cf09e90306501890b047a0d2c02c85d903660d02052c1d3053206842c181a701b608da03bc0cf00a607040ec8077014a030447d8937137e25644f7802f05020bc40a581148183076c052c0a501e228a2052c0f1028101de0ec83c9024a029403b8a27145225644f780c1029901de0ee820f104601dc26341dd904612a20ecc1250352077447d8a29137e27bc14085ab167a076419041dd8282076e139804303b627342228375030e272a0e0c1e10446096c09281dd0381088e1e4812504b6208c25484c700ee083c138407780ee0bc42b641e183c2096c0d481dd83ba289c02189cc83c304940d481c083bb09cc0ed8043143d076e29f88f303b60d640c384f483b70c842ea84450c76272c29e850a83b30cdc27841c19452050602189ce819f014c51680cf145a25f41118195053a09444be8223053a05ec01e89c107920d0c1a2841706a20dfa067c053019e00dc51c814113e203c451d827912b606a44e0823d03b2016415a41a9879205a613283428283074c2348078819f285c02189c107923214411803102d2033c1b78bb9067d049e256806583520672029c053141e28d452e8065038208fc482804714460b7c4fe812714f2020c0d783c2824f0acc5e484450bb629dc5ae8461035e11a44b1860f036e29ec07d81ff062101960298a5d0382014c0328195146a0a74128807d83a611a41e1406580a60b745114053941a014c032814103ba0cbc03e82bf120101f617582b3071619f42ea82d90bc20b2449d8041088a0ea412c898e80cb014c5188065056e01f415b812703b60adc175838b008a17641a589f680fb049c022807c83b701144804127808a010c50e40659462014c03281db03c2049c474833511ed049e03281db05d60e2c2ea857f0b5a1784143812712bd) (ReplayFast.packedGroup 6 0xa40bd807b00520124035809b06321124555805d010a0d641a080a3068902160428ae8813701ac024809b041611ac22e831a813711240358099807a278a035c07b00920004014836101320b040b880a906320214224800100ba0d841ec839f00ee08041228aad154e0d840c4806b013502165db808507b102a61918028813311242218099074d026e178853f0f75026603d80290092049403980990136029601e89e0813705d429f85d5063a18ec0ae81f3073e066204cc03d13c902161cf83451852064a03fc09905de052c1558bfb073e081c1a1819f0a2e146c265845b015101ee05a804988920122032c46b0462074c0f9829900f601940fd810280cb03a40e9838f00f603bc081404985ce25a40318049013600a403f8085008202944d581d300de02c422380651619029605281d300de02c4032818303be0f92052c9ad03be268a042c049013601fc137808b00520214020829701922b9c0ef8b0a810b01040748105135901fe01480a5089e128c03f8041134601145cb82b707b2269c11684b30109029601480a5008202f4307862f06650296014822b05e6191c065409b85ce25a407f809b0149032e022804112e5029602480a517ae022c020829715f203261ad82f104ba17542bf86130886027418e40a5814a2f5a05ec045008227544f089730177052c1788647040e2fec05d81e480f7074c03d40a5846200a203dc20503fa01ea04ec14b074a007c010848f0aca1034133861f01910126024809b889e023e5f9830680c705ec0144049811e0b92001c45f08aa08a409f8525025a018c0ac80030092070c5ca408f85ce0c1c047811b0096042a047c2190639012e04f80298052012c044c09d0009015600b807880970ae41c483cd005203d400b80f500aa00a404483a7024a091c1e4804b087a0d1422e8359013609b406b408981ea01542218449074e01ce1238b7b087a1174552405f808e2baa02ac03b0571012e2278c048077010c166402980522904014818d143d00a6172818d0571002652180551045001e01d801d004e00a41018009000e044a01dc01d004e096c01482030012001c229844317062672014c027000e00ec0148449088602b45634029807600a400e8007047602f201dc027000e285c0028441015a2882014c03b000e00a450d802708a62fcc1ea403b800e002413180070012009c00e816308a6012c1c14007807e009c00382030012004c02f801c800f00ec00e802704b6001c01f80ad0709001e01d8027003a00fc039825b000e13ba039c01d004e00fc01d807304b626ca039c45302c6012c02fc25b0709012e22e82fd07660ef40b2855508660da406d82548077001401f8027065225f40568154804f009c15c403980022aba013c027068e017c00e4027857200740258001004e023c169843b00721e8a013c01d004e0b0409d82d305962ef406a8073186d00e601c80a10075012e044804b003a029405ac00105c90296025831d004e012c00e844901ce2bfc14b82eb019606ec14782b7014a0ac2025c04b011304241a3404b803a0004025405f80020f2c17a8038804f089431a822500be007400083a7004d017e15c805f079a117400e843d02de0ecc1de803f02ca0504158405f803a0004014804b80122902013c00914790076013801d171200d4013801d09fe043a013c04b0c6a009a025c05f02220074013804b01120cc2013c02717020072013c02700bf012c02f801d016a02241e640b58096017c08a801d0c5e09ba02fc05f148102260bd83da80bf0014227801d16de0012025c313009602d42248b970c6a2bb2013c15f02210076013805f004e0b9c00e802701120adc531811114960eb40df844f1416084c49d82db012f2fcc52d40898252009e013801d008a13f2019c97f088a074c2348a44804f2f5c00ec01d09322bac00ec03302f602dc00e802705d2025c044844901120f7c05b817b023201044c08989131a0ea429f84450c7e06b44c541198082263a044c3df016e05ec0448041134626ac4d483a90a7e18fc0d68084811302dc044401d8232112400e8a58823300745754105934626a416289aa811301044d6401d803a00cc05b810a803b00cc0bd80b7003a059c2278c430f4a0af40e68104803b00741e74033816a017c01981bf009702d408c4033816a017c05a8ad7006602d41a64033819a00cc0b3844f061100ce025839f029a02d409e808908922a84571803315e9053605a811102ce113c19780cd061104f605a8129805204661738111803a28fa044c0cd011100ee0ad8bbf09360cb401d40ff88a612c4183408988a6025404481c902a60462030c15b00c203fc088843b0f4604ac61c821f07ae062c02481c302fa040a088c0ff00c2056c5de8c95074607340888049042e067c129812881ff056c0e98553177a03fc21d81fb03dd04ee0ad843b0f4630e411a8289051604640f84115888601044db410f889205b204dc4490335025e04b809a81970bac065403395e62bbc0198ac2820b08941f58459020a063c0c8813b004904263d2844f02ce0e34084818f16f9042e02082b0820b043c1424029889e0c140b3802918b503d602382e6805300a4108810480770094153803b179e040a075c3d308520c0c5f040d189ce03ea048c43b0301008e0748455012211ac1c78c8b01a2053c0018023172a))) (q (q (ReplayFast.packedGroup 6 0x3622d800d087901060078292806b0e9c526402b8056062c5be402f805e005412d8018805f02dc001402b8c7231545be40278006072c03080188037001c030800280231434515800b15c1003600d844d0876003428684490932011427e801104d606045e84011808e00aa006c01b089a0034173802700222a8a013c00d05ce011c562829517ad003600d800d145d00460238010801b011c0078a17001a281a00dc44f07cd003e0078449158a00b40078143021a009c4a4801b06ca11a43e781b7040e03e45988120804f1134047400f943e00b40078a31088a29a423487cf036e081c59b8009023e009c2c88056801f00b40178041149a01343e7820708d206dc59b804b009a06bc3e78207127e00d416c83a9001e17742f185910b9e17c431e820900910136257804a806b1f3c103893f14f60c9c4528a6f006a271a025c0b308d21f3c51a81b7040e2cda020c1e7005900be016800114b100b60088449148200ae01584f3002100ae008844900aa0044224801101e600ac0168251000a002423481af005e14c402580e4805f03cc002802f08d206dc3e782071676051413481af0012046c02680e50a6a08dc24c804f14da01041888bc30a390136239830d093100be056802e8097107c0e381d102ad00b6257801080570d5c008cac5002225a4230807880230ae40318a3115be01b40158aeb0022002c223804b005a086c00d81b7021a11a448f402d809a2c241b280d706b601144f0802d123a0ba4234810d0775012e4a8804b129a06dc234404d8016013402089ab135a016c4d4404d929e25444a580e312690046005801100d500ae005811b05ce01bc04181d70056092c026806480db2b940358aeb00da002c57f8045052e0c4417480b313be030c23481ab062e061431c406b80d62baa036c06d15d501be020806680db01ac23980b280d701044d2406585760a9411b4063958a017612b80b280b7006c13d810d11d9015616080f304a100f659e803d03ea0c82028c4411341012e4a3894b129e05241ad80d08023118c00880af18b605441f680bf01d5012614d848d067500a62ef8b3d064100461828c5b015e00a4008402d88ba00b4168403d967a168409c838a805b0b840084025805a009419681ec806b0eac16d403380022b7a017c05b014d00a62198092804f035c533401d802a27da003c007000500660138002802b0074001400992c2002452c801500120fac00c802904be1f3a00cc00907d60064014c04709e613b200cc4611419005600189f8801b11940c08242801300045208009002a003450b803508de0154516804300e62702006c00500122834232800d087a000c0008251149a091c0674015832a000c0008251002e0faa006c445002e29a2004c0010006003400289f3145600140008015149203c451e8019143200241cd4019800200545248019073500560008339002a291c2228a4508c2061c50c8375004300fc00f40158002075450c8461073500360018035015a00045208035001a005415c83eb14d627e40dc804303460adc10383cb1919005600682b914da29ac0ea89f8801b0654000825113f20bb4038400380c600540068021005e28fc5178029000500be006802100b100a62268441012d00860068088803f260c000897e802b00a40bd8339000600340148041146214740e9806f0162049a001c003001a2582001c00d000a000c51f8a2b0052003400280410065000e0068029004200540018a5d145e240452582ef12760c5416c802f0bbe17745ab8579003e232c0a2814b026215145054003801a00a40018a35008201f44c44003802a00840068029000600f451c8a55142624244a182ef02960c540178106807b00340148021002a000c01e809f008226044c780d912f100f6317821c800708a400180238f9e00c200ac02900420034011804b007a297451789011416052c49d802f0442005452d403d88aa0104062402188aa003401482b704de00f42518982801b0e240148049004201442278bf304fe003401840518052008418c8635089e128c1c2402180f600a4024802100a2022c035805d00ca0d64073814b05e217d42ea857f0b5a184c09b809c80d700a4028805d01d20c72032c1d303420d140508baa80bb00841584051805205ec014804918c6008403d8051056e017407380c10892019202ec07b00ba0adc028802900920084073884f083202ec224807f1345017602880290092008403d805d01ce318c060844912e601964d681171355017642783c708ce30ec20c851b06b2081c0f280e680a3039c014804900f60084631805d0562074c14c807500a20b541d3405d804200a40248c6300ba0d645d582b080bb01240928449004200a402e89a900ca2a9a02ec02100f6012401485f50baa18ec18e806502ba07cc4d589ad073e0232010c02902f6112402e806b00f60124010835906c20d141cf8b0906c22ba403682aa804301ac02e804900520c64045807b00422b9c00b836480430654178814b0bea0e940f285d50afe16b43098021003e2f1409b848f018e04cc03b82150552141c5a48ae880ef0c940bf85bf0ade12d202ec44900d6017403d80490002021410583c908ba0d1403b8359040202ac10381e500d10216035807b009202141b08098810b049405282f1029617d42ea857f17e2278c15489e480d7) (ReplayFast.packedGroup 5 0xf241ac8449006a2d1c174863912d1002e00480b31046061c1cf83c906b2006c01a8bc3168d001600b800d000a00fc481844911da002c2238449004a239c48f813506aa013c38c8920802f0014001827711f100360028195000e000c47b890d11ca0934411830b121e0e7c1e48029092e2a42002c195000e00fc0018339000a003400e802b13d900360028195000e000c0068449150500360028195000e00ac006860c800b001432e800b0b4616b400b8029024500160028009007e00b44be82f500522cec0db81b90c820dd451c402d801200fc01682f5130900b6004803f0052048c2d5803d130900ae00f8195000e0f9a00fc03f032a000419c801f01e600bc0408048803f00a409185ab0b420004493803f00022a3c000833901f619740db81b9001200dc00f40258052048c2d585a1007e010c00080250056279a012c029024616ac2d08043032a001c54c80f7004a0984491402b936224a4524802f0cba2a62014c195007e083c0148a990006000400389b1005e03b2014c197005100962248441139e009453a4029841e132451d8b99026a2542013c36f07820d1200dc257006a006c00c4025801a29b200dc0010672006c0c3882306b20e7c0108007004a00fc49988eb12fa00a42974025801e27ba00dc001056200fc0078449150e001c55f4019800a005e001831c800b2834001c005079a095c001801b0032005c018802d15f5000e00183890009000e0028449004e00c4002800308be009438c835508862c0a012c2b9004e000c22f84650032001400d8043056e01340b48359073e2d240344003804e0ae40018005001600ec1aa8025068e03340f581010362021c15281f909a10096095812f187200ac0698024807700c457d4027804e0ac40024031888e0012016c4490009009e0138031007e009c138845f03020c62013c03f04ae0ae2002c0270012016400282e302c200fc03380430056271a013c05d142e0d5c0048059000a2d640b0801b016602b449e890310460b6415980e116be0ba402a401b803200d400d80090172001200dc01b04ae0f3200dc2b9006a11ac17e83c90075006605a805880070f9c001801502b6018400c8095004e117c00d800100ae00fc028802c80af00041f040218042286202ac0fd0955013e08e800e809b006406f404b80022b32024c977000e007a016c995000e26ba009c047001d00460168a04801b0034000804b0022011c06e401180920ae2006c00d17c60d54059400d802613fc0068011151d0036006804b80260f9a006c00b001a001200ec00912ee0bd400e40138092004c00c404984fe005445282f3032a0934007800b0519)) (q (ReplayFast.packedGroup 3 0x1402f40078002001457581e9000e0244137400783d21874112400583d2001402384f30892001c22f8005008a271c1148022800f11240c08243000b000424c4003802a000611280b304ae00140258005000e0024000863515b50006000800300222a22004c0070006121c02940078006001c0028040800f001c1e84005808600144e38043059a0016002803f032a000419c800901020082004c009000a00ca004c00d000a000422484450012291417a800b028a007a006c005000600e2002c019032a001c00283e680170d4c0a0863916fa009c18f4005800a051c0028145007e002c0598449028a208c0c389a5073e) (ReplayFast.packedGroup 1 0x70002112457580470006003c002400380060f9a003c001000e00544fc4007800229640098005800a001c15c40058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17367 : (runProg 6 (evenMask 217) (s17367,get4 s17367 0) p17367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h74 h98 h116 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s17367 := ⟨⟨⟨⟨⟨⟨Z158,Z5544,Z158,Z158⟩,⟨(R u96 Z1456 96),(R Z7499 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2405 48),Z3756⟩,⟨⟨(R Z588 u10 10),Z6290,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1631 32),(R Z7566 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z2782 u114 114),Z4768⟩,⟨⟨Z980,(R (R Z6799 u68 68) u82 82),Z980,Z980⟩,⟨Z2016,(R Z7759 u98 98),Z2016,Z2016⟩,Z3108,Z5066⟩,⟨⟨(R u96 Z1229 96),(R Z7312 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2241,Z3388,Z5234⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5745,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1504,(R Z7517 u82 82),Z1504,Z1504⟩,(R u112 Z2437 112),Z3830⟩,⟨⟨Z660,(R Z6374 u82 82),Z660,Z660⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7645 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2830,Z4815⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z6846 u68 68) u98 98),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2045 48),(R (R Z7818 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3165,Z5106⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7353 u98 98),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,Z2305,Z3500,Z5266⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R Z5978 u68 68),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1531 32),(R (R (R Z7533 u52 52) u82 82) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 (R u49 Z2528 49) 50),Z3872⟩,⟨⟨Z737,Z6506,Z737,Z737⟩,⟨Z1871,(R Z7689 u98 98),Z1871,Z1871⟩,(R Z2892 u116 116),Z4910⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z6956 u70 70) u82 82),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3234,Z5146⟩,⟨⟨Z1385,(R (R Z7401 u82 82) u98 98),Z1385,Z1385⟩,Z2334,Z3613,Z5298⟩⟩,⟨⟨⟨(R u9 Z515 9),(R Z6098 u70 70),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1578 32),(R Z7550 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2718 113),Z4734⟩,⟨⟨Z777,(R (R Z6662 u52 52) u116 116),Z777,Z777⟩,⟨Z1953,(R Z7740 u98 98),Z1953,Z1953⟩,Z3033,Z4993⟩,⟨⟨Z1190,(R (R (R Z7089 u52 52) u82 82) u116 116),Z1190,Z1190⟩,Z2209,(R u112 (R u96 Z3300 96) 112),Z5181⟩,⟨⟨Z1407,(R Z7449 u98 98),Z1407,Z1407⟩,(R u48 Z2359 48),Z3665,Z5393⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5603,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1476,(R Z7503 u82 82),Z1476,Z1476⟩,(R u48 Z2409 48),Z3761⟩,⟨⟨(R Z616 u68 68),(R Z6310 u98 98),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1644 96),(R (R Z7582 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2797,Z4774⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6804 u68 68) u82 82),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2021,(R Z7764 u98 98),Z2021,Z2021⟩,(R (R Z3130 u53 53) u57 57),Z5072⟩,⟨⟨(R u96 Z1238 96),(R Z7316 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2253 48),Z3434,Z5248⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5768,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1509,(R Z7521 u82 82),Z1509,Z1509⟩,(R u112 Z2474 112),Z3855⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6400 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7649 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2836,Z4847⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6855 u68 68),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2061 112),(R (R Z7837 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3180,Z5122⟩,⟨⟨Z1337,(R Z7358 u98 98),Z1337,Z1337⟩,Z2312,Z3506,Z5271⟩⟩,⟨⟨⟨(R (R u9 Z429 9) u10 10),(R (R (R Z6006 u52 52) u68 68) u116 116),(R (R u9 Z429 9) u10 10),(R (R u9 Z429 9) u10 10)⟩,⟨(R u32 Z1535 32),(R Z7538 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3876⟩,⟨⟨Z747,(R (R (R Z6546 u52 52) u98 98) u116 116),Z747,Z747⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7693 u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2988,Z4926⟩,⟨⟨Z1161,(R (R (R (R Z6995 u52 52) u70 70) u98 98) u116 116),Z1161,Z1161⟩,Z2144,Z3249,Z5150⟩,⟨⟨Z1394,(R Z7407 u82 82),Z1394,Z1394⟩,Z2339,Z3618,Z5303⟩⟩,⟨⟨⟨Z522,Z6118,Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R (R Z7554 u52 52) u82 82) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2725 113),Z4742⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6734 u68 68) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R Z7746 u98 98),Z1977,Z1977⟩,Z3044,Z5007⟩,⟨⟨Z1195,(R (R (R Z7131 u52 52) u98 98) u116 116),Z1195,Z1195⟩,Z2218,Z3320,Z5185⟩,⟨⟨(R u32 Z1418 32),(R (R Z7468 u52 52) u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2364 48),Z3672,Z5402⟩⟩⟩,⟨⟨⟨⟨Z263,Z5691,Z263,Z263⟩,⟨Z1485,(R Z7509 u82 82),Z1485,Z1485⟩,(R u112 Z2429 112),Z3820⟩,⟨⟨Z622,Z6324,Z622,Z622⟩,⟨(R u96 Z1652 96),(R (R Z7606 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2818,Z4784⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6819 u68 68) u98 98),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2026,(R (R Z7770 u52 52) u116 116),Z2026,Z2026⟩,Z3147,Z5081⟩,⟨⟨(R u96 Z1245 96),(R Z7322 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2273 112),Z3452,Z5256⟩⟩,⟨⟨⟨Z372,Z5777,Z372,Z372⟩,⟨Z1513,(R (R (R (R Z7525 u52 52) u82 82) u98 98) u116 116),Z1513,Z1513⟩,(R u112 Z2480 112),Z3862⟩,⟨⟨Z681,Z6414,Z681,Z681⟩,⟨Z1818,Z7659,Z1818,Z1818⟩,Z2864,Z4861⟩,⟨⟨Z1095,(R (R (R Z6870 u52 52) u68 68) u116 116),Z1095,Z1095⟩,(R u112 Z2070 112),Z3189,Z5133⟩,⟨⟨(R u74 Z1349 74),Z7369,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2318,Z3525,Z5279⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6050 u70 70),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),(R Z7542 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2615 113),Z3880⟩,⟨⟨Z765,(R Z6558 u98 98),Z765,Z765⟩,⟨(R (R Z1920 u69 69) u97 97),Z7704,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z2996 u114 114) u121 121),Z4930⟩,⟨⟨Z1177,(R (R Z7000 u70 70) u98 98),Z1177,Z1177⟩,(R u74 Z2166 74),Z3258,Z5157⟩,⟨⟨Z1399,(R (R Z7417 u52 52) u116 116),Z1399,Z1399⟩,Z2343,Z3642,Z5312⟩⟩,⟨⟨⟨Z548,Z6134,Z548,Z548⟩,⟨(R u96 Z1603 96),(R Z7558 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u50 Z2746 50),Z4749⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6773 u52 52) u68 68) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1996,(R Z7751 u98 98),Z1996,Z1996⟩,Z3075,Z5017⟩,⟨⟨Z1200,(R (R Z7160 u52 52) u116 116),Z1200,Z1200⟩,Z2229,Z3337,Z5198⟩,⟨⟨(R u32 Z1432 32),(R (R Z7491 u82 82) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2378 112),Z3703,Z5422⟩⟩⟩,⟨⟨⟨⟨Z309,Z5733,Z309,Z309⟩,⟨Z1498,(R Z7513 u82 82),Z1498,Z1498⟩,(R u112 Z2433 112),Z3824⟩,⟨⟨(R u9 Z631 9),(R Z6354 u82 82),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u50 Z1729 50),(R (R Z7622 u52 52) u116 116),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2822,Z4797⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z6833 u52 52) u68 68) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2030,(R (R Z7784 u52 52) u116 116),Z2030,Z2030⟩,(R Z3156 u121 121),Z5092⟩,⟨⟨Z1281,Z7338,Z1281,Z1281⟩,(R u112 Z2280 112),Z3463,Z5262⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5862,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1520 32),(R (R Z7529 u82 82) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2487 112),Z3868⟩,⟨⟨(R Z721 u70 70),(R Z6454 u98 98),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z7675 u52 52) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,Z2882,Z4904⟩,⟨⟨Z1105,(R (R (R Z6949 u70 70) u82 82) u98 98),Z1105,Z1105⟩,Z2083,Z3207,Z5142⟩,⟨⟨Z1375,(R (R Z7384 u52 52) u116 116),Z1375,Z1375⟩,Z2330,Z3572,Z5290⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R Z6066 u70 70),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨Z1572,(R (R (R Z7546 u52 52) u82 82) u116 116),Z1572,Z1572⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨Z772,Z6598,Z772,Z772⟩,⟨Z1931,(R (R Z7718 u52 52) u116 116),Z1931,Z1931⟩,(R (R Z3025 u51 51) u57 57),Z4957⟩,⟨⟨Z1185,(R Z7084 u82 82),Z1185,Z1185⟩,Z2189,(R u48 (R u32 Z3274 32) 48),Z5172⟩,⟨⟨Z1403,Z7435,Z1403,Z1403⟩,Z2347,Z3649,Z5374⟩⟩,⟨⟨⟨(R Z561 u73 73),Z6246,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1607 96),(R Z7562 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2775,Z4757⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6794 u68 68) u82 82),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2009,(R (R (R Z7755 u52 52) u98 98) u116 116),Z2009,Z2009⟩,Z3094,Z5061⟩,⟨⟨(R u32 Z1210 32),(R Z7308 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2237,Z3372,Z5225⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7495 u52 52) u82 82) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2389 112),Z3716,Z5488⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5547,Z159,Z159⟩,⟨(R u96 Z1457 96),(R Z7500 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2406 48),Z3758⟩,⟨⟨Z590,(R Z6294 u82 82),Z590,Z590⟩,⟨(R u32 Z1635 32),(R Z7568 u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R Z2785 u114 114),Z4769⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2018,(R Z7760 u98 98),Z2018,Z2018⟩,Z3109,Z5067⟩,⟨⟨(R u96 Z1232 96),(R Z7313 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2242,Z3394,Z5236⟩⟩,⟨⟨⟨Z346,Z5746,Z346,Z346⟩,⟨Z1505,(R Z7518 u82 82),Z1505,Z1505⟩,(R u48 Z2471 48),Z3831⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z6378 u52 52) u82 82) u116 116),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7646 u52 52) u98 98) u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2832,Z4816⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6847 u68 68) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2048 48),(R (R Z7820 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3167,Z5107⟩,⟨⟨(R Z1330 u10 10),(R Z7354 u98 98),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2308,Z3501,Z5267⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z5982 u68 68),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1532 32),(R Z7535 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3873⟩,⟨⟨Z738,(R (R Z6510 u52 52) u116 116),Z738,Z738⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7690 u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2946,Z4912⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z6957 u70 70) u82 82),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3235,Z5147⟩,⟨⟨Z1388,(R Z7403 u82 82),Z1388,Z1388⟩,Z2335,Z3614,Z5299⟩⟩,⟨⟨⟨(R u9 Z516 9),Z6106,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1579 32),(R Z7551 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2719 113),Z4736⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6670 u52 52) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1958,(R Z7741 u98 98),Z1958,Z1958⟩,Z3034,Z4994⟩,⟨⟨Z1191,(R Z7091 u82 82),Z1191,Z1191⟩,Z2212,(R u112 (R u96 Z3306 96) 112),Z5182⟩,⟨⟨Z1408,(R Z7451 u98 98),Z1408,Z1408⟩,(R u48 Z2360 48),Z3666,Z5395⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5658,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1482,(R Z7505 u82 82),Z1482,Z1482⟩,(R u48 Z2410 48),Z3762⟩,⟨⟨Z618,Z6314,Z618,Z618⟩,⟨(R u96 Z1645 96),(R (R (R Z7591 u52 52) u98 98) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2807,Z4775⟩,⟨⟨Z989,(R (R Z6805 u68 68) u82 82),Z989,Z989⟩,⟨Z2022,(R Z7765 u98 98),Z2022,Z2022⟩,(R (R Z3131 u53 53) u57 57),Z5073⟩,⟨⟨(R u96 Z1241 96),(R Z7317 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2255 48),Z3437,Z5249⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5770,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1510,(R (R Z7522 u82 82) u98 98),Z1510,Z1510⟩,(R u112 Z2476 112),Z3859⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6402,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7650 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2837,Z4854⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R Z6857 u52 52) u68 68) u116 116),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7840 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3181,Z5127⟩,⟨⟨(R u74 Z1339 74),(R Z7360 u98 98),(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2313,Z3519,Z5273⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),(R Z6042 u70 70),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u96 Z1546 96),(R Z7539 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2612 113),Z3877⟩,⟨⟨Z749,(R (R (R Z6548 u52 52) u98 98) u116 116),Z749,Z749⟩,⟨Z1899,(R Z7694 u98 98),Z1899,Z1899⟩,Z2991,Z4927⟩,⟨⟨Z1164,(R (R Z6997 u70 70) u98 98),Z1164,Z1164⟩,(R Z2159 u10 10),Z3250,Z5151⟩,⟨⟨Z1395,(R Z7408 u82 82),Z1395,Z1395⟩,Z2340,Z3619,Z5304⟩⟩,⟨⟨⟨(R u9 Z524 9),Z6122,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7555 u52 52) u82 82) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2726 113),Z4743⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6765 u68 68) u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1989,(R (R (R Z7748 u52 52) u98 98) u116 116),Z1989,Z1989⟩,(R Z3046 u121 121),Z5013⟩,⟨⟨Z1196,(R Z7134 u98 98),Z1196,Z1196⟩,Z2219,Z3328,Z5186⟩,⟨⟨(R u32 Z1419 32),(R (R Z7474 u52 52) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2375 112),Z3680,Z5404⟩⟩⟩,⟨⟨⟨⟨Z267,Z5703,Z267,Z267⟩,⟨Z1486,(R Z7510 u82 82),Z1486,Z1486⟩,(R u112 Z2430 112),Z3821⟩,⟨⟨(R u9 Z624 9),(R (R Z6326 u52 52) u116 116),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1653 96),(R (R Z7618 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2819,Z4789⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z6821 u68 68),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2027,(R (R Z7776 u52 52) u116 116),Z2027,Z2027⟩,(R Z3152 u121 121),Z5082⟩,⟨⟨(R u96 Z1247 96),(R (R Z7326 u52 52) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2274 112),Z3456,Z5259⟩⟩,⟨⟨⟨Z377,Z5784,Z377,Z377⟩,⟨Z1514,(R (R Z7526 u82 82) u98 98),Z1514,Z1514⟩,(R u112 Z2481 112),Z3863⟩,⟨⟨(R Z694 u10 10),Z6422,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1822,(R (R Z7661 u52 52) u116 116),Z1822,Z1822⟩,(R Z2865 u52 52),Z4862⟩,⟨⟨Z1100,(R (R Z6918 u70 70) u82 82),Z1100,Z1100⟩,(R u112 Z2071 112),Z3201,Z5136⟩,⟨⟨(R u74 Z1352 74),(R (R Z7371 u52 52) u116 116),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2326,Z3531,Z5280⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R Z6054 u70 70),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1556 96),(R Z7543 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨Z767,(R Z6566 u98 98),Z767,Z767⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7706 u52 52) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R Z2997 u114 114) u121 121),Z4932⟩,⟨⟨Z1180,(R (R (R Z7010 u52 52) u70 70) u116 116),Z1180,Z1180⟩,Z2168,Z3260,Z5160⟩,⟨⟨Z1400,Z7418,Z1400,Z1400⟩,Z2344,Z3644,Z5322⟩⟩,⟨⟨⟨Z557,Z6142,Z557,Z557⟩,⟨(R u96 Z1604 96),(R Z7559 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u50 Z2747 50),Z4751⟩,⟨⟨Z936,(R (R Z6779 u68 68) u82 82),Z936,Z936⟩,⟨Z2002,(R Z7752 u98 98),Z2002,Z2002⟩,(R Z3077 u52 52),Z5019⟩,⟨⟨Z1201,(R Z7297 u98 98),Z1201,Z1201⟩,Z2230,Z3339,Z5211⟩,⟨⟨(R u96 Z1440 96),(R Z7492 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2385 112),Z3707,Z5459⟩⟩⟩,⟨⟨⟨⟨Z310,Z5738,Z310,Z310⟩,⟨Z1499,(R Z7514 u82 82),Z1499,Z1499⟩,(R u112 Z2434 112),Z3825⟩,⟨⟨Z634,(R (R Z6362 u82 82) u98 98),Z634,Z634⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7633 u98 98),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2823,Z4799⟩,⟨⟨Z1042,(R (R (R (R Z6842 u52 52) u68 68) u98 98) u116 116),Z1042,Z1042⟩,⟨(R u48 Z2035 48),(R (R Z7803 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3157 u121 121),Z5097⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7347 u52 52) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2285 112),Z3465,Z5263⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5951,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1521 32),(R (R Z7530 u82 82) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2511 113),Z3869⟩,⟨⟨Z724,Z6458,Z724,Z724⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R Z7676 u52 52) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,(R Z2887 u116 116),Z4905⟩,⟨⟨Z1119,(R (R Z6952 u70 70) u82 82),Z1119,Z1119⟩,(R (R Z2104 u33 33) u57 57),Z3208,Z5143⟩,⟨⟨Z1376,(R (R Z7385 u52 52) u116 116),Z1376,Z1376⟩,Z2331,Z3575,Z5291⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6074 u70 70),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1573 32),(R Z7547 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨Z773,Z6602,Z773,Z773⟩,⟨Z1934,(R (R Z7719 u52 52) u116 116),Z1934,Z1934⟩,Z3030,Z4970⟩,⟨⟨Z1186,(R (R Z7085 u82 82) u98 98),Z1186,Z1186⟩,Z2203,(R u48 (R u32 Z3280 32) 48),Z5173⟩,⟨⟨Z1404,(R (R Z7438 u52 52) u116 116),Z1404,Z1404⟩,(R u48 Z2350 48),Z3651,Z5376⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6270 u52 52) u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R Z7563 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2776,Z4758⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6795 u68 68) u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2010,(R (R (R Z7756 u52 52) u98 98) u116 116),Z2010,Z2010⟩,(R Z3103 u116 116),Z5062⟩,⟨⟨(R u32 Z1215 32),(R Z7309 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2238,Z3378,Z5226⟩,⟨⟨(R u96 Z1450 96),(R Z7496 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2402 48),Z3719,Z5530⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5566,Z160,Z160⟩,⟨(R u96 Z1458 96),(R Z7501 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2407 48),Z3759⟩,⟨⟨(R Z591 u10 10),Z6298,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),(R (R Z7572 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2786 u114 114),Z4770⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6802 u68 68) u82 82),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2019,(R Z7761 u98 98),Z2019,Z2019⟩,Z3115,Z5068⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7314 u52 52) u82 82) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2243 48),Z3397,Z5242⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5761,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1507,(R Z7519 u82 82),Z1507,Z1507⟩,(R u112 Z2472 112),Z3832⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6380 u52 52) u82 82) u116 116),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7647 u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2834,Z4817⟩,⟨⟨Z1070,(R Z6848 u68 68),Z1070,Z1070⟩,⟨(R u48 Z2050 48),(R (R Z7833 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3168,Z5109⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z7356 u52 52) u98 98) u116 116),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2310,Z3503,Z5269⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z5994 u68 68),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1533 32),(R Z7536 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3874⟩,⟨⟨Z740,(R Z6538 u98 98),Z740,Z740⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7691 u52 52) u98 98) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2984,Z4916⟩,⟨⟨Z1148,(R (R Z6958 u70 70) u82 82),Z1148,Z1148⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3236,Z5148⟩,⟨⟨Z1389,(R Z7404 u82 82),Z1389,Z1389⟩,Z2337,Z3615,Z5301⟩⟩,⟨⟨⟨Z518,Z6110,Z518,Z518⟩,⟨(R u32 Z1580 32),(R (R (R Z7552 u52 52) u82 82) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2720 113),Z4740⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6718 u68 68) u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R (R Z7742 u52 52) u98 98) u116 116),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z3035,Z5000⟩,⟨⟨Z1192,(R Z7094 u82 82),Z1192,Z1192⟩,Z2214,(R u112 (R u96 Z3309 96) 112),Z5183⟩,⟨⟨Z1409,(R Z7452 u98 98),Z1409,Z1409⟩,(R u48 Z2361 48),Z3668,Z5397⟩⟩⟩,⟨⟨⟨⟨Z261,Z5670,Z261,Z261⟩,⟨Z1483,(R (R (R Z7506 u52 52) u82 82) u116 116),Z1483,Z1483⟩,(R u48 Z2411 48),Z3763⟩,⟨⟨(R u9 Z619 9),Z6318,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1646 96),(R Z7594 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2810 u51 51) u53 53),Z4779⟩,⟨⟨Z992,(R Z6806 u68 68),Z992,Z992⟩,⟨Z2024,(R Z7766 u98 98),Z2024,Z2024⟩,Z3133,Z5078⟩,⟨⟨(R u96 Z1242 96),(R Z7318 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2261 48),Z3439,Z5250⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5772,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1511,(R (R Z7523 u82 82) u98 98),Z1511,Z1511⟩,(R u112 Z2477 112),Z3860⟩,⟨⟨Z679,Z6404,Z679,Z679⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7651 u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2838,Z4859⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6859 u68 68),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R u112 Z2065 112),Z3182,Z5131⟩,⟨⟨Z1340,(R Z7361 u98 98),Z1340,Z1340⟩,Z2314,Z3521,Z5275⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),(R (R Z6046 u70 70) u82 82),(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u96 Z1547 96),(R (R (R Z7540 u52 52) u82 82) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2613 113),Z3878⟩,⟨⟨Z761,(R Z6550 u98 98),Z761,Z761⟩,⟨Z1911,(R (R Z7699 u52 52) u116 116),Z1911,Z1911⟩,(R (R Z2993 u114 114) u121 121),Z4928⟩,⟨⟨Z1167,(R (R Z6998 u70 70) u98 98),Z1167,Z1167⟩,(R Z2162 u10 10),Z3251,Z5153⟩,⟨⟨Z1397,(R Z7409 u82 82),Z1397,Z1397⟩,Z2341,Z3620,Z5305⟩⟩,⟨⟨⟨(R u9 Z525 9),Z6126,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1601 96),(R (R (R Z7556 u52 52) u82 82) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2731,Z4745⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6769 u68 68) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1990,(R Z7749 u98 98),Z1990,Z1990⟩,(R Z3048 u121 121),Z5014⟩,⟨⟨Z1197,(R (R Z7146 u52 52) u116 116),Z1197,Z1197⟩,Z2226,Z3333,Z5192⟩,⟨⟨(R u32 Z1425 32),(R Z7489 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2376 112),Z3684,Z5406⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5707,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1489,(R Z7511 u82 82),Z1489,Z1489⟩,(R u112 Z2431 112),Z3822⟩,⟨⟨Z628,Z6338,Z628,Z628⟩,⟨(R u96 Z1655 96),(R (R Z7619 u52 52) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2820,Z4791⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z6823 u52 52) u68 68) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2028,(R (R Z7782 u52 52) u116 116),Z2028,Z2028⟩,(R Z3153 u121 121),Z5086⟩,⟨⟨Z1254,Z7327,Z1254,Z1254⟩,(R u112 Z2275 112),Z3460,Z5260⟩⟩,⟨⟨⟨Z378,Z5841,Z378,Z378⟩,⟨Z1515,(R (R Z7527 u82 82) u98 98),Z1515,Z1515⟩,(R u112 Z2483 112),Z3864⟩,⟨⟨(R Z697 u10 10),Z6438,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7667 u52 52) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R Z2866 u52 52),Z4864⟩,⟨⟨Z1101,(R (R Z6922 u70 70) u98 98),Z1101,Z1101⟩,(R u112 Z2073 112),Z3202,Z5139⟩,⟨⟨(R Z1355 u82 82),(R (R Z7377 u52 52) u116 116),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2327,Z3564,Z5286⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R Z6058 u70 70),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1558 96),(R Z7544 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2617 113),Z3882⟩,⟨⟨Z768,Z6574,Z768,Z768⟩,⟨(R (R Z1923 u69 69) u97 97),Z7707,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2999,Z4935⟩,⟨⟨Z1181,(R (R (R Z7024 u52 52) u70 70) u116 116),Z1181,Z1181⟩,(R u74 Z2172 74),Z3261,Z5166⟩,⟨⟨Z1401,(R Z7424 u98 98),Z1401,Z1401⟩,Z2345,Z3645,Z5330⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6146 u52 52) u116 116),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R Z7560 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u50 Z2753 50),Z4752⟩,⟨⟨Z941,(R (R (R Z6787 u52 52) u68 68) u116 116),Z941,Z941⟩,⟨Z2004,(R Z7753 u98 98),Z2004,Z2004⟩,(R Z3078 u52 52),Z5036⟩,⟨⟨(R u32 Z1206 32),Z7303,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2231,Z3351,Z5213⟩,⟨⟨(R u96 Z1444 96),(R Z7493 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2386 112),Z3710,Z5464⟩⟩⟩,⟨⟨⟨⟨Z320,Z5743,Z320,Z320⟩,⟨Z1500,(R Z7515 u82 82),Z1500,Z1500⟩,(R u112 Z2435 112),Z3826⟩,⟨⟨(R u9 Z637 9),(R Z6366 u82 82),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1765,Z7634,Z1765,Z1765⟩,Z2827,Z4803⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6844 u68 68) u98 98),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2038 48),(R (R Z7804 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3158,Z5100⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z7348,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u112 Z2287 112),Z3467,Z5264⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R Z5958 u68 68),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1522 32),(R Z7531 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3870⟩,⟨⟨Z735,(R Z6494 u98 98),Z735,Z735⟩,⟨(R (R Z1869 u68 68) u116 116),Z7680,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,Z2890,Z4906⟩,⟨⟨Z1125,(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),Z1125,Z1125⟩,Z2110,Z3210,Z5144⟩,⟨⟨Z1380,Z7391,Z1380,Z1380⟩,Z2332,Z3591,Z5292⟩⟩,⟨⟨⟨Z512,(R Z6076 u70 70),Z512,Z512⟩,⟨(R u32 Z1575 32),(R Z7548 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨Z774,(R (R Z6606 u52 52) u116 116),Z774,Z774⟩,⟨Z1943,(R (R Z7720 u52 52) u116 116),Z1943,Z1943⟩,Z3031,Z4978⟩,⟨⟨Z1187,(R Z7087 u82 82),Z1187,Z1187⟩,Z2204,(R u48 (R u32 Z3283 32) 48),Z5178⟩,⟨⟨Z1405,Z7440,Z1405,Z1405⟩,(R u48 Z2351 48),Z3661,Z5378⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6272 u52 52) u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),(R Z7564 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2780,Z4760⟩,⟨⟨Z967,(R (R (R Z6796 u68 68) u82 82) u98 98),Z967,Z967⟩,⟨Z2014,(R (R (R Z7757 u52 52) u98 98) u116 116),Z2014,Z2014⟩,(R Z3104 u116 116),Z5064⟩,⟨⟨(R u32 Z1219 32),(R (R Z7310 u82 82) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2239,Z3384,Z5230⟩,⟨⟨(R u96 Z1451 96),(R Z7497 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2403 48),Z3724,Z5537⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5571,Z161,Z161⟩,⟨Z1466,(R (R Z7502 u82 82) u98 98),Z1466,Z1466⟩,(R u48 Z2408 48),Z3760⟩,⟨⟨(R u74 Z594 74),Z6306,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1643 96),(R Z7578 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2787,Z4773⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6803 u68 68) u82 82),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2020,(R Z7762 u98 98),Z2020,Z2020⟩,Z3121,Z5071⟩,⟨⟨(R u96 Z1236 96),(R Z7315 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2249 48),Z3403,Z5247⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5764,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1508,(R Z7520 u82 82),Z1508,Z1508⟩,(R u112 Z2473 112),Z3854⟩,⟨⟨(R Z668 u69 69),(R Z6398 u82 82),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1808,(R Z7648 u98 98),Z1808,Z1808⟩,Z2835,Z4825⟩,⟨⟨Z1083,(R (R (R Z6850 u52 52) u68 68) u116 116),Z1083,Z1083⟩,⟨(R u112 Z2058 112),(R (R Z7835 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3179,Z5113⟩,⟨⟨(R u74 Z1336 74),(R Z7357 u98 98),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2311,Z3505,Z5270⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6002 u68 68),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1534 32),(R Z7537 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3875⟩,⟨⟨Z741,(R Z6542 u98 98),Z741,Z741⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7692 u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2985,Z4921⟩,⟨⟨Z1160,(R (R Z6992 u70 70) u98 98),Z1160,Z1160⟩,Z2136,Z3248,Z5149⟩,⟨⟨Z1390,(R (R (R Z7405 u52 52) u82 82) u116 116),Z1390,Z1390⟩,Z2338,Z3617,Z5302⟩⟩,⟨⟨⟨Z519,(R Z6114 u82 82),Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R (R Z7553 u52 52) u82 82) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2724 113),Z4741⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7744 u98 98),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3042,Z5001⟩,⟨⟨Z1193,(R (R Z7101 u52 52) u116 116),Z1193,Z1193⟩,Z2217,(R u112 (R u96 Z3310 96) 112),Z5184⟩,⟨⟨Z1411,Z7460,Z1411,Z1411⟩,(R u48 Z2362 48),Z3670,Z5401⟩⟩⟩,⟨⟨⟨⟨Z262,Z5685,Z262,Z262⟩,⟨Z1484,(R Z7508 u82 82),Z1484,Z1484⟩,(R u112 Z2428 112),Z3764⟩,⟨⟨Z621,Z6322,Z621,Z621⟩,⟨(R u96 Z1650 96),(R (R Z7599 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2813 u51 51) u53 53),Z4782⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z6808 u68 68) u98 98),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2025,(R Z7767 u98 98),Z2025,Z2025⟩,Z3141,Z5080⟩,⟨⟨(R u96 Z1244 96),(R Z7319 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2269 112),Z3451,Z5253⟩⟩,⟨⟨⟨Z354,Z5775,Z354,Z354⟩,⟨Z1512,(R (R Z7524 u82 82) u98 98),Z1512,Z1512⟩,(R u112 Z2478 112),Z3861⟩,⟨⟨Z680,(R Z6410 u98 98),Z680,Z680⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7654 u52 52) u116 116),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2839,Z4860⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z6863 u52 52) u68 68) u116 116),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R u112 Z2067 112),Z3184,Z5132⟩,⟨⟨(R u74 Z1343 74),Z7365,(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2315,Z3524,Z5277⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z6048 u70 70) u82 82),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1548 96),(R Z7541 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2614 113),Z3879⟩,⟨⟨Z763,(R Z6554 u98 98),Z763,Z763⟩,⟨(R (R Z1919 u69 69) u97 97),Z7700,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2994 u114 114) u121 121),Z4929⟩,⟨⟨Z1175,(R (R Z6999 u70 70) u98 98),Z1175,Z1175⟩,Z2165,Z3252,Z5155⟩,⟨⟨Z1398,(R Z7410 u82 82),Z1398,Z1398⟩,Z2342,Z3632,Z5306⟩⟩,⟨⟨⟨Z531,(R Z6130 u98 98),Z531,Z531⟩,⟨(R u96 Z1602 96),(R Z7557 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2734,Z4746⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6771 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1993,(R Z7750 u98 98),Z1993,Z1993⟩,(R Z3049 u121 121),Z5015⟩,⟨⟨Z1198,(R (R Z7158 u52 52) u116 116),Z1198,Z1198⟩,Z2228,Z3335,Z5193⟩,⟨⟨(R u32 Z1430 32),(R Z7490 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2377 112),Z3699,Z5413⟩⟩⟩,⟨⟨⟨⟨Z308,Z5720,Z308,Z308⟩,⟨Z1497,(R (R Z7512 u82 82) u98 98),Z1497,Z1497⟩,(R u112 Z2432 112),Z3823⟩,⟨⟨(R u9 Z630 9),(R Z6350 u82 82),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1658 96),(R (R Z7620 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2821,Z4793⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z6831 u68 68),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2029,(R (R Z7783 u52 52) u116 116),Z2029,Z2029⟩,(R Z3154 u121 121),Z5091⟩,⟨⟨(R u9 Z1266 9),(R (R Z7337 u52 52) u116 116),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u112 Z2279 112),Z3462,Z5261⟩⟩,⟨⟨⟨Z379,Z5842,Z379,Z379⟩,⟨Z1516,(R (R Z7528 u82 82) u98 98),Z1516,Z1516⟩,(R u112 Z2485 112),Z3866⟩,⟨⟨(R u74 Z703 74),Z6446,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7673 u52 52) u116 116),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,Z2870,Z4868⟩,⟨⟨Z1102,(R (R Z6948 u70 70) u82 82),Z1102,Z1102⟩,(R u112 Z2076 112),Z3206,Z5140⟩,⟨⟨Z1360,(R (R Z7383 u52 52) u116 116),Z1360,Z1360⟩,Z2328,Z3566,Z5287⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6062 u70 70) u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1559 96),(R Z7545 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2626 u116 116),Z3883⟩,⟨⟨Z771,(R (R Z6578 u52 52) u116 116),Z771,Z771⟩,⟨Z1924,(R (R Z7712 u52 52) u116 116),Z1924,Z1924⟩,Z3018,Z4936⟩,⟨⟨Z1184,(R (R Z7062 u52 52) u116 116),Z1184,Z1184⟩,(R Z2183 u98 98),Z3262,Z5170⟩,⟨⟨Z1402,Z7425,Z1402,Z1402⟩,Z2346,Z3647,Z5368⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z6150,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7561 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2774,Z4754⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6793 u68 68) u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2007,(R (R (R Z7754 u52 52) u98 98) u116 116),Z2007,Z2007⟩,Z3081,Z5058⟩,⟨⟨(R u32 Z1209 32),(R Z7307 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2236,Z3357,Z5217⟩,⟨⟨(R u96 Z1445 96),(R Z7494 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2387 112),Z3713,Z5473⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5744,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1503,(R (R (R Z7516 u52 52) u82 82) u116 116),Z1503,Z1503⟩,(R u112 Z2436 112),Z3829⟩,⟨⟨Z654,(R Z6370 u82 82),Z654,Z654⟩,⟨Z1770,(R (R Z7637 u52 52) u116 116),Z1770,Z1770⟩,Z2829,Z4805⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6845 u68 68) u98 98),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2039 48),(R (R Z7805 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3163,Z5104⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z7349,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2295,Z3498,Z5265⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),(R Z5970 u68 68),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1523 32),(R Z7532 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3871⟩,⟨⟨Z736,Z6502,Z736,Z736⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z7688 u98 98),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,(R Z2891 u116 116),Z4909⟩,⟨⟨Z1130,(R (R Z6955 u70 70) u82 82),Z1130,Z1130⟩,(R (R Z2131 u73 73) u97 97),Z3222,Z5145⟩,⟨⟨Z1383,(R Z7400 u82 82),Z1383,Z1383⟩,Z2333,Z3594,Z5296⟩⟩,⟨⟨⟨(R u9 Z513 9),(R (R (R Z6078 u52 52) u70 70) u116 116),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1576 32),(R Z7549 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2714 113),Z4733⟩,⟨⟨Z775,Z6610,Z775,Z775⟩,⟨Z1948,(R (R (R Z7735 u52 52) u98 98) u116 116),Z1948,Z1948⟩,Z3032,Z4992⟩,⟨⟨Z1188,(R Z7088 u82 82),Z1188,Z1188⟩,Z2205,(R u48 (R u32 Z3284 32) 48),Z5179⟩,⟨⟨Z1406,(R (R (R Z7447 u52 52) u98 98) u116 116),Z1406,Z1406⟩,(R u48 Z2352 48),Z3663,Z5380⟩⟩,⟨⟨⟨Z565,Z6274,Z565,Z565⟩,⟨(R u32 Z1629 32),(R Z7565 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2781 u114 114),Z4763⟩,⟨⟨Z971,(R (R Z6798 u68 68) u82 82),Z971,Z971⟩,⟨Z2015,(R (R (R Z7758 u52 52) u98 98) u116 116),Z2015,Z2015⟩,Z3105,Z5065⟩,⟨⟨(R u32 Z1221 32),(R Z7311 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2240,Z3385,Z5233⟩,⟨⟨(R u96 Z1452 96),(R Z7498 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2404 48),Z3741,Z5543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17367 ok17367)
