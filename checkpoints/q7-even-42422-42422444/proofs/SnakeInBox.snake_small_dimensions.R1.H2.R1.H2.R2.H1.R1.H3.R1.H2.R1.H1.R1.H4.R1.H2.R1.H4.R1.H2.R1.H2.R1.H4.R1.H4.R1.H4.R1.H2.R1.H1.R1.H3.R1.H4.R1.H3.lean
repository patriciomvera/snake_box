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
private def s34897 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3522881) (lf 111058459639834) (lf 106505)) (node (lf 61027123585067) (lf 9150512888952648220702) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132676) (lf 1157518572252381198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 8781559980984648679432) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 882796794214907942) (lf 82209907356971112272592904)) (node (lf 12416639143) (lf 7896107279136445759534) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 10805477398) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 1062926485121810444) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030431771) (lf 8043708236831480463376) (lf 9224480030123436720196) (lf 52231030431771)) (node (lf 8523341883) (lf 9371873833230728282170) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 1044928582843695146) (lf 6241820701) (lf 6241820701)) (node (lf 1135045110511911098) (lf 7784808468) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 101716168319113) (lf 9371765730346996776988) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023109831) (lf 88520082333708) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241445) (lf 141303082811500) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 1071986461069115412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 8781397866791225835556) (lf 110511187435657)) (node (lf 105015105904783) (lf 9150368779262130241576) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 1107974028549603342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1125974681821544456) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704458261) (lf 3473789) (lf 1107976775718043686) (lf 5704458261)) (node (lf 12416639145) (lf 9150666020136072118318) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 141300800765978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 891790796242714638) (lf 8523800631) (lf 8523800631))) (node (node (lf 270353) (lf 7600842268271616311320) (lf 1107996566927065162) (lf 270353)) (node (lf 17114325151) (lf 9150548940839411433544) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 141300398178372) (lf 6376087631) (lf 6376087631)) (node (lf 139105067049149) (lf 90165456699412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 163831125229611) (lf 8043744272225569259548) (lf 163831125229611) (lf 163831125229611)) (node (lf 110514274869385) (lf 141296371154952) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 7305541231908302716936) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 1062939679260966934) (lf 3277083) (lf 3277083)))) (node (node (node (lf 112710479126669) (lf 3424599) (lf 9076680879959936892964) (lf 112710479126669)) (node (lf 7583703085) (lf 8855401018067335692328) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 111061479538708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 131407411798191) (lf 76973598736396) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107194376) (lf 6420169578360718196752) (lf 1107978974741020714) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 9297996782744185028662) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 90165456699425) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 8707601871202370748430) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 6715326497336932417564) (lf 1108013059601760360) (lf 1368103)) (node (lf 1548473) (lf 8855419053356566134862) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 141300532674630) (lf 14966972575) (lf 14966972575)) (node (lf 140204578824383) (lf 1125993373518610452) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 90671650296583557193433100) (lf 6862972508620426952734) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 181424653697099) (lf 141296371925000) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506789159081) (lf 909801896485748744) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309863) (lf 7785299990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1216014783430770703) (lf 3228009) (lf 8781695104366632828964) (lf 1216014783430770703)) (node (lf 1532085) (lf 7896134299634698403884) (lf 1532085) (lf 1532085)) (node (lf 16174948557) (lf 17247191062) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 765688907970199564) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069845) (lf 7527046280379342618640) (lf 8781560013969997512772) (lf 51129237069845)) (node (lf 8389107757) (lf 9150566945342316298294) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 91270270304294) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979483) (lf 1071934784022396942) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727649128487) (lf 7527046286976412385308) (lf 57727649128487) (lf 57727649128487)) (node (lf 1459212463857270853) (lf 9298140915524447191126) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 127554154201170) (lf 1810649) (lf 1810649)) (node (lf 3219847) (lf 1107994367903711252) (lf 3219847) (lf 3219847))) (node (node (lf 130303739076749) (lf 7527109338470707314718) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 88520081948684) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 738665113464373256) (lf 16846250155) (lf 16846250155)) (node (lf 3522861) (lf 909818389160312858) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 172045) (lf 3162439) (lf 7785299994) (lf 172045)) (node (lf 61026049777679) (lf 8043744273325080887326) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1157533965415399438) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 1062924286098554888) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 3408249) (lf 909818391979180070) (lf 79724190736521)) (node (lf 16577454263) (lf 9371864819434403758126) (lf 16577454263) (lf 16577454263)) (node (lf 14765719765) (lf 137449758998550) (lf 14765719765) (lf 14765719765)) (node (lf 8389566517) (lf 1125976880844521484) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 9372026932528314974224) (lf 1126008766681727046) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9298122885732774887482) (lf 4228243487) (lf 4228243487)) (node (lf 105181121517887267174711324) (lf 1157555957527330858) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68727732084829) (lf 107756703137812) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6789194545579406164104) (lf 7822257242551085383708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126458200178887) (lf 141302814277665) (lf 126458200178887) (lf 126458200178887)) (node (lf 1062977070777794724) (lf 141303217029230) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522833) (lf 1126030756914511892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109961364504713) (lf 3391821) (lf 7453250307880231714852) (lf 109961364504713)) (node (lf 131403384938639) (lf 8043600163634562908200) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 10804707348) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253582) (lf 639588118403596300) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 30238650343447) (lf 3383707) (lf 8781532978078582079530) (lf 30238650343447)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 122060287959238) (lf 129753177489434) (lf 122060287959238) (lf 122060287959238)) (node (lf 140204444672183) (lf 1062927584632930318) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319057) (lf 7896134288639582126104) (lf 127551134302290) (lf 1319057)) (node (lf 516145) (lf 9372081006510169096264) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 107762944999492) (lf 6376054815) (lf 6376054815)) (node (lf 1153060608667254972) (lf 90167738400788) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 102266259734699) (lf 9298140883638609985564) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107132035269) (lf 765700456466169864) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 630578722407284744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 1125990074983677974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112160656195725) (lf 3539291) (lf 891802893958037540) (lf 112160656195725)) (node (lf 11879702701) (lf 9371927866530652176424) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 17247649812) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 76971317051404) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454280) (lf 8043483056850111528976) (lf 1062942978333311018) (lf 972878685320454280)) (node (lf 12819325099) (lf 9371846809433940754486) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 1157555957124677668) (lf 16711885013) (lf 16711885013)) (node (lf 66528440295481) (lf 747675608972312590) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100617059377319) (lf 7600770212876601507868) (lf 1108016358136643694) (lf 100617059377319)) (node (lf 1515697) (lf 9298239990318203011150) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 111061479604298) (lf 778321) (lf 778321)) (node (lf 9445881521099197104318) (lf 1044942872669356052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318390292645) (lf 8043564129339985739806) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 88520081440780) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855486620552901755048) (lf 1071931485487005704) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457321) (lf 135247850012694) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95668115996815) (lf 3309933) (lf 1062939679798427684) (lf 95668115996815)) (node (lf 33538661720085) (lf 9372026947921477763116) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948497) (lf 93469293232150) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 882782498282045452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85837127663781805736280076) (lf 7527055287578597376016) (lf 1071964470836346948) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9298276005921082507318) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 1071947981584711718) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523833435) (lf 1044913186661007374) (lf 8523833435) (lf 8523833435))) (node (node (lf 89464347826477860678582280) (lf 9297933718055750565916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 116561924391109) (lf 9298276023513268551766) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 17247928402) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 1071967769371164692) (lf 3350935) (lf 3350935))) (node (node (lf 8707655931444491223180) (lf 8043618172535514284062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 141296640360460) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 7231889363602151653384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 882798990016725018) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 565269) (lf 3293511) (lf 1071984262045827098) (lf 565269)) (node (lf 97318524510351) (lf 9371927861033094037534) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 141296774299662) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 1125974681821265928) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 3506553) (lf 1071947978161930278) (lf 97316510998665)) (node (lf 3825655849) (lf 9150512897748741242926) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 141298384551962) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1071933684913651724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122056529404046) (lf 6862891440528599253016) (lf 1062958371496099910) (lf 122056529404046)) (node (lf 12819325103) (lf 9298140900131284402234) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1157560355573907498) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 129749620047892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8560118009301034123400) (lf 9150422815860589019164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 137449759055994) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 141303753916532) (lf 15638257831) (lf 15638257831)) (node (lf 3326231) (lf 90162369609750) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155085) (lf 3359055) (lf 9224137738959569895460) (lf 1155085)) (node (lf 8781442908838841073806) (lf 7379535391378320605224) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 141298250317844) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740299874350) (lf 738667307118788620) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252030385236410391) (lf 3539327) (lf 891806192492920874) (lf 1252030385236410391)) (node (lf 16711622809) (lf 9371864822732938641460) (lf 16711622809) (lf 16711622809)) (node (lf 135254830145734) (lf 10805477402) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204310323383) (lf 1125977980355641358) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413531813) (lf 8855419023669752184856) (lf 1126029657402867794) (lf 99517413531813)) (node (lf 466993) (lf 9372026965513663807564) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 909835987185123398) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634747998) (lf 91267250044948) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128655344124075) (lf 9372080982320913285148) (lf 128655344124075) (lf 128655344124075)) (node (lf 128106595131529) (lf 1157533965012746248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 639585919380340744) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359007) (lf 1107978974740693014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171471) (lf 3408225) (lf 909817292467552292) (lf 1171471)) (node (lf 11879686313) (lf 9372080988917983051816) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 141303216979988) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762365821102) (lf 8560027917512914272268) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 1107978974741299242) (lf 50031738724379)) (node (lf 1126004373065261226) (lf 7896161326730020814902) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711884953) (lf 1157562554194542628) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 7453367389375915655182) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 126455515512999) (lf 8855148809891132719132) (lf 126455515512999) (lf 126455515512999)) (node (lf 2105521) (lf 8855419056655101018196) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 1157554860163170378) (lf 1056857) (lf 1056857)) (node (lf 1056893) (lf 1107993268392067092) (lf 1056893) (lf 1056893))) (node (node (lf 130303739125925) (lf 7600869293167915466782) (lf 130303739125925) (lf 130303739125925)) (node (lf 128656686547147) (lf 141296639623180) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040960235) (lf 738665108095549448) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 891802890870751258) (lf 3195179) (lf 3195179)))) (node (node (node (lf 113261375897743) (lf 3244399) (lf 9224443983734231646244) (lf 113261375897743)) (node (lf 12416622757) (lf 7896026214343152943150) (lf 12416622757) (lf 12416622757)) (node (lf 48933972369477) (lf 111061479538710) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464106941382832) (lf 891789697536802828) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120958896832669) (lf 8855220860888101011472) (lf 8781695121958818873412) (lf 120958896832669)) (node (lf 16980091061) (lf 9371846811632964010042) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051466) (lf 1157562554328760358) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204713140459) (lf 9224480000436622770190) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 92919941079177) (lf 7600842270470639566876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 1157554862176436328) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 127550328815636) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 141296773791758) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 9076563770976462258184) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3506491) (lf 1107978974740693018) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 22541666230281) (lf 3490121) (lf 137447141703706) (lf 22541666230281)) (node (lf 131403519221903) (lf 7379481348182792060968) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330887) (lf 1071945231530573838) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368015970476) (lf 9076861008551869251592) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 8781695105466144456742) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 141300398063642) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 78066802130958) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1044946171204354122) (lf 1318945)) (node (lf 12819292319) (lf 9298276008120105762874) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 909834887673495620) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672121417788) (lf 747687700647411732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1342104577880981547) (lf 8043699236229295472668) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135754527527676485861384) (lf 1157503178686709768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781959) (lf 630578715964833800) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 882795691481792534) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3277139) (lf 8560172045895129923620) (lf 42334217707533)) (node (lf 3288719377) (lf 9371783751342576058408) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 107762944606228) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 76971317035020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945346069) (lf 7895891089861657165840) (lf 1044928579018309674) (lf 48929945346069)) (node (lf 34638576050203) (lf 9372026952319524274228) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 141304022384666) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371723958) (lf 7231862345302922264590) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 98967590600869) (lf 6198817663272125448220) (lf 135247850012754) (lf 98967590600869)) (node (lf 1564857) (lf 8855401038958056620110) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 1157552660871446598) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889967) (lf 93463991631892) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 59926403964965) (lf 6862963501421172195358) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1157554855733985288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 738665108095533064) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 111056177938454) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43433863667727) (lf 3514795) (lf 1071946878650302500) (lf 43433863667727)) (node (lf 16174686377) (lf 8043618180232095678508) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 17247928340) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 9224110704167666089996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 8560181070686570725444) (lf 1270064576834289691)) (node (lf 8389107771) (lf 9150548930943806783542) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 891803996489564198) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302006923448) (lf 882783600075374606) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9372026969911710318676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 141300801110090) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 1044943972181000212) (lf 2105597) (lf 2105597))) (node (node (lf 130304007577765) (lf 7896026205547059920926) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 765700456734605324) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987)) (node (lf 3326251) (lf 1062939679260966938) (lf 3326251) (lf 3326251)))) (node (node (node (lf 26939175837705) (lf 3408241) (lf 765703201621360678) (lf 26939175837705)) (node (lf 31339772698647) (lf 8043618181331607306286) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 141302814277654) (lf 64327135158293) (lf 64327135158293)) (node (lf 958547) (lf 909804098328018956) (lf 958547) (lf 958547))) (node (node (lf 34636696870935) (lf 8043618164838932889616) (lf 1071964471239229508) (lf 34636696870935)) (node (lf 9298010295745849426076) (lf 7896134307331279798330) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 909820594022334506) (lf 6241869901) (lf 6241869901)) (node (lf 138004481663163) (lf 108856348950548) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128105521160359) (lf 6862999529118679597084) (lf 128105521160359) (lf 128105521160359)) (node (lf 179226167279687) (lf 9372063014101892137072) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925351) (lf 1126027460996972648) (lf 1925351) (lf 1925351)) (node (lf 3260687) (lf 135247849734164) (lf 3260687) (lf 3260687))) (node (node (lf 61026184060967) (lf 9371864810638310735902) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1157515273717448718) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 9076680864566774104072) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408193) (lf 108857154650138) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 172041) (lf 3547567) (lf 127550328815642) (lf 172041)) (node (lf 61026049810447) (lf 9298086841542593069086) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 882794047180668942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 909801899304763400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 891803991187963942) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 8855337970971087274030) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 17247928342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131093) (lf 1071933684510769164) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636696838159) (lf 9150512881256066826256) (lf 909835981883523142) (lf 34636696838159)) (node (lf 4228309039) (lf 8043735281518988918842) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1157552658992398378) (lf 8389369933) (lf 8389369933)) (node (lf 1144052309766652090) (lf 135247849242644) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 128105521160357) (lf 7379535384781250838556) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661570236615) (lf 88520216551438) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906676933) (lf 1157560360003092588) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 129750157590548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3260747) (lf 747687705881919524) (lf 110512261177481)) (node (lf 131404458746027) (lf 9371729708147047514152) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300615) (lf 1157560353694859278) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 9224479997138087886856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 3506557) (lf 1125991174495961126) (lf 46732801155093)) (node (lf 12416639129) (lf 9298239972726016966702) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 10805198874) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 909805195020632078) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319071) (lf 9371765728147973521432) (lf 1126010965704982602) (lf 1319071)) (node (lf 9371806279240076607646) (lf 9371909869724328706120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 1157552660737228868) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606910140) (lf 1044925280483049492) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102816082665643) (lf 8855401011470265925660) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 88519813054472) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 7453115184498247565320) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293467) (lf 1071946878649925654) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112711552868493) (lf 3539287) (lf 9224254832549881741348) (lf 112711552868493)) (node (lf 3288670225) (lf 9150548923247225389096) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 5503197204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1107962482066096140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101165808427144) (lf 6862891436130552741904) (lf 1125993373518938154) (lf 101165808427144)) (node (lf 12685107371) (lf 7822320307239519846454) (lf 12685107371) (lf 12685107371)) (node (lf 16711885015) (lf 90168611192868) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 8781388847497343172622) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 161631296618535) (lf 6862900449926877265948) (lf 9224480049914646020200) (lf 161631296618535)) (node (lf 1548465) (lf 9150566958536455831630) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388927) (lf 891820483057057812) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 90673421238059478307651596) (lf 7600842271570151194654) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 181425459003467) (lf 1107974028146950152) (lf 181425459003467) (lf 181425459003467)) (node (lf 136904835670185) (lf 74772293779464) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326247) (lf 135247849734166) (lf 3326247) (lf 3326247)))) (node (node (node (lf 96217938927759) (lf 3309929) (lf 1044925281288912932) (lf 96217938927759)) (node (lf 1532087) (lf 8043708252224643252268) (lf 1532087) (lf 1532087)) (node (lf 14027432081) (lf 90170758299670) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 765688910251900940) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537051025421) (lf 8043555114444149587984) (lf 909834884653596740) (lf 33537051025421)) (node (lf 8389107741) (lf 9298140897932261146678) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 141298384912422) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979451) (lf 78073110872078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57728185999399) (lf 7895981168451274506268) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 9371927891819419615318) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 141302814277714) (lf 1810641) (lf 1810641)) (node (lf 3252619) (lf 1126008766681628692) (lf 3252619) (lf 3252619))) (node (node (lf 130304812884109) (lf 7600896314765679738910) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1157554856002420748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 747672310437429256) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 91264968343578) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 303117) (lf 3211591) (lf 135247849734170) (lf 303117)) (node (lf 61027123585039) (lf 8855419026968287068190) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806795) (lf 909815644944941070) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127590605) (lf 1071931485487513608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015053) (lf 3424633) (lf 9224281855247157641254) (lf 97316511015053)) (node (lf 16577388711) (lf 7896134300734210031662) (lf 16577388711) (lf 16577388711)) (node (lf 14497259716) (lf 141304022384662) (lf 14497259716) (lf 14497259716)) (node (lf 68727597867093) (lf 1044912087149379596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614550798350) (lf 9372062961325334003728) (lf 8781695123058330501190) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9371909862027747311674) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 93469293838378) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084797) (lf 108856348983316) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8560118009301034123428) (lf 7896044218846057807900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 141303082745889) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1157560360137310318) (lf 16040927463) (lf 16040927463)) (node (lf 3211543) (lf 135247850012692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 109962438246537) (lf 3457357) (lf 765702102109732900) (lf 109962438246537)) (node (lf 131404458745999) (lf 8855256902879259574312) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 17247158292) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740367253550) (lf 8707502790911056789516) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 47830836387863) (lf 3441023) (lf 882798993238163498) (lf 47830836387863)) (node (lf 16711622837) (lf 8043600170231632674868) (lf 16711622837) (lf 16711622837)) (node (lf 135254830153943) (lf 141303082745882) (lf 135254830153943) (lf 135254830153943)) (node (lf 136905775440055) (lf 1071934784021889038) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1108013059601662034) (lf 1351717)) (node (lf 1056831) (lf 9371873843126332932172) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 141300398456900) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1107975676205760532) (lf 2089087) (lf 2089087))) (node (node (lf 1053944579064430763) (lf 9371927859933582409756) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912455598217) (lf 882794046778015752) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098120) (lf 9076428662987640897544) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440925) (lf 91264968343574) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112161729937549) (lf 3178845) (lf 9224263839749136498724) (lf 112161729937549)) (node (lf 11879702697) (lf 9298239969427482083368) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 141302814277652) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017742) (lf 7231862344203410636812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972878685320454280) (lf 9297861653864642740240) (lf 9076861027243566923818) (lf 972878685320454280)) (node (lf 16845889723) (lf 9371864823832450269238) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 141298250973220) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077753) (lf 747675611254013966) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005338443943) (lf 7822131141761518780444) (lf 1126030756914561134) (lf 127005338443943)) (node (lf 1515681) (lf 9372081009808703979598) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 141300800831562) (lf 761945) (lf 761945)) (node (lf 9445881518900173848766) (lf 1062957271447273492) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318390292621) (lf 8855220868584682405918) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 141296639574028) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150634525732254580904) (lf 74774575480840) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506473) (lf 137447141703702) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113260302041231) (lf 3342701) (lf 9224434976534976888868) (lf 113260302041231)) (node (lf 64324987297813) (lf 9372080991117006307372) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 141298653020182) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014928) (lf 882782500563746828) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85837127663781805736230924) (lf 7600842263873569800208) (lf 107759924822084) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9372062982216054931510) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1157555957258895398) (lf 138003676356811) (lf 138003676356811)) (node (lf 8523833403) (lf 9076870019049658892302) (lf 8523833403) (lf 8523833403))) (node (node (lf 89464347826477860678565896) (lf 9371720694350722990108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125358017413317) (lf 9372062999808240975958) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 135250735710290) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 111058459639828) (lf 3416479) (lf 3416479))) (node (node (lf 8707709976289488486540) (lf 8855274911780210950174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 1125988426924900364) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722466349) (lf 765686708946944008) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473719) (lf 93463991631898) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 565285) (lf 3342663) (lf 129750157590554) (lf 565285)) (node (lf 131403519221931) (lf 9298239963929923944478) (lf 131403519221931) (lf 131403519221931)) (node (lf 61029271330891) (lf 1044923633766301710) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298240007368016167116) (lf 8781695088973470040072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 91267250405414) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 9298086850338686091310) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 93469293232154) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1107962482066882572) (lf 2023543) (lf 2023543))) (node (node (lf 122058542678175) (lf 7895909108658213191704) (lf 1071965570750857286) (lf 122058542678175)) (node (lf 12819325087) (lf 9371927876426256826426) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1157562554597195818) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 130849265893396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034107016) (lf 9297996768450533867548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 725156514947497992) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 137449758998644) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 5503139862) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1946296333) (lf 3457359) (lf 7305793448880598712356) (lf 1946296333)) (node (lf 8781505959783715651726) (lf 8043618178033072422952) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 91270269943828) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192090799) (lf 765688905285664780) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1252047977422454807) (lf 5756068777307456864272) (lf 909820588720734250) (lf 1252047977422454807)) (node (lf 1531963) (lf 8855392017465150701620) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 17247928346) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 882783596853772302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692598437) (lf 9372026936926361485336) (lf 130849669234770) (lf 125905692598437)) (node (lf 1056817) (lf 9372062994310682837068) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 1157536168196784198) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634747966) (lf 882798990016725012) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1417261) (lf 6420223629252828135454) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 909815644542287880) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 639585921662042120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408159) (lf 909834881834975254) (lf 3408159) (lf 3408159)))) (node (node (node (lf 25840603766799) (lf 3440993) (lf 9224281854147646013476) (lf 25840603766799)) (node (lf 11879686289) (lf 7896026213243641315372) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 7784898580) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762097385646) (lf 8781388846397831544844) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50031738740763) (lf 7526983229984559317008) (lf 1125993373519216682) (lf 50031738740763)) (node (lf 4094124085) (lf 9371900852629469298742) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 765703206922960934) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 882783597793673230) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 126456052383911) (lf 9150296715071022415900) (lf 126456052383911) (lf 126456052383911)) (node (lf 2105505) (lf 9150566961834990714964) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 1071967772794011722) (lf 1056849) (lf 1056849)) (node (lf 1056889) (lf 1126007667169984532) (lf 1056889) (lf 1056889))) (node (node (lf 103915460059277) (lf 8043591150937750011934) (lf 103915460059277) (lf 103915460059277)) (node (lf 128657491853515) (lf 738678858970333196) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846266603) (lf 74774575497224) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 909817289648668698) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1187857) (lf 3285391) (lf 1107975676206415908) (lf 1187857)) (node (lf 12685058213) (lf 9150404811357684154414) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 141300800765974) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818463007429755056) (lf 891789699818504204) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282853224588) (lf 7896026197850478526480) (lf 1044942873474957380) (lf 990895282853224588)) (node (lf 12684992669) (lf 8043699252721969889338) (lf 12684992669) (lf 12684992669)) (node (lf 137453719216330) (lf 882798996258062378) (lf 137453719216330) (lf 137453719216330)) (node (lf 140204713140411) (lf 1745010708) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 128104447402149) (lf 8043564128240474112028) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 9372026973210245202010) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 1157555961688080488) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 129749620506644) (lf 3547567) (lf 3547567))) (node (node (lf 26941189349415) (lf 8043681222930297585694) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 141296773808142) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 882780299258789896) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3522875) (lf 107757643005978) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 40133852274697) (lf 3539273) (lf 1126035154961088538) (lf 40133852274697)) (node (lf 105015105904807) (lf 7600842277067709333544) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197523471) (lf 1157555955648282638) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1071931485890396168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946361877) (lf 3391869) (lf 1044926380800540710) (lf 1946361877)) (node (lf 8120639529) (lf 9371909855430677545006) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 108862456250394) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827109511223) (lf 78067070566414) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 1062960569982271562) (lf 270367)) (node (lf 17114325175) (lf 9372062984415078187066) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 107757643005985) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792886373586534460) (lf 765702099425329172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1342104577880981547) (lf 9371864809538799108124) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614661) (lf 88519813005320) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 630578716099051528) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 909817289648668694) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5167620109) (lf 3293523) (lf 8707745998485074772004) (lf 5167620109)) (node (lf 7583703087) (lf 7896107275837910876200) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 141300398063636) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 1044912086343385100) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84626873552489231146975240) (lf 9297843639466133225488) (lf 1062942977796227114) (lf 84626873552489231146975240)) (node (lf 67624193450011) (lf 9372080995515052818484) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 882795697723179044) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 7453223274187839537166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 125355869667493) (lf 6346391615862070296604) (lf 137447141703762) (lf 125355869667493)) (node (lf 1564849) (lf 9150548944137946316878) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 1157554859894734918) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889951) (lf 1044928579017981972) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 59926403964941) (lf 7600833264370896437278) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 1071945231127920648) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 765686706262409224) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211559) (lf 127550328815638) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1215997190170869775) (lf 3539297) (lf 90167738777636) (lf 1215997190170869775)) (node (lf 16174686353) (lf 9297996777246626889772) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 135250735710228) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 747674509460684812) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 8855148803294062952464) (lf 891820486144081988) (lf 1286173)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1157533967026012198) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058409375531192) (lf 9076680867865308987406) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167980613) (lf 9372081013107238862932) (lf 5167980613) (lf 5167980613)) (node (lf 1827025) (lf 1107996569813041226) (lf 1827025) (lf 1827025)) (node (lf 2105593) (lf 1062958370958917652) (lf 2105593) (lf 2105593))) (node (node (lf 130304007577741) (lf 8043600158137004769310) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 882794047046451212) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7231862342004387381256) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 1071946878649925658) (lf 3391789) (lf 3391789)))) (node (node (node (lf 44531361882121) (lf 3441009) (lf 765703203903062054) (lf 44531361882121)) (node (lf 65424633159703) (lf 8855274920576303972398) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 129753177489430) (lf 64327403610181) (lf 64327403610181)) (node (lf 1007735) (lf 9076707888363561631756) (lf 1007735) (lf 1007735))) (node (node (lf 52228882915351) (lf 8043681215233716191248) (lf 9076870048736472842308) (lf 52228882915351)) (node (lf 4228341815) (lf 8043708259921224646714) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 1157536166317735978) (lf 8389369947) (lf 8389369947)) (node (lf 1144052860663447770) (lf 111055640641556) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 128104447402121) (lf 6863008536317934354460) (lf 128104447402121) (lf 128104447402121)) (node (lf 179226167328839) (lf 9372081028500401651824) (lf 179226167328839) (lf 179226167328839)) (node (lf 15705358564) (lf 1157562558757945448) (lf 15705358564) (lf 15705358564)) (node (lf 3293455) (lf 137447141425172) (lf 3293455) (lf 3293455))) (node (node (lf 34637770743847) (lf 7896134291938117009438) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793800333) (lf 747686058359308302) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 891787498513547272) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440961) (lf 1044943972181000218) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 303113) (lf 3178821) (lf 129749620506650) (lf 303113)) (node (lf 34637770711055) (lf 7896161313535881281566) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1157532865903755278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 9076707886164538376200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 891803993469665318) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 9150485876150976970798) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960776315076) (lf 135250735710230) (lf 120960776315076) (lf 120960776315076)) (node (lf 8121131061) (lf 76973599244300) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882882575) (lf 9298086833846011674640) (lf 108859436449862) (lf 52228882882575)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1157554858015686698) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 137447140933652) (lf 2072701) (lf 2072701))) (node (node (lf 128104447385737) (lf 7527109337371195686940) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457663258823) (lf 91270270689318) (lf 126457663258823) (lf 126457663258823)) (node (lf 15906676901) (lf 1126029660020228204) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 130849669234708) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 9076545771971115532324) (lf 110512261243017)) (node (lf 131403384971407) (lf 7379517376979811090472) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 1125988427059118094) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 6051171644292049518604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704491029) (lf 3539325) (lf 7453367404769078444074) (lf 5704491029)) (node (lf 16711622839) (lf 9372026949020989390894) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 17247649818) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672231) (lf 78070828662798) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1319069) (lf 8043618169236979400728) (lf 1107996566927343690) (lf 1319069)) (node (lf 516157) (lf 9372026963314640552008) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 1157554859760517188) (lf 6376087583) (lf 6376087583)) (node (lf 1153060609606779068) (lf 1062939679260966932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 129204361732267) (lf 8855419025868775440412) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125705) (lf 738678858701897736) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 630578720125583368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326235) (lf 90167738400790) (lf 3326235) (lf 3326235)))) (node (node (node (lf 112711552966797) (lf 3359067) (lf 891802891676336164) (lf 112711552966797)) (node (lf 7583703081) (lf 9371909852132142661672) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 10805198868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 1125976880844013580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118757994471560) (lf 7600761199080276983824) (lf 1044928579823796266) (lf 118757994471560)) (node (lf 16845873339) (lf 8855337975369133785142) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393817) (lf 738668411999256590) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 161631833489447) (lf 7379409283991684235292) (lf 1108015258625015916) (lf 161631833489447)) (node (lf 1548449) (lf 9298140911126400680014) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 9445881521099734106302) (lf 909834881834975252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 90673421238057828838834188) (lf 7822203200455068467230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 181425459019851) (lf 1125988426656464904) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150666052579048063176) (lf 1044909887320129544) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408169) (lf 137447141425174) (lf 3408169) (lf 3408169)))) (node (node (node (lf 113810124972175) (lf 3342697) (lf 9076843009546522525732) (lf 113810124972175)) (node (lf 12483739828) (lf 8855364991469339918380) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 141298250317846) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 9076563773175485513740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129237069837) (lf 9297933711458680799248) (lf 1044942872669470788) (lf 51129237069837)) (node (lf 12685107381) (lf 9150666024534118629430) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1157552658723962918) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1107963581578231822) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727112241161) (lf 8043555121041219354652) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9150666042126304673878) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 141303082745938) (lf 2105565) (lf 2105565)) (node (lf 3285391) (lf 111056177938452) (lf 3285391) (lf 3285391))) (node (node (lf 6936768500368374268044) (lf 7822257243650597011486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1071945231396356108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8781397851398063046664) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 91267250044954) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 565261) (lf 3227975) (lf 137447141425178) (lf 565261)) (node (lf 91276186993368266130636814) (lf 9150566932148176764958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523139599) (lf 1157536164438687758) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127590573) (lf 74774575988744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 3449251) (lf 1044926379995054118) (lf 97316511015049)) (node (lf 135802505322663) (lf 8043708253324154880046) (lf 135802505322663) (lf 135802505322663)) (node (lf 14765695172) (lf 90170758299674) (lf 14765695172) (lf 14765695172)) (node (lf 68727597867061) (lf 1062926485658894348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 9372080975723843518480) (lf 1044943972986585158) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855419042361449857082) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 141298653626410) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019293) (lf 5503139860) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8560081976655523119240) (lf 8043618171436002656284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 17247928353) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1126030759531855982) (lf 16577798375) (lf 16577798375)) (node (lf 3277079) (lf 137447141703700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 109962438312073) (lf 3490125) (lf 8781415881189735350308) (lf 109962438312073)) (node (lf 7010555477762724118670) (lf 9150404808059149271080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 10804740116) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648379043718479918) (lf 639588120685297676) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447000599) (lf 3473791) (lf 9076680883258471776298) (lf 47832447000599)) (node (lf 12416524441) (lf 9371765743541136310324) (lf 12416524441) (lf 12416524441)) (node (lf 135254427492550) (lf 130852689133594) (lf 135254427492550) (lf 135254427492550)) (node (lf 136905775308983) (lf 78073110364174) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3020234789) (lf 8043744270026546003992) (lf 1126027458379579474) (lf 3020234789)) (node (lf 499769) (lf 9371900864724097204300) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 1157560357318737988) (lf 6375989279) (lf 6375989279)) (node (lf 69827243729007) (lf 1125990074983677972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128654538801323) (lf 9372026939125384740892) (lf 128654538801323) (lf 128654538801323)) (node (lf 128107668906181) (lf 1157532865501102088) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098088) (lf 639585915219591176) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473693) (lf 91267250044950) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112161730035853) (lf 3318163) (lf 909817290185850916) (lf 112161730035853)) (node (lf 11879702673) (lf 9372026945722454507560) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 141303082745876) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 7305649320498383061004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 32437673631771) (lf 9371648630159615164432) (lf 1071950177588068394) (lf 32437673631771)) (node (lf 138001528610987) (lf 7896134305132256542774) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 1157560355171254308) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943288) (lf 7231889366900686536718) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 127005875314855) (lf 7895918118056491204636) (lf 9224480053213180903534) (lf 127005875314855)) (node (lf 2105529) (lf 8043744303011894837332) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1044946175029739594) (lf 761937) (lf 761937)) (node (lf 2105473) (lf 1071964470836232212) (lf 2105473) (lf 2105473))) (node (node (lf 103915460059301) (lf 9297942726354516951070) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 141296639590412) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579047833768) (lf 1107960283042840584) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522857) (lf 765702099425329178) (lf 3522857) (lf 3522857)))) (node (node (node (lf 113261375783055) (lf 3162479) (lf 1071946879053185060) (lf 113261375783055)) (node (lf 11363716799950966136868) (lf 7600869301964008489006) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 141300398063638) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464107210014896) (lf 9076680866765797359628) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 103364831715468) (lf 7895990169053459496976) (lf 1107993268392181828) (lf 103364831715468)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 122060556427466) (lf 141298385190950) (lf 122060556427466) (lf 122060556427466)) (node (lf 69827243499579) (lf 1107963581578510350) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97318121824421) (lf 6715398554930970476572) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554284229) (lf 9372081014206750490710) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 141303753916498) (lf 1777825) (lf 1777825)) (node (lf 3449251) (lf 1107996566926999572) (lf 3449251) (lf 3449251))) (node (node (lf 8707709974640019669132) (lf 9150422816960100646942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1157562552583929868) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 8560054936911655288840) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 1044928579017981978) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1122313) (lf 3424585) (lf 130849669234714) (lf 1122313)) (node (lf 97318524477583) (lf 9372026940224896368670) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1157552657113350158) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007368016167084) (lf 1044909888126124040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 1107976775717765158) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9371873826633658515502) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 141298653020186) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523817079) (lf 1125976880844800012) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581619609742) (lf 8043483061248158040088) (lf 1107994367904088134) (lf 999903581619609742)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658419772) (lf 7784841236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1400875) (lf 9371783744745506291740) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1157502079175065608) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 141304022384756) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 747687700647411734) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3195219) (lf 7453367401470543560740) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 8855274917277769089064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 141298384551956) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 882782497342128140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1252047979033116695) (lf 6862873421732043227152) (lf 909820591002435626) (lf 1252047979033116695)) (node (lf 33539064422427) (lf 9371909858729212428340) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 141303753916442) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 882783596853805070) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 9372062965723380514840) (lf 1108016358136594514) (lf 125906229469349)) (node (lf 96718788214909369626001440) (lf 9372081008709192351820) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 108862456348742) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634616894) (lf 891806189405683732) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 59926672416811) (lf 6862945487022662680606) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 88519813513224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 9076437670186895654920) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490079) (lf 107757643005974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 43432789811215) (lf 3473761) (lf 1044925280483426340) (lf 43432789811215)) (node (lf 16174686381) (lf 9371765739143089799212) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 10805477396) (lf 7583965201) (lf 7583965201)) (node (lf 9372022478413690945710) (lf 738667312487628812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1270064574955225115) (lf 7600770206279531741200) (lf 9224480015829785559082) (lf 1270064574955225115)) (node (lf 4094124077) (lf 8043744286519220420662) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 1157518573862993958) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 8560172033800502018062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 126456052433063) (lf 9297870667660967264284) (lf 126456052433063) (lf 126456052433063)) (node (lf 9445588753034933305504) (lf 9371927890719907987540) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1157555959674814538) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 909835981346619412) (lf 1056881) (lf 1056881))) (node (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 128657491869899) (lf 1157515273583230988) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 74772293828616) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 90165456699418) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9346855575561) (lf 3309935) (lf 1125990074984333348) (lf 9346855575561)) (node (lf 103366442524836) (lf 9371765740242601426990) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135158341) (lf 10805198870) (lf 64327135158341) (lf 64327135158341)) (node (lf 974965) (lf 909804096046317580) (lf 974965) (lf 974965))) (node (node (lf 990895282853224588) (lf 9371765723749927010320) (lf 9076843027138708570180) (lf 990895282853224588)) (node (lf 16980091053) (lf 9298077849736501100602) (lf 16980091053) (lf 16980091053)) (node (lf 137453853434058) (lf 891806195512819754) (lf 137453853434058) (lf 137453853434058)) (node (lf 139105067032763) (lf 90162369576980) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318121824393) (lf 8855220867485170778140) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757857351) (lf 9372063002007264231514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892581) (lf 141302814376040) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 130849266352148) (lf 3211535) (lf 3211535))) (node (node (lf 26941189349391) (lf 7600977379558972555294) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 88520215707662) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441399271468) (lf 8560172030501967134728) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3350935) (lf 1071964470836232218) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 40134926016521) (lf 3162443) (lf 7231871364596804927524) (lf 40134926016521)) (node (lf 96218744414351) (lf 7895990182247599030312) (lf 96218744414351) (lf 96218744414351)) (node (lf 61029271330831) (lf 88520216444942) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007367613317292) (lf 9076870015751124008968) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004497941) (lf 3416479) (lf 1062940779310055462) (lf 29139004497941)) (node (lf 8120639513) (lf 8855419035764380090414) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 141300532297754) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440148023) (lf 765690004797292558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 7895918115857467949080) (lf 1071967769371230282) (lf 270365)) (node (lf 12819226783) (lf 9371864833728054919240) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 107762944720964) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 882795691481792532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 163830319906859) (lf 8043708243428550230044) (lf 163830319906859) (lf 163830319906859)) (node (lf 119310502125765) (lf 141296371138568) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (node (lf 3195163) (lf 90165456699414) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 8781532974780047196196) (lf 42334217805837)) (node (lf 3288703017) (lf 9371864816135868874792) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 108862456250388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 1062926485121302540) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107210772) (lf 5829873768000938803216) (lf 1071950177185185834) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 7896044233139708969014) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 909817295487451172) (lf 8120901657) (lf 8120901657)) (node (lf 1117028512710705334) (lf 738668409717555214) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 125356406538405) (lf 6420178592157042720796) (lf 1126035154961088594) (lf 125356406538405)) (node (lf 1564833) (lf 9298122896727891165262) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1071965573770756166) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889919) (lf 1071950177184858132) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 59926672416805) (lf 8043555122140730982430) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 1157555955245629448) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 882780298318872584) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 129749620506646) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1216014782356914191) (lf 3178857) (lf 1107975676206137380) (lf 1216014782356914191)) (node (lf 12550856885) (lf 8043699245025388494892) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 141303753916436) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184944) (lf 747674511742386188) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944730714125) (lf 9297870661063897497616) (lf 9224263857341322543172) (lf 15944730714125)) (node (lf 8389107765) (lf 9371909859828724056118) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 909818394999078950) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 9224254820455253835790) (lf 2056315) (lf 2056315))) (node (node (lf 22542605918217) (lf 9371702679952213475356) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704851525) (lf 8855419057754612645974) (lf 5704851525) (lf 5704851525)) (node (lf 2105567) (lf 1157560357721391178) (lf 2105567) (lf 2105567)) (node (lf 2105585) (lf 1071965570347876372) (lf 2105585) (lf 2105585))) (node (node (lf 103915460010125) (lf 9371765731446508404766) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 891801246301208588) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 738665111182671880) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 90167738400794) (lf 3457325) (lf 3457325)))) (node (node (node (lf 44533509398537) (lf 3457393) (lf 7453367402570055188518) (lf 44533509398537)) (node (lf 11437260579666835849238) (lf 9297996778346138517550) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995510293) (lf 141303082745878) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 9224281840953506480140) (lf 974931) (lf 974931))) (node (node (lf 34636696870927) (lf 7600977371862391160848) (lf 1107993268392460356) (lf 34636696870927)) (node (lf 4228341807) (lf 8855364999165921312826) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 93469293559850) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663447738) (lf 5503107092) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 97318121808009) (lf 7896026204447548293148) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 9372081032898448162936) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 1157555961956515948) (lf 15906709733) (lf 15906709733)) (node (lf 3326223) (lf 1071984262045827092) (lf 3326223) (lf 3326223))) (node (node (lf 25841409253391) (lf 8043708244528061857822) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1157516373229092878) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 891787500795248648) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473729) (lf 108859436351514) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 565257) (lf 3293509) (lf 130849266352154) (lf 565257)) (node (lf 61027123585063) (lf 8043735266125826129950) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898083468) (lf 891801246435426318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 1044909887320637448) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 909818389697478694) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 7600977388355065577518) (lf 12819292327) (lf 12819292327)) (node (lf 120960776315076) (lf 141303753916438) (lf 120960776315076) (lf 120960776315076)) (node (lf 8389566549) (lf 1107962482066604044) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030431767) (lf 9298113855443775946768) (lf 1107994367903809606) (lf 52231030431767)) (node (lf 8523341879) (lf 8855401027962940342330) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1071950180607967274) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 90162369609748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128105521160329) (lf 7600896313666168111132) (lf 128105521160329) (lf 128105521160329)) (node (lf 126458200129735) (lf 93469293944874) (lf 126458200129735) (lf 126458200129735)) (node (lf 15369543845) (lf 1157562559026380908) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 1108016358136594452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92369178460297) (lf 3342667) (lf 7231889378995314442276) (lf 92369178460297)) (node (lf 105015105872015) (lf 7896026211044618059816) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1157562552718147598) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 6272532573176966791180) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 3359103) (lf 882798990956462122) (lf 46732801187861)) (node (lf 12416622761) (lf 9372062977818008420398) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 141302814277658) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204444672215) (lf 1044913185855012878) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319065) (lf 9371864807339775852568) (lf 1126010965705261130) (lf 1319065)) (node (lf 516153) (lf 9372062992111659581512) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 1157555959272161348) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1071946878649925652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 129205167055019) (lf 9150566931048665137180) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 747686057956655112) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 8781280757807751200776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 1107975676205760534) (lf 3375389) (lf 3375389)))) (node (node (node (lf 94568470151309) (lf 3391835) (lf 8781541981979301953572) (lf 94568470151309)) (node (lf 7583703057) (lf 8855419032465845207080) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 8657715220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407143362735) (lf 738667307118805004) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118759605141657) (lf 7895909104260166680592) (lf 9076843012845057409066) (lf 118759605141657)) (node (lf 138001394393259) (lf 9150485880549023481910) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 1157554857613033508) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393785) (lf 9224110705267177717774) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 161631833538599) (lf 7526983236581629083676) (lf 9224480052113669275756) (lf 161631833538599)) (node (lf 2105533) (lf 9371927887421373104206) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 1157562556476244038) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 107757643005972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90673421238059478307602444) (lf 7895990176750040891422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 1062924286098046984) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424553) (lf 1071984262045827094) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113811198713999) (lf 3178861) (lf 9224416962136467374116) (lf 113811198713999)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 141298384551958) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 7305793435686459179020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736280084) (lf 9371720687753653223440) (lf 1062957271447388228) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 1157554857747251238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731871803) (lf 1125977980356149262) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727112224777) (lf 8855211860285916020764) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 9372026971011221946454) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810593) (lf 141303216980050) (lf 1810593) (lf 1810593)) (node (lf 3318163) (lf 1044946171204288532) (lf 3318163) (lf 3318163))) (node (node (lf 8707709976289488486564) (lf 7896044219945569435678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 88520082227212) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 747672312719130632) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 1125991174495322138) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 303125) (lf 3260743) (lf 1062977062656868378) (lf 303125)) (node (lf 97318524510375) (lf 9298140884738121613342) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556295) (lf 88520216166414) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307497500845) (lf 1107960283043348488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 3473785) (lf 1062940778772971558) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 8855364992568851546158) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120960776315076) (lf 91270269943834) (lf 120960776315076) (lf 120960776315076)) (node (lf 66528305913909) (lf 9076861010750892507148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 104464343359630) (lf 5829873772398985314328) (lf 9076843028238220197958) (lf 104464343359630)) (node (lf 12819325111) (lf 9150566947541339553850) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1107978977626996778) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 127550328356884) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8560118005452542083208) (lf 8855274910680699322396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 10805583988) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1157562559160598638) (lf 15638257863) (lf 15638257863)) (node (lf 3293463) (lf 1126035154961088532) (lf 3293463) (lf 3293463)))) (node (node (node (lf 900812294652559497) (lf 3539277) (lf 765702104391434276) (lf 900812294652559497)) (node (lf 8781505959783715651750) (lf 9371765736944066543656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717255) (lf 90170758299668) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503584177088541343790) (lf 76967290503180) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 47832447049751) (lf 3506559) (lf 891806190211219498) (lf 47832447049751)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 141303216979994) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204310323415) (lf 1107963581577723918) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1315079681447624741) (lf 9371909843336049639448) (lf 1108015258624950354) (lf 1315079681447624741)) (node (lf 499761) (lf 9371927886321861476428) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1126007669787672644) (lf 8523603999) (lf 8523603999)) (node (lf 69827243663423) (lf 91264968343572) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128655344107691) (lf 9372062967922403770396) (lf 128655344107691) (lf 128655344107691)) (node (lf 119310502109321) (lf 891801246032773128) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 6272532570977943535624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490077) (lf 93466273333270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918828892453732493) (lf 3375457) (lf 8781559996377811468324) (lf 918828892453732493)) (node (lf 16174686383) (lf 9372062974519473537064) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 130852689133588) (lf 5436448785) (lf 5436448785)) (node (lf 8855513644349823500462) (lf 738667310205927436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50029859676187) (lf 6420178585559972954128) (lf 9076870034442821681194) (lf 50029859676187)) (node (lf 16845856939) (lf 9371873831031705026614) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 1125990077601628196) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 8707628892800135020558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100067236446375) (lf 8043492070646436053020) (lf 1126035154961088628) (lf 100067236446375)) (node (lf 1450145) (lf 9150548947436481200212) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 1157552661139882058) (lf 729169) (lf 729169)) (node (lf 1056895) (lf 107759924707348) (lf 1056895) (lf 1056895))) (node (node (lf 95119232770189) (lf 6862999530218191224862) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860593524939) (lf 88520081489932) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150666052578913616040) (lf 1125974681820758024) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162411) (lf 882795691481792538) (lf 3162411) (lf 3162411)))) (node (node (node (lf 927837191354318991) (lf 3211631) (lf 9076870031144286797860) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 7600878309163263246382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 141300532297750) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 7453376395475658784780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120957017759884) (lf 8043564121643404345360) (lf 1126007667170099268) (lf 120957017759884)) (node (lf 12685058205) (lf 8043681238323460374586) (lf 12685058205) (lf 12685058205)) (node (lf 137453853442267) (lf 1157560355305472038) (lf 137453853442267) (lf 137453853442267)) (node (lf 8255135803) (lf 1125977980356427790) (lf 8255135803) (lf 8255135803))) (node (node (lf 101716168335525) (lf 6862972507520915324956) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358554316997) (lf 9150666044325327929434) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 141304022384722) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 1126010965704917012) (lf 3482023) (lf 3482023))) (node (node (lf 8707709976289488437388) (lf 9297996769550045495326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 88520215658510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868428) (lf 765686711228645384) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3391803) (lf 93466273333274) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1677860873) (lf 3457353) (lf 135247850012698) (lf 1677860873)) (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 1062938032275816462) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 9076842994153359736840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 1125991174495682598) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 8855401021365870575662) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 107762944606234) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 9224479999337111142412) (lf 8121147479) (lf 8121147479))) (node (node (lf 999903581619609742) (lf 6420178589958019465240) (lf 1126008766682005574) (lf 999903581619609742)) (node (lf 12819292335) (lf 9372026955618059157562) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1157533969039278148) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658288700) (lf 137447140966420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32438747504683) (lf 8043681221830785957916) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 725157614459142152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1157562559697469558) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 765702099425329174) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3227987) (lf 882795692421578788) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 9150422822457658785832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491847) (lf 141298653020180) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 891789696731086860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13745439023113) (lf 7600743184681767469072) (lf 9076707904856236048426) (lf 13745439023113)) (node (lf 67624059232283) (lf 8855419039062914973748) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 137449758998554) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371723990) (lf 6272631653468280750094) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 125906229502117) (lf 9372080980121890029592) (lf 1126030756914511954) (lf 125906229502117)) (node (lf 1564861) (lf 8043744299713359953998) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 141300532396102) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186097745982) (lf 909820588183601172) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 24741897609229) (lf 8043537107742221467678) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1157552656710696968) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 74768267247624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 107759924707350) (lf 3178789) (lf 3178789)))) (node (node (node (lf 43433863553039) (lf 3490145) (lf 1062939679261343780) (lf 43433863553039)) (node (lf 11879653521) (lf 7527109346167288709164) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 8657993748) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 9076536751577721241612) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834273307) (lf 7895918111459421437968) (lf 891820483862380612) (lf 1270064576834273307)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 882796797234806822) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153058410315055288) (lf 8781532962685419290638) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 111061479882826) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 108857154650132) (lf 2105599) (lf 2105599))) (node (node (lf 97318390243469) (lf 6863008537417445982238) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 747686058225090572) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 74774575529992) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1044925280483049498) (lf 3309867) (lf 3309867)))) (node (node (node (lf 26939175854089) (lf 3342703) (lf 9224480012531250675748) (lf 26939175854089)) (node (lf 1499191) (lf 7600896323561772761134) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 17247649814) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007733) (lf 8781559983183671934988) (lf 1007733) (lf 1007733))) (node (node (lf 17044242358287) (lf 7822257235954015617040) (lf 1062957271984472132) (lf 17044242358287)) (node (lf 16980091037) (lf 9371864826031473524794) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1157533967294447658) (lf 6241869909) (lf 6241869909)) (node (lf 140204578791611) (lf 107756703105044) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 101716168335497) (lf 9371729701549977747484) (lf 101716168335497) (lf 101716168335497)) (node (lf 179225630408775) (lf 9298276037806919712880) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925349) (lf 1157560359734657128) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 7785299988) (lf 3244303) (lf 3244303))) (node (node (lf 26941189316623) (lf 8043699237328807100446) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 141296773840910) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 882780301540491272) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375425) (lf 107759924707354) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 40134926082057) (lf 3195211) (lf 747687703600218148) (lf 40134926082057)) (node (lf 131403384971431) (lf 8855220874082240544808) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 141296774578190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1107960283043627016) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3441021) (lf 1071947978564812838) (lf 46731190542357)) (node (lf 12416639157) (lf 9371927869829187059758) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 111061479538714) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 882783596853755918) (lf 8523800663) (lf 8523800663))) (node (node (lf 270361) (lf 8043492068447412797464) (lf 111058459705418) (lf 270361)) (node (lf 17114325167) (lf 8855401035659521736776) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 107760797237316) (lf 6376087639) (lf 6376087639)) (node (lf 139105067180221) (lf 891802890870751252) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 163831125213227) (lf 8043735265026314502172) (lf 163831125213227) (lf 163831125213227)) (node (lf 128106595147973) (lf 88519813021704) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 1044925280483049494) (lf 3244315) (lf 3244315)))) (node (node (node (lf 95118293082253) (lf 3359063) (lf 882795694703280164) (lf 95118293082253)) (node (lf 3288702993) (lf 7896134297435675148328) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 141300532297748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485231) (lf 1071933684510261260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107210760) (lf 6346382602065745772560) (lf 93466273660970) (lf 84628054252200188107210760)) (node (lf 11585104751533025091626) (lf 8043618185729653817398) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384981) (lf 1157536165915082788) (lf 14564384981) (lf 14564384981)) (node (lf 1144050110474928310) (lf 8560027918612425900046) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125356406571173) (lf 6641539521041959993372) (lf 9076870068527682142312) (lf 125356406571173)) (node (lf 2105535) (lf 9371909873022863589454) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 1157555959406379078) (lf 17114587343) (lf 17114587343)) (node (lf 140204578824415) (lf 93466273333268) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 59926403915789) (lf 9297933719155262193694) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 88519813791752) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 891787497707831304) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260711) (lf 130849266352150) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1216014783430656015) (lf 3211625) (lf 1125990074984054820) (lf 1216014783430656015)) (node (lf 1499317) (lf 9371864818334892130348) (lf 1499317) (lf 1499317)) (node (lf 14027432137) (lf 137449758998548) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 7231889365801174908940) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 33537051025429) (lf 6862963493724590800912) (lf 909834882371895364) (lf 33537051025429)) (node (lf 4094009373) (lf 8855419040162426601526) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1157536166049300518) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523849851) (lf 909805195557945358) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727112241189) (lf 6862963500321660567580) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884293) (lf 9150566962934502342742) (lf 5704884293) (lf 5704884293)) (node (lf 1826977) (lf 1157562556744679498) (lf 1826977) (lf 1826977)) (node (lf 3187075) (lf 108859436351508) (lf 3187075) (lf 3187075))) (node (node (lf 130304812884133) (lf 7379535385880762466334) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 909815644810723340) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 8781388844198808289288) (lf 16846250187) (lf 16846250187)) (node (lf 3506477) (lf 1125990074983677978) (lf 3506477) (lf 3506477)))) (node (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 882796791933206566) (lf 82208726765350394861289480)) (node (lf 11437512784544570728470) (lf 9371783754641110941742) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 64327672045589) (lf 141303216979990) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007699) (lf 1044912086343893004) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915343) (lf 9371864802941729341456) (lf 1126007667170377796) (lf 52228882915343)) (node (lf 4228341791) (lf 9298086856935755857978) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 141298653347882) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663316666) (lf 130849265860628) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128104984289445) (lf 8043600157037493141532) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007486189767) (lf 88519813898248) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 129753177555052) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 127551134302228) (lf 3375377) (lf 3375377))) (node (node (lf 61026049810471) (lf 8855364983772758523934) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 765700456868823054) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 909801897023062024) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506497) (lf 111056177938458) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p34897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49cc39a52758a2249c2939c8a7109d49c6177926aa4df0bbc092851701e14986092851124c1487e3ad921ea4db0ba4935c12501e149a62c3813ca4cf015c02a8916a4cb09240f5526386c60eda930c5330ae5497e2638488a4bb07f40a1916522d1491622c853324a249142b983c724b7131c1b746738eba119433952598aba157c1aa525786c6144c20152558b6a16ec2bd52538eba19ca928c50b0a1a0dba618cc31185e0d52927c5dd0c99246e48d8053124149363fc8334a4971964316524588b249142b952498b220552915d22b0669491e09881928fe31ebc16087710fe104460918110a48b0e7421f52438ee6216a920c76d111548fe2aa87a9113a214291ec335038248ee3fc9239913a1f6a91bc5db0af548d6092851b2467011407948578ee2215c2aa523185c248b2917c5871e9d48b628185ed038e0f943ef882d90b220b2915c7f7114f22a44535229878e13b23c5c8970f15489e82f84e120a5489644e87e48f3f22143cf52238afe0db2910c59d0af5487e2e186daa43b174c30b521b8b0e04fa5eac25105da04c45e9cbd517a60d5290cc25105da04c40f24cd18bbe1002667cccf19a20d52064c127019215ac1aa521786c6121290ac0eb04de1eac44687e6a42717842bd52118afa15ea061c1270185043e091810ea41f0d8c1dd520d8ba615ea669ccd319aa0d52905c5d923e148263ac85190e51481e2ce8154a40b3ce4901c6791e7d472e3b091ca8fab1e8443987d4a3230f048c8819ea40317642cb857a8193049c06451ff8b3a0e228fec41121ad47ee0918313021d47e61e087758eea225c40f51f780c247d63bb880ca3e717648f651f18b2a15ea8f7c5dd23db164c2bd51eb80c21ef43bbc8850eed47a60f891dea3cf161c2bd51e58bc60f528f1c7390b261afa8efc5e123bd1fb645487eca3c3176c1ea51df859e06c28eec5d90af5476e44e87a8a3b31d5433091d7866a21f443f87fca3ab078409f51d3913a21e28e8c1cf008d20fe454883e906322a441851cf8f9e219e44a8866a39b46441e15199a3321f428e5c7d103391d7e0ce87cf0ebe219c2fa51c98ebe219c2f747bf8f7e1e36439878ca38f1d743ac87571696188c5a451c583fe082460051bf8eba1d643ab8aa9154a179c5444a378aca15742774a3586a20cfc2ed85e3045d28c62b7835306a2010c04a47d98eba1d6c51b8a310b4628d237cc1410eba1d643ab85650aba0d4419f86f90bb21bec37e82cf0fb2192c326822d086a13b28d5d1ab06ed46564268810a2d71b0c659516983fa06823ecc6f90bb21d643ab86fb0aca1574276916b0df2162c2c985750bb21d643ab86fd059e45a433e87d89a5b1d743ad91948fb346fc1598d111aee1f6469683792387125c6434d2d8ad615941c5838d1a5a4706244836c8fb3202c40887610ece1f443e08199028606cc66647698ed21f628dfc75d0eae07c432884350cfa34440fe8c22a2d31be42c99168a2d71be42c9859522d546f61e29191034146ee8c38376a3731da43e151b78f860dec8dac769102546ce44b8774999b055c0af813b199946c63ae875b0b8a171c1c5815706ee050c8d5c811109a1f02572c75d0eb6169c2d48ae4a32b169c2d48b648ecb221441046f98eb21d5c37c86fb0df21d643ab87650dfa0b3c8ca91ab1acd46561599195028233fc8aa81a10fa21d843dd875b0eae45a435c8277028d4656159919503fe1d6c3ab867d0cf2364435c81a104ee459a8cac6791a191d962b2855d09da1be40a087590eae0d4419f85750dfa0acc167822f0eca359c67f81ff22b61f443b087bb1ad246c48d18d65236646546b151b38b1a45a28d1c75d0eb2468a8d8c75b0ade15ac6908aa30cea35b42cc858d1a6e0ed46b1838d0286169454251af87de0dba3b2c6f90eb21d5c37e82cf0ec946b63ae875906a20d1c1f7861303ce01323dbc7b70f9d1d963b291ab8cf236223b2c2b309a61d6c3ab867d0cf236446868cb303fe456c3e887d30faa1d843b187650f7620dc3d0814701ae09dc35d849108da029462c51a98eba1d648d4483b909a20ea41cc873107146a60e88614a34f0e7c2e251a583fe06728d1c3ed0c2546861048146a33f362c2078d44a33b028c62c47b7912a1eda8cdc08900d946668b18142a32f1a8c55351958cb22a8a8c9d18f078946463eb918f909a209265fccbf02be353a8b8c3db07852a8e3ae875b0eb22a8a37cc7590eae177c37c91710dfd4636207918b878a46261bd9187a2ee207a402c8951009461633a8d88a30719d413d8c82a2e315942ae84ec8df317842ef85790eb61d5c37c82630d7245c48bfcd5d0cea35628b8c2b30af21d5c3ad82630d7245ec8bf917122e92a8e55086811545460633a8d80a2eb45d46c4517182820cfc1a8822f03fe456c3eb8767104a45c48c0516ba2d635028c0c75d0eae2a7454f8621078945fe2bc87570eb61ae48bcd1791a1945f613d8144a2f732d433a8cb2a2f319d46885177912e202a8bac6751b1545ce44287d2a2e313848b4516f995e35542708d66a2db051c3b187bca2d719d46a24a6d8eb61d645368a910d1a2a4a8b4cd690cea35b28b3c14722cb1f448b1c8970f754586207837aa2bf31fc0ff8c6aa2bb1d743ab821f0c99456e0ff81a0a2b30a2c8abc59b0d7145566b381ff19c5454e0a4818aa2a315bc2b5837d0769) (ReplayFast.packedGroup 6 0x2b9c24e8acb089a1d6457685e70a061d6c575874d069a0d1c32e803107ca20a4415876b0ede21e44508663065e0904122871b14aa28bc34692771559018e95883570ca61d5c3ae8ae70eb22bb424e8acb0bce2e2c2268503020e00543ad8aeb0e9a0d441a6833f073e35c42d28a2f032606442ce81550cba00c41f2892310521dac3c0885110f2155403188f50096091c04181cf253d018e3ab856f06a60d4404b806700c64a4a32ec757093a2b2c08380150ade0d4c1a88099251e23d224ec56b0aca485c3ab875d15ce12745178107002a1d64576856b06a60d3432e85e914aa4a8447a8019253919763ac875715da1d6c5758ad30d16194c6c0449d8ca612746c087570eb62bac3ac8aed0ad61594345921715a5127608380150ca61d5c3ae8ae70eb22bb42b7856b0aca17a495b8a55254223d424e8407077600c402285a1130219749544923820e00543ab875b15d615ac1a9834d097a4a7232ec7590eae2bb417185070eba2b9c22a824702421d6c575874d06a61a2c25a86d31112222c3b5876d0f521e0c42980e90106155407f805124f6277224ec7570eba2b9c3ac8aed0bd2295495b8107002a1d6c575874d0ad615941a9834d068e0d5c1b18ad30d1612d427f849d0b421b4c444876b107a120c0658923013e48ca24ec7590eae2bb41b18ad309fe1d6c57584b50d161d745738107002a17a452a92a111ea115409086530e9a15bc2b5835306a20d341a383b903260644098859d02aa2ab416e8d750cb2362410f822903d6307c94580451302029c659927b247e03fc4ee41078ca61d5c3ad8aeb0eba2b9c3ac8aed06a20d3432e85a10b4a28bc0838bb9032617a452a8131155a1a345e041078eae1d74573875b15d619742d28a2f0b42194c3ac8aed0e9a4ad495c80250046248c47a811f097a11540838acb0a06179c9478031010e1e043c187850f0e1dac3b6876f0ee220a43ca885511020f941f180bf0aaa197c1ab8413159e454456e86bb093a360a947c7570eba2b9c3ac8aed0bce194c5f180372565041e3ab875d15ce1d6c575865d0b4a28bc01188f5004a248c95c92b50ca615bc2b28107251e101a959d2911301041e3ab875d15ce11543ad8aeb097a047c2b28353068e00c404387830f0a1db43b787950ffa215405f810701e22602083c7590eae2bb43a6855d06a60cfc28382e30aaa0cd4083811313b9197695b865d25664ac295bc7570eb62bac2b58353069a0a7495c929d8196248a32ec7570eb62bac569875915da1a2c5e087570eb62bac56984b50eb22bb4345874d0da6222c3b687830eba2b9c32e85e7159617a452a86530ade159495a929d080e0ec46ba529d8062010c47a81212539197632987570eb62bac3ae8ae70eb22bb43a68bb91ae20e9c1d892b50cba21ec3b6888b25724adc569868b096a1b4a95cc29b053a28bc0128922a56f194c5dc8d7107624ac232ec6530eae1d74573874d0ade15942ae86630cba113422484550c3e2b2c56788f5080e022422252b5848a091c517802311e94ace32987570eba2b9c3ac8aed06c62b2c2f38bb9076235c2958c56b0aca123a94ec455010d194e3ab875b15d61d64576856b0aca4a7432985830afa35d434592a9891e2b4a329c6530eae1d6c575875d0eb215ac2b28613255212d425c8ad3242e2b22957c4e51a954ab612384550cc54aae16e871aa5531d743ac86530c2618543ab856506a60d1c95492ab246748cc4c052aba53a17943ab875b15d61d74573875915da1d342b58353069a141c171871b254e226c198829b053a1dac517892310f2032c331802508a22b22954c7570eb62bac3ac8aed0ad61594345848915a54a9e17185070da61c6c952c8892547227444d52a18ade0d4c1a880430131201e4268806a53f197c028861f04654a763ab875d15ce1d6c57585a31592194c3ac929f0c2a184c94e83fd251f0d8c3ac875715da1d6c5758ad30d164a3a94ec7570eba2b9c3ad8aeb0b4a28bc1a6834724ee4a7294fc7570eb62bac3ac8aed0ad615942c1848525372b4c3458d69253634aa3cdc7730f354a763ab875b15d61d645768aad0d1a35a42b58565090a34ac569929b88ee3162329c7570eb62bac3ac8aed0d02194a94ccc5d0d86312a94bc5d50af215dc3ae875b0eb215bc2e385c50262495c30e46538ca64a3a94ac0d10dce32e2949cacf0a5a2772329c5d30bae15dc01885e50eae1d6c575875d15ce1d64576874d0ad61594329812b03c2295430e824105c2071c1fe87dd091e1dbc56988a10d1613fc38d4653869a0d1c19f827505a20992328c6530af21942948c56506a60d1c07a528f97d21d5c2b28353068e4a3c07a8980a51f32cc06e8c58a517307c3ab856f06a60d445e0809700ea23d2693c15f149934166828d7d03fe339a410cd47081e363a3e9c7d3104206742f683c299933324693928b251b1d743ac85d10c254a2e6938d650eba1d5c33f867d1b0e360c2ec92898b26192a943c7590eae176437e52858b2a0e228dac7c3236a0de2693ccc91afa36243ae87590c26174c33b8d8e99931d743ab85750aee192c6be85830b0a349c0098cc8a5071d743ac85d70c254a062df86daa4ff49fc16c82d512d149fe4af82e1132549f692087faa4c7117c931523fa47e03aa93dc33f0aba045293cc51724d9182e305857aa4ef04c413a52738aaa)) (q (ReplayFast.packedGroup 6 0x360a366c75d0eb21d5c366878116f51f9604c8908803b00745db47c5926a1a7449747818bd629aa366c75d0eae1b321c7c38f1a711dce3ae875b0b9a1d5c5bc8933149a2c942d4801f176d1b362f385ed14d1040e08187570eb22cd43ad8b330ad615941a6834704ea041c2448ab1124e2cb4346919c84df0ec41b5426d97c6313406e8caa84171dcc3c4420180322eda081c2010eae1d6c5998759166a1d745988103147a16941058a5f027617a42c08d7084171d6c3ab8b330eb22cd4340826d026e082c0e7875b0eae2ccc3ae8b31020628f42d28d750fce171c2c58ace84db1d6c3ab8b330eba2cc40818a3d0b4a1d6459a8ab1027a1a342c08d748207082c018812b0eae1d6c5998759166a1d74598874d02062c7425c84510b4609bc52f813115621a3416e82970da609b4444426f848217a417081c70cc6474c3ed4103841600c409587570eb22cd43ae8b3104de005401188ff0242091c22a80870f021dac3ed8103156204c452f85e905c2071a081c75704de0094493802311fe1d6c5998759166a1a34081426f84161d5c3ad8b330eb22cd42b28353068e09bc3468ab1026203c4026426f841600c4095875b0eae2ccc3ac8b350ad60d4c1a6826f11fe1b344cd804d0a0e0b8c0988ab1052e1f1404e8adc8f8b047490a46cd841608043ab8759166a1d74598803f13b909be10087570eb22cd43ae8b3104de04c44ee426f8eae15ac1a9834d15622b74081c7570aca0d4c1a38103013a2b9a136c76b0fca09b2081c75b0eae2ccc25e82970eb22cd416e875d166211541238121041600c4095874d0aba0d4c19f826f0fca1dac3c087930ff2020c05e833500a2040c08b89f8841704ac100875b0eae2ccc3ac8b350eba2cc42b7856b0aca0d4c1a8834d068e082c2d085a30b4a2c7451e86cd11fe1f140908a5503d604c455882dd01ea266c56483b90322032c2ce892715120274628865918992b2614b8015004a249c25e809d018209bc9128792951317748ae4a558f8a1d5c3ae8b3104021d6459a89dd94be17a46c047c58eae1d6c599875d1662082c2d18b1d0b4a28f436688ff04021d6459a856506a60d1c3468ab10262297c4ee87c48d9b15bc1a9835100460262105c7570aca0d4c1a3820b0d9a1f1607a899a84171d5c3ad8b330eb22cd43408a550eba16043ad85c70b161d5c5998a3d053617343f3812b0eae1d6459a83470aca0d4c07a899b05c6141c08e856b069a2a2447f820b002a2baa105c75d0eae2cc422a82450eb22cd43a68351067e05ac3e287c70ed61db444d87830ff621ec38d8085066a1984028820b046a46fa544c75d0eae2cc4122875b16661d342b7835306a2026400a802102d6249c3e484bd0ede223c36946cd8eae1b345588a5504021d6459a875d166215bc1a983510262061452f809913ba23fa3f3c5810eba1d6c2c881730b8d1b363ab8759166a1d6c599829705ba1a34095874d04da1f943f3876b0eda222444f86d30d9a152c33d871694ab1d5c3ac8b350eb62ccc3408d748c3b1bf46bd420194aa1d643ae86190eae1d6c5998b350ad615941a8834715921a2c596820103ca4a0c2c1848484031d5c3ad8b330eb22cd43458b2d0c3a29543ae86190bca2cc43a68351067e04ac09881d1026e28f4309928d053609142d285d3252e340c5c48d731af61c2c57b801502d61f1c3b687fb10f60cd43318201089211545448b2b11fe019c1194af794aa18743ae87590c3204dc30992970eb61d5c5998b31026228f42d2856f0ad60d4c1a8834d01322edc47f8aeb80322b7606589269593187452a87590eba18643ab875b16662cc45648131026e28f430985a50af2171c6ba461d94aa1d643ae86190eae1d6c5998b3515621a3456481d10b0a184c2e985d50c3a3652567cd891a1a1d5c1a8833f045e33b40ff8a8895932fa40058cca94ab1d643ae86190bca1d5c3ad8b33166a2cc43a6856506a60d1c01881e1159e005456e8ac914aa2ac416e8d75171a168c2d28b1d147a008c47f824708aa021c3c0876b11361c6c2838ae781e2266a56ec75b0eae2ccc3ac8b35069a0d1c346827515612b4e3d4889d0f252b3e3ad875716661d6459a8acf0d1a29545584acf8eb21d7430c81e10eb61d5c5998b3106a20d345648193147a2b2e2d28d7495931d643ae861903aa00c42f2875716621d342b7855d06a20cfc2d0857d0c264a342e985d51592266c01f88ff0242091c22a866311021dc43c3808300a208cc2218a8900ae2caa564c7570eb22cd43a685650aba0d1c19f811d0a0e0b8c38d88a30ee21ebc07482d109e22bdc0688b2e955b1dbc43e4a2f869a28ba52ac759069a1d7430c81e1145f0d1c13a461d8dba1d5c3ac8b350aca15741a3833f05a213c457b86e7165d186630e85770c31277606d81b30bd200d40278be28b9f1d743ad8d75199606142e6c5cf0aea17324c0c75d0eb215e42ce86151b0609ec673492397622eb41c68bb6905320a41cc48f5825609d2414c357091d19763b987cc80c7018c329c56b0aca122224ec1850275041e2b58353069a031a031c7570eba2b9c3ad8aeb00c62b242d1875915da2b4c3458107244635d2083c7590eae2bb43ad929b15d5018e32987570eb62bac3ae8ae70eb22bb424e8acb0bce018c569868b1b01018e2b78107002a15ac03183b90b424ac41ab87570eba) (ReplayFast.packedGroup 6 0x2dec283875b16f21d34040876b11360d64241807f179a31f43ab875d00fe0d1c1a8835903de29a40df8c648ec300f45f144838bca266c5178ab886b302043b5889b0eb21d5c3ae8b7b05c6141c3ad8b790e9a15ac2b283590bca1d8438d435986b202043b5883d0eb21d5c3ae8b7b0a0e01fc3ad8b790ade15ac2b28353069a1f24203835706c62d6434584b50906027c3e9c0c712651f26040876b0ca6040c44d87590eae1d745bd82e30a0e1d6c5bc874d16b21a2c25a871b0f921f4a3edc58706dd1f4e41e87a90a0e04744ee83e109051f263ae8757013e041c499435981021dac44d87590eae1d745bd82e30a0e01fc3ad8b790e9a15bc2b28b250ca62d64345871b0bca1e54203810306b234aa3cac58706d902063ac87570eba2dec171811d00fe1d6c5bc856f0ad615941a983510f26020455c8107126612f414e80bf017a005404f809916b2242400c801b149a2c94517812b026229a401a848f047e0d5c1b18103089e48b20e0c25d162d02061a9834d0eae1d743ad8b790f260204499856b018d020614b811d097a027405e407f8eb21d5c3ae8b7b0eb62de401881071266047c25e829d01022ae403f818903811db608f8507013a277203fc75d0eae041c49981c5142a02ac5b3807f0ad6157410384aa81031d5c3ae81c5142a041c499876d04be0204641476d8eae1d743ac8b7b0eb62de42b585650ec11d9e65386c319691d8e94c8c58840f1d6c3ab915883f721fc3e441f9823e1fe20f9c88d0f2907162ae8353067e044a0e0c9ad0a0e02744ee8ad3017906f63fd8334831315941a9834701e101fe3ab875d020e24cc2ae8353067e01fc0c4875d0eae2ae43ac87570eba2dec3ad8b790d1a15941a9834718b2027407889ac8313097c031811301522852040c0a900c501fe1a8833f010207cc0fc807f046a16542ee81bd03121d9c3b141bd83f20d4419f807f046a02040f985dd0eba1d5c2ca864b085e31cc2048c6717e615741a98117142a07c43ad8b79020e24cc14e84bd023e1d341a68015017e1e4c3ca876b0eda1f6c3fd81c118ca0714103833502b206f452681d5031607ec1d3823d8afe1712103c7590eae1d745bd82dd05b22ae41308b16838b03f463041bd8eae1d745348c6506a20d3411f81bd047a242463e8a4d004624bc0c541c1832a00c43ae87570eb22dec09581cf14d20b840e081c5047e1b348fc805e80ff02040f987570eb61d745bc810712660a7425e811f00620d441a68051040e005404480bf1212009c0148795074e1db40c58783039e01fc11f8a68840f02040f98189039e081c3b1858f0ecd1d8e5d08c670eba1d5c1a8834d18f206443b147678b0215ea103c75d0eb60d441a685770af2178c2eb813b03f6469c0c841f9810207cc0ca8c670eae1d6c3ae8b79020e24cc14e811f00621d645bd874d154a1d9c63f8209040e07e45f98aeb031204ac0e78a6905c248f23b8d23b06691d9e3ae87570b2a493a0f9cc670eba1d5c63581f317e61d9c552915f087619423b3cc6718d607cc5f987570eba0d441a6833f045e10ec2ca83850c96174451a81fb073e0e8463c819117421d8e0b28a4c83f731cc63e856f0aca31b420083db020507ce3ae875706a20cfc02881fd045a2a92040cc670eba1d5c1a8833f01022fcc0f9822d159e31aa0f9c7570eb61d745bc810712660a7425e811f0eb22dec3a6856b0aca07cc00a80bf0f321dc444881fb0b421b4c3b0c68b09122d620fdc7570eb61d745bc810712660a7425e811f03e6005405f87950eda214c3c9876b0fb61ea42ae833f06a6020408b8a1517e631bc6338351069a31e40fd818b1a4e31920fdc1950eae1d6c3ae8b79020e24cc25e811f00621d645bd874d0256073c53482e10382071411f81610d9a242452681030046010459289ad0722141c07480ff0aa907ce3ab875d0aba0cfc1a98081022e28545f98c6f18ce041c2b78351012e297c0c48ae7121216040f8823500aa162c8d8408198ce31bc08381f303e2020452f818903f616040e78225027631fc0ab81430f7a1d8c438862a810301443ab875b0eba2de40838933053a12f408f8031002a022405f8909004e00a43ca815707161db40a187830f8202043b3844b10220dda0fdc33f06a208bc63581f118ce31bc3ae87570eb22dec3ad8a5f0312162c2c085c72362055c20481430c961eec3de85d1146a17643b0876318fa31cc64587d10fa61b9c0d041f398ce1d5c3ad875d16f2041c499829d097a047c3ac8b7b0e9a2a945758a5f15ce1684635915f03f607cc2c5864d0ba2176463e8c8b0e0e1c3c369927d06692bae02887570eb61d745bc810712660a7425e811f0062005404480bf12121e5411c876d0f0601fa573c10714be06242c081cf027e09840d441899742319c3ae875706a20d340c48c6502ba293256ec25d15712b3e0fe8aa49593047c060808715631e54446878294bf15bc2b58351069a06441dc877294ab080c67547e991521fa251ec8590f3127e666d8cf703fe34fa00ec5a70039277617180ea93371a349554923852e1b4a1c7c38f1246345c1c98d22926b0d441a6924684031694100492f8eba1d6c3ac857d0b8a15e430a47b18f62213a493c55511ff1e5444688528edf1dbc3c247b191521ec23fcc0c115a603aa1cac04903dd0e3e4918395071d1e0669d8d65092a))) (q (q (ReplayFast.packedGroup 6 0x27c04e8b5b15760d8c13a8131009d00fe3ab875900f61d6c5be80210b462ca42d28a510046243401289370ade15ac2d083b5048a00541a98565068e00c401f81711116187c08280f5136200d404e8a6b02622aea082c03100f611543ac87570eb62df449b84bd053a047c3a680c10f322164440865f252226c449a803714d62cd4098836315762d6c3478c58807f00c403d87570eb21d6c5be80210b462ca42d28a51004a24dc2d08351069a062c01f80418eb21d5c3ad8b7d040e1d8a01fc7590eae0d4c2b2834d068e03d413a89b1013a2aea010c7590eae1d6c5be810512ba04141228449076211343ab8759004224340908015007e21643c38085010e0f8444188030f9a21f443f888f0eb62df43a6804114a200940c28937097a205c36943e1806201ec3ac87570e9a15bc2b286610cc628e42f283e11a2d01060ab80310eba1d6c3ac87570ade15941a8834702d205ac0a0812b1116162c2e3857d080e07bc59a803914d500fe3ab87590042243408284490762113412280150eb62df403d874d0f962204330861f111605040bd8a51053605a2010c10508920ec412280150eb21d5c3ad8b7d06a615bc1a88095004600840188a51126e0a6c08f84bd00824ac45ad897714d600fc4d8809f0a9e030416d87991576216451787cb025605aa4bbc7570eb22cd403d875d036617ac30c8d811a4a26bc62640418eb21d5c3ad8b7d097a00c42b585650086010453589b105be28d42a7c09f0a0207e2226c0150eb21d5c3ad8b7d00f60d4c2b7856b0aca0d442a7854d08aa11344868b35012a008c0108043008200c4528893714d626c414d82df03f2027c51a4449820a091403d87590eae1d341a9856f0ad615741a88c15076a34e451c89770cc21154224844d121a2d2c59a809507de10fa4bbc0150eb21d5c43e887f12ee293e0838936949b312c13a826b157525de3cb888f171234e43ac87570eb62df43a6856b0aba0a7425e86d1017e1a4c24f8976848b01ec3ac8757048a091c5288023121928e63ac87570ade157430f841b088a2d2a4d7c7590eae15ac2b28357090228d2445c56f0aba0d4419f89ae902f1d643ab875b16fa15ac2b2834d068e09d42478abb0d1e2d6a082c7590eae2ca400a83530aba0cfc08b8a17020e24dc40b8d75182a041463c48178eae1d640838937165200543ae875b0b9a05ec0c287590eae157419f8353022e285c5178abb1116205c632810517f1222e2b5855d190612a444548178eb21d5c2ae833f06a6045c50b826b18562fc4082c105102d25ae6c08cc704d63132445c75b0eb21d5c1a6833f16da02bc576896b051d205e08d87590eae1d6c5be84b900f6168c228874d0ad615942ae829d01562db425786930da2222c4478891111a21fc42c8853102e1e642aa8399018211fc1ab8a35891e2d6a4d7c445046a1d643ab8b4b00f62aa431287590eae2d2c3ae8aa90ca2015c60d49ad90b21e1a4d5c24708aa020a4cac117020a285a4bbc4af16d925ae2c686b68403080452843e187c2101c59a495d85360a745288025126d255e6258d2308ee358a00ec01d16511dae3ae87590ed6040a49ac07b0eb21d5c2f48035136124ce1d0836a8f5f21643d7490b8eba1d6c2c785c68ff71d6c3ab869d015a293c485801917411f163ad87570f8909b62b2834706a603cc03d875b0eae09b43fd8d70925f1d743ac85750af216742c785950c2a33ac672865919cd24263e989ab132a034c4ab47d38fa627c40678b1291cf32bc32c8ca6919b01ec3ac8757136226ac4ca86e70bce361a44dc363080d1b360698cb880ff1d743ac81030c321b3403f483da3ae198a3fdc9af0b4a25723fcc3a100551f9603d875b0eae2c6c2d28a388fa703440668a1081cf1d5c07389768f5333c46488cd50ee70af40cf40e78eb21d5c5548a9f252a29fa064c0d11971020615e8a7e80ff1d5c1a8834717c607ac01ec07f119a00f4473407f806e00e44b5407b868e01fc2b283530eae1d7403d80f5135901ee03f87590eae1d745bd875b16f215bc1a98351069a0d1c19f80e701320324484893300f6040c01b8b95003600645928a4d17d21a3455c80810ed718643668be281030d441a38935026248642dd928303dd01ee3ab875b0eba2de41a8833f068e0d3407380c9126615bc1a9807f0132242403d875916f60204345868d16b22ae492b8b250ee6006c5ca803524ee29a2040c7570eba0d4419f8347069a020407380c912662f0405b8c5881cf1d5c3ae801501ce194c5ac41c199420f7c5e840e780f61d5c3ae85650aba0d4c19f80e70226285406784ed16e5039e3ab875b0eba2de43ac8b7b05c6141c2b58353069a1f4c25a811d053a027c0608ad301cd01ee040807f0eba1d643ab855d06a60cfc0898a150ff22dcc067852517a2041c49980a900c601ec04e8ab9038232e42ef86fa83831d643ab875d16f61b9c0e0407b8eae1d6c3ae8b79053a12f43ac8b7b05c6141c08e807f0e9a15bc1a9835101ce1ea43b5879310a203042aa801500f61f923fcc7570eba15ac1a9834d0fa61d5c2ae87590aca1fe427785df0df91fe63ab875d067e15740408353022628543ac8b7b0eb62de43a6856b0aca12f414e80ab01522d9c03184ab09de1a4c36e87c90d1a2b723e4c2e30a0e1c5c95286ce890716041acc58d0af502063ac87570eba) (ReplayFast.packedGroup 6 0xaf4474493594f21b8453e492382e204ea486ca570dda29720e0c1c11955242e5f683df1b0d23fe8e6819e81cf0ef42b2855d09e20f0c1e088fd01ce1896313862500f5039e3ae80e70c4229ec4ba86ed019123f665784e51b1d23be65782bd1b1d23a66cb86751b29234e47488fd00b2234a445c2cf0df921f63968d5c9037205c46c805911dd205e02a805713911f9e2bc85750eba1d641fe86128f6315e42b7855d0f62165421f47cd8b3a08ba3d8c75d0eae0d4419f86510c96165c1164799823a027c14c80c08f13006c11f80351591010602084028f0f094c04a47858c5a0f043b5d18f10e91a3e29a874a8cc329cc8cb8a98833745940cd465388be14342b945cf8eaa19822e3c5150e4903d609280f48b6b068c93244b984a607aa242c35504e2079223ec2e30e3109be2bf826e88a3160c1b5444d8b060dba224c5570ab610121dbc4c10a7211642b9424586920ce42ce8595046908f62aa87b10219080609080370a0a03aa0c4c11d05be00d40754105853a12f42aa88ff0179032e26280c6803b1d643ab8189136200743ac87570ad615942478b5b0196027c52740cb8eb21d5c2b5801d0aca123c0828b5a80ff35cc0ff8ce4804b15bc2b28351068e07ac202807e804346d40a2401d804a00743ac87570eb62df41a9856b069a008462c83b1019624dc3298b5b0d1e2aec12f81c515da30ac0548a16804b00743ac875706a615ac1a680210762032c49b865316b6027c0c489b0804300742bf856b0aca470200ec01d00a21d643ab875b16fa01ec1a9856f0ad615941a380210ca62d6c25a82010b4616945948a510772008c0128015048a243449b812108aa021414e878510fe1e5c060809f01e226c2100cc4b0eae1d643298b5b1aea11e46b1404186d20db42c18404804301ec3ac87570eb62df40108b290b4615ac2b2844908a100fe10e81b080431d5c3ac875b16fa01ec01085a514a20e841a9856b0aca0d1c0838489040203c449b8b5b013e26c2010c3a1176e1d643ab83530ad60d3462580cb126e02dc63c401d8eb21d5c3ad8b7d00f60d441a68021003a00fc020823d182a168c2d28b2914a20e840c9423d8eba1d6c2c7839f0479010601f8c05183e1d643ab856b0aca0edc608403f803a008401f8041074e0e7c3ac875706a615ac2b2834d068e09d40658817091e2aec49b844d18b1010601f801d00421d643ab875b16fa01ec2b5856506a20d341a3827508a22aec2d28a510326062c1d080250082123c49b844d81462d6a01fc01d0eb21d5c3ad8b7d00f62ca42d1803f089a11466ba8cc50eb21d5c1a683471499113603d87590eae2ca4228875b16fa12e401083710b460e5c40c8859112200743ae874d069a0d1c2c785c50afe09d440b8923157500fe3ac875716520d4c2b78351002a025c4868075007d0ede242847516b50a6e2c291a8814f0a6c0b5401d825600843ac87570eb62df403d83530ade15ac2b28351003a243404b80a71652168c2e783b7089312243ca40a78eb21d5c3ad8b7d00f60e841d38023076e2b2c528401d80421d643ab875b16fa01ec1a9856b0aca0d1c00e844901ea26c422683a1074e123c1db8b5b1aea31645f480a70b4a00d455d8a51026229aa226c353003a01cc2b5834d018e00a2224c01500f61154123812100420dc43ac87570eb62df401880870f121e14401887f10b6206c3cb84491652168c25c83968893005401087590eae1d6c5be807b0e9a0d4c2b585650aba0cfc1d083a7091e2d6c25a8105076e307c6ba8d2b0b4a11f45288555004a24dc14e8995017d0ede3ac87570ad615942478b5b020a11e44d78d20820b31641db8c3a803b00843ac875706a615ac2b2834d019624dc00e8031007e2ca40828b9d18b200645288201073e123c61d8b5b076f11d462442018eb21d5c3ad8b7d06a20d343b18207032104163ac8757006200fc5948353069a15ac065893700e600843ad8b7d00f615940c489b1013e2d6c247839f020a080201fc7570eb20d4c1a6856b019624dc3ad8b7d00f6006c1db8bc1135e2e7200ec7570eb20d4c1a6856b019624dc095802100f615941a380f5089226c404f809d16b62aec2478587007e00d401b8a6b166a04c41b18a511216007201fc3570eb21d5c3ad8b7d00f60d3419f8b95076e00645948a5106c62f543b540218eb21d5c1a9856f0ad615941a8834d068e008404b890d007e032c07a89371362112404f848916b511265e58b9d00ea2fc201fc7590eae0d4c2ae833f007e045c50b43e187de012201fc7590eae06244d880310ade0d441a98021012e24343ad8b7d00f615ac2ae834d019624dc01f8357076e2ca41dc857f07c2006452885b5020a2fc461f805300aa28e45548b4b2362314421f8641186a2a243f391ac87c300843ab87590ade0d441a98097121a06244d8803f0ad601ec3ad8b7d00620d34065893706ae0edc59483b90afe1d745cc8bb1173a014c02a8a39020a2aa45a58bbd0c8e171a1dbc4bd08aa091c09085a30036021c1cc87891006206a01fc7570eb20d4c1a6856b019624dc2b78565076e123c5948b5b0036027c5ce40218eb21d5c3ad8b7d00f60d4c2b5855d067e005401085a30b4a2ca45288245004a008c49b890d023e0a7425e8455007e021c3c2887f0f2e02fc08b8a17015612a45b641058eb21d5c1a683471362)) (q (ReplayFast.packedGroup 6 0x23f453f8a7b0fa209dc31088970d76202c375408186a20cfc466822f068e0b4401287570d3e20442c7892f0fa623bc6758c91010233ba477c4090eae257449a827711de29fc396918491df23bc396863122da21c24aec7590eae32d415e893794fe29f43708a3714f11f4e1a3833f05a21d5c3e9893719d6324439682bd02060f1c58984e319c524de3e981ff230920463ab8d73194e01fc6bb80818e5a020234fcd8f19e2365c6bd886f0b1e351c4978409126a09dc0a387c10f8621343fa881110ee0dec34f8630926b15ac2ae84a90cc124be2bc890a820701ec00e85790aea1d743ac86130206179c682490d857a2ff461191c50e5a29fa466c025121a2332473c75d0eb6239c5728ac50b4a2b1a073c0e71af524362bc8435121728dc1ea48fd9af6329c15e91670341239e3ae875b145628b42d18a24919b309c2c9867b184521f651385a515b121be6c781ff19e119863ad87570cc1209659f86231671198633088250d361a6453848258eae1d6c33080630d3a2a6a410c81f0c621f9e44b886e8fa7362c0ff8cee8f9b46dc0a347b18b46290a3b0cb610dc62d8a374c6e911d11bae248837a8dd319ec372c6771b211a863ac8063157e1b8456043bf8dda1b9c00e40f38dd61b9400e40e78cf635da012c5650aba0d441a3833f05a213c401280e71a2633ec64a84e501e634241df859d0b3208bc3508d10877f342467d87590eae15bc2ae8cf7087a103c3b38b4703831b8c5a240f38b261ea2073c5650aba13c41a3833f05a21d6407980e71abe328415e81c11a9e0efc49a89b0877f35541a8833f045e052c2cd887d0fc907066aa8351067e16442c6822f0d423572073c0f3068e0cfc16885790aea1d743ac8351077e0704309861507ae48d40d9819d0fae213441283c10786039c47e84e5045e103c2ce8c9c83830efc07985650aba13c41a3833f05a21d741a881c10b1e16742cc822f136226bc3968d831aee32d432c82bd119907061df80f30aca15742788347067e0b442b7843d03821d9c3ab8351067e19ec8cf859b045e29e43748a7e83830d1c19f82d106a223bc15e8cab193a103c0e088e70b2216341178cb50d431cb44d843bf81e60d1c19f82d10af215d43ae875906a20efc6c386130c2a0f5c91a81b3033a1f5c42688250782039c3e68820877f03cc6c78347067e0b443ae8351077e06843eb884d104a1a842c7859d1af608bc32c8a7a8d431d743ac856f0aba10f44108aff15fa179c1e043bf81e6363c65c85650aba13c43ae835306a20cfc1df858f0b3a35ec1178659153a034c08989ca877f363c3ad87570ade15ac2ae8351067e10f441081c10cb235ec2c8858d045e365c5488a950d3212bc54541c18eba1d643168785169221bc2f691ca81e7164c8bf85650aba13c407985930c3e0d1c19f82d10eba1d643b081a10fae213441287b109ca29e41e18b0d1622191c1eb85e7199103ce2cb8cf10b26365c2c58d7b068e0cfc16880f303421f4444b87bb0286051c0ab86a10fc900962b2855d09e20d1c19f82d1004a344c67d8c9509ca070468486250fa60efc57d47d38ade157421e85990f5319ec68843bf8c4a1d5c8e386e3168d07062c99178804b07c41a3833f05a215e42ba875d0eb200941df81c10c2618541eb92350366039c412884d0fae067c47781ff0f52166c49b43bf8aca15742788d5f1942355415e81ff0c4a337c4ca8766838300942b2855d09e20d1c19f82d10eba15bc0e087d3077e1f9c0ff86250ece10f44ca892f192223362728b0c8fcf1d743ac8d7d11fa296458685e916211f662ba836a8ecf1d643ab8afb16021b8457f43bf8eba23bc0cb82bd03fe32ac64885910b3a26544738c9d081e29920e0c02503e215942ae84f1068e0cfc16881b30fa61d9c0cf87d7109a20941df80e7246a07021dfc3bf078a23f427281ff1922166c8bd43bf8eba1d643ab83bf16262c3458886270bce35f23b3c75d0eb61d6447782bd03fe32ac6488cb30b22166c383876711ce2dda3e9c02503e2309c6c781ff19e226540e28070804b07c41a3833f05a215e42ba875d0eb21d5c2b7856b06a20d342c585970b2616543288409004a1f4c30986150fce07841eb81b3076a062c4668d5f1942353c66f8cbf057a1f62466c93723211f4e2c9858b068e0cfc168875b0eb21f4c6af8ca11a9e35746a882bd1ab21c1c3618b188fa715941a3833f05a2164c3ab855d09e21d6447480f30f62139458986df8dbe2c423d8c67b19691d8615e917a83831d640818af50dc22bca012c1f10eba1d5c32884090f6215e42ba8759004a184c30a83d7036603cc8c8897681e7164c49b40258aca0d1c1a980f30aba13c419f82d10eba1d642b7835103d6101401281c1032e1f4c3b086e1119a2c5457a85eb1aa11d863ae898d161a2bcc2f58760919b1d6448586e115e91f4e5f681bb1b0d07062b78565080a157427887590382296452d8a5712161b846af41c18ade1594202834706a603cc2ae84f10fa607044ae82bd1abd1f4e4868a5d01922582012c56f0aca10141a3835301e61574278833f05a21d5c0128103119a01943e981c093631d5c00e8a9f0dce29fa478c62111e201544e549af8eb2363c4778934932b15bc2ae85970b3a10f24bbc59322fd25d61ef81bb11fd242e1de81c109ca242a4aec3bd03820af44854937a2f6) (q (ReplayFast.packedGroup 6 0x165c3ab856f003a309c6048c1b088a308c60886eb0e5a12545b1401d8082009410e8579004a06c4020859b0b3a15ac2ae84a70b2e16440a0819504c609840e2810711de1984486801d0c461cb4497886f1a8d00763ab874d003a01ec03187c504760c0c08f8293041a1f8c43f87fd0fd60cd413e82dd015a2ad2020c0250af21d643ab888b0081184e30992af1949184e27184df194112063ae875b15c22b7c2d28a28877f1d6c3ab807b16ea1694524426d9ace362c675856b0aba0d3419f828f095623f463f41c18d420efc3ac80630d421b8c5714041838216642ca80250eae15ac2ae8a37095601046138bf71836308c5f98935182101062ca8599146e028c020843123c9028e2ae856b09561d5c6788c9119d633bc633893519c501061a383530aca03c40e28a370b32163c2ca87570082028c1368d7b1aee1d84653426d8b2a166451b80a3069a0cfc14782650aba15ac255848104da365c64588fd1add09b62cc834d067e0a3c1328579035e163c309865904da28ba3b0c72d121109b614d81cf0262360c396826c8c271d743ac807b16e21b8c58644818b2a166451b80a30af228bc14d8612814715742b584ab1b1e362c8b78c7f1ace12643b040418b3215742b584ab146e163c2ca8757104a01046bd8d77194e31e449a8d62808316542c78599146e15d413088250ad615942448353069a031c0e2896b034601c41bf836d0082184c05186590902361a051c75d0eb62dbc5a88931156e028c3b144818eae34946c18d81189a12043968b548c2727e42b5856509121d743ac89af0cb201ec39686e118ba35b46c8847916ad01062bc85750eba1d642b785650c260754020496b8b2a163c2cc8575104a15742b584ab069a0cfc147875d06a204fc0c589b112d6196403d8adf148e2d743518ccc92d715d42bc875d0eb218544b58981155526c64d889f9997235bc2708d5e936315d42bc875d0eb218544d7865900f61cb43708ccd149526be65584e31ac926062ba85790eba1d6430a8599130231f2412c56b0aca12243ad8d8b22de35cc6288d671b1211e43618b52838300942bc87590eae222c41281c1004926561bd862d12ef21c440641c183821f4e3e98d4692c319645a0495d8eba1d648b78d7d168a2d042f48a628dd31d643ab8b3d167e1b8459b41c18aba159427786e90b1a164c2bc875b0eae0d4c2b5834d018e12a435d827704c606c40f88489038247942048067071e2214678869d0ecd22168d58146871f15d41c5836d00520e3a3b3c7590eae1d841df8b0b0dc22c220e0c56b0aba12a42b284ef0ade10f40e08d6f0cf236520e0c8850d3a051c3e187f510ee24dc0e0840f1a96125c63941c18eb218c43b383bf038124de6b3849718fd22163ae87570ec245bc1df8b0b160e188457c4871910a21c249ac72d09c612645b148fd84f6126456a48118eae204467548cd89ca0f12412cc270cee307a3b0c7590eae1d8458240f38eba1d6c079481199c63244396849509c62d8a405c49f18fd1ea63d488cd1a891ea6437880a8dd715e426984df07aa303234fc75d0eae209454540258eae15e43ac80250dfa1d6c2b5855d0dd61664131869e8dd71d5c2bc8759004a1bec37e875b0ad615942ae86eb0b22165c2ce87a9094e098c0e2848911de243440889351a6e31bc6a08c3f093223f249ac59d0ad61574253856509da16442bc85750eba1d642b7886f126a0f1c309836f076a24dc4978659230124de3ad875700f62dac2d18b22926b1d6c038814b010224bc3108acd0d362cea497c75d0eb62d9434d8ad6921b15ac2b284890eb635cc69f8d6718a2362443788fd88f21b0c5a748ef8ad615942448353069a031c2ae84a71a8a35b462e8c871b2211e424b8a0515a202a449548e990de233669b849918dd21be24a849f18ed1f963ae87e4902319f46b147a9984619f460846eb804a1be467780e78df201fe33a8cec804b009403f8c0101ce344c2b5856519ee1ea43758c6b19fe125c51b8c37192a343424484e308f22d32375c6b50dd51ea63d48d129017470c6b647e5948234b458f47d38cfe34da34ec81118cd16a63ae875b0d39040e2d285a7150903ce5508a1f0b522a0a040c75b0eae01ec5b585a5148901fe4668025068e0cfc168807f01e616742cd81030fa6202c15e886f0e5a1f940a6808090df166c372480b8b4215e42ba875d0eb61d643ab856f0ad632d464e872d00f61964655861307da0ed464c838d22d62c9a3e9c59b22e9040e08180f28d3b2a6450e85a5152d040e2cd88e881e701fc1a3833f05a223343ac875706a208bc34e87d301e624dc466807f0d3a16643e98347067e0b4437580f30d6a00943ae89f9101607fc0818c670c462c1c408c49719c5202e6578c7f146e455427184971609040e2d0875b0eae15bc2b5807b1636040c32c85a31a0a2bc41f683b48fa70d4419f822f0af215d43ae87591b1e33c443786eb04ee051c3dd88970fa206740d986151b0e19645518d948dd716643ad87570ad6157434fc4a90d751a761a8833f119a08bc03f85a1068e0b4401287570b3e039c6138c1b121a2fda073c5790aca157421884ef07a901fe03f85910b36039a040c7570eb62c6c2b5855d00c61a742578b0a80ff0d1c19f82d1119a1d743ad875706a208bc040858d0b3235ec6b98ca700fe339469c82bd0342) (ReplayFast.packedGroup 6 0x1f0c3dd87f5112e21dc3e8863122d21cb4159861c80c70164012859d0082124400e85950b32070403186e51b2d01660128595008216646c58d67093231fa020c01d00a200942cc856b0aba010404084ab003a16742ca807f00a20cfc1a882350b1e03cc00e80510b3a0cfc1a88595046a1d5c03f8a9b0eb62a643ae8a970b32163c1bf8a810b4633946b98d770e5a1be46bd4041803a0144012859d067e0d442ca82350b32163c2bc83530ade15ac2ae834d035a010402c818b039e025404084ab081203c2040c35324f5016601285990ad615742558041003a0144012859d067e0d442ca82350eba1d5c02c8625152e188454d40598082007402880250b3a0cfc1a88595046a163c6b985a900b200942ca8d67003a01441a985650aba07046c784ef24f632bc2718a08808315e400e8051004a167419f83510b2a08d42cc858f0ad615741a6804103160a6c05184ab0d3e0202051c01d00a20d441a9856f0b3a0cfc2ca82350af206b42c7834d0316073c04a819106fe041c01440818eb61d646c58ceb1ae636246be86c316d21c1c37c8d8e8083007402880250b3a0cfc1a88595046a16642c7856b0aba0104255875d0eb628fc59c8b3b0d3e16946b94041803a01442ce833f06a2165411a85990b1e1d5c1bf8381008233946b98d7704122a6c39681c11af50096012859b0f5215742b285790ade007402880250b2e11142b5859b094e0d4419f80a30466040c04083d50eae1d6408b86fd09dd045e00e80250b2e15742b78051088a15ac2cd84a706a20cfc05182330206164408b814d038a03cc312890d11dd045e131814e8207166c2cb85910eba1d6c3ab8b39167e2cec34f8d8b1ae61a6c2d28acd029a28fa078c0f300ae016446b40a38ad61574012859b094e15bc00e80510b2e11140e080f1146e07148f280810f522be44fd80a30d9a2cda078c1c10ad61574012859b094e15bc00e80510b2e11142c885790aea1d743ac856509de4794040823b041a068c30a895d020603c408b87810c262582081c0a30206361a106c56b0aba129c3ac8757041a2a545498a8d0dc2045a11dc55d0aca13bc2b584a70eba1d6c3ab81f1041a045c3098b4316822d1c34c86231b15083634f80a31b1d039e3ad80e6822f351c1818d9682071d743ac8b39167a17a453040f19a7235dc24a8d62804b15ac2ae84a9003a00942c980f100fe014419f8351046a15742b784450b1a15e43ad87590eae0d4c35d8277022e03cc08181470f76225c3e8820d0dfa09b411d87d284db1d743ad87590eae2a3c54a8a91152629dc3718d471af6168c442420d803a164c2c6855d0ade01442228353067e1d5c3ad86bb022e03cc159825d041a29b411d916919ed08ee20d8936841b45a468641038d3a336a079c0510eba1d6c3ab83530ade0d445458a9715362a644e3862100aa35cc47685a90b46025c0118a8081e315742b584a9003a00942c9855d0ade01442228565038215e419f8351046a06c427791e501021d6c3ab86bb01e209740798a8d14da184c6ca40f381e634fc1048cda81e71a741048936810302041068d3e81e315742b78051088a03c4040869e81e30d4c028927b195e45bc63f80f7141100960128cef1ada1be406440e781e6040c51085a31431032633f8d96814715942ae84ef0dd101fe03f81fd0412342203fca5519a901063ad823b00810096012856b0aba129c1a6833f051e039c47483530aca0d1c0518a3701e201fc56a876712fa032455e40a3867e0d1c16840258ad61574253801d00a215bc2b281c1004a111427791e500c609b2040c417083634ca031c55d0aca13bc028833f06a208d41a6828f01460824330402580c6191c2c581c1004a15ac2ae84a7069a0cfc1478080838315e43ac8757111502064748579053602040d7826502620702040c75d0eb215942ae81a309de47940408a5315ae2b6c56a85e90c26361a040c55d0aca13bc3ab827d077e184c5b14063869a0cfc1478353003a01442bc83510ade00940d681cf012a477c14d856b0aba129c3308353003a014493d856b0aba129c3ad875900fe018c040869910de1e045748d470e0e350203fd18300fd0206479805313b100962ae801d00a215e42b28351069a0cfc01281f1046a191c1c781af059e13bc8f2828f0aba0d441a6858b031615ac25388e9003a02046728c791a9e09ec69c84110f9902063ad8081125e21f41dfc55d0aca13bc3ad827d0d36184c5af438f86a20d3400e8051067e009411a858b0316191c2b5855d094e068c943828f03810c0e24a8d6e838328dc8f28303038235ec6b78cb91abe1384240430384fa184c3b3886f0d460efc69c427d99e209ec6454025869a0cfc147802484db15742b78051088a363c69f8d5504da1044374426d901634fa11dc75b0fca34b43d840258aba15948ef84ef0ad6129c00e8661004a187c1048cdb102233c2106c4111aa900962ae856523be15e427781ad003a01442b7856b020e1224012858b088a47948b7826c804b15ac2ae84a7003a01442bc875d0eae15bc1a8834d0b3e062c328843f07a6083451883b500560e3c01288e712ae2b0a012c75b0eae009459187fb0f89009634d86a3164100762bc87590eae0094445801c841b15e42ba8351068e468c8d781ee80831f9459085a51475007651b80410b3616742b5855d094e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bca49dc93b137a03444dc49f180aa014c10349dd811200a24ecc0e9088e271e3b787ac93630af40d049af893e09ec01049ab962203344d4499b89ca0af48de498189120da24bec867103925ae920856a8fc712443f1496183fe26524aec05900c1255e3ee8060926f279c4eb80ad123124d637089f0925f0fbc1e845bb804e16ec014491b8e26045a486c411121746ec1e0490386de497c1b54373a2ee0dca2f6c5ed033923f60e7813a91e71a5438c48f18d261c62454c857061622bc38c489d8262079a432c15f02851f160ea84028eb746e443247578ba215ea103c7c507810076103801c8df303dc030401d915200743ad87571b2a22746c886b90df20a2c676489d8cfa35a2103c6750cf219dc44e86f91ada081c67148ef8412050a476c5d703aa06b2474d2a30ac9239e8c987d6915319fc6b4489d8cf235ba44bc17102a122562ea83f307a11cbe2c2857a8d9717541e8411d848e11541718507023a228c44086d90db6197c33186cb0e5e0cd2446c6490605222e17981ea9113028c119824b02a522161c585c890ff01c4035887d849a0262439c25f02711dee0f8877a90df103c1e0485f82ae04e242ec53f0879104e18e806a8817104c205811690b74a8c926485990e21d948b98417040617ae2f5819c90ab162c2bd478f83661e3a429c25103d521460898070909f0bb41248354909b16541c247f38e061bf428787f2909732946518354908f118492948458996031a420c25506a520662c8881890671c4c27d81168fa712643e9482b88b60e12412c53d095520660b98150902b48ac38b4811854e06423aec3a10eb9202e231848090070e2c24883868f8b1f1441345eb878217ac31648018aea0e123ffc76910ed1ff61d892228ff71fec00380031e391fee6ed80111b7110a621487b68fef1c0437e831b094d1fd638186fb05d60d1a3f9c2f1068d1fbe152827c8e9b10443a683768fd7012412482f303cd1f9683f81fd1da51f8e8ca837a8fc319642d747dd80b21f5a3e9c27b01691f26035824d045d1f1e13d81468f8b1da40ce47c387420db23ddc29d022d1ede1cd83848f6b080c0ce47b18d420cd23d4c1fd028d1e961eb846f06dd1e8e3db819c8f4315fc2bd479983fa06723c8c7050bdd1e262c381b30f121e3e0ab813a8f130f5c2f5836b071616ba3c3c41123120f023c0c463012d1df644492a30dc91dee13b81548ecf124420483888ec708a40a8476185ea0d1a3aec4090709196e17381ea836b196c0da85f28eb3215c457474d87820e2c1eb836a8e970e84014474987be0f023a3c41106f51d1632f8737955a15ba242c2ed09091cd622987888e67189c478411f8ea21f22082c11f02091cc63a892a68a9f12dc2a74729a4ce246a393c4b70f3111f63a8847c8e4b1d4c4cd4723823a277238dc75b25011b4e3a986d28da31d4c36840e9823a03a2075c11d01d51c663a787348e2f1d3c39b47158e9e1cc2375c74f0e651b3e3a986ce8dd31d4438a40878242021a041c1210105198e3aa86628183047c06040bd823e02f205dc11f017502fe08f80be8dcb1d4438b46db8ea21c6a36cc7510e31197e3aa865e8daf200c3f946cd90061f82351c85910311a8642c87b48d3f1fd43d2469d8fea1e4234bc84d0f451a3e426878e8ce321fc419466f90fe20aa336c87f0fb919ae44688408cc3223440a4625913a211a30ec89d0fdd184e45488448b8f21cc3d045b5912e217a284c8950a1116a644a885c8aab216c2aa456f90aa15522b5c8530aa9159642885548abb213c2aa45099096142219ac7ff0669046e3fe83348213046c084410b8236042a042c1210109043608d810c894f1d5c34744958eb2171a240c1290f0d032e09380ca88bf0b9c2da4447824226aa220c75525590efe2639262871f117c92b409982520262049c1290125025e0948096812b04a404a40ef824a03ba076c12501d9044e091811287031d7433843538eba19ba1a8c75d0cd90d363ae866a818b049c06240c7824e031a1a3c7590e510cfe3ad86da86071d5c3a5429b8eb61b6213ec75b0dad0456091811484db1d5c3a4423b8eae1d1a11bc7570e8908c63ac8726841b1d6439241c58eb21c8a0e0c88d0f8d05363828700822f0cd42aa92431001041e3fb833482070cd4401880081e7165421d838881e3022402540e782be0512064c4470ab61102051c231067608da040c5d703aa06ba03fd187078901ee10e815480c71fd43be4059909a1dea020c49f06f5009650080531205007600e80510af21d643ab8351067e00942ca859d0b3208d4020849100c601fc02c815700f619846778d6d1a22050c3dd88970fa245a415986fd019101ee01285990b3a0d3419f828e80b30074012859d0b2a018c03f804100a20cfc1a882350b32163c02c808100f61be4051407b8eb61d5c6728cef01e2039c03d40a38102016400e80250b3a1654031807f00a20cfc1a882350b32163c2bc80a31aee03c420b890b1ab903c63ae875b14362a442d28a8e8147020402c801d004a16742ca806300fe0104028833f06a208d43ad87570146039c34b8aa681cf1d743ad86990c422a82051c75b0eae2a5434c8a9080f701ec55385a51445020602c801d004a16742ca806300fe01042488051067e0d4411a85990b1e15e43ac875708120dfc0738ce51aee340c3308277028e) (ReplayFast.packedGroup 6 0x223e4d380cd141914a65b58693025204640928753053a12f43688887111e224c3f48aad02062dbc4b58b71019a14b429480fb119226744d0827f04721924359896c96e3187c094812311b22ac411c8a0b0c7227225b7c61f0252048c5b780cd11b22ac42258a0b0c6e27f25b7c61f025204944648ab10896269431b899c8e1b159c1a286dd0462048c0928b6d13521c243868d7e96db03342838a0e96d7048c0928127123e033448a496b8ea60a7425e896b0da12da630f812902460464092812713d223e4588898d124a2c3c3a88507053a12f4368888f11222ab45588b0d0c6e2bec296844b10ad2d9e2b8834f0b7e494a36fc123024a1b7c4844b65810a1dbc08d46df8ace0d1436e823116c62d8436f47b181520a4c3d8810c96c7048c09286ed0dc628625b0c123024a1b84502ca0513dd0e560948125068a0d3c1ca4b5f993e2f3c1ef8ca88b730a2c2cb87390d72054c157859705161ce435c91e309860cfc2ec85b90af52d761f7892f07a62bac50f836a96b70c7c32282350b360c0a5acc24903dd2d365a68f2908ee40fa5abc51114692d562a08113066e0ce418c831316a709d41324b518cf22d3e7948011207d2d3623a84791e392d2e6ee8b498cf2378259ac2c3035d2b5e59a8ad6968f14c42544b45843a05425a1c2030c592d06005801307c912d625a868b0d9d2cfe2f183d0967b0aac19f4b3b87da0f4a59cc5dd044a06c259bd2850ca621323bac41704121dd259ac38708b20e22058c0f70161292e2e9870292af255c0d0461783c216148ea83fd0c2e292c30d4b3387420e1a108c22104220d52598c3ef079d1fd62ef87f4965f17840d88703044208941814b2d8af20f4432381b0965716343d04b298ae2159c2008b08964f1ce49444b258cf23072591c129024e00a2590c345069e079c5894b1f8ae2159c3d0857b0afa101a58ec129024601aa58dc129024e009a58cc129024610c40354b17871600a258ac70719612c2e0948123024a2c2c0244b13825204940234b0b878e01aa584c129024a0122583c1f303792c0617186e4959b04a40938157003200bc5c9445d858a1bf2153c45d15990a7e153829f02a52bfe1d3838495fb009c0168467090122e646b80a9117107b666e827b18e107a60f4834303d921562be885495f300b401384c108ce15ca558c24708aa173a258c29d097a02fc5588084895b12c42ac84ac95ef0a84125814903212bd614e86ce8fb30fbc3ec4af1898e12fc1c34aed8d7e1ae4251833e83bf077c0ec835483af075c0ee8354892b0bc424a4aeb88620f42574c3890c9e19442ec831a905719cc415925295cf1674521838909820eea3b1c5970ec52b962cd857a95c7176c21a83d095c316440a94adf88b60d3256ec153062e0a7c00e495d92ba21d256dc1cf035d2b660e283470aae143c181870295af0eec1c341158642150c08a4ad384360d52553c1cf154d2b460e885850c2d2b3e1528354954f06b40d78a27154d2b36126806701292b2e2f1831f062a06c2563c4cd09921e5252dc5e3062e296a446c31f11190bae17581ae958b178c55dcabb07a12b0e3258ac18caa093c9294abd8a6215cc26084bf0f290ede1db85390f2a12fc2b94abb8b0e1f6c1e9836b098e14cc28584590ae52ae61c283890ca714c43294ab78cb217ca55ac1d10b0a186a553c1cf11fa2a74553813e955306bc0d6813b027e2a841728aa8954f0b945534aab8bba06b2554c311154f092c1aa4aa58a3603d2551c51701e92a8609f82a702752a7e0c0813c953b073c47e82a7027d1a7e34f882688cb11941c04a9b82e22a2a54cc5970452055254bc5130ae52a2e09d82ed02792a260b9813a950b1ae435f84c3067d14fe29f826c95070abc2dc8192911b14fc4464a818e561c0a53fc21d0bba165c535ca6b007d29f60d882e70359194e260865294f7105c1e24a77854a0cfa539c2c7035d29c61f5839d0ae529b62ce81b114d705440d6830f0542297a534c1b114be06b2532c4170eeb0f143ba806094c715042a1865494c3178c0d74a5f84a20b9c1aa4a5d82a2053c2bc8a5b861e06c252bc16d039205442bc81ac94ab318c5cf8a538252049c0b8802694a304a40918a4f843a01a2526c929016e19f462d49298252048c09389291172015448e4a4b85e2181424a87da9493185430b82f10a320832523c45b0c76093c1c04a45a32a218a521c59d070929062308380947f11941a64a3b8a7a044234ec0b506f61a7440943fb8aee15e41d0893306da0e1c1c283fb08ae12fc29c85728d6f164c39c86b694730c4c29b8112946f02240788049146b0bcc93546ab854a1fbc19f86ab109d28c635687ee945f0abc90f4a2d8a0e4a8c8ed92390db203a415e81c2852f0a5c34686ce863714ec18d86b3047528ae2f181b1035a0b9c12981ee8d970fb436544d189a2031a319c5f90c660d4a514c3fd06d5289e0d68311035d28962c586650c9d288e026804904a6025a510c6650c2d213e2e9921082f305e41428152803b00744274653803a194a1dbc01d076d121600e8484943f00749224a1d803a49822b9c01d0ae50d5600e83549437271c0744a199356283a502c0cf132528062d7878f0be527ee0b8815293f310c41ea48618a5e0c3493945ab8cb216ac925887110c126f6297830d022d244e4a680a9122526e64cc89f7019a)) (q (ReplayFast.packedGroup 6 0x1a9c13e41fb8246049417d830113b6041e08f8908813b048c13f80cd0252236416b8b6b00fa0d2c08c8125068a041c4db801904860a6437489090fda282c3aa84550cd60bec4ed811f141a16940fd8ac9010e02743c189d3038223d405341fb8532090c00c8123024a0d141a78031006a037449d80c103de1e5c09581fb014d19ae14c824300320cd433589ad0dd51fb6094812311b204642b8834f06a618dc15f89fd00de2724225881705fa2e0c5b246e996d60a640948123019a2364121801905ae04642b8834f0e9e0c043358103066a037445889ad010e152422a87171416187c1a94107824609fc066812911b22dac03e8119024a0d142b386e9020e0c9c149829d13b628345b38a0b08aa047c48486a90d261ab450485270e3222bc42b834716d91aa62b687ee823f15b435487ee820f09fc066812300fa049408382fd05f60c044e489db121205243ac8a0f0c6618fc08f855f067a1c0411d411f82461a4c3548a0d0d02047a319c55f069e0cf43194759868a159c1a3463384da08bc295c5e10e010afe2b8834f0c720d4a083c27f019a1ba4094812311b201f408c8125068a15c42b3834f020e08fc11c824712762724505863306a61fa430f863b0c7227cc4fe89090e06114c29582310e2e2db43ac410784fe033437481290246236416b8b6b0ada04640de833503e626b438789f3020e28bc506410784fe03340918b6b0252236408c86e905ae06f40f98335135a1c3c4f987e91416041c3f68103114a0d142b3834704fe0b5c066807d024604941a2834f16da283c23e86e50d1a17a44e9893b0262079c0ca82be8fd315c41a785c124a51c3e00d84530e170304375c0dd010d1ba609187550ea6282c5b38a0c8dbf177c2bd427f824a0d142b3827f068e26a2335c01904862c1c06044b5802a0ee213fc123024a253c17f812911922dac2b8870505b209fc4d3829d097a12d437f866b0b421b7c11f8239048e25944b989a50c72210236fc4bd053a1d4408c810311261a04369466b8e0a0a7425e84b50dfe1d4409281291192157c08c8571069e0cf492989a5048e115408188930cd61b448ec86930c3e0c0a335c8a5024a0d3c2b89253134a1c1437f807d0246159c2d189970cd61ba436c868b0a06267c4dc836319a21c02335c125069e15c492989a50b46265c4528893024601f42f389b90cd61a04372466b897a15b42af81250ae2159c19e871109fe2bd44cf869306c60c0c20083b5085e478225ac751024a04a44648123129e01f42af81190ae20d3c19e8d85096a08ec484852f0cd6168492989a5048e196440a466b824604944a7852f0ea204a446481190cd6269412384550206045c44987110da519ae0918125129e14bc3a88129119204642b8834f06a6187c38b88ab115e22c492081030da608e4388897310ae18ec225899c896b1d440928129119201f409181190ae21a4c25a85a10da2221c44988a7020608fc11c824712ca25cc4d288410c72187c3758908896b1a4c03e8d850ea2049409488c90ada048c08c85710ace0d3c9298d79134a091c2d185e70206265c4dc8893096a485c4cf427f8e0a2dac2b6834b04fe1bfc19f807d024a04a446484d7178a006c00c89970b86256a26bc129024e2c8c2e18026894300bc00c8bc484ff1c142af833d04fe0c0c11d82b78bb21c0213fc2d90ea2048c092894f05fe04a44648b6b00fa04642b8834f0d261aa44bf80a90526322439c8353134a091c08380ad8fd209fa03ec55f024a0d142b3833d0dba08c436f823b056e1aa4353807d0cd62dac05680cd1356268426b897e815b048c2b383450dba08c450789db141202b4250466b8246159c1a286dd046227a45888b05157e135e05784a198f61c1c640407d8dba157c19e823b0d2609b42b383450462048c08c812709ae138c26e832b0a5228143a8807d019e1c3449b89e7096615ac33584a080fb1d440918129023204944a188c312f6262c0548293060a12cc2508c7b108620fc387879b020e157403e80be8657048c092870a856f1b7c2b383450dba08c40918125056e0cac385c0d301a21b9c4aa432b8dba157c19e823b0d2609b4094812516de0cac385870d019e230c22a844b131e18dc4c3470b8a5212f414e8567068a1b741188a050ea2137426b8129023204942b8834f12d6215c2d0889124a61b3c38581171222033c4618247131d2446094812311a2091c4f5432b8ace0d1436e8231140a14a42af833d04da187c11d869312220caa5b7c123024a27b40678990940b048c0928a04922304a4092870d019e0c24461896f08aa18e44c7470d8252048c4688455089627ac31b89e28a53048c09281271222033c48c432b86520c9c19584dd09ae048c08c81250ae20d3c25e896b10ae1684448888124a61b3c383865f13d6033c4c742b78dba157c19e86df04da187c11d86930ace0d141188129024604642b8834f024e14a49298b69056e27a447c8b11124a2c3c586875105c60a7425e824708aa1c34105879b020603f407c896d888e037405e42b78252048c08c82b705762dac0668a0d141e23644b68a0a96d304a408c8125024e26344d489a7119224544d282b7057625b63a8829d097a091c22a81030e1b224c44186cf0e0e197a294c6dd0abe0cf436f823b0d2609b42b383450462048c09285a116d20adc15d870d0a52) (q (ReplayFast.packedGroup 6 0x147c4f3852903822dbc25e829d0252234409289430abe0d142b88567067a1684203830304da1a4c36888910fda277c1be885d0d23177c311c3470e01101e2d0823d1222048c4f5809d0a5207045b784bd053a04944a184fd0252234403e861f0b161d645588a05110221e417189ad25461df423e868b0d1a179c2f489e5139e2784203893a894315c41a7863706a5070613f8123047a027409286910382128428f852313ce1a9c484427f824608f41a285670ea209fa0e0c123047a049404e852900fa15b41a584b7096612ec4f289e713be1a9c48486c7067e135c488812313d61a9c348812911a2157c2b8834f067a049c2d085c3136a006414c80870f0626b40e0888102d2173c0a0861f0c4618844e089e3045e0df421e85e30e06009c5e246c7824604a44688125128615c42b38031006e226c4f044d78ae20d3c26b4691824604a44688571069e115422989eb13be135e2de9252894302740918125047a250c27e812911a214a408c8571069e215c2b2855511461f2c8ed820b0f3612844f5925316ce16f44da89df04860a6438744a1813a048c092823d128613f409488d10a5201f42b6834b068a15c42b38657048e12841a3833f04fa28142d0858d08fa179c2f489e11276135c4f28407139e0a543b6870f0062226c4ef4407824604a4468834b068a101c0188087003209d409889b4880f0d142b88567069e07bc203858102620d8c2e444d7824604a4468812512860d141a7809f0d221c8c4e7803103de04ac09889b500320a640b544a1824604944a183450ace2c0413fc34713dd08f61a28567068e1b1c0948125013a033c46184a1131e11541238123047a24243a7827f0a4a14a403e8119140a1bfc27d8d851b1a19646bc84d716de0a7425e811710ae1c4c44886d289af04a409288c309ae2f1400d80191306170c4ac46c78252049404e80cf118612844c78455048e048c11e89090e9e09fc292852900fa15b41a58119068a159c30f8717115a22bc55685cf0b421b141188a0509f6215c25e833f16dd1b162ec87028943048c092823d12121d3c13f8129013a033c46185250a5201f42b8834f024e0d4c929861f0b421d6438b8a050dfe22ac45788b109f6361492086c516de2d9c2de84a112b11b1609481251186046414e84bd0da6215c389844b0206261c11c863b12dd08f613f8129024a027406788c30a4a01f42b6834b024604642b8834f047a263c1a982bf0c6e1d644b7898700de2184502823900a6112c60b8c250ea21ce4610827d183a2dbc36286c7123508f6092809d019e14a403e856d069608f4419883f16de047c4bd80a919121ce413e483f8252049406788c312de014c22a82470eaa14942948119097a21842aa820b002e0212419c09d019e049413f855f068a159c19e8832847b09fc04e80cf0abe04941a28567067a08f4419c30304da1a4c4198b6f1086027429484bd053a04a409280cf11861154123875504fe149408c83450ace0d3c4b581170b4a25641a38a050e0249fc16e85e1113a25e2419c129024a033c4618455048e1d54292852902320d142b3811f0d4e25ec4c580a9052631ec2598347190220cc502423d8252049406788c308aa1d5429285290232187c324898700aa218441f8b6f023e1a9c4bd898b015212cc11e483f897a20fa430c125068a159c421c4fb068e264a41fc129024a230c22a82470eaa15b408c857110ae15742aa88811062082c2e78421010a16842d18371002a0ee44c1427f8252049404e80cf118614a40918329061a03f407c8309060a24244b7897b057e047c4c78b6f08aa06f600b84b0813b048c092809d13d220fc58681bd061a0c2448482bf14f106f6092809d131a048c4f48571069e20fc58683530eb226ac17185070c3e049c49281bd161e12f414e827f025223e403e8119108624242978717115e22c442b8103089608e457d863b14f1210e2b8834f06a604a447c812313d2046415f863714f22bec11c852d0896045a3bec77d0da520fe093809d124a06f4587827f024a263409488f9024627a408c83450ace04144214101820211541238117066a038407289ad147a111c07b80bc8203091c0804105848e12f414e82e3020a040608080ff01f60cd44d68a3d12d90416171850708aa091c25e829d022e155407e80f90416111c06e8104837b09fc04e8127124a04944c6812911f2048c4f4807d0ada0d2c08c83450ace06f414c829314662afc5b3811f161a242422a834704fa28bc4d5869315de141c25d886084ff027409189e9024a0d142b38751108506f604e8937110e09fc0938925024a263409488f9024627a403e856d069604641a28567069e0cd492681bd135a1fb495181c115de20fc5198019068e0cfc4d585a10b7a141c23e816b161a04ac22a85e9010e296401881ee907f027449b888704fe20fa49bc12313d2049418683051212047c55f4887824a02744c6812313d20d142b382e310870d1c4d5483f824e2494092898d025223e42b68119066a1fb45178aee8fdb28f44d684bb0e1d09fe09488f90486091c5198b671619027603e8129024604640928b6b04fe033416b88d9013a151c2a884b3097612f450489f3141a07ec35389090dd61e5c0818243048e26dc3f48a0a8f2f15b40918299145e26da375c56d069622c4374c7190d2609f2353c56d0696) (ReplayFast.packedGroup 6 0x1f438286e7056e32da03ec56d069604a40918119024a0d142b3812700fa027408e80d301a2243c45e80a712a21d541238455047a0f2430f81bd12121b1418082310e2e255445688a709f62ab42ae85cf097a168419f8952837b0f2430f823d024a027408e80d30252048c06888bd014e254422a875502320d142b384a1037a2ac4440827f10ad06f604e811d01a6034425083c9047a04940948123117a029c4a88455048e1d54093890f00fa15b41a58119068a159c1a785a1037a1a4c39c82311b0a255427d82d90bd215ac42b893b24820cfc4a9829d0b4a0a5c19a8939127e0bec09889410516062a0dec5a1037a04940918127121e15b42af834b068a159c19e823b053617644a9829d0b4616944a28939096e070413fc4fb04fd070625081250252048c45e8455048e1d54093890f023215ac2b781f30ede070225bc56d069615c41a7876c880f4a8c36c41bd824a04a409188bd08aa091c093890f0ada0d2c2c585950b2e164c3228643053624f4037894912a6015c6108c0718262fec2d185a5135e06f21e4c3c90af208f4092809d023a034c094812301a222f4053895108aa091c3aa8127121e01f42b6834b068a159c1a3840712aa1c0448484fb05b236146c683010cb2135c6bc84bd0b1a09f44a943c9847a049404e811d01a604a409180d1117a029c4a88455048e1d54093890f00fa0d142b88567068e255427d82d9080e242437f83011b0a36342f386210cb2251c4a48d7909ae12dc25d84bd129625144a983630b6e10041e4857a89af048c0938125121e15b408c855d022e229c149829d0e3225044a986930fdd101e092809d023a034c09180d1080e24fc2b38345068e255416c84fb047a04a445e80a712a211541238755024e243c03e855f023215c41a7833d04da128438085650ade177c2f092a30ede1b642f385e9128e24ec20281e7006204c404380191271101e08e8123013a034c06881250ace0d141a3895505b213ec11e8129117a029c4a88455048e1d54093890f0abe046419e8295080e0c0c34984a10ad6045c92082fb052e250408f8952894304940918127121e12cc25e894d0d4e254a203c09d023a034c091812501a2159c1a2834712aa01f437f86891b2508f604e81250246157c1a28567067a148c26d84d912121a44092809d023a03440698123068a159c11e82d904ff0d1c4aa423d823a027406980d10246049429189090a422524324893d05fa187c093890f0a3e25343538953053a151c09488bd014e254422a82470eaa15b408c857123b20cd42d085a3135a28f44a2837d077200540e0c08700120302053c09d023a03440698123024a15c41a78353014e148c29089090c6e2522053c09d023a034c068823d0382048c0928571069e0d4c929875912aa0b6427d87510b4204a445e8127121e01f42b6834b0232215c2b588a30f96198437280a7128a006c1cc835704fe254c5b3827d005e2f1439c86fe84ff048c092856d0ace1a2c247894a814f048c0928571069e494c3ac89550b4204a445e8127121e0d2c1a284d70fd2254c49c868d0032090c05388f5127d08f60918127024a243c25d84bd128a135c4a941c1823a048c04e80d301a204942b8834f06a61d644aa82d90ea2187c09488bd024e243c03e81190a92112c2298949128a128431d84d7121224f44a9830104720a7440a411d813a01f40948123023204941a285710ace0d3c294823d1286234413f81c116de0a7408e854908aa112c4f589e306a6128431d83470c3e24244e08a05061608e41718814823b027429481c116de12f414e827f0246049411e894309fa04a4468807d023215c41a784071212148c42b8555115e082c3cd811d06a6187c38b83290e1e1c2c4ef80190fd226d208ec09d0a5207045b784bd0232048c092823d128613f413f84071212148c42b88a3112222bc14e807d068a159c340811d0c3e1b1438b871504620c9436186e514091a0634a86d0823b048c094823d11a202742948125128607045b784bd04fe13f408c84071212148c4f5885700fa0d142b38347024604944848a050dfe047432c8d8c880f027429481c116de12f414e827f0246049411e894309fa157c08c83450ace0cf439188571122101c18186930d9e0d1c3408a04880f09fc04e852903822dbc25e8123024a08f44a184fd02321c8c2aa879b0416215c448829d025223442b8834f1066278c2039253057e16843ac89c10da6281411c80570d161c3c04189e50d8e277a203c123047a20cc4f1861f04fe027429481c116de12f4092894309fa046439185550f36082c2ae883110ae220414e812911a215b41a58571069e27ac48884070b9e1c3c38585a513be00544da819307760ee42c383710b2a108402b89c10c7e15ea419c61f04fe027429481c116de12f40918125047a250c27e81190e4615543cd820b10ae220414e812911a215b41a58571069e128431e864313d6244420385cf0e1e16944ef89b50e161db600a819323ce0eea385c79b04161c2a391c09d03822dbc0918125047a01f41a28567069e136c26c852113c612844f587230eda18f432486430c4608c46c28d79140a17a40d885a5127615ec4da813303cd1df6091837d085e277c2d18d4c8c470d142b386228edb157c1a28567067a1a4613686911a911c8e11e8123013a14844f184a11222)))) (q (q (ReplayFast.packedGroup 6 0x6c5198aef026249540c9453f848e115441e44e7824a04a4464898d032e00f411f824712ca181c25044d788aa1cdc22044a1824604944d280cd1415007e0918125032e157c19e823b121215b41a5829b16d600f409481270cca16fc2de802f09ae128400c801f11f5135e091812512b603344db44b780320a6404380e3020512865e28bc30e5a2eea1e4c5d123d90ade0cb82b7161d0b060cb8123024a28620d5c1d103550ade0918125111d0a5e0cb8123024a2afc4eb80cf12f509fe01e85d30e021c0c2af833d047a166c2cb8302847b174c30542318ba621520cbccb106960d141a7833d0cf2212a0a6c129024627f448080531519047642a833e821715c41a7833d0c6a0e042c8822e8213091c32f40e9848e11543a240a7897a1eea04ec5d507e60f4a01ec125023a04a401e807d8366011a01ec11d007a0f5c584403d813a01f465b8567068a08c401e807d024a32a42b681290ace049c6588707119622ec6168489013e241a04ec09d0bbe188a04ec09d014e01f46498c9f0786209c3b4819d01d232b42ec862281d307c40948123057e01a45fa409d807a01f404e8129024a230c09388b50ada159c616809f091223da04ec09d0dba0474018803d00fa0494094812705fe03a411e88b281d3027429286dd023a00c401e807d0212042c27e82d701d2139c30987a682170bfc29286dd032e05340948125068a159c0854109807a09fc0cb8108821713ec0854197825204941a2856705b2042e1a388ca821309fc04e8525013a0bfc36e807d02121ecc30e82c0821300f403e8125014e324c04e856d0abe04a40858109057e02ac6568197118d09fe04e82ff0dba0474018807d047b13f416b87f101d1065e36287390955047601e807d014e324c6548129068a15c42b3834f179e07ac0dd811d080a2d7c470411d824a01f401e80a7069e0d140f58ca919262f3c0dd812911be238c08e86dd117e0b5c27e809d0a4a0bfc1de814d89ce212436b82c0823b04a41a28567046232dc37388e4807b01f4053811d029a327c1eb83450ace0cf41e983cf0bbe176c1188cb70a7e2c246498ca9025204941a2834f179e07ac01b81bb007a25943708968829b0f5c0948125077a0a5a08ec12500fa32a40538c93025204740d981bb008e2f3a08ec07d0246029c649809d0252047464f89f107910476092807d014e04a41a2834f029a07ac1f08c97023a001c5d1411d824a01f465480a7069e0d140a681eb0062079c649809d067a00545298c8f037a2fd411680530f321f3c43385f50be6091c22a8087023a25cc53c82d90a0e286a08ec07d1952029c649834f068a05340f581e714a6323c0de8bf50f321f3c43385f5002a00c404e811d032d06f6092812907c215b42b881271632277401381850769065e6478c93024a0d3c19e8bf5045a014c8b4896f0f9e13f443385f50be60b8c123845501d2271c043414d824a01f45898bcf032e0534019895e832f2c4c5e78125006625920a6c09d0a4a0bfc1de807d1952029c649814d17ea042c3d98625032e1d7c09481230379065e27d86e709cd053603e80a7192602746548053033a1f3c43385f5023b1b9c08e85df196d04760a68cb6814f159c03e8345068e32c42958677196d02762b38345068e027411e82d7023a029c091807d195204a413f8cad0e02177c2f08c9f1926065c15b85e7057e0f265fa8b1d081206f410342bf882e080c10342b78abe04a409183450ae20d3c50788dd137e13f40f5803113b2014420b84431405065e16b812902460d3c19e85e9032e06ec50788dd139a13f44ec8051046509fe15b811c847b0d142b38347023a0adc04e812313d213f409488d1047a0474053807d195215c42b38cad0c46177c2f086f1193e324c4f782e30bce17a44f09191080a105c01889d8847b04743ac86fe8383070437386e31421070649a89e8823b01f465b8ca9162a048c03e8cb70ace0d141188a0f0dde27ba053c07d024604a41a285710ace0d3c08e8231196e07041a9823d141e27bc46e86ed142e0afc31b84b7014e273211ec11d00fa32dc58a8ca8838327ac50586e71425047604e812300fa32a40e0827f0e5604740f882bf13fe192465683c90e0a18bc380887510ee177c2f0918f0ed2327c64985ed0781047613f81c102460d142b384a1023a08f425bc1230c6e1d6450144a184fe070404e807d0246157c0948571069e0d4c4ff83c90e0a1c042ef806908850f266548cad024604a42b8834f06a6236c39581250c5221b443385ef0be20f5c01b81b3009e2f3a13fc1c100fa1c0c37f85df0e0a327c6548129024a09fc1eb829780922d7a13fc3c1239220720e0c07d024615c41a7833d0812070413f86c50e060d4c65685e1142a189c4e58b1d046509fe2048129024609fc15f806f17ea1d6446e80571399029e03780a684ff159c1a28123047b0d1c50941c1881201f4382811d195a1c042ef823d193d047638282b6813b01f40918125025215c41a78943129e22f404e895106a61d644aa86e7196e1bfc15f8637023902760918125129e250c03e8ca9013a32b43ac89550dce179c2f48cb70e02177c2f08c9f19260704204823d882e2c745fa41c18abe04a409181250ae225241038443037b07c4034409d824a048c04e875912a9047649e806f1292029e02b8bf4813b048c092894f1286) (ReplayFast.packedGroup 6 0x272417d89db057204a446c82d7007a17942af81190ae2042c2508455031224ec308860d13ee00dc28281f9110226b4416885701060f8c20a8051077a27f4324844283f304a409188d908aa157c1a7833d0cc604242d2861f136e0706136830302921ac4909822e8313115401a81c30fbe48e44d68879010e198c00a80190b422bdc4db410b824604a446c855f024a15c41a7833d0c0a180431c860713ee013c1c0826d060600dc2c6921317b104160948123032e02f406688d9007a04943aa87510942283c302860713ee013c01b8b8081bf04a40918197017a033446c803d0abe049419e823f0472091c49d89c9094217e430380df020318e4380826c81bf04a40918197017a033446c8247094200f4092823f127618244fb80370c0e0b0430185f90472272437f81c117d60204085857a803f048c0cb80bd019a0b5c5b58119024a0d142b3801f0a8e12cc25e84bb14120adc4f986a70f2e242408186eb0dba08345b1401f8246065c05e80cd16d600f42f2812501be0a4c14e89db056e047c48480eb05822db437f8b6308fa228c44c88a7003e149c50486ad0d51007e0948123032e02f406688d90232215c22a871909421a4c00f40eb807a0d142b380e59496083206fc1290246065c05e80cd11b20b5c5b5803d0bca15b408c81250ae2046c081924d066a19b43378aad114a28f43f689f301ca19ac06f80eb022e2db428280e10a0226e40608a070c0a00541b184a10776168429f40eb832e02f40668123136e27cc09488d905ae00f42f28571069e1514075865f094217041c0810105821b640e086370c72205c4fe41018252048c0cb80bd019a236416b803d0bca04943038605127627dc01a8b41038d03ae2a280510246065c05e80cd0252236401e85e50abe04942b8833d0c3e10744fe8443088a0ef42ea837d06fe2824293890904da1c0411e89f7006e0f8a06fc119017a0b5c92680e50206229408d8aad0ede04a40918197019a236401e85e50abe049419e80df0106151401a8037127626e430886090582128436c81090dba070430f826c81cb04a40918197017a033446c82d7007a1794092844f08aa26e425086050c120b0449d80351459037e08d81170ede039404140bd824e24940c482b7097a1d4c07580df025223e409189e9032e00f408c83450ace02f45868105048e11540808b1101fa03e41848305041a12c453c82970ba6005400c801b14662bbc92a8af6817b048c4f48197007a157c0928571069e0cf405e830d0612242453c8639070209b4071c3030b1a213a05ec127124a062415b84bd0ea603ac05e80df025223e401e85e5023204942b8834f03f216841c080e3020608044528a59006a2f9c02786050582141c36d40e3824e24940c482b7097a1d4c05e80df025223e409189e9032e00f42f28119024a08fc11c8a5914f2038c304863905822bcc48485070db6113c29788e883f31d4c2f287310da62c444498607020608fc52c418981d602f406f812911f2049c4928197007a17942b6834b023224dc5c7833f0b4214fc586871b0b7a28cc0178019177d03ae0938925053a0adc1498297053228cc198803d0ada0d2c1a285670e361aac586820d01d60b0205ec127124a00f42b683450ace111c588820d017a0a4c14e82970d560ada05ec567024e24942b682db025223e41968a59047e037c0938925032e046405e85510a9612f40c482b70f5e24dc19a40bd807a0d142b38447162208342e9812911f20cb452c8035047e049c49281970ada048c09285710e6a2bbc05e854d0a0a140456489b91606005400c8363146649541dd40bd825223e40938925065a296439a8aef006a08fc06f812313d2065c2b68119031207e43d587af003207cc51980bd145e03e415b87530669111e25b82b70d162c0c3468aaf024e249414e8447025223e41968a59006a08fc06f8197007a17942b6834b068a159c13a848f02560d8c0e38aef0fda1f7a25bc12911f20cb452c823f01d62c343a880df024e24940cb856d0696046419f89370e3616f45198aef05321fb419a4447825223e41968a59047e03ac5868035024e24942b6834b024a2bcc0278447056e0cfc38d85bd159a28ca223c12911f2113c1968a59006a08fc2b6834b068a159c346868b155e2c0c13a848f02560d5c918432d825223e42b6834b068a038c16082010486091c5198b0d0e360adc3469277155d080607182c10a0e04a447c812313d200f42f2855f0ae203ac586860915e6113c01b82010ede19bc04183e300a2014c02a83bd14f22bec31d8442840304a447c803d01c60b040758b0d0c122bcc06f8127124a15b42b387ad04020b6e04f8489160503ae283875101be04a447c8127124a048c4f48197007a17942b6834b023204940828455056e0cfc49b85a1088222044418aad135a040c25b829314660a5c517811f15de242425d852f0add038e06f812911f2049c492803d0c0e18445868af3006e141407187ad01d6027c58185670ada1222071c12911f21154123803d0bca157c2b8876f0cde2ab422383e30cbe014420b83bd0c3e110c57d40df832e00f4196832f05be038c16d80df05c629645578b110c0e2c342b2812911f211540938925007a17942b68087159226b425e8881056e198c2d08b3c8acb296401e85fd155e04a447c8127124a0d2c1a780150032)) (q (ReplayFast.packedGroup 6 0x33c48c812911a2006412189ed007a17942b6834b024a09f419f858d00ee020c0438031006a00dc49d89e10bfe2c7a041c123025223441a5856d067e01dc2d081271232006412185670f0626b40f9866111021c9c33189e513d616f44ef84bb105101de22a845313d616f44ef406f803e065c01e85e50ada0d2c094812500ee0cfc03780830a52230c05d80df08aa114c4c785bd1305037e09481251186256400c824301be021205dc129024a230c4ac801904860a640918943069615b419f85a10bca04641a280f701fa03ac4c78755088214fc4408883147a197405d816b025609a413a897881d704a409385bd005e2e7a06fc129024a230c4ac80190486048c4a18525069615b419f85a10232159c0938783135a082c33088810cc6263c2de802f13062dfc25d83990aaa0d5c27b848f1311020e1a5856d003e0cfc2d08197007a04a40918125068a049c06988bd121e24e414c82430032020c4a885bd0cca00bc4a28bbb177e12ec22980df0f9605ac0b4812b01d602143c181f3018209ac13a893e81d705040918125069e0cf40288209046a24f206fc1250252048c45e8453024e243c25d855f0ae226b43518085072e01441b8841b088a2522041c123024e04940cb801f01a6243c09488bd0032090c14c803d0bca11542208881110626b432e8087001605aa037c197003e01dc1a5856d067e168401e85e500de28bc06f8129024a14a4461898f0106260a06fc34b0ada007c19f85a1032e00f42f281290246049409380d3117a243c4a889450107091c22a84410976006c44089ad0d46021c006839880ef048c0928b6f01a6254a037c56d06960494037871b132101be00f81970ada0d2c091812501a61c6c4a9401f832e15b41a58129024a007c4c688c900de090c123895b094201dc38d82b680ef00f400f806f032e04944c681291192091c2508077047e259430185f90486256c11c89730662048c4a78127122a0d2c19e84bd010602fc05480ab12fe26840a4828f0d6a15ea041c01f00de139c16081250252232411f8965007a065c4c68247094218244cc8503089e0cbc1998123129e179408c879303e64a8c2b586d90a5a037c4ce407981ee03fc49380be80ef049409488c90486256c11c8973047e25940938915069615c41a78015003601e403b89970b82064c0c8838103c208a45e3406f807a049400f806f01060144091894f02522324029897300aa2674075810b8abe15c41a7833d0c922d6c1368443020b08f42e983d2810701bc1a2856701061b741064083824e049400f891500de04a446480830032256c00d8997002a00f42b6834b0ae20d3c05385d324aa03ee1dc81910326167439740a7868a159c10640838ada0d2c041810d024a04a400f88c9020a048c4a78127122a15b42af84b1015612ac4d04083824a04a400f88c9020a02143bf88a7135a2634091894f05fe049c48a81970d26020c15b84b1015202ac07d897f13421c643598908810701bc092801f131a048c4a782ff007a0464041810b066a0b544b285fd0c1a029c075410b824a007c4c68197007a048c3aa874f1722128448485d30c02029e352857a8107049c092801f122a0a4c4bf811f01d501be0828125003e26340cb8123129e0bfc09488c9014e151403780831212042c08e80850efe046c45388f0823b049c09289150252005c464411b824a007c4c682c105b21d44091894f05fe049c48a856d069604644d68335053a043613e82b68217020c37f8123024a065c053806f003e253c07b8c888107049409181970582029c28189b9003e253c09488c90abe0cf4041899d0216014c4b986490c6609fc136410b803e0494041899d0582029c27f899f0246065c28189b90a8a263416c8751020a253c17f8127122a04a446481190f6225fc08f82b7053a046c19a876f0d4202140868015003602ac4cb89a106fa0efa041c125003e0b0405384ff133e048c0cb8503137215144c682d90ea204144a782ff024e245409488c9023201543d8897f023e0adc14e811b0ede19c40428083002a006c0188997071e0efc1de8371083d01be1608123024a007c4a78129119226340cb855f067a1b7415e86e30e12037c484899d04da015460e8d0b044a01ba053c125003e263416082d90ea20414091894f05fe049c48a81291192065c08c810b0dc6242406f899d00aa14b43d880a712fe047c15b40df8dba157c19e8123024a065c160801f131a1b8c484823b0d2609b430f803d0ada0d2c06f863d023a2da2085c125003e263416c87510246253c17f8127122a065c01e85e50ada0d2c08c86d911322294453810305260a744bf82b7023e242429786e8820b049400f898d0246253c17f8127122a04a44648197007a17942b681190aa615342278455089626e4250899d0c121814160927f01be1b64452810305320a4c14e895b12fe0adc2df8a7681bf065c2af8123024a0cf436e86e3017b242431b826c803f065c01e85e5024602f45b580cd01be041400f8327057607ec15b84bd02160b045b6847d113e07cc0c4809b018106260cb80bd019a048c09488d916d6037c082801f064e00f42f282bb02162db4160847d11461fb44f988a1155a0bf44e482fb13b6005400c89b715ee16842e084410941042e0cb80bd16d6033406f8105003e07ec15b84bd02460494180890905fa) (q (ReplayFast.packedGroup 6 0x148c180805712aa13ec16c86d91146229442b8103089e115411f894712a2182449d405780320c0400f85230dda01bc0cb80d10246049c09280d3121e0a7409488bd0ea600f42f2856d023215c402b84f909ee251c4a586050c22254449d824705aa14fc08185a10b4622c44a287170e320d8c3108699076a25241be894c80af00f40cb801f0032034406980350602148c376806f0246049c092890f097a1d4c08c855d114e23ca01ac1250252048c45e844f08aa251c3028950803301bc0cb801f0a520a7425e8753007a04a408c8125006a149406788c300ae263c123845500f2257c00c808309f613e4502861113090066092801f032e00d4067807912be04a44618057131e14940378529097a1d4c01e85e50ada0d2c08c8571069e005400c801b12b2260c0428a050bfa18444c284f909ae168407d4085803e065c01a80cf024a14a409488c30032256400a807912be015c4c78455048e1494037829d097a1d4c01e85e5069604641a784fb09ae155405e85a10206064c16e813112f101e60948125003e065c01a80cf118614a401e807909f613e427b8a05130a26242fd8085003202ec4ac4085807a065c00f807909f6281401a80cf024a13e44c285fb068a159c10684f7131204a44618057131e01bc2f2808500a2014c02a896f130e042c38140bb824a261409488c3003602ec92a8982810b04a409288c308aa091c2b68567010a26b444084410b46123c1b18982817704a409288c30ada15c400a801b241e260a03cc129024a007c0cb8035019e230c02b898f08aa091c292806f0a520a7425e8753007a17942b6834b02320d142b88567069e037c07484d70aaa256430f85a10b46082c4c180bb140a08342e98079002a03ea03cc079010902f60378197003e14a425e8129024a00d406788c300ae263c22a87530a4a04642aa820b007a179426b85a1053a037c4ac824701fa0c24182808512de0a5c00a8af6817701bc25e8119003e14943a9885711460a740cb803d0bca157c0918125067a0b8436c89bd0dba09b448440578252049400f8197006a033c461852500de14a414e84bd0ea600f42f2855f0246046419e80e3017a256402b85550ade215c105866f114603944af823f017e261430280bb140a49fc36e86e1022e2424184826d0c7225ba072c0e3024a17941a583450c0e2814392927712f102fe0948125118615b42b8823f0072021c1f2801500360d5c4c185c1077502ee07185e5024a1824302927f0db2281202bc01f032e00d40678125017a256409488c300de14a414e8753007a048c227844b08a626144c389830c1217044af80bb047e242418680eb00ad02f601e8197003e033c0718129024a230c292806f0a520a7425e87530abe048c08c833d01be113c2258985130e181450280bf0dba1b8405e40bf819e049409488c3023214a429280e301be113c4c28605140a182493f80190486179402b86d901f2227c0f980be81c7049427d84f9140a18144c240df8032090c041c0790aaa082c04240578252049446185e50232153422789850c12181493f8a050206229436c403580de065c00f8529053a00f42b68129024604942b388d11286015c4da80190106242407280eb089e11544f089eb0c12181449d86ff05be00d45f5854f07fa123c4f240838246015c4da812911a201bc00f8197007a157c19e8083089e115438689e113d609b42fb86050e01020e29481230252234400c8243024a250c27e829d097a1d4c2f2855f02320d142b3833d0e162294441855509ba148423e89e3140a083403b89eb017618dc07140778b4a110202bc123025223440cb803d024a15c41a78057122208fc11c893b138218244f0844f01ca020c31c838080af007c0918125128613f409488d100de065c294829d097a1d4c01e85e50232015c484852300ee277c06f80eb01ca113c22a844b13c227ac4f186090c0a291c49d8a0513820b7c36c830b10b503960cb801f0246049448480eb0a46250c27e806f0a5212f43a9803d0bca04641a2856710ae228c23e80e5140903ae1a285670dba08345b040df824604a446881190b42170406f40778036114c385855480af007c0918125128613f409488d100de065c294829d097a1d4c01e85e5023201dc02b85a10106037e26b89ea8107157c19e808280af048c0928943025223442b681190ae20d3c06f89eb070202ec30f870d0c72278c2ae8555138220c4105879b0e16015c210870f002a0dc41dc89de81bf17942af834b02320d3c19e845501d2155430f870b060609b400a85d30322064c2cd872e80ef048c0cb801f0a5201bc01e85e50abe0cf42a484db09b2148428f89e313ce01dc05d89eb01be0c0c1368d490d5e174c082870081bf048c09289430252234414e84bd0ada15c430f877d0212220444187ed0e1612d44ef40bb8ae20d3c31b838080ef048c2a485e50abe0cf42d080770cc627ac041c6650b66213c13640778b42048c26e8125128613f4294829d097a17942af83450ace0cf443c887b2546490423e86d1140a1a4c1068231060501be00f8197007a17942b6834b0252048c08c8125024e01bc06784fd01a2234448c89ed010628bc19f871b13be168403b89eb122212ec3aa844111021fb442b82930a46041c14b4083803e065c03780cf024603444da8197003e01bc06881270246) (ReplayFast.packedGroup 6 0x15dc49783e38026133a1dcc3970882004c2bb8005001e370c7a3857f07de0ee41f183d287730f4c21984270771133e0078f4680df18b40378864877313bc2678561042602241dc836889a3134489644d989ae19ec33a913a89af12dc89e44d18cf644aa267c3c709de13362888048897b19dc7bb44bb8cee44ca25bc677227112d604483990a6e01aa126c24d06a912ce145828902261f2403844b1851601ea250c005091f003c6de448d85161af2245c5770aea1ce4560810c88fb1964314872b0aee0f4c37d83d70f21116e24b837a889f01ac1158112889719e40078f5e888f19e486d4441872e15dc009867f0cf211047c68f4f07de0f4c2748a37000a372a220c00f072d10960098679001e3d3a1cbc3971e4215dc82d867720be004481b83ef07a613a451b84218006377220fc57f083b004481b43e5878e0f8e2748a36877f0a2c0aa43998112466c035831d863a044a1cbc5770cfe19e483a8f29169e0fbc1e984e9146e000c5a5438f892e0de2169c575043e0b4c1b1c28102a90cc61968331001e3a92198c679001e3ab2197ced90cf23b4a196cec50cf23af2195c21f02a90ca676486791d95011693580450a220f4a061c0c3018e133c015432785ee011a192c5570ac212a2185c0470096146c935424f86aa49642b684a881d703fc0bd815102a603ac1274309835615cc21183d0860b115c200430187aa0f44298850d09dd0bfe21681aa85f7011c3c0804c85c30e9c01642df8aee15d4130829f035e0bb413a42dd85da0b9453042dba4ea013216cc4a508850b4e2bb857503c6087c0c7815503620c3c1aa41ab87d206aa160c17b02a50aee1888154856f1ce437d417782ee054a158c5770aea192c30086fa853b14dc088424f86fa093c1be85cd08b618ec1a94299863e09b2127c24f0b99078e10f8a7c83b7078c0ed8354852f13841e1429382f600b213fc42f07aa2cdc1e84269855e0cfa121c24d046908fe0ff8864847b0af48ad4231859e0202109c50b0a260f4a100c42507d20f420fdd1e301762b3c35b41f9874e0e1a0e9c48d0ac2122a0e1c2b303e206c20e0c27723c502ee0e980ba83570fc42b941978ca60f520c6c5770e720b3c37e8a61010206320c7c1cb042606b20c6c7030a1e1d820c4c59915d905e62ca8ae882db0e6c538416b94da481a053c457014d05a610d8a5c823f083c52b411d8bae06aa05ec5830179042622a81088237175459d4117831e0d240c6410d8bb22c9a085c5d11449041e53f8a98820b16340bc41038b022a22080c5e307a500e62c2803881ff163c57f40fb8b0a475207cc4cd145d03ae2618a3081d3160c51440e585621342071c5e30361037e2c3836a81a7054c0aa816f02da2b4a068c27304c902fe15680c6817b0fb449940bb8bc229ca053c5630ad211644c04085883608243e640838586084203cc4f50aae13ca03bc49f06f101be43887bc80af0d041a19152807b0924116403983c204ea01ac5790aea0f9c1b5845907a1007e2cd86bc8033157c0918125067a00f42f28197003e006406880d300ae242403b80350a8a152429089490072255416c86d911422ab4037826d0ba61c02037c1250252048c45e861f0c6e04244a84039824604940cb80571212007c00c80d301a200f403b80350a42252428f894d00f2136c2a4854500de049c487829d025222f43a985e50232029c2e9823d0af6251c306893b009e00e45ef83e314c220bc5ec82b9010501e62af833d0c861abc1814077868a159c36e820d065500d60918125032e015c484806f003e0064068812701a6243c25e8129117a1d4c01e85e50abe046419e8079064a0bec17e8941127a02f401a89550db2228c42b844f08aa251c4a885f7020100d601e806f0ea6065c00f801901a2034c0918127024a243c25e8079064a015c48482fb12820bf449e80bd01761b3415c8329025222f42f2855f02320d3c19e80350ade2ab40428947017e24ec303860d12a203a403b861f038224e205fc0390385021601a85e50246049430285fb0c2202144a840bd824604941a2856709f613e44aa8947017a191411e820c817b157c19e826d06061ac411e4085824a04a409188bd069e0cf403b865f1272187c0a481af045d01e60918125032e015c484806f003e0064068812701a6243c14e84bd025222f43a9803d0bca15b42af81190ae20cf403c8883010a24ec16a823f0176153427d84f909ee25544a3894b0c0a254429f865f0b42168c30f894504da0c0c1b1823d0b320ed205dc8a50bca048c08c81250aaa1b6401a8954810b04940948123117a04640428555089e11544a3860912a102160918125010901e60378197003e00640688123024e0494069890f053a04a445e8753007a0464041893b00f2021627d84f912aa18444a34079832e0494091801f0032034c08c806f0ea6034409488bd024e243c14e80831276015c48484bd007a17942af834b069e0cf403c8955006a15bc55685fd0c0e18344a8824701d2135c03b81170c3e168449c82d3060624fc098857b0b36062a041c2d5047e040a03cc06f032e007c00c80d10246049c09280d3121e0a7425e8129117a1d4c01e85e502320b6436c81031146091c11f885712a224ec2278609128d015e0378197003e00640688123024e0494069890f053a12f409488bd0ea600f42f281190dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4c299824300a20dc405384450812160c0228f771ee601cc0dc8efd01ee01743bb91b3101a1f441bd80410cee1e642488f791ef63cbc14591e2826b15dc033892f07de0f4c2998587048601441b880a7088a1024100818d038640ac0228f9d00e603dc02e8777101a0ddc020838b026a41720e1c20100ce161c0c6857f0aee24bc1f783d30a66090c0288371014e11142048583072a003c2bb83d309a6011479c8f7100e60b4c77e8f2f01ee057c02e87790eee171c3de80d90386050a0c6cf0d001e3f5209ac369031a084c27740678402134404185810b0a019c2bb8575214e43ac87390e51e8e3ed47f980031be619dc33a90ef21da0fa483f813505660c9c3e887cf23661f9c43385a51da60c0421a83e5081211f48744327a0fe17bc0d0413589a208042ba80831e8e000c6f990eb0cea43b41f4907f0cee43bc7f98fb50b02019c85385850aee04d402c85a51da60224266830107ca0fc438092090ec20c9a2d2c57701ee07f4030840908360f442d290e8826b1f0443a81348bdf1f948ad8301086a43a209ac58521ce160487285770aea17bc09a825f0fe6054c395873920fe43a432c81ff0c5517be68e826504ee0a24145828320fe075c42f81448bcf3f3c0078f088b63131c26589dc89a3001c00884d1040215dc2d88f771d4a370c2c28581099a0c047b98f7107ae102421a838d1eea0ddc32c8809100a219c1b086870bdd16c612184d180ce08042f680130022001c10085770aea3c8479c8dc30b0a16047b88efd1e1a0e3407b86770cea3dec7bc84d109ae102420d83d10b4a3dd226bd1f706ed13460f881fd112e3cba267c29d07a90c0625a83d480fb016c03980db00f90bee24f80b481a7004c0088f2880cf080403390eb01a615dc0e78521030319dc87740d380ce0804041c4cf206d019e10081810bea16042bb81cf0bce17b40d681f115b6289c589857524da4744069852104c60984041807b0112019c1808139055e055c35e82fb0286134426b87b9071a1b0c2d485b085f7001c6f1422583e2477c82f41818aee063c2fa81cf15b62c4c0d68a270bce0894161826124da0d5409c818105f517d6009820106e917b60088f768b4719dc7bd43c781ee255a1bac0111e4108061b885770cf208042c3892f07de1024198804500e60f1c2d18375001e3e922d1c00f1fb90f1e7808f1506eb116c07b85a2840319e41ba85771e9e080487c85e9000616146fb90f7078e102420d83d5096a3b621e3c67906ea17b48558fb7092e080487c85e90b0243cc32c85f71db23d3c33f90ff0aee116c404880d0006219c4388df708fa0f1c26642018cf20dd47fb8fb70bda42ac33f90ff0cfa43f42bb82010e7217d444a85530b0217a22fac6790cfe43fc33e90fd0b724204204843508b60cbc40680f703fa17d22f4c5e91e9d17de101841b132917d63bb80608bdb19e433f83750aee43fc1678f4f15b617a6007903e8bcf0fc41e985110099090e1b8833083f7494c2bb857509161ce4204864d03e2088c43281fb0fc61f02069c1cf1626098c161830b01a6090a2a7c54f07a9173e12b854a8b7f1efc3e945bd8b0e43ca1bac01106e916ee1678ada87d30a2c4fd43758a3e15dc1ba83e907aa19e47568007096a372a1f4c3750b760e341c7880d10e2202443385650b0a102433f86791f1a3ab47c184351f0a11f400383e51b950dd62dd838d0aca16042c2857706ea102420d83d107d219e433e867f1f0a3e2c2458f8c86eb0e3c4068777092e15d433f86791f1a3c5407b806106ea07c479891df03fa3cfa2ddc5650b6f16042d9c6791efd16961f4848a8b4747d402e456586ae004c5a8455d850a05521bac375101a203c3bb878d00c21dec05a45538aee15d4561407b94a215dc2ba821d14d601ea2a8c157004d153e59c8225147201c22a6c6792045152e0a881550542064a2a4c58320ad14961bb8a450fc10116025804905e601121e3c3c709690e561ca8b12899b02241e984cd146d13f633c8f5e89ef19e46fe43978cf2412202bc39700ae149a198c331072e13f429384f70a49151e0078efc8a07003c7b244f786620e5c27e85270a0613da2a2c00f0a3d14fe00785048a5b19e47ee45298cf24142293c3990aae156c2ac8a3703b60d941da857d0801076e04481da89fb13f402b85258432148e002800f1b85148616781ae84331084790405796aa0e5c10c858300ad13f627e85210b062d5402b848e8a4313f41cb8b550432140e00285028a3f19e4780451b8cf23c52282c6791ed5140e00785018cf2372a247c005091d13fe33c8fb6891f004c24744fd89e613f42c1830489fb2d541cb821909ed13ee33c8fa489f319e481744f79692000c27ac6791e51139e33c9062860b19e481f4219811201a418284f508ae08642bf836513ba00ac156824b0316031c11485590879086610c8588860b02240348305044a029c273843d146e15641b281db93ba02fe05f802a80af15f41cb808900d2076c30783ff0616011c1a082ef24da099402b84dc83b702240788a370ac2158c2b384e7076a08ac4ee802b055a076a10cc08900d213d422b84010ac2139c28d8219008e079c1a080c70b7513d604487eb01e113ce1ab8b50860b0224034822509ce0c1451b44e78aae158c21e44dd8186009a220c00f1ead0ee6884867722090e5e22083970772) (ReplayFast.packedGroup 6 0x15dc2ba8c5500ae3ab2169c3570bca1594267837b01c2146c07b85b70cf215dc2ba8f3f18aa3e1410183d908120b4a267c6790aca15dc006867f1c8216ec7c6449b8cf23ab2249c20907b1113e079843b094a0e6203ec0f70f3207f403e80d487bb196402880f701460f6426789ca8613082c116c22d09d613a418443d992ba492a075c0eb03f10dee02084fc85ff10ec114876305fe173c03642ff887608a43b1806d00460e12169c3d515720f42116c3d505fe0f4a105c4a3074a0e1a070c5810aee15d4217827f01c20e1419e834f163219cc116864e808b2bac2188b1900890386217827f0ae2294c57340b9886a153a031c4a3070d015e5758431008b2ae41ea4041808a161c02080571f6a01040228057025616f202bc04100ae004477e40578082004428f4041808a161c2c08585025601042bb857500ae113c7a390df0c0e439c8728d1f1a363fcc00480030c1637cc2688ed30822038433a867707ba0f6487690ef01720fa4248849b092641fc2aa820b05a646cc031881f0c520f1487484d306f5134602285870b02161402083710a4e11fc0ed8459076911fe2b08569080228da227c057008a161422780111ee5113e008844f07b6015c022858100820dc47b8838d121a242c7528409001a001c71c85271b85113e02b804100223d9220fc1650285015e33c8057092e01142c385810b0a04ac02085770aea0fc487184e100fe18ec204840f1db243e433e867f21fa113c87f43e58cf202c21c8c6791e9d015e022858500ae0d4600883318cf23e0a02bc0450b020104008867900ad0176270917080af3dfc78a8f6b071a13841ed8056808b017402283311e4200442a4433180ba011411cc4f30c4d0176022805d0026003c11c42c78cea43b211ccf730b063d1a02ec00f0026011433c8622808b011402e818f9f3a3bd400885bc80bb01141b883e51e42134402e83310012182a02ec35101ee063c208804507ca1344303841f198633047908003001203841ee83d90172126c249855504160b1c26983c5103e46cc02e80610472021a163c04507ca33040c783511e42330c20f841100060024268860701c20f741ec80b90936124c2aa820b09220f5c33a905d0cee417c07b90370bca15dc163902b0c26018c314905906f71ce48f182630e050b1e2bb852123be0b3c0f8852b09ae1d841c5851506d102e607b841106f618ec406880f09b61ddc3c6805d00c202cc11c808701720b1a070c0f708221e1c48683c10936124c1c8881f103a46cc02e80610472021c3b7856f09aa11fc07087110a11134602283e506e9107e02283e51e42107c82a43e58cf201140c7835106e2138424b863b06620e541ab83e4872b1344008839489a338c40068f1c86a301140e5c52d1fa9063e02280410a524132073c351147e096c12c802a80af0f0c8c3838e808b01142a3800f0a3e011600785e50bce15fc31e84d10c86192c02083711eee002c0028e391b860cc402b841101ee19dc33a8f7b1ef218e40228f390372072c40687bd0e8e1244073818f1ee9039e2dc91e31e5e09dc07341cba2e621643cc8f750b723cba022c37109a2002c71c80051b86015c2f38f770c7a190c2f2857f0c960cc433b8f7b0c7219d47bc80f70822311402085770a4201140e58f7501920d4432c89fe8c97003c7b8464389a2010428144d18c7a0dc424b864309c218ec198800b0cf21342321c00f0082141231ec1fb04ab003c78641fb801e146a0c7c0c90cb227fc4dd825506a1011602085770e72063c02281fb1e5d18e62bb829c858f082c2aa41fb83f6158c2ad84ed058d113e39c848b021a19542ad8469089d179e2f380130c7219e47da46398bce004c7db45e78026020c33c8013010618e40098371092e002c00785e71c6a138431d833080ff01fc22d463b8822462a037c65900dd18e6020801321c518de7ff8679200115262a490368c531964409887706ee492c314839111510b1e2bb87030df60b1c1a3463587ae03c2319c5850c5f19e487b46278cf2090a312c10d091619a433946239e9e160c7c1462181121372309c0f700c201740fa808685a703dc030805d03ee021a14ec29d23f60454381404585a601122fec38d071d0e561ca8e4a848741a42c1903e8083090c30985870bfa0104310860b00123d1a310c2430082187600680111c71133e20484ce8c2717f412180410c1b393c0048f2085f703dc17d460b9cd2161c7274607a0b6161c8754603801617d22fec00b0bf91806515806916aa01b22fec243008217d22fdc541022517d60078e388bdf43ac2bf91288b7b19e42d2cfb70b0e3e92277c7390e0511f633c84cd1cd5090e33c8243008213bc1f2c47d07c913be33c8041001613460078e40899b00247a7447d801248bc79443f19fba161c7fb43e59cd6161c72a43958016002478e4243801a004412143278cf23a2a121c041040319e472041e3801a002479940458aee15d4022406788ee019a0e1c47708ea3e0a0e0c47708ea3dfa09acebf0b0e3b52058c5bd20c5019e23a8f3e808b087c0f181ad02a209440f740418aee019c49783ef07a614cc269858704860144204820106e2029c222818d026a416c79080451f3a01cc07b805d0ef21ddc3c685c7101a03541bd80410cee026c248905d20be07040584135801e08040338587031a04d42bb892f07de)) (q (ReplayFast.packedGroup 6 0xd6e2e98ae486af17842f641c3a2ee458c1bb86990285070633c81c100223c520e0c6a30382177c2ec801106f619e435241c186f60d6c23b84750cfa3e2c03386a315ca0d648f9835d071e204c8dc880910ce16a41af8013001a11d423b85fd08ea11dc033835703823cc45a68f851c8207fc28d81430d1a070a2fec00d00ce17f406946a59ed601fc7c245fd98aa1a9479f436184f61ea21adc67d0cf200447c5837b092e0d84270846d106a20dc8bb876506f20d6c14b436180ce0d640088679092e3dfc1c685fd1012203c402883906c211b41eb84d307a63daa361c41b07b11ad633c90c48d67166c909437b86f6004427e46af83fe050c2d3862c8d5705cc570419b827a04fc0ab81b30336050a353c28d044e0552230c4610d4d1aa62e586a784b20d4a05cc5e301711a965538e408be716442f946a38cf219fc351407f89c2103c03f437b8cf219f41bd859900223e2a1bdc67f00ce15ec1bd85d30cf21a8e0088f8c8d4319e433f8fca86f719e402e837a8d3f13841e242db813a0fcc0f082db01f5025e12b80968777119c1dd469982ae2212332c1fd1dc1195e32b862c85ff0bfc33281788d2b157c2b684ab15ad036607b80d88d17175c345469183c200e4011804a86a316641a8468d82ae00e2345c1d115511a26270908a88e311c433f867d21a91a1e80d867d09a90176009805c8d0319e485a46738a7609b2338c67d0cdf19e483940c18cfa3caa02ec01100ba1664060866d8cfa19ae33c8f8a8cc719f433c90168cc3145c511465f81ee0f62279c0110cfe001c6e7405d8182017427980670022197c33c8f308cbf184c33c80071b95184e52986128a371964500405d80ba030403380110a35065e58c8431032e2baa28dc6790cfe15ec2ef8f8c80bb030402e80110a35197633c8e2c80bb13cc060801100ba195633f86438cf23e3202ec0670af601742ec80110c7b19e47c2405d802219e433f8f8d0022019c2bd85e10cf23dac02e881f104e458c3b48f3f0c7307fc0ce878f028518a60e7813e89e713cc06046278bc206c22b2c67f20e1030606086270b1e1592313c0110182019c7908f7101ca0b860038dc281cb06141d380e505c1188e27283c281cb03942e546139536225c0b8892302a604f41248317053e0d522f9c81902e604f456e813a8bdb2a9c0e78b1282f310ec11481791531179e10e816a845b177c11645cf839e2a7409f826104e608440d4427f8bb609fa060c0c10b3216d6008847a81830304033857b0bbe168e00884bd897a3dea2c4d0950cea424a2b5d0c10cea42fa2a7ce870cea3a1225dc4bb226d142633d913889ab402c33d900c8947417433d905e88e3430433d90c28817430c33b90be818300447b28f210182166423d40c180ce15ec2058f750bb23dec06083db8cf63de2060c69300ce15ec2058f750bb2177477e83db1e1a001c2d08dc31e723dec1f484e5057a00347978471018203dc752440b881611ee7bc844f8cea3dda205c659089e128c2528efd1e1a001c6e183e91e5e0244752840b0c39113e1ed8067070e0e241c584090782207c40e85b510ce280220ad0090cea402a206d00d0cee40221eed1210cea447a199d1230cee447a184c599242509e6145850883e719e47d6406780ce004428f8efc8243082403040e188120e62048c0f7082e124a033c01300ce0044790809100ce15dc30e8f391eee073c29085a28123019c008809100823d5a048c0110026019c790801100ce3ddc2a78067002216147b98357001a001c0708f6507b6024475285851ee616042ba8675018338e47b88f791b8610e422783991eea10240ff86590f09024603380110b0a3dcc1ab854f001a001c0708f6507b63c342ba81fd01ee024402c868f100e463c030805b0786102420a840d024213541c28389071612441b080b5016611ec13c80c1159207cc199856a81231f5c3cc81b303fa3c344d887c10b021f1c0a187a902ae09dc09c8e3904e209cc6228f7b1ef2370c0c4830b0e7a02441aa40e19e1a16147b98581028206542bb857501c213447ba8ea5040603dc184805900c210241ea838507120f4451f865307ba3582184cf0d0f821f5c3e389b10aee15d471c8c451ef63de41848dc285d315d4075858881db0ba407645bb870e03e435e454f8022153a2a9c553091614ec255454f80ce153c79745b7a39e17ca2a7c0670a9e17b403385750022001c6e183e90a4d15be33a8ee48acb00447b845558e0e283a2a7c01300ce0dd2293c6751ef1145633a8e0e8a130b3c13244db83720672205c40b03b5133e10181a08873129421c8388893714f403544738a1e13b2238c3c30d3e0362205c37d07310d4625284370711019e2b2858500ce0d421bdc0111f050b4e33c911080cf004403342b58cf23ff20dac6791fdd01f617a86fc80cf0dec28d82d300ce14142ba83db09c20a5c40e8823100a20e41b0880308d9019e2b2837b0a360b4c267807d093616042d9857508ea11c423980671ed6314c62b83db052e207c40e88270b6a219c3b48007036a372c33e8f8b07d23cc4006835d1c82113c7c2865903fe456c3f0878505720ad40b1840a80fb19e42ba85650a36133c1698f3f1ed60f6c2708297103e208c413800d000e46cc2e387691c82372c03e8f3107d219f47c542d386f60b4c33c805689a315dc2ba804480af) (q (ReplayFast.packedGroup 6 0x207c66c91770066048c093872906ee2e1409481230232049c1c5801b08a62e9c043802f135a04c419a829513a100de029812702461ca40d983d7161200dc5eb8bdd0f3207f43e8917722c61c92029c123024a25c40298948815706cc0948123024a23ac46a88c503fa02ac1eb8b0900762f5a055d191019a323a012c1990abe15c421f833d007a01d41a58129024604941a2834f024e33e46698cf517fe10440f6810911aa22dc0558cf50822049409488c5024607dc1028345069e07ac5ec80250076234a012c10b1a0217442f28125025223145c3856d0abe0d2c0918119067a184430489050ca2193c17185070b2608ec14d8d0f0dba009436c86c910b504260f684110c3e157c0918125068a0d3c19e81270e52014c4a482bf03d62f642f285d1006e27d4308860914061944327810913fd0afe0948125024e01241eb890d0716006c0148ba883db10440948123024a049c49089c303da02ae02483d70f0e02ac63441ed825223ac09289710c3e157c1a2834f067a07ac5ec85e50ba200dc54386110c122a4c328864f151e042617185070b26042411d88790dba101a03ac19903ca157c1a58129024a0d142b8834f067a049c21e822f163a15440f081ed19f2341c6698cf517fe2f641d3820912e223ac03a803717522c5c48641ed83ca15440f0855f0ae2066421e8b1d069e0cf411781b3025204940f682bf0bfe34f46748c1917ca10440fe872c8bff0afc1a7833d045e04a409283a70bfe2fec5e381ff0e5b25c401b88ea8bff0d3c19e822f0252049409385ff033a25c449088eb0fa200dc8bb916317ae2f74392c143159a0e2c1bb41ed8abe15c421e81ed1aa50afe39a8c07057e34f22a8c345069e07ac094812500920f5c2af8571033210f458e833d045e06cc2a8873719f115462a88d3d1aa61cb460c45518abe15c421e81ed057e1cd460341ed824a049c6988cdd1816106c10489711242026c620419983ca0d141a781ed03d60b440cc8129024e2ca42c3874b2416313c0018bba83db07940f082d103321a6c2ca8c4f00122f920ccc1b303320d3c19e861f045e04a4091806917fe2fec5f781ff033a1f448b18129024e000c3718551172d06661a7833d0c3e08bc0f281b30ada157c1a285710ace014422181ed0b320b443078019029a0acc0cc82770bf215dc2e986f703d62ca435c872523811a6e2e9872e8bf307941a2834f0e5e15ec0f58587165107b62b8861f03ca0d3c0f683811082163c2fc872e833317fc34d81470f7a45cc0cc8cf919fa1384649469b99ba33842708c8e8c1f157c2b384ec83db0cf42af861f060617fc2b8805108860d3c117856d0696048c093828f03da24844e18a9514de02a4642869b04fa2a422ffc34b068a0d3c19e85fe83db0d2c19e828f0252048c20b87331ab607b453a45ff8406082466944f19a1619d4687414d8252048c40d814c874f103c20b8c0683cf239c0ce41e583ce0d3c1a28b0903c90b462af856709e20b420f3c74f069e0d140f381e507fa32ec1eb85ff0c1e0e9c0028baa874f15b40948571024e0e9c014802702f648841da43a79a320d2c094834f024e00a4013838b03160e9c68a890d1216300c2048b1c880315c42b387c508011d4660e867518411d3e0e0801118890b4600c8345067a0b423a3c345067a0f2c2ef82d100311d162af8129024615c4034806b045210f239bc7371a7a301c15f8cf48e6f0d2c0918345069e0cf409387351a0e334c5ff8c69082e08243c389210156270a39ac72d18322fec398c1ff081e081a396c411057e081c0fe8ce8871f16041c7472784a20642392cac701f20e7c59e9268855b0c5416840cb855a032a391c513091105be0b782710e3704f42ba81528e2f14e425546eb8b0e05f4375802e8e2b166c145871182a6092c0aa417582ea08540a8470fa2ae1b3c386c4c31679127622683b485e3160424e420d85e20832385c51714691c262c2813a849b0c5c12647058b0e04ea37dc1cf03511bc60e486ef82fa04ea376c25111151bae129813a8dd3145c24446e78b3a184a372c165072626ba371c1ff028516de2db819c8dc319e489346db8bc21c0a26fc4e31fbe3f5426f8fd289c7489c27284e320991b5e2cd859d09591a2634490971fc6139484346898d12138c26f8fe08d131a247f346d38bae2ad2368c5e3035918562c286148d9f0a2c2cd86be8d9b3b147d280f71fb91ade25684ab09820e120d7c1cd04e606bc2bb813e8bf701a42fd806c81eb147407a40658a82019408842a58d6e47cc8f182a50afe0cfa15bc5d9056d142e28584bf0a6215ca363c36d06d612fc54b46c587de0daa353c67d1cc91a9633f8eee8d4719fc74a46998cfa3baa346c6791d2117a62c7859920c90bfe2ca82fe81d7167407540e58b1e0392069c0d30bd10fa62cd83e88d17166c35344b18b3612c232bc5850d1517f60e0861c84171664105432b8b2e0caa290c5e10a4107e62c781f8820f294408345e7811200aa079c08901e610ec035919b0a7a0c72239c4730df9157612c882a891729442f343a38746122a1bdc59b043a29442ae837a8be70e9c2e544778b0217ca23ac59101d615f42c880ff03f20e9c0bd85390b96130c25542c18b220b021c7c18502790dee5a2821d0d4e29a21afc4310711070e32b81c286bb492c4bb83768383004433c81c11e01) (ReplayFast.packedGroup 6 0x4345618669108d11de02c805e88cb3fcc2c38fd4880f47f476943218642101a229c7390bb219321bdc5df06f50d0e19b834304650c3e49983a110010bae2998442838b071417a82ea83470c3c0d1443f84b2170423244078a86044a179c0f105e60122172c2e50622046215dc2bb0345100e365858302360494012424fa35e093c5984401824a0f4a1fdc5db078f0fbc09443bf894a0e220b3d09902ce40821dbc67f1b9d0e9e1fe836e86ff3c940dd8e3086f713a41e943558fae1a5c06b434f83fe43e21a5d01303723fba1a2ce6b0cf239a219ec67921750cd63e382fd81ee47aa05ac1470f7e02d2171c2e30a860c841bd810706050b8e2a1832105af17842ee826c85a3147417b926a857f176427742a388ae0ea41b5429b8a720dac22b827c852b1a1c33f84d4852707f44ab427f8bbe0112126d1b70285005e00b824c84fb005c363424f802e142a11dc01708ed08b600b86568423005c2e74207802e08b20d5c017035507de00b827e83eb005c5ae41d7802e075a0efc01703bd07b600b8af883b3005c10841bd802e194a0d1c01714bd066600b8abc8317005c1fd4173802e0eda0b6c017158905ae00b816c829b005c0b54129802e2aea00ec0170039049e00b8484824b005c50f4123802e15ca08cc01706a9033e1f383d0819b005c1c1850b07a902be160829305462112054c70524d2160406f836d0c1217242e6858d09920aac13e40a583b20964382409f8aea0dfc1b5403d8b061d5a019c40f1199006e2c9923680330cfc35d40178066027c092812900360f842af81230ae2029400c8017149e0b3c589803d034602bc903843f01520532057c0a504c6006200bc0170036027c58483fd1641029600d809f024a04a41f0860e8067029401940a9802e027c092812900360f841a58345069e0cf4054800f197a32342728cce8153310461684e518bd029600b809f069604a41a78127004e03340c54033802e00cc5d2800f173500ce00b834b068a0d3c19e8005000630c200bc01b013e049409483e123a2005c589401b82e60464052800900022e6c5298c33024e027c094874b187a033c2b6855f188a12a424b801b019e04a40918125024e02bc4898033117102960528bdd024e027c094874b1726000c5e440a59792033c0de8371069e0d2c19e834502e6046412780cf0ada048c0928567024e066448980a9014a1224495419980062e4c5298bd70036027a08cc1190332027c0678129024e2f240018b930e962f740dec49717c106660048001013e033c0948127173631143a584971879046604f856d0abe04a409381990012000408c81bd173506660cc809f0ada157c09481271792000c5c981bd8e9612a20ccc123024a049c4a6891d01362f220b9c1730016003c5e4417386960d141a7833d17a6002461741198252048c09288d70066253204fc74f023215c42b3809f03ea100a04fc09f09a600640b982cf033105ce0f68cf3013e134c00c82b30232033c1f9874716420f542048c971872000c5d58a53037a335c60181fd078d027e68e817302322f6c04f81f59626100400b409f97b607d40fb81250246253c093891f0ada159c61c8487013e281a0fbc1f71806033c07b8c9683ef07d400c80cf0ada157c0918127163234542548497125a2824054826315a907d60fa8b13036604641f981f719e62c841038bab000630e2103c129024e294c0138cd702ae08160fe91990f3107de094812523a232ec0078c3883eb2c2c6014119823204a4092804903db05cc5ed4119801a04620f2c5990d35066669786771a5105ce0048c38826716141e441198252049400880491791042e2e891f08213087c55540cf990219e463a40cd8252049c1d88028815707443844075808215ea02ac3d701bd014e20b869e8077162c8ee402587da114200dc129024e009c01483b10035005e01d8017004a166c2bb85f8807700ec01291f305a100ee1a7833d0abe15c401d843d163a08cc00b80250b360efa01dc017004a166c0f2834b0516054c099813102e615ec13282d10dee062201bc6590b6d00962af856709da157c2b6801709560b440f281b3025204941a2834f00320acc01b859d23fe1a6c20481eb00920f5c012919109e100de01b8745002d00de0f2801714a615b42af8571006e167425591ff088600ec8ee82d08077161c2c08694806f005c0f2812b006e29540018c28806f079400b856d0abe12bc2b8843f14a600dc01d8bc30cfa2ed201dc03b00a62fbc5268c4480a700ec05b8929007b2c94607403b892e127c6b54037975e301c6a18c3d1a6a02dc24c8928804b356c33a8d5680430f5c47f401b869604a41a7812702ae064458b8020802f005c094812300d201d403586410c8e17e200bc1b3067a00f4012801b1816327c66e81fd0252048c0938c7101ee245c467819d0fa2458c0a1801702ae2c6c5d9401b804a06642af8571087e0cf401e807503ca0d141a7801b006e0f5c58481eb0b0a0b448f98750806f07940cc833d007a157c2b8843f004a006c2b384ed03660064159819f0fae463c5fa8297181d006e0d981290246049400d841119b21e640fe87d7231e00dc46788c100760f0c0678c9a80770f5c584803b17b900de0fe841102460494093872900aa24f404d8c3c803706cc0558053006e464410383c113e20b5c17e81fd03ea)))) (q (q (ReplayFast.packedGroup 6 0x19e41f8434f80ce16f2146c067051a1194004874b0cf2168403380410aea436c81f867d21fa10e43a788751cd61cbc85583bb081210ec1a785c487770e141c4849b073213041dd474fa31e0024001869f1cd603846fb474b8e8e1344033872d21bd1d1e39b87168e8b07c42fd473f80ce0cba39ac4650012003c39a473780ce0104223473580ce19e43974733859e0d42397d03f1cd608bc0e785208303119403390370c0e002473481cf0a420602396c67921c50a3614683048e5306e43044725882e182238bc0670082435a363c6790d8d1c461a9870f8b02019c32f8709a07e1c1633c90368de719e436cc0031bed1b1e33e90fc8cbf003c232c06707230e447a343518aee0d4439c8473057d0d4e03390e500ce19e4879428d80ce04ac2c080b10cf2439209ac28d0b0a160423286c700ce01040e986c90cbe436409a80b11e9206f407b8479085a000c33e811106a643d44e283e90145197e364865f0d9719e487c465f8c5e197c19746c9a1ca43a4769865f21cd119603383f10cf21192363c06709fe3ed2318c67921550a360338fcf204e18c47cc8067008240cc0fb84d1037a1024364903d1d72080c363867d057a4104821828d04161fea364c067206d18c60338041206607dc81e84d11d72080c0de84090c62410c15e86c71f3118c60338041206607dc26881bd0812019c81e8eb9040615dc36486c70c620acc54046c980ce3e62318c067207a3ae410180f700c2016443a86308d8f019c75c895701ee3f3a0dec575037a0e122e2c5850b0243cc87c924b21ed06f62bb857507120f540de83d089370e2424d806c88c3172c23085c48d531aa42e24669a056161c85385770aea1cbc02e90ba8c7f0c640894285842a0a1424640bb8c4e02ec0ec45dd8b3a13c659983a10a5e13c41c2452f814e1eda027c4af009d059e0958166821b164c086450b882e142a066c43101991136145870e887f113490d44298b0e10fa186c52f0619052633c81488587165421441af858606ba072c58101c904262cb81088a7b10ec42644578a1a115a21cc5990871130e35e853b0d7110fe07483fd03c200e407d843f243a113224ac575070e032c014446788ce008c04b444d8e0a161c22680df092a186430d85d1087d05fe08c81d702fe1c1222cc63f01bd0a8e2c782a286c741f408490a482a301c403581510cd221f2195c6bf0d720c942fc853d0986048a10fc5e3125d068e33f8f5282a3116443f41098656087c08485dd02a20d8c0d181b08d3719fc76e46978cfe3ac234ac67d21d1127624e81b7037238aa348c1b7037e3b3a049c09300511a1e39c8a8483db3d340ff8f328127048c26280950126095c0f6437f86fe06dc0dc8e3c8cd3118c1b546578b5216b2329c31f06221bf229ac7010a6a1bf2274c3110039108e76881c11dbd0ebe286853324510a3629984e90846048a0b9c3af0f2a132c014416d82da0f9c1f5819902e64792142c28d050a046224ece2503763b02012c3ed0b06496c01243558ee60af41aa404f81d20ff407d81e100720eac1d7849d004649bc027464f84de1ff41d882f1071e0614021864d805e0aa4422464781d20ff434841398232075c0be813883e707cc7d54641811217ea31fc5d7015610fc568460f8b3a0542054c185076202a218ec6e322ca4692042c49f04f60212151c39f054501561c5805480db01ac18e806c8c13080c3da87ff249508ae11580708bff40dc234c67f20850d4e6fa81c11c0d059e1a981671bc90d4e0ae815f1c250c36186871884b711a412d92530b160d4a2fcc55b0ad212a22e7c0fb03c249c402645c9801236722b9c3e70245033e21180ce8ae301245ab804a877f16641df445988b2119c035456d9bd6159e33c8dee8a3b109c1e842a38afe0e1c1c282a30afe13c2284c3870e2e0e12187c3d708120c3a246c59b0d161c4408c448788360d7200fc28b003d117e2cd816f067f0a2c0aa810315090b4602782d10c350b9e13d80b4846f08dc00380110a010b961728011001a001c6cc42e585ca36f40008e3485cb00240018d9e85c308dc6f980031e8d08de00882e0842f0524284913a829319fc33e914e8207040c0a4831f02de085c08c82e705ca0b1409f858700ce08be0a590ff0cfe43aa0a5c6770cf243ba081c45f020615d40a5813a8207117c18f816f045e09b433982370ab21234081833e845f052418f822f08be1bdc379824b0e2a054c2438138863719e47fb4149863e05bc18d845f029209cc08c824b0a39154676d867d1da5147612f813b0aea1c420a4c265029221ca18dc31f02de085c08c8273063609940a4887303ae154218dc31f02de085c08c82730c7e19242cb826502920c6c43991ff03ae14722afc679216114769348a8b00ea14722a8c63f0c92165c39c873f04ca01d435b814923ba47fc934851d80ce399c0048f4288bf0c7c0b7824902320bd40ef81d708be0074132828b0292129c11b8a8b0aee1c02117c2c5059e0464117816f850205ba28cc2710039142e4108a7a8a0f46548c7874c849f0e243db824e85c70b8c08a44578a66115c09144f18a7209f2277c57f03f21ff449980ff097e144c29c82a302450cf619e90c889ab161c30940af876202bc3fe44af87fa09ba229c59308a5121e12e87f6805b00b44228794890b16740a942b78a320ada086c7390bb2) (ReplayFast.packedGroup 6 0x15d41078409070a0e84291420f80ae04dc174820f058e015c0308575001e00146e183a10a7a3a9414081fd03e23cbc0aa828b0a4d0ba602b8546841f0b1c02b82e9001e083c75242e98e52032a02bc00f00ad0b7e33c90cc80af01ec90180610afe16cc2ba8061000a140459983a109220b1c0dc80570aea0e142048061077a138433e867f0d3e19e47c58f8d103a208c413886710721da4236819f08de0acc1b4835107ae2adc7c240578cf23dac0fb80571f090b1e0308583001e3dcc030858306610ac63ee805e854f095c2fd428d81ba259a140c4db04f31f7437c414b858615fc2c18575071221341ce855280f7003c03d40d38aee477c167864908e61b6a03dc07b03ee034c33c867f0cfa3e343998f8a81a701ec0fb8f770cea19dc7bc87331ef501ee03d814b001e001400586790cfe372c7208f8d0342034a135c0610aea0e840d08385054e090e24a87f88297083c0a54063873a018a0d0c1a100c1083e030800f000a002c71c8dc303430e8404484950bcd052e03d814b01a605d677186771dcd052e2ba80610b0615fc05985770196052c0e28111026e019c03085830afe05d40d08677201906862a380f70342074e0078f728343196450987070303003c7bd4175a25a19dc2f74111947604442a08388829701ec069c0610b0e477c29082cf049208d419b8339062e2d4a065c00f1ee901ee0658577029a086c10780610b0e0b7c03d85750b0615fc059810f01a604d409b867722623b9c89691371f8a3dec32c80f704d6275209bc00f1eed04d633c867f001e3e32069c521059e0994140828b0fee04643908760819701842c382df019619e433f867d203209e480b40cba01219dc33a900d04f2402a059ca3f15be0e1202bc0411ebe015c030857f00823dfc7af82e90c11028629c852f08850186050806700c20d4c2c08082814301841a9858107e1018603380610196028439b80b301a607dc39640d3826e1cfc0fe819508ca034c03390e1037a102400781348167019c06980610e6e02cc0fb83628167019c050872d00c1028603080670082111c03085bd08ca003c1de81370e7e018406980670aea13841a786790cfa03dc87c90fd013608bc1a887390566098c35f80d909221e74236878b014202ca04dc4e1106a20dc3c5879f0eca026c3b3869e81970184065849a80c3019c0418067019641fc7da8175026e1cfc7f980f70082435c2ba806108120e2424882e721da0e1406990e90b4204ac2c2860705c20e8c0a5406180ce3ed409b873f1fe603dc7a3804121ae034c87481f721be41fc0308335001e46cc87687d1103e23340c090ef0cd2074c8b4417580ce3d1c09b873f019641fc2bb81f103fa429c14681ad206e073c06ac0091cd1032e2d080d300ce05d406a8747034243a408490a7019643b4033867521d5068603384ff0282034c09b873f00ce15d40d082b10e6a42a421782c7048607c40aa828b0cfa42b2121c0f700c246cc40f869e834311942d080d300ce14ec19f8243019715d4145815503e2054c38a833f026e1cfc32486cf0d720df4065870d150600a413280730566017c3ee81a08a77019c363445f8cf243f2158cfe902123fd20bac40901ab0354069806708ca05d4121c00f207905d606985a1067e05d206ac5a10562090a04dc0f70166026c06a42b180ce01042ba867921b60e2403380410aea0ac41c284ad0cfe16e486e42b180ce08bc2608575056216e435b43638e6a42a2163c0d300ce15d41b190e08563156c29d85310562154a121c24300ce1684041833f058d090e03390ea81a7034c38b85a501a6019c12185e50b0a1522121c24308be1694069861f026e1cfc0338fb5206e3fcc83f858104121b2222fc0d3026e1cfc033845e84871694069861f026e1cfc03385771f6a1c5c38890371fe6090c2d0858508be1b222d2c0d30519117e2048417037a437a121c1f10406053485340d38b7a1c4409b873f01a61cdc03385770cbe117c0de84090cf2090c2d280f707b207c410185aa88bf19e432f80d30e6e04dc39f80670aee15d412190e308be19f40f88203029a055414590ac8b570534855431186222d4a22fc41700a60eee3b5924a81a7019c33c90810cf20eec1a9858101a50eee09b873f0b7a082433c84650e6e187c03385750b42003c12185a50bca196439a80f701460f642048385071228fc51d89ca85d310240de4137826e1d1a0bac0670d2a43ea09bc1370e1e05d419f81370cbe019c1748679058d0cfe0b78575067d0ba6303867d08be43f20bac1750cbe1fea075c57d01d505d632f806702ea090c38280670b0a0eec873417582ea197c03386070bca04dc33e82e907d243f20bac5e5026e15d40ba80670aee0ba444b8171044e054c0b7810310e6098c08c82f50dfa052a09bc13700ce41fc09b849b80ce19e4840447f8cfe19f4880428d8256171209bc137025618ca121c2430b0a43da09bc28d00ce1c5c7a38607206e1d3c09b90a683a70acc1a84137851a019c2c290e703a61d2c39785a1077a15d400482e11cd2022423f80f30936076c8748409071628fc32c81ff0b561e14341868507ae2acc09b804a8e9f0a3403381af0cea052c876852123be0b3c09b81d905060992397c3530b0218ce14685c580ce020a2dec06706350fc633c80d2851b197c14643bb80ce18ca146c28d00ce)) (q (ReplayFast.packedGroup 6 0x126423c8fd48937401c244c05123e511e6002829b1ba90d2e2448499086e18dc1a583688387103c0e1881f07890d2e29682a308ca15fc8f99213036a19e47fe9015069611e2244c437093210342bf8637242647cc2328fd509363fac803900509123fe224dc4ef1baa3fac803900502ba11ba1b4c67f06d1126624c849b063512760ff91a50fa2458c432449b838212620e1c1ff081e070a227cfed2022113c7fd44999fe6004c7ea44958bc201d223cc40f03fe11e48d2448983fe103c26d84798fa2070e3f381c285372ccc1d0838500a20a6a239c0051bad11be0ff86e322ca136a232c5832419113e0dc8730886f198c20a442f80a2484a213c267025d108621485d10c2d0d06145859b00a2121438a85dd15ca064c1a0829f055e0ab4132441f8b361ae4261829902a90d262cc83a106910e1e2cc8349870e14bc252827c855b130c15643158ad2101216bc41b04120932156c6b9062a1bdc16b82ac817f3f7c33b8fdc805302fc01442f79e72003c81542758c5a1dac34f404983c2012207ac2f701e9033e1cd8275019d0bb630d86190afa291a13ac57706d507be1768275069207ba046c427011901a6034854108790fde2ab855909110fd6028836a87e32cfc092810086c7161c47e41978cb2065a0f5c2ed03d506de1b18e81036e415a1b1c1bb06c6393a128c2510cb50ba61fb80de840b06e41024197883e1d6c17440998bbe033c4fc8431008a065c0668531125e15d43e1809887db44bc89a865922550db6028836c87d707a45ac8626813301b404c887d0676214205ac27b016900de0ff803687cb0fac2b940d9857a26c43ea80d887570fd41d5845087b32bac28689f8879f074490d43cd90de461c8b043bf892e18ea1d7c6790cfe434a1d1c67d0cfe3e3a10fc499043d0e2633c86a486fb19e46d443698cf240621b3c5c10ab90d9633a90c086c706fc0dc8e6086a7384433b8e0c86a319f4227434f8cfa390a19fc67d1ea10cd633e8e6c866319f46fc42f38cea3b8a175c6790cfa4342174c1650b5d0b9e24e8e270d223ada097c1b90f4604ba163c1ff22ce469208dc08905e500961f6802502360dbc928848885870db4391836a854f492c32c865710d90a961648118816b03dc0fe80b4852719d433e90ea842f19d410b426b8cee3a12097c1b9025d093e127867d1d25093e33c854e848719d46d4423980a247ba10fc0f705cd084e021880a83f70bd43088b58838b178c10f842701a506f626084a8835b0cec15340498ba215f45104021808e01240d98020813f06ec2db408580a20fbc8d786c5010a0f3c499809f15e20e6c218842d0cc2048a042c05103ea15e41e6824e80af019c02b8085207216340d0c67d208102162bc8051006a021436283ef125e034c200418f8cfa4092042c057010a39440048f22810b163433e8e5700123caa02bcf9d00ce15e402b9045206e415401a858b0b1a1644790905920ba407c0428ebd01a605360048e4e81a701448d786c5125e02c610984c7011b10cc091406783820dd202bc05700ce023482a409b80a215ea046c58f00a240dc02e90570baa15ea033c2a300ae4152032c06300a20e141df816b024649441e740618cfa419202bc0510cfa17a45a882a30dbe19fc833405180a2015c0308587031d014602b805100c2161c27a8f2080a3015c03085870396026c02b80610b0e014475e806708420a9403085830b0e15dc0d0826b00ca01a453e81ad011a07ba033c057013601842c380511d7a0534826857f20aa02c415281fb00ce15d481580d320b2000c6ee83a103420e14305840907be06ec3a4897d156d052e0b286e280cb0a94030857507420e14032824281a7161c21d814b04710146030858700ae026c0a680b1054a15d402880f7022206f4069902b052610241c283a10841034e152814d00c2161c02b80f70aea014408881bd016207ec2c18577038a052c21b80d2838b417c0e284e300f21552149c0610b0e015c33a905d047216e41a8901f05660a4a11cc67720bd06f6030858700ae41342bf905503f6160c2ba80b320b2196420b83d9047207c410191df20550536030857f0b0e015c82a82a503f615dc0fb84d1037a416475e840901ee0f640f88203041240ac0a6901e8163015c033860681370a940fd805700c215fc2c380670aee026c0fb84d1037a102433c80b11d8a41b436683d903e2080c104902f029a408a04dc05700c215fc033809b07c90ade0018dd881370a9403080570b0e026c33c82c30342000c6f0409b80ae01842c3832d00ae01842c382b7013619e4161c0091ca90ade07b8575054a0444030852f03f6015c2bf85830b0e02cc15b86590cf24144270841714160bac4ff42b780ae01842c382558cf241b204dc2a500ae01842c38575013611bc23c80031bc20e8459983850cfa14e4839867f04aa41d204dc0f70aea0a9408880610a5e015c2c3867920a2138404d8491070e0e245998365073a0d9c5118a1d140d026e27082a50aea026c23642a580c2161c02080570503412433c904484ab0184161857500c60a94091837d06d20ebc15b423980f2137c50541fb80c2015c2c380670a9201842c38057047101ee33e911480af015c020800f1ebe19e47ab405780f6015c0fd420f8cf23f9203dc25500af015c03d820f001e3ce2107c05700c215fc325805700c2) (q (ReplayFast.packedGroup 6 0x1142cc81fba0ba07b633a905a830f19f47d340b580820cb40c3821f049a01042ef82fb016a40dc0d5c40100e902d602085df049213e40fe81ed00ea10047cc849701ee02d40d5841b0bee07ec16b42498082177c04e834b00ae10047cc903b01ee19f412481aa85f701040334187830e087e020832d049a010410f904506ea021481b42dd80ba40da10fc041043e07041cb805105f6021436f87c11f32166434782dc85f7177c02886df080240cc7cc859906c2410210fc5df0382087c200834a843f010481990270696477c2cc8f9903e2087c82042dd81ee1f4c820424d8082040430642498836124a080c0410202010400484f483f7169c26b41ed8082139a0d5d03d091241020c3c5df0082168402bc05700e9043633e906e820319e472a40bb9c9a002478f408d8bbe02341e883d509d606aa046c433011a06ac1bd404180a2009402080130bbe020c24a86de8087102418040418bbe009402182ed008202740e0800f09423d2c8ef80bb01720c040f88f491e9a102403740bb859e02ec1a5858d0bbe022418081870866179c59783b308ae15c2021c0250bbe010c24a834a80870094020809d0086177c0868013001e3a7c7a580f70696477c2ba81f10cfa3d441ac85931e921b0c7a640418bbe00940208495017a010a020c00f0202009402181c11e663d240af867d1ea23bdc24b804123e607b47a6824d08de102444a8f4a8203177c0e0867d0cf2040487e410d801e004c77b410180a20d62012c1fb021a02e4021837102820cd4080824900a21b7c01282dc8493167c1a54101817201442ef8359069610dc01a8100848b003c721410d801617d40078249048a002c19a81fb008638ec33e80411c860094086837f093a38fa124c00b066a177c2bf8359001e0d3a086cae3086a0432103c583004907ee0a082070bbe0d2c167852123be092459681fb0c8a1bf2103c207001638a4103800b0cb9081e10382fb066a002c2fa81fd064e21943de800f22e6136c2018e3c866b004c00583d91cd10bee0058e61048b002c19a4207840e180a105c38b08a1081e02185df040e002c12742078b1a01d20fac27b05f502f62ef80748087177c19c80bd085a081c0fa8aeb08621484021806c840f0ce405e814103ea177c122804483eb0ce405e81f70282092205ec1f5067202f41038013001e0014280820b010a0cfa227c67d1b69111e218855907310f6600580130cf239aa0b5c6791b6502f605e834a8133177c4fc84eb08622bac04c816b07050e9633e8df0817b02f419c859903ea002c002867d1b550b9e0028dec817b0ce42cc81f50bbe02f4575843107b227e4275844f02460e941c1809905cd0cd633c8e6285cf004c19a40bd867216640fb81f5088e02f424c849b05ce134424e869889a3002c713449b8936002c0fe88650f7a45cc26d867d1d1d126e00586a68933163c005800f1c75111e19c859903ea126419ac00b06690bb61f7851d01a502762ef809d07e6225404088ed03aa1bd417643398bbe026c0fa844700160ce216ec5df059e14841f582dd05ea117423cc6b104c90406080837b06d613ac1d68122867319e47394249859e14848ef8249046a0cdc19c8478888f07d42ef8013092a111a24cc1c103e901ee33c807a892b02c4200c5750fb20fbc200892e816315d43ec91af125e00d405841f5869611040fa8602848b16542cc85df059e14848ef843704922bac11a8245066e11e652d8b5283eb15d42ef81f508c7004c041444f8862118c036442d885a13ac8f24437859e14848ef81fb089d0d2e2ef809a852b19d4882420f841e06341b4420f831a10320e5c0bf031a40342cc867b2015063605f818d039619e433185932029072e80385930829063605f818d0cfa19e40e58fe50b36405a0e5c637041e0a540c681cb0cf2003c2078f0f1de6057c24b824d03e207fc8ef8fee852b02fc14a867d0cf2405c2cc8ffc852b02fc7fc8599082909b61eb838b07e9083e05f858d086d02fe05f82950472083c05f829508f20d2c134c28b00a205540a98ae5083e086c0d3826504d211342ac826c88f312641078295069602fc11c857f051611ce20f86d501f30a2c0a980f9058511ae52185090a7215a42214295852a0d2e05f820f069610da227c6530dfa14d418140bf817e0da405f840c836b0ff407840bf8c6e126421b80bf041e113c0da8465051616e41a0847308f2125c0aa81f108d6136c3e8800f22ee45847894479801e3bca239c00f1e15113e31b8499086e119405f820f1fd60a2c2dc834102aa07c422740bf8c6e083c24c84371f223f3405f828b0b7211947ed8fd91faa0d047e88497081e4584406815522e61d9443881f10bd50d061518340889f3fe4802900709b6001420787d11baa1f9c057924b20050d9e2f0837282f314f40bc83670ec50dce028922086970144359417b82f617ca107c34b041e3f8a1a5c4790696126421b863708e60da40288465242647cc1b9844f036a11ac33c84a9202911ae0078f10889f3f447ec8fcd1fb619640ff840f0c5a265443a846b23250dce7eb8ffb201e3fb4808844f037207fc20783d7234a079c1b587d108d60e2c1b9447388e60a6c24c447388f2072c33c847288f30d2c24c84371faa11e48018ff9081a119424a90051fd612a424d44a587261292254c1b909391296207852488f3) (ReplayFast.packedGroup 6 0x4772077c51101dd033e1f380ce80d704ac035412d8b1e05ea060c38d06b9023632c8966810701ac041808c812310ac3db4083825a014403580911f3a3bd40e080031f32020c6e84091825a0144035815d2416071c7838f27032e02440604197838201ac78e80511b7219f4795816700820e1c78d8f25071607fc0cb41c780a204b40ae920b004a0634001806b038e19e411880910cfa01ac83940918382014403581670b320d249068395204e40ec0ff865901223ae421c8399081209d2118c06b1bc1071e0e080511bbe40f41a4810c82bb04b4028806b004a3c849058003001200440c690591bba393c81b87c3074203a40ed905701223af2096c06b025a13ec096815d004a063403584e10cfa01440e391f30cdd071e24b918d04a906ae3d2846c82bb01ac1cb415b8dc61d6c3f0412d80d600947908cc3198241140048011031a393c81b812d20b2103c16b87c10fae21d40a382f723be08c40f8924b20ad051e0ff91a522b61b8c0a3924b0c5a0b5412081c705720a443b8412d80d601448f981fa811b0094826802500d614a2041c349030d01ae096808d01060094005800f000a118c7b28f711c72370c044815b05ee0b3c8ef8231167207c47b98f7500de10241cc84b500d6150c36d415b86a201440ad8f79047e0d243e082d71ead056e028818a825b0094096818c80d3029c034412d825a1514179800f092e13848c680510cda47cc31e412d8cfa04b4007844b02ce19aa096c12d001e19f4028815d060a056c0d591f3069200146e4415b8cfa056a182c1c100a23d348f9833e82bb0704028867d000a057433c84fd1f160d240208dbb0952371a0aec0511e863d442cc920d1e6612a47a5412d85e6023400781c100a23c3c79d8f591e9204b49058f7c825b1384028812d0dc61f04002918f07860f5c4998dc4825b19e40ff84e100a20574096819d0fae463c1e183d71266385217ec05124150bee0ea81b485e7009429f42e78cf219f47e4420b87ae082a121c2431b550b5e8ca918f04d90afe1518f5683b716c40ed408d8106023415f800b001e00146e18e3904de1ff42d88722857f0234231426d881e21bc1368376811b023401282bf0a8a063424b84e1231a003c33c805100763e1215fc4250546112a14ac1c1072109260e08630811b0144012803b0a060afc14a802504921ff41d8826f00a202342c6846508c2132416142bf804a140c01281c10e590a56012867d0a050936009800f1e89092600780051b81081670186791bfd070e20781ff0f99056614990ec824b145470641178cf2386a088c66708a5020e0128083031901f62ec873900fa034a056c295220d020e0418025024a0444028800f015a3a94270851f092e463475591f30cfa3aba056c00f00a210440568efd1ee203dc0af8159022e062e7ba91f31ef102b600784e1015a0efc33e82488223003c0888ea502220014007800b0026020c0288ea702be3a840c5920b1d55062e75080510cfa3abc2cc81670af648340c5846f1d51062e6d78ecd0316389a088c00f004a020c092805102223dc477e815f022e3dd49058f56822f105c10482fd11dd044600780250106049402880ad0222057c08b80f70386056c0d591f30b32059c9068f3d040a3e020d5c05124163e1a0b3c0510611056e0288f5d23e63d8208bc0511df2482c77f4111804a020c09280ad002619f40418051022247cc905910e8223020c0288141221643c489f85990692484c0888167022e056a092c1ab001e3a8c0078051024a3d9c7b28efb23e6057c07b824c8357004c00780051d463d9c7b28efb02be03dc0d5824d9eda070e2df917c835701447aa8f4506923702041c025010606ac126800f1d4a003c27080510cfa070c01d8eaa838701448c684971e06163490981c31d390ad6207869e849b06ac0078ea28493014477f91f31e05087e8f9911c8357014401d8013001e0014092841103563d1c6e18f751dfa09bc10483d723f21be20d5c00f09c202b41df8efe824b3da47b28efb08360492041c0830026003c0028dad1d4213bc74f4083804a06ac00980510076003c10f82a3010602b47a6421f801e3d5c0568f5c835700140d5800f1b823d542778f4483570704881805d0b1e213c88d415b82820b9c7e380a303fa03dc4d94159893e09ec34e40fd81fa42da092c20902031be48fa845a81fb19d485a40d38e72176415f80bb8dfa143c1a340b58cf2387a056c4e1000a002c0298209082e1dd440f80f701fa46cc8b187e700be23bc8d0862d08aa056c0ac80870cfa02b43bf409d8cfa023633c912480af0bcc77240438cfa19e477640418b321192012c02500ae010c7ea4025804a010402b85df00260d2c24a8ff280af015c2ef808d05da010c02b808d013a177c0d540b1824a1b1204ec0850569023602181c10635015e02180250a5901162cc86de808702d402085df05f6010c81b824d01620d2a021c2fb008a02d402085df020202342b085690086015c0698f1d1f32125c0018ddb146e0c041f98409086a40ec81e865912c1010e04685690bbe015c06990271e3a3e6404e91df0172125c81d81f1207a000c32c8ddb0086265204cce5300123c9a022c0b50082011405d9045013240da05dc0b5008202ec04683970132111c3fd40bb808a010405d8099060902ee02080ba808b01040e090450bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x26c01f8067203e0284030809e814300fc1234067807e187c090809b00ce3c840a680031bba028420e414d8c3e048404d85e306e5019e24584b10bc2128a01fc61f0242026c19c803f00c3163c217403f8c3e048404d8339007e059c0418060807f187c0908339013600fc1b381ac807f00fc30f8121029a019c05081a1031d019e30f809b06721784090837300cd00fe30f809b067217841678121007e059c0c7414d8c3e0ce4090834b0b3a16641a7409b8386187c0a681210136407c04f858f109e415c0c382dc8137070c0c390370c3e0534090859d0136174c0a841c3830e2d420d0c3a10b322ccc29782d90709061e30f8121029a061c15181a10c3e04840c3814d0546153404184e6830f187c0908341030d02862ce83a11666028452141b781ee08c20c3c1fb0c3e04841a08670829b0ce4790814d0839054602e9056829b0ce4815905f02423f540a68ebd04060c9c3e891b30cf641742cc8f9d04321d7437c414d86723f54815905f0242053480f81ff047a1f5c8c78219019241344cd830f0c45053682f83410619051e21880c9010a0542090c0250501033601282fe819301441d084f10f86033c2bc80cc813305942524067856e3c62012c067004a032481e905900a23e8c7ed81211d8602640f6904e813306dc1f78098824303247939059207a009409090210cfa41bc04c80031bbe0bec1a3906101061592090c02509620432064c70900a200941b88187029a083c0e180c9028e07148268ebd06c203dc37c812103e2407c8ef84e300f218ec4fe8491093e0b8c367905c838b051c24b845b06d2203475d87770df219fc0f891df20a5070e0a6820f030e00940e28f21209a103c16b87c103f2407c112905d0412138c2f081c284130f1440f8009000645dc7278ddd06ee0e2c10442258cf608943e341f9a09a087425891df20ba138c24f918c838b05341078187004a125c0e283690581071610e84b123be0d420a6c051004a07e479081c5036e0fbc0a641f9877a07e41608051004a06dc1f785e315ca10dc02880250bc62b941a841f9804a071610381c4830f00947ce8ef51f2207e47cd8187081e0dac15a881f22ee09ec1bb80091f3e0e2c72383f507fa3e8433f805f23d23ea2104c1db06d907e677a8051004a081c0fc81b707de002472341f9804a07161de81c503f2087430041c380a22b941ac81a1a0aa020c80f4147881e106c75d4025828e08240a381c300ce014481b8f99092e3f3c1b49035034200942ef8ae520390da6270918c841340f40e090588387019c2ff8147828e070c82c41ed89c20efa0e1c255028f08240a390291f2e40ac03f820e828f08241b4840f06f6083c1bf8cc319823e7479082d70f821f5c43a80091c9e07b480f81c3028e417482a84af068d07b6207805105ae21d410780af20aa07b482e828b0b3605540f8899b2496417c1ad905686ff103c15a867d103e45dc8b187e708b63e9c1bf8f9506ee09ec3578f9e86ff0144057828b0b363e7c0aa81f11336492c7d4835b1f410dee107821906d7103c15a881f22ee116c77a80031ba109ee137858d068e0f5c427867f079a125c7d441c3893e09ec0e1436984120da482641018836080c0804369841214a21b0c7772366203440f874c81e30fbc078435d8672091a1a7c149004a063a104c34f06ba166c14582090afe1b7c239435d869e08242bf8591015e1b7c10c83518cfe0d42104c209069d0d4633e9076869f0ef416043478b1a15fc1d8826f08c21b54161433f8ce207ea153c41b1685082610482a70cfa014482f8f210bbe1b7c24a814c854f19ec104c209067e166c145805100ea1c540a981550dbe107c2ea815703e23cb483890670d820abc83582a70326102420d80091d8e396425a8b30867f19bc82e42098dba0cfc2cd828b00ea05540a9841f0baa07c40ab86c1041219fc82c902b20ae3f5432c89b10b5a16a43e7433f8cfe4172160c2c10a5207e60fc82c1004a0ce633c867f20e90c6633f9030861b19ec82e42c18582413217fd04b0cee4122160c1f9004a091e82f82158cee416a104c67720c507e62a6901e835b070480e41798bc2122a075c2ff02f1037e06f847481270e8459983850a7214242b4809281bf07e416086ad01d5024e26285610125023e02885dc80db161c278857907421e5406f8513045a17b420284490856023c036409f810601ac82a40478112078407d80f1008e0ffc93840878cb2027a02fc3bb0d3d014e2708053082e08243ba850b103e0c348d987e7115a017c316876f08aa091c043412d89ca0af44ba4115842a06b430740eb81d604b2087c115021e0c6435f4327857a133a16ac327000600246d342b985aa0ae2174c39b05d10cd6782800f1f510cb607b84e50ee90c9e71f80011b910c6e1a386fe86130c2400980111e550c26820800f1ea10c1611b8de900063cca179c40913350b5600180091b350ae66db80011c5d0a461488dab00123732148c0010006390a06cc1f109ca036213ac7c10fae18e212cc13d0e4e04fa055c5d703a21164055861504b22902125c13d0dda04fa090c417024109060dc87248463080c53242178b3216ea108c051070d06de1f8836a832b06540db41ad849606b2032c59900c905460288150838f0da4206419780a208420bcc59d02f105ee349821680c71664031415d80a2) (ReplayFast.packedGroup 6 0x32a04dc08f0016003c05a867f015e026c07c80ad1e823c1478b81011f11026e33e86790cfe0424058809a8213177c01a8e92816b148c002816b016a00141078679021207b46e94109800a380a05ac0b5000a02b4083c67f030d03e62f180f8820b44bc33d913081f32cac04940df82ee0554119831f150903360668148815b166c1a5409b813611c433f841b22861ca48a3408f801e023c7a18005015a02bc6fd80af09ed02b600780ad01263d5c07c85b901bd03e600780f901be166c2328ea11eba3d6479a8f5504823d6a07cc59b001e0d2c06fc67f1ec5024e2cd8239085e09a2047c08f0126042400785b903463d1a049c093011e001408380df020a03e2083c093011e1674084828b091e041c9034109811e056433e830881f30cc46f94093811e123c06f83e302120d9c07c836708fd023e0028341011e024c2278db081270d040478005012603340a68341000a05e205ac67d000a02d2049c341000a0574049812482bb0d042ce800502ba024c0b3834102f319f433f8e2282cf119400580050546059c1d2867d1c3a381470b82411c31059e042824282bb0d04002800f06ce024c1db412f8b721a6a049c59d01260e84599808508d5045633e867f1de1043633c867d1c3d04161458715020a49241a183110465041e4448177063e062207cc28b090a481c1b9859d0436069c132829f031219cc10b40ad80f602b207acf391ee63dd43948f70816344040588e9681df014473d8e7723e639f2075c41b04060ac43da40cb8b2e48da05fc46705a102c62f18034811b160c1d3403580a224bc1f780b107a500ce01f8f26803f00cc01a85d306e6007a01ac01f01d60234065808d006a07043174035803e00cc0468179038218c4019801f006a02fc0288ae50516063c903848504ca07c40ab8426817f02345a84035811a00d405f80ef0026439a077c035011a007c02e8158817f00d400f80eb00f100d601a808d0cfa004c22f4035803e03ac01a408d803e0d0404680bf003e023c00281248117022c18540bf811a007c1a081fa811b007c1a0801f054601442ee803302f202342ce827f017e04542a581f101de03e407a82ea81f319f40028e1881eb13840dc84db03ce1f5c204918f107647fc14b8491035503be33e8f6d00063812046c01f01d60d0401ac03f0219007e00f821d23be00ca00fc08d003e059c01a803300a20d6c0764035806a02360668032806b007c17b801f006a11040b34035803e059c1f1801f02ce00d404680ef0a46074c005800f1eca3dd471c8f791ee20b5c20780890d16196443a87450c5903be34980ed801e11ea046c0af0a4500d602880330bbe1b7c57285910dae0f8c2ef82ed006a06540f4834d00fe02347bc900b07da0a34743408d8bbe0bb41a6808d093e299c4b180ed1ee6401406e8e8081db19d489986592251023677e8f931f7a3efc7dd8e4901ba023203fc0f501da03bc380401f8066007c028807f06b601ea03fc01f0abe014400f8107006601fc2cd828b15ca063c0a9815504ca055c0f88267025e0b4a03fc07b003f00cc02892010382014401980f9003e0d6c33e8ff1215a081c0ae401f81f2041c019801f0302063433c90cd216a01fc7d741818382014401985df0dbe2b9436b867d218e42b48678fb1219619641768035092e07a4732834d037e299a00fc0f90382014401985910dbe02fc33c815d003e42aa0aec67d219e42dc03f8fb081f30144083803301f20d6c33e867902ba06340c08fc882bb070410390fc81f3041c01980f9031a19e4028815d0b360a2c572815302aa055c0f8818f04ca099c097800f1f05063e2cd828b02aa054c16282ad055e0a120aec67d02ba0606007867d02f73e1c03f8f6c82bb003c78140f98cfa014401985df15ca0c242ef867d05da002c122401f85161644028806101f20b0c00f84c30379041e019810700a200fc9009046820f00cc01285b90ce103362cb815c80cb2adc4be886e80670334019810700f20604258817b096d00ce0198065019a03ac065c3e300f101960198065068211c2032c0cd0066019407582a300a217742ce8341022a083c2a581f100f206044d887d7231e032c4cd862308120f5c52191ff06de0e741fb84aa819700146ff4079807e4162019c18f006608a454c8263050e0a2c23884ad019a083c06582bd00f2002c00780051c7219046e1407980f241147ce84df20ba127c58240cb819a060482f4033819a0bdc0668167031e083c0c08441035a166c145815503e226c43eb918f0a0600cc06541ad801e0f6a0c7c0cd031e059c09bc1810cee04da066c0cd032707041174147807e40f2066c67f019a03ac1a08193007e41c2032c59d012210c41af8147148601942608824819b19fc066811b8cf2445a066c67f019a19f408d8a99051606b208dc0cd0236070c107800f066a01fc7c440cd819a2a6414583508387414c0078f6e834318d41e1411b831e033408d867f0382003c7a9411b8cfe063c0d083ef00a21b141768579023603340c9c67d0359046e38a828b083e054c15785c3091a046c0c941ad801e3e3a0d0c18f019a002c0078e44831f08a42cb8a99086a176c0388a630c7d061e33c8e2082cf00948224151829213620a6ce110cf6383a050d1350cf644da04dc67d0cfe4532033c67b1ef501862b486d5075a1aa201fc61f0242)) (q (ReplayFast.packedGroup 6 0x5c18f817902a101b604b806d045d01c61448a8480db01b40c68071015a01b410481410225064e1d089330f860b0c289831482271bc40a891ef069208d414c818705920c5c053c6bb02e60992038c0ad0412084c37881510692061c0d7811905920a240d882650af205cc35e406d842602b40d781d9015a01b41048151030e47bc05380710c7e044c1898321036215e435f40df8b0e08ba067c1af0da2038c0e482a4812f07e411780ad0282161c06f81cf06c618a454e81af019e064c04b40a7814e10f204bc17f05920c2c37d8221012d064e2b483a90585061e2fc81bd04f9033e139858711fa073c4088257061502b605680cf0416064c04283ef0b0e46bc36284c70dd204a40d68b3107c2497c2b183f707f61114044867f030e190a10cc26104be0c8a105c0cf0432033c004820a8433190c33f80ce842f043c16a41ad879649444814173958e2cf209cc67d0521008e8d786c50e16008c1f040cf8b4602b409c80cf010a08ba067c139015a08bc2c391af07f61b141fb925f0ac6494428b8b3107c2111404481f88193161c06783a101921f0c161817309961bac04a4139835a04e425e4183831e00246d240ad83060704056822e842b02241854183815a060c25e421384e22a7a0c1c011045d04e633b813881eb16041388183027902b62c380ad04260ba407a820f89e20e843e1859505860fdc2d884bf08860e0a07ac0f50cfe190c10780f4842702b407a858701be0d240a8420f8cfe061e001818681bf083c10540ad815a037c07a41f983f212f207ac0ad01e904e60048e8481eb161c0a884bd07720d240fc40ad81b2084c05680f50cfe190c33f805502a219e48a5800302723882109c0ad01ea12f402a8151097604e40fcc00306a504e62c3864f03f2486c54f81dd038a04e20fcc27304e207140e940ad81b202b407a412d801207e2056c0ad0196161c09682130cf204b2109c1510cfe0f248a5412d815a032c2c38151079212ea056c0ad01e900ae2c3802a815b02b409686790cfe00247c6412d881a04b40d6420f8cf207f2096c12d00123dca056c0ad041719e435142038b0e092c177820284130fdc224836e84072a8c552836e83c716140f141fd801200046e541fb83fe18b20fcc0031b4507a616a805503cf06046dd41e38232077c37740a58b0200ea024c42100920292045c1d7011604620e9c11903ae1bba0e2c59305121d0c54241c39e7206fe0048e60837306e473580111c8106e600684cc835b3a240048f7a834706ac0d680091cea3a2402a81a2835b3d947bd8055031506ae73880091ead069e7498e7923e60154748403783760f7c01b40d58c3a03547a340c383c6397c0088e32805702a40154027830a0bc41c78a8b004e12e415480c2831b0614178838f076209bc3fe82130c9903be36e80ef001206320d2cf55001239ba0c5c1a30012062a0d1ce8723e63a0a015c18505e20ec454584b900550656054834683230e2c28d418f8006000471c418d9ed247cc7b6418180060004719402782762a2c25c802682f315e40d2817882f70e045208563041a1b4a0bcc2f1150905de8828e0d1f8244e4372912882d743f48f990f882cf028c191415d8e8202ea0a6c1d7027505262f082cd0e7a02ea097c5930d0d048e0ff840f03cd02ee05d870280fb1ce42ec87f300fa04fa08dc1fd04ea105c23b40a58b0e0ff40f0803915424874052819080930124214411583fe1992087c769237218e2084c5df078d01562c3840f04ea46548c7837700aa21ba024c3fd009104062ab84eb0e761fd207cc145028609dc0f8832281eb0ccc33f86e081db47bc0a840918872166403180910245037e33f811a81b30ebc20540cda25219dc89640cb8b0e09d42079195231e0f041058376817b07c437d402d830a0ec401640b587ae04a2030c58d00c101b6064806c816315e4156403585da00d204dd01f003f007c00540258136009482280790b2a3c84005901f0162417c2ec809f0f421072058c215013700941cb8339007e0bf412a40759476043a012c00b06ba026c012901f013e162c2ec8074813719c41ae84890049002e04d800b01620d0409080b1001616e419c80bc813702c405a800b1d7a02d40058f9d206e02d40058079016a002c11c902b019602d400585b90516411482f8fd503ee026c06c92068197002c06580250b7217fa065c0b500160dd205ac00b016a032c0e08146819716e40e08468817b002c12340b5801619c2058c00b067d02be232831a81370dcc2e8805d2235024e028801a8017004c005408f8b3a166c883400b80160f8c049800b011e026c768867d1db602bc0978ed6815f3acc24b83691d69026e049800b011e003c1268ef703da083a049c00b07c6023c0058093045e166c05e40938d8e002e047800f0016024c752808f0016024c007809b0b360a2c77e805102aa3d9478681f108220d8437c409b811e002c04d40ad84d63a2204dc0ed0127003c04980431d323a8c74d849706d219fc75585b91d61024e00780930cfe03342dc8f051e2e07b47b74093816a02bc04d859b05161c5404980de8137003c33e820f02f63c0a005c08f016a003c005809b1d4a02b426c85df006a153a056c0af01f202c41038f75083603d204dc00f0016026c33f80cb015a3ac2065c67d0cf2042408a409b8162081c04d40b180a2) (q (ReplayFast.packedGroup 6 0xdc00a82eb006e15ac00ac0150b1a005c0528037028203d402a80e505e2065406181d705960a2439e832b004e059a02ac015006e005c1828581014a0184161839f00aa03d403281810acd015679c8003002237ac0ca90a6806f00dc03a80550139009e0c28581004d015600a80550b02084c0168017014a01d40c2803702da18840e084dd0aa201cc33e811b21f5009e310802680eb005402a8037002e02940ca858d071e09cc2c08213030a05040b6862103a6028c03a82cb05121cf4191405580aa033c01b407d81be36fa02ac055002a005c052803700fa081411b80031e8901f607a8581002e0184161838b073e01f4032c065051205fc0eb8273243501f60d282b9042e125c409837880ab00dc00a8017014a070402a86790db20e4202ac0f50b02005c151806100aa019412f828903ae04fa032c065058a0342032c58d02fe0b2c39e86bf064a2d1c057405585aa015433c81fd1ce500de00a8581002e0194052803701ca061417882130366137420a847b005a009c0448115033a1f44008878b21da3b4c7da81f521ad019600a8581002e05042c6803701ca0e3c0c282f10426019403e833b05121cf40f5832b0c42028c10c407d806e005417885810426075c2c0802680cb160403e82cb09d2075c0888126806f00540538017014a00dc055858104ea0b8400182d7057d00de7058037054601546fd4053846e0e4200ac051002900de04b8df2802b005401b803185d615aa00ac015006e02741ee4015802e00c401b86dd028201940298213027e04f408b81d7002a04ba029c065006e00c402980cf819e19b2029c141027e04f412c81b302ae0a8413282b300a5019600b8031006e050403280b1021a19b2058c213027e04f4058811790a6094419b828f04c9043601b80cf80060432032c037019e019423d40cf806e005c0188213013204fc058c1d703ba01c6165815c80cb005c90581770006145201bc071006e1a0401b8017006201c40568065042604fc0eb86791ed619e40a54065806e01c428280370062005c8f9814104b20a0c13282b3033607fc0018e00806f005c01891f300e202b401b80b1042604fc0d981d7038201940c980cf1e6502c601b8071240600dc03880030acd00de00b803123e601c405686930162084c09f81b303ae070401b819308f9033e0e08009068902c600b803100e247cc0a080cf027e04f412c81b303ba055c14182af04ca0acc058819f0af61f442cc91630dc6048c0018116819f005c8f98071023a056c067411d80e2022e001811c80e3005c01880ad00e2084c09f81d70386005c0568071027e084c0eb808a815b0b2c14482648117022c038c01723e6050409f8259027a06cc141815704ca0acc029805f9e72000c6f54053833e1f448b186e30156382a018c01704e609c403880ad02ca074c089809d002e09cc138807102ca074c165815d022602b417580170dba005601880150cfa19e480b9141228a452402981ff0086017c04484090826466a0aec5d902b905e603d82e7077e010a032c6791cc6433486490c521620f7c032416582ca034c056416d8cf206e20b2c07104e209cc00b8113023205f437784b909b9052e0048e78806f00dc091c6791e2a3e147af84e1024500de33c814b1ce6444c88680372221052e33c8009034e004473540d38cfa19e433680091d2502b6038827104e6005c06981d3022615ac138801700e209cc06981d3022602b41ee812f88f60044097815905d2083a097c12f0cea0a4c8998055220904be89a910700aa43b2089c2cb05121cf454285790fe5034e0e180710132022e349808a815b01c41388273002e1764069809903a60b2c0ae40998a9e002423d408b802e1b7406a8193034501c604c808b0a0a022c038809904e209cc00b812f0cf23cfc78a8f851f063dfc0a58275000e1ee43de918f072216a48b982970f124692045c00300e302b404c827104e6005c0898205046e00c41388273002e1b7433e86790ada043470d8dd71bee014c02a8db31bfa022c2cc8070815b0264056800302b70004100412f81a619b2056c2050132159c00b80ad2416033c08ec00906f902b608e80ad019d04761388273002e044e08680d381a6097409740df85ca00040f48e36819f371c6e28d99006e3722056c2e505aa002402a8da081330264053cdff00063d9204cc06d0132029c05680031e7102b605680172416033a038c73d00e1033e17080031ee63dc47ba816502b60e2c10840a7802e482c6f58e091c1607fc0878e070cb23834138827310ee492c3158675082e1cac7078db10b3201c40454099814e005c05680992166446488d910302ca0e4c0ad821e815b000c23d409985c2005c8f980ad217642e48578099217902b605680031ead02b602a80ab80063dd2053c0171bd637ec6ff80971be6015470591f30249025e0088dc280db063c0c18dc2802f02b400b8097014e01b204bc5850bae0744378821305e204fc1398a4903c605ec1648223023901b605680170b0a175c0e8822f02a210fc1e78b2b07920fe410680aa802f014403680ad012e084c00b406d8bfa01b2053c4f3000e0d4a04bc23700db037c04b806d014e08ba063c569018d029e05686f1042606bc08c82c9019e2b2c52d81d902da0634053815080db025c10980ad00da005e0e785ed035e074c164830b0df6) (ReplayFast.packedGroup 6 0xd4a01ec22f09de033201cc06b007100a6014803d0cf20106003803f20d900f601481c1006200a40038679004a10ec29e8595207e0d7419f839f007a18949054029800e00a403c403b871205d201cc10706a500de035800f0d2e3a92018c031006e01ac09a403780d604da010c02101b6035c1aa85c70366208c0d04031800e0484018867d06720144003808323e600ec8324031800e0484014c0510052001c01d809e805f01ac117402d80d60542014c00706b9009e1f786c508ce012a00dc08900d2466a00cc0b71261005e0c2838f076200b415582a90b9a172c12d802e802b161c01c81e108420ff407485d3017d00360f081b50091001e003822d000e005416d800d02da006a00ac017000e050400a8019004e00dc0148030806f005c0038585002a084c01380fb04e6078c165801903c2174c0858133042a1d0438180fd0ad6134c0bc4027801a030c00cc007002a003400b8019030a00e401b802b01a900660038015001a005c0a08027003200a4015800701f609cc0f08027008e0c2c03985b5000e161487490df02363b4a014c585042603ec13981e30ba61cf402380a3053a086200cc00d002a001c00b80190056006e00680d48033161410985d300fe006c16582890e7a1c0c37e871d09da15642988018804f001c2c28213002e174c0858133004e03ec01c81e104e6055c0f1821505961d0414e87030dfa134c38e802904ee0c8c2e781f106160f5c0a180730f8201648c783c30c6e108c02d80f71f7207047d9402980521b1c33c80111e2a3d7c7568f6b03da3c02014c1450f82463c2da90df080e0f12013c007002e161408585d300fe006c19d82cb0e821c0c37e871d09da156c2ac85370a660ed4014822b012900560208007002e174c00a8483019d005600380270029010600682e0806f174c241402783c200e40a080fb1022095c139830a802b0b94006c007040e00340038015004e00dc21480d2806f005c00385d30b0a187c323807f00360b2c3a087030dfa134c92884ed07ee14cc1b783d70c22181409d865102ae07c40a187c1231e0f0c33e80ee804f05040038049002a003409c4015801a001c00a84290131005600b80070ba6161430f810b002a191c03f801b05961d0438186fd09a64944276855907ee14dc161836f07160f5c308813b02ae06ac07c87c1031646548c7807707863ee200dc5850426078c0ef82c504e61c7c17c4015800e0504024806c801b005c003858500820f242148015001a017c2af804503d23cda006c017000e00542c283c908520104006801b034a022c03e401b802e001c2c283c9002a10a416a80cb025a141200ac5d30906161410983ab002a09cc0b9825f04c2078c39e8a4b0d7649440cc4015a43602b40ef400d800e16141e48429002e010434986dd0345001e00b80150bbe001c167834b006e038c05d8027001a223459f400d8bbe00dc1a582cf00aa02ec01392091596129c295400780360034003802b83821b1a00dc00708f6001c006801102b10036003801b002a005c0a0858702121b7c006802b0192167a006c01500c2005c0848139000f0034902800d000e092400680070022429a003c00d240a005c00a85df0906003408480070192006c2c3810100a60b7c2af8203030e1ad4084833d01ce196433c8fef1cc63ebc06e84971345014e00a8017021200340df4007801a014c0039203001a014c0038679002242aa029c015002e003408481e7008b000c2e4400d802a005c2ef84830036014c0388045010e0a542ef8f471ee63dc402e81ff1eae0e34060800d090e102471c83011d49021e31e8f74808b005400b8045013a021c038805303fe005400b85df090604040088009012e19e41a290db21ee024c879409d803601c404380110d95021e00a8017010e01160288044810f005c00a801b0bbe120c0298071010e07fc080801101aa439487390d70126025e028810e8127196443b924b054e03841974087802243a2038c053002a005c2ef84830036161c08480c900e2024c31e81ff0cf23dfc7c18e41016a021a049c015002e177c24186930dba3d5c7bb8c4718863dcc7b88f751c72043c0dd865903fe21ac43b831d058e07ec31585f102c2058c18384190e321c4c91540718126005400b85df0906006c02981090192161c0808009012e07fc08788770cf239cc7468e8b0cb2492c31582a708121cac0388e2c812f005c084868c8127005400b810100a60424064801b002a005c2ef84830212161c3498009031606ac73f8e8103fe043c32c8877249618ac15384090e5638a4038c12909660f940c38ac70d75014e038805300e20b8400886f280e3005400b810900c201c433c81fd1c8101c60308015002e04240454061802a005c084806c8037014400d40079bd6001c853401b80c2005c00d861f0cfa19e40e0816a80c3018400b81410126025c10980b104e601c40e9409788f6000c092409380360352030c0930029006e00b8587002a006c030866d021200241274061802a005c2c3801b0212026200ac017002a178401b82cf0176018402a809706062b6429a4097802e005403ac027085d015602a842e80cb178416780370176018456d85870412484c01380550605018618f91de80ab17841678037017619148ef4037839a2cd2013c2cf0bc206bc29091df0176052428c8478802b)))) (q (q (ReplayFast.packedGroup 5 0x97c0a9814f0052023c0f8801d044e44d40ce8001083609e201ec01f02e2000c707403980860b8400f803702de014402489230c2605c454d84dd04be15e4129814f0232089c01c81e1007a0542021c01f006e014433a847b0086441437380031c19010e00f80370cea11ec0a8805106e20024001854f1c1a013c3098579007900de01b828b008501560029079003e3ce485f80031bd60fa41b2400580aa00140038051007e40ac816804706310156002806b01b1005633c8677212d0036006801480a70024797404b80063cba00cc6790027006484f90930cfe004c24490a28033014c00c90810382424a00cc04b00ae4214849801903ca004a00ccfad1fca3cc402b90850b0e0064017808500a9006684e8f312126187c01d907b09c20164151867d2136428432c834900c616640488de7018a02cc928801880b306dc1944057a1263f9402b802f081e0ad440f917708b63eb202bc04b1e62042402ac0091cb9012e0259092807700ec029d023001e3cc201dcf3100760044840403ba12600ec1168065009500ee849804b2126014c811803b0bca01d40094053a126012c02990930076179409585e3085e0b3c29083eb03de0bd422e82650d62004a029d0930bc6070401a9080807700ec84e404b8cfe428a01dd0930382081c840402f805e421a00bc5870152005a005c86910c61f6c3ca83d7032100060058001007600de0b7859b05161c6c1328051057604fa000c00100960a2c01b404b8016000401b80438d56166c226810302a900de01b856e8077015c01bc679000300dc0038ecb000208ec7744001806e00ec000804b002a001c76585871dc616840299269008605bc089814c80a7001c76581711b66000c75640019dc6012c0008037000e3b2c26a859b008500de00f8025006e3b2a000ce2d000236ca025ced903823b8a024c1710279011e01491dc808b00a4217403d82e2014454d813d04be09840a78103017500e626e8afd018e1202018c147007e0a8c830402f8cf24222016c06b001e019a009c679002500a62cb8593005a001c014402d805e164c19f8593005900be2cb8593005300a42c985970cf219d484a4029a14219f484940138cfa4282002c02900260012010c08909ca0af40104005805200c401e802f000a0a6c2cc806b001e0e8a002c005007100f6018802900d6011c01e8603008a01ac02490ef21d23fcc11e87d122c608fa024c3a1053603a42cc806b020a12a405040478a4600a2022c0450c0616540fb806b000e05040e580f3008e0a6c87790df21ca1f9417980fe808f180c079800703ee072c2ca806b02be0a6c8778ed3057a4972022c00500d6) (ReplayFast.packedGroup 4 0x1ac019400980620482002c679000600040288013000e020c00291ef026a0102002c0030026001c04181508007000400f811f02de06bc08c82c9050e086c0b48265026206a2000c003000a007c01b86630001000e002801f006e000c17380008007000433e80050012007c02886e7006e000433c8f8b0006387a004c011000a007c01b800100a2002c00a849702a2011c33c866d229200241b4824f0212449200ac005003e00dc03d80008023001400f803700560002006c1f10035001600280190001002e33e8001800200142c4800500023cbc00580291e5e0074797800d0071002e00280550002005c7978051001e026c0059195231e000c00480111bc6396c83f834921060054848826d005e008c0788026802b3cbc7f180031bc601441fd8047005e425c28380210651002e002805500023cbc00b8157211e003c04d805100220024001907f1cb6378c1a4864f210642340059091008e0054009400b90ea218c02886590fc2002c153838b03b60ca200bcf2f002e00a6007809a802f3cbc0258de30052005c01cc01120fd00a60288a8b027a09c409d804b1bc61374129811900e6097c0d99093038a4244014908303121cf400a40299e5e03ac1948621003b002472d400180aa014400f816f006e00e48058fc31ef200f409d813d0366)) (q (ReplayFast.packedGroup 3 0x396a005c003000a0024003801321220004017800b00a20ca407b800d1cb60d5c314868904c202f4532400d800e014a004c0030012001404d800f1e5d0026002801300f2005400285230012001400683e30c06003c2578f72801b1794035800507c6003c1a383db1ef50026035800b000a00041f186030a46003c0048f7b1eca3dcc7ba8f571ee20cb42078ea5001a01ba00ac005002601e402883e30a46003c1a4802d1ef1002e00280031fc6001c7ea806b038d002604683fd0102075493c804c800b000c00080050cf200ea002c0050382001c0058013001e0022009c0010023014402280ec8017000432a8007008a) (q (ReplayFast.packedGroup 2 0x151a001c005000607ca000c001000e000c00c800880030014000803f00223e8a004c00500063eac0038f9c800b000400280090016001c006807901720092006c0010012178c00283e3006a180a005c003000a3cbc01480010012178c002800300a217b40064009800a000c0008009000e002c0cb800d80a6) (ReplayFast.packedGroup 0 0x28001000601ac3508001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34897 : (runProg 6 (evenMask 217) (s34897,get4 s34897 0) p34897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h57 h73 h89 h122
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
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
  have good : Claims4 f s34897 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3619,(R (R Z7465 u77 77) u122 122),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1163,Z5289,Z1163,Z1163⟩,⟨Z1971,Z6124,Z1971,Z1971⟩,⟨Z2771,Z6859,Z2771,Z2771⟩⟩,⟨⟨Z375,Z3831,(R Z7594 u122 122),Z375⟩,⟨(R u89 Z1388 89),Z5545,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2156,(R (R Z6282 u75 75) u122 122),Z2156,Z2156⟩,⟨(R u57 Z2947 57),(R Z7017 u105 105),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z740,Z4878,Z7768,Z740⟩,⟨(R u32 Z1576 32),Z5731,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6470,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3156 u121 121),(R (R (R Z7185 u74 74) u75 75) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1029,Z5137,Z1029,Z1029⟩,⟨Z1808,Z5879,Z1808,Z1808⟩,⟨(R u113 Z2552 113),(R Z6680 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R Z7283 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3665,Z7497,Z185⟩,⟨Z1188,Z5337,Z1188,Z1188⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨Z2795,(R Z6882 u122 122),Z2795,Z2795⟩⟩,⟨⟨(R u2 Z474 2),Z3877,(R Z7630 u122 122),(R u2 Z474 2)⟩,⟨(R u96 Z1444 96),Z5581,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,(R Z6320 u77 77),Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R Z7044 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4971,(R Z7801 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5776,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6544 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3194,(R (R Z7208 u74 74) u105 105),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5178,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1848,(R Z5968 u75 75),Z1848,Z1848⟩,⟨Z2628,Z6722,Z2628,Z2628⟩,⟨Z3446,(R Z7315 u75 75),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z288,Z3719,Z7529,Z288⟩,⟨(R u32 Z1216 32),Z5404,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,(R Z6202 u74 74),Z2026,Z2026⟩,⟨Z2829,(R (R Z6914 u74 74) u122 122),Z2829,Z2829⟩⟩,⟨⟨Z591,Z4754,(R Z7671 u105 105),Z591⟩,⟨(R Z1489 u25 25),Z5661,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),(R Z6373 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,Z7090,Z3052,Z3052⟩⟩,⟨⟨Z936,Z5061,(R Z7840 u122 122),Z936⟩,⟨(R u96 Z1648 96),Z5828,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R Z6592 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3252,(R Z7237 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1116,Z5224,Z1116,Z1116⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6020 u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R Z6756 u74 74),Z2673,Z2673⟩,⟨Z3505,(R (R (R Z7380 u75 75) u105 105) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3795,Z7553,(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5482,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u112 Z2070 112),(R (R Z6236 u75 75) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,(R Z6975 u105 105),Z2865,Z2865⟩⟩,⟨⟨Z678,Z4804,Z7744,Z678⟩,⟨(R u32 Z1534 32),Z5699,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z6422 u105 105),Z2313,Z2313⟩,⟨Z3108,(R Z7154 u105 105),Z3108,Z3108⟩⟩,⟨⟨Z996,Z5093,Z996,Z996⟩,⟨(R (R Z1733 u33 33) u50 50),Z5855,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6630 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3320,(R Z7263 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z1943,(R Z6074 u105 105),Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z6803 u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3534,(R Z7415 u77 77),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3642,(R (R (R Z7471 u77 77) u105 105) u122 122),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1167,Z5298,Z1167,Z1167⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨Z2776,(R Z6864 u105 105),Z2776,Z2776⟩⟩,⟨⟨Z380,Z3859,(R Z7609 u122 122),Z380⟩,⟨(R u89 Z1399 89),Z5558,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z6290 u75 75),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7021 u105 105),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,Z4900,(R Z7781 u105 105),Z747⟩,⟨(R u32 Z1580 32),Z5741,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2373,Z6480,Z2373,Z2373⟩,⟨Z3164,(R (R Z7192 u74 74) u77 77),Z3164,Z3164⟩⟩,⟨⟨Z1036,Z5141,Z1036,Z1036⟩,⟨(R (R Z1817 u67 67) u97 97),Z5930,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R Z2574 u122 122),(R Z6692 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3399,(R Z7289 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3672,Z7504,(R (R Z189 u66 66) u67 67)⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨Z2009,(R (R Z6170 u74 74) u75 75),Z2009,Z2009⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6894 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z3881,Z7648,Z518⟩,⟨(R u96 Z1451 96),Z5586,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6330 u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3032,(R Z7048 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5030,(R (R Z7820 u105 105) u122 122),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5788,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6558 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3210 u122 122),(R (R Z7212 u74 74) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5185,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1856,Z5982,Z1856,Z1856⟩,⟨Z2648,(R Z6728 u122 122),Z2648,Z2648⟩,⟨Z3452,(R Z7319 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3741,(R Z7536 u122 122),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5411,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R (R Z6208 u74 74) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,(R (R Z6925 u75 75) u105 105),Z2833,Z2833⟩⟩,⟨⟨(R Z616 u75 75),Z4763,(R Z7679 u122 122),(R Z616 u75 75)⟩,⟨(R u89 Z1503 89),Z5671,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2280 112),Z6388,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3061,(R Z7100 u105 105),Z3061,Z3061⟩⟩,⟨⟨Z967,Z5065,(R Z7849 u122 122),Z967⟩,⟨(R u96 Z1652 96),Z5833,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),(R Z6602 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3261,(R Z7251 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1122,Z5230,Z1122,Z1122⟩,⟨Z1900,(R Z6034 u74 74),Z1900,Z1900⟩,⟨Z2677,(R Z6760 u74 74),Z2677,Z2677⟩,⟨Z3512,(R (R Z7395 u75 75) u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3816,(R Z7558 u122 122),(R (R Z347 u67 67) u69 69)⟩,⟨Z1324,Z5505,Z1324,Z1324⟩,⟨(R u112 Z2076 112),(R Z6246 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,(R Z6994 u105 105),Z2876,Z2876⟩⟩,⟨⟨Z695,Z4817,(R Z7750 u105 105),Z695⟩,⟨(R u96 Z1548 96),Z5705,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨(R u57 Z3117 57),(R Z7160 u122 122),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z1014,Z5100,Z1014,Z1014⟩,⟨(R (R Z1760 u66 66) u97 97),Z5860,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z6644 u105 105) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,(R Z7268 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1144,Z5263,Z1144,Z1144⟩,⟨Z1954,(R Z6092 u122 122),Z1954,Z1954⟩,⟨Z2749,Z6819,Z2749,Z2749⟩,⟨Z3572,(R Z7424 u77 77),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3649,(R Z7475 u77 77),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1177,Z5306,Z1177,Z1177⟩,⟨Z1990,(R Z6144 u105 105),Z1990,Z1990⟩,⟨Z2780,(R Z6868 u105 105),Z2780,Z2780⟩⟩,⟨⟨Z391,Z3863,(R Z7614 u105 105),Z391⟩,⟨(R u32 Z1418 32),Z5563,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R Z6300 u77 77),Z2189,Z2189⟩,⟨Z2965,(R Z7031 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4910,(R Z7788 u122 122),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1600 96),Z5745,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z6488,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3175,(R (R Z7197 u74 74) u77 77),Z3175,Z3175⟩⟩,⟨⟨Z1040,Z5145,Z1040,Z1040⟩,⟨Z1824,Z5951,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6704 u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3430,(R (R Z7293 u75 75) u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z247,Z3680,Z7511,Z247⟩,⟨Z1197,Z5363,Z1197,Z1197⟩,⟨Z2016,(R Z6180 u74 74),Z2016,Z2016⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6903 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3886,(R Z7657 u122 122),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5624,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z6338 u77 77) u122 122),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3043,(R Z7052 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z920,Z5047,(R Z7826 u105 105),Z920⟩,⟨(R u32 Z1636 32),Z5813,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6570,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3232,(R (R Z7224 u74 74) u122 122),Z3232,Z3232⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5192,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6741 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3460,(R Z7341 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z300,Z3759,(R Z7543 u122 122),Z300⟩,⟨(R u96 Z1238 96),Z5417,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R Z6220 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2837,Z6953,Z2837,Z2837⟩⟩,⟨⟨Z628,Z4773,(R Z7685 u122 122),Z628⟩,⟨(R Z1516 u77 77),Z5687,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2287 112),Z6400,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,Z7129,Z3077,Z3077⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5069,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5843,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z6612,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7255 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1128,Z5239,Z1128,Z1128⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6044 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2708 113),(R Z6765 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3519,(R Z7402 u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3821,Z7563,(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 Z1335 89),Z5526,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2138,(R Z6262 u75 75),Z2138,Z2138⟩,⟨Z2891,(R Z7002 u105 105),Z2891,Z2891⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4822,Z7755,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z5716,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u77 77),Z6448,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3133,Z7172,Z3133,Z3133⟩⟩,⟨⟨Z1018,Z5107,Z1018,Z1018⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z6656,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,(R (R Z7272 u74 74) u105 105),Z3337,Z3337⟩⟩,⟨⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z1959,(R Z6104 u74 74),Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),Z6827,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3595,(R Z7432 u77 77),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3658,(R (R Z7487 u77 77) u122 122),Z158⟩,⟨Z1184,Z5330,Z1184,Z1184⟩,⟨Z1994,Z6154,Z1994,Z1994⟩,⟨Z2784,Z6876,Z2784,Z2784⟩⟩,⟨⟨Z405,Z3873,Z7619,Z405⟩,⟨(R u32 Z1430 32),Z5574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,(R Z6312 u77 77),Z2205,Z2205⟩,⟨Z3005,(R (R Z7037 u74 74) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z777,Z4926,(R Z7797 u105 105),Z777⟩,⟨(R u96 Z1604 96),Z5750,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6538,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3182,(R Z7202 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5160,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1844,Z5960,Z1844,Z1844⟩,⟨(R u113 Z2615 113),(R Z6714 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3437,(R Z7310 u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3703,Z7525,Z263⟩,⟨(R u32 Z1209 32),Z5372,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z6194 u74 74),Z2021,Z2021⟩,⟨Z2822,(R (R Z6910 u74 74) u105 105),Z2822,Z2822⟩⟩,⟨⟨Z569,Z4745,(R Z7667 u105 105),Z569⟩,⟨Z1480,Z5649,Z1480,Z1480⟩,⟨(R u48 Z2259 48),(R Z6348 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3047 u121 121),Z7085,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5057,(R (R Z7830 u105 105) u122 122),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5824,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z6580,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3248,(R (R Z7231 u74 74) u105 105),Z3248,Z3248⟩⟩,⟨⟨Z1102,Z5211,Z1102,Z1102⟩,⟨Z1869,Z6012,Z1869,Z1869⟩,⟨Z2669,(R Z6750 u74 74),Z2669,Z2669⟩,⟨Z3498,(R (R Z7370 u75 75) u105 105),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z320,Z3763,(R Z7548 u105 105),Z320⟩,⟨(R u96 Z1245 96),Z5459,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R Z6224 u74 74) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2841,Z6958,Z2841,Z2841⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,Z7735,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5695,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z6414,Z2308,Z2308⟩,⟨Z3103,(R Z7134 u122 122),Z3103,Z3103⟩⟩,⟨⟨Z990,Z5077,Z990,Z990⟩,⟨Z1723,Z5849,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R Z6620 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7259 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1134,Z5252,Z1134,Z1134⟩,⟨Z1927,Z6054,Z1927,Z1927⟩,⟨(R u113 Z2718 113),Z6793,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3525,(R Z7406 u77 77),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z365,Z3827,(R Z7571 u105 105),Z365⟩,⟨Z1368,Z5537,Z1368,Z1368⟩,⟨Z2146,(R Z6272 u75 75),Z2146,Z2146⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7013 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z736,Z4854,(R Z7763 u122 122),Z736⟩,⟨Z1570,Z5726,Z1570,Z1570⟩,⟨(R u48 Z2350 48),Z6462,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3151,(R (R Z7179 u74 74) u75 75),Z3151,Z3151⟩⟩,⟨⟨Z1024,Z5116,Z1024,Z1024⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z6670,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3386,(R (R Z7276 u74 74) u105 105),Z3386,Z3386⟩⟩,⟨⟨Z1155,Z5284,Z1155,Z1155⟩,⟨Z1967,Z6116,Z1967,Z1967⟩,⟨Z2764,Z6846,Z2764,Z2764⟩,⟨Z3615,(R (R Z7454 u77 77) u105 105),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3620,(R (R Z7468 u77 77) u105 105),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1164,Z5290,Z1164,Z1164⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨Z2773,(R Z6860 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z377,Z3832,(R Z7598 u105 105),Z377⟩,⟨(R u89 Z1390 89),Z5547,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,(R (R Z6284 u75 75) u122 122),Z2162,Z2162⟩,⟨(R u57 Z2949 57),(R Z7018 u105 105),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z741,Z4880,(R Z7769 u105 105),Z741⟩,⟨(R u32 Z1577 32),Z5733,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z6472,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3157 u121 121),(R (R Z7186 u74 74) u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1030,Z5138,Z1030,Z1030⟩,⟨(R (R Z1813 u67 67) u97 97),Z5883,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2554 113),Z6684,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3394,(R (R Z7284 u74 74) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3666,(R Z7498 u122 122),Z186⟩,⟨Z1189,Z5339,Z1189,Z1189⟩,⟨Z2004,Z6164,Z2004,Z2004⟩,⟨Z2796,Z6883,Z2796,Z2796⟩⟩,⟨⟨Z475,Z3878,(R Z7631 u122 122),Z475⟩,⟨(R u96 Z1445 96),Z5582,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R (R Z6322 u77 77) u105 105),Z2223,Z2223⟩,⟨Z3018,(R Z7045 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5001,(R Z7802 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,Z5778,Z1624,Z1624⟩,⟨(R u48 Z2404 48),Z6548,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3206 u122 122),(R Z7209 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z1070,Z5179,Z1070,Z1070⟩,⟨Z1851,(R Z5970 u77 77),Z1851,Z1851⟩,⟨Z2645,Z6723,Z2645,Z2645⟩,⟨Z3447,(R Z7316 u75 75),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z289,Z3724,Z7530,Z289⟩,⟨(R u32 Z1218 32),Z5405,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,(R (R Z6205 u74 74) u105 105),Z2027,Z2027⟩,⟨Z2830,(R Z6915 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4757,(R Z7672 u105 105),(R (R Z612 u74 74) u75 75)⟩,⟨(R u89 Z1497 89),Z5665,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2274 112),(R Z6375 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3054,Z7091,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5062,Z7842,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5829,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3255,(R Z7248 u74 74),Z3255,Z3255⟩⟩,⟨⟨Z1119,Z5227,Z1119,Z1119⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6022,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R (R Z6757 u74 74) u105 105),Z2674,Z2674⟩,⟨Z3506,(R (R Z7381 u75 75) u105 105),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z334,Z3799,(R Z7554 u122 122),Z334⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5483,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u112 Z2071 112),(R Z6238 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,(R Z6979 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z679,Z4808,(R Z7745 u122 122),Z679⟩,⟨(R u32 Z1535 32),Z5700,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z6424 u105 105),Z2314,Z2314⟩,⟨Z3109,(R (R Z7155 u105 105) u122 122),Z3109,Z3109⟩⟩,⟨⟨Z998,Z5096,Z998,Z998⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R Z6632 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3322,(R Z7264 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1141,Z5260,Z1141,Z1141⟩,⟨Z1948,Z6084,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R Z6811 u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3540,(R (R Z7416 u77 77) u105 105),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3644,(R (R Z7472 u77 77) u105 105),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1168,Z5303,Z1168,Z1168⟩,⟨Z1980,Z6138,Z1980,Z1980⟩,⟨Z2777,(R Z6865 u105 105),Z2777,Z2777⟩⟩,⟨⟨Z382,Z3860,Z7611,Z382⟩,⟨(R u89 Z1401 89),Z5560,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R Z6292 u75 75),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z2958,(R Z7024 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z748,Z4902,Z7783,Z748⟩,⟨(R u32 Z1581 32),Z5742,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z6482 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3165,(R (R Z7193 u74 74) u77 77),Z3165,Z3165⟩⟩,⟨⟨Z1037,Z5142,Z1037,Z1037⟩,⟨Z1818,Z5934,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6696,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3424,(R (R Z7290 u74 74) u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3675,(R Z7505 u105 105),(R (R Z190 u66 66) u67 67)⟩,⟨Z1194,Z5359,Z1194,Z1194⟩,⟨Z2010,(R (R Z6172 u74 74) u75 75),Z2010,Z2010⟩,⟨(R (R Z2809 u51 51) u53 53),Z6896,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3883,(R Z7649 u122 122),Z519⟩,⟨(R u96 Z1452 96),Z5593,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6332 u77 77),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3034,(R Z7049 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z883,Z5036,(R Z7821 u105 105),Z883⟩,⟨(R u32 Z1631 32),Z5795,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),(R Z6560 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3211,(R Z7213 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z1090 u81 81),Z5186,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R (R Z2649 u50 50) u51 51),Z6729,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3454,(R (R Z7325 u75 75) u105 105),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3742,Z7538,(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5413,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z6212 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2834,Z6949,Z2834,Z2834⟩⟩,⟨⟨(R Z617 u74 74),Z4766,Z7680,(R Z617 u74 74)⟩,⟨(R u89 Z1505 89),Z5679,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),(R Z6392 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3067,(R Z7104 u122 122),Z3067,Z3067⟩⟩,⟨⟨Z969,Z5066,(R Z7850 u122 122),Z969⟩,⟨(R u96 Z1653 96),Z5837,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6604 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3262,(R Z7252 u74 74),Z3262,Z3262⟩⟩,⟨⟨Z1124,Z5231,Z1124,Z1124⟩,⟨Z1905,(R Z6036 u74 74),Z1905,Z1905⟩,⟨Z2678,(R (R Z6761 u74 74) u122 122),Z2678,Z2678⟩,⟨Z3514,(R (R Z7396 u75 75) u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3817,Z7560,(R (R Z348 u67 67) u69 69)⟩,⟨Z1327,Z5508,Z1327,Z1327⟩,⟨(R u57 Z2095 57),(R Z6248 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2887,(R Z6998 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z697,Z4818,(R (R Z7751 u105 105) u122 122),Z697⟩,⟨(R u96 Z1549 96),Z5706,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z6436,Z2335,Z2335⟩,⟨(R u57 Z3118 57),Z7168,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1015,Z5101,Z1015,Z1015⟩,⟨(R (R Z1761 u66 66) u97 97),Z5861,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R Z6646 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3331,(R (R Z7269 u74 74) u122 122),Z3331,Z3331⟩⟩,⟨⟨Z1145,Z5264,Z1145,Z1145⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨Z2750,(R Z6822 u105 105),Z2750,Z2750⟩,⟨Z3577,(R (R Z7427 u77 77) u105 105),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3651,(R (R Z7480 u77 77) u122 122),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1178,Z5308,Z1178,Z1178⟩,⟨Z1991,Z6146,Z1991,Z1991⟩,⟨Z2781,Z6870,Z2781,Z2781⟩⟩,⟨⟨Z401,Z3864,(R (R Z7615 u105 105) u122 122),Z401⟩,⟨(R u32 Z1419 32),Z5564,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,(R Z6302 u77 77),Z2198,Z2198⟩,⟨Z2999,(R Z7034 u122 122),Z2999,Z2999⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4915,(R Z7791 u122 122),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1601 96),Z5746,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6492,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3176,(R (R Z7198 u74 74) u77 77),Z3176,Z3176⟩⟩,⟨⟨Z1041,Z5146,Z1041,Z1041⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z6706 u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3684,Z7522,(R u2 Z258 2)⟩,⟨Z1198,Z5368,Z1198,Z1198⟩,⟨Z2018,(R Z6182 u74 74),Z2018,Z2018⟩,⟨Z2817,(R Z6905 u74 74),Z2817,Z2817⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4733,(R Z7660 u105 105),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z5634,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R (R Z6340 u77 77) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3044,(R Z7058 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z922,Z5053,(R (R Z7827 u105 105) u122 122),Z922⟩,⟨(R u32 Z1640 32),Z5815,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z6572,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3233,(R Z7228 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1095,Z5194,Z1095,Z1095⟩,⟨Z1864,Z5998,Z1864,Z1864⟩,⟨Z2661,(R Z6745 u122 122),Z2661,Z2661⟩,⟨Z3462,(R Z7354 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z308,Z3760,Z7545,Z308⟩,⟨(R u96 Z1241 96),Z5448,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R (R Z6221 u74 74) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2838,Z6955,Z2838,Z2838⟩⟩,⟨⟨Z634,Z4775,(R Z7686 u122 122),Z634⟩,⟨(R u32 Z1520 32),Z5692,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6402,Z2295,Z2295⟩,⟨Z3078,(R Z7130 u105 105),Z3078,Z3078⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5070,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5844,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),Z6614,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R (R Z1922 u69 69) u97 97),Z6046,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z6776 u75 75) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3521,(R Z7403 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z353,Z3823,(R Z7564 u122 122),Z353⟩,⟨(R u89 Z1338 89),Z5529,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2141,(R Z6264 u75 75),Z2141,Z2141⟩,⟨Z2892,(R Z7006 u122 122),Z2892,Z2892⟩⟩,⟨⟨(R Z721 u77 77),Z4843,(R Z7756 u122 122),(R Z721 u77 77)⟩,⟨(R u96 Z1559 96),Z5720,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6454,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3135,(R (R (R Z7173 u74 74) u75 75) u77 77),Z3135,Z3135⟩⟩,⟨⟨Z1019,Z5110,Z1019,Z1019⟩,⟨(R (R Z1786 u33 33) u51 51),Z5865,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6660,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,(R (R Z7273 u74 74) u105 105),Z3339,Z3339⟩⟩,⟨⟨Z1149,Z5272,Z1149,Z1149⟩,⟨Z1960,(R Z6108 u75 75),Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6841 u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3596,(R (R Z7446 u77 77) u105 105),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3660,(R Z7488 u77 77),Z159⟩,⟨Z1185,Z5332,Z1185,Z1185⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2785,(R Z6878 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R u2 Z470 2),Z3874,(R Z7620 u122 122),(R u2 Z470 2)⟩,⟨(R u32 Z1431 32),Z5576,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2207,(R Z6314 u77 77),Z2207,Z2207⟩,⟨Z3006,(R (R Z7038 u74 74) u77 77),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R Z7798 u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5751,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R Z6541 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3184,(R Z7203 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5164,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1845,(R Z5962 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6715 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,(R Z7312 u75 75),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3704,Z7526,(R u2 Z265 2)⟩,⟨(R u32 Z1210 32),Z5376,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,(R Z6196 u74 74),Z2022,Z2022⟩,⟨Z2823,(R Z6911 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z586,Z4749,(R Z7668 u105 105),Z586⟩,⟨Z1482,Z5652,Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z6362,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3048 u121 121),Z7087,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5058,(R (R Z7831 u105 105) u122 122),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5825,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z6584,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3249,(R Z7232 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1105,Z5214,Z1105,Z1105⟩,⟨Z1870,Z6014,Z1870,Z1870⟩,⟨Z2670,(R Z6752 u74 74),Z2670,Z2670⟩,⟨Z3500,(R (R Z7377 u75 75) u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3764,(R (R Z7549 u105 105) u122 122),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5462,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R Z6226 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2853,(R Z6964 u105 105),Z2853,Z2853⟩⟩,⟨⟨Z671,Z4780,(R Z7738 u122 122),Z671⟩,⟨(R u32 Z1531 32),Z5696,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨(R Z3104 u122 122),Z7135,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z991,Z5083,Z991,Z991⟩,⟨(R u2 Z1725 2),Z5852,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2474 112),Z6622,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7260 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1137,Z5253,Z1137,Z1137⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6796,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3528,(R Z7407 u77 77),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z366,Z3828,(R Z7575 u122 122),Z366⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨Z2150,(R Z6274 u75 75),Z2150,Z2150⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7014,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z737,Z4863,Z7764,Z737⟩,⟨(R u32 Z1573 32),Z5727,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6464,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3152 u121 121),(R (R Z7180 u74 74) u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6672,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3388,(R (R Z7277 u74 74) u105 105),Z3388,Z3388⟩⟩,⟨⟨Z1159,Z5286,Z1159,Z1159⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨Z2768,(R Z6849 u105 105),Z2768,Z2768⟩,⟨Z3616,(R Z7455 u77 77),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3632,(R (R Z7469 u77 77) u105 105),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1165,Z5292,Z1165,Z1165⟩,⟨Z1974,Z6132,Z1974,Z1974⟩,⟨Z2774,Z6861,Z2774,Z2774⟩⟩,⟨⟨Z378,Z3854,(R Z7602 u122 122),Z378⟩,⟨Z1395,Z5548,Z1395,Z1395⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6286 u75 75),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u57 Z2950 57),(R (R Z7019 u105 105) u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z742,Z4881,(R (R Z7779 u105 105) u122 122),Z742⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6476,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,(R (R Z7187 u74 74) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z1031,Z5139,Z1031,Z1031⟩,⟨(R (R Z1814 u67 67) u97 97),Z5903,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2555 113),Z6686,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,(R (R Z7287 u74 74) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3668,Z7499,Z187⟩,⟨Z1190,Z5353,Z1190,Z1190⟩,⟨Z2006,Z6166,Z2006,Z2006⟩,⟨Z2797,Z6887,Z2797,Z2797⟩⟩,⟨⟨(R u2 Z477 2),Z3879,Z7644,(R u2 Z477 2)⟩,⟨(R u96 Z1446 96),Z5583,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R (R Z6324 u77 77) u105 105),Z2232,Z2232⟩,⟨Z3030,(R (R Z7046 u74 74) u105 105),Z3030,Z3030⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5007,(R Z7815 u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z5785,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6552,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3207 u122 122),(R Z7210 u74 74),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z1072,Z5183,Z1072,Z1072⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨Z2646,(R Z6724 u105 105),Z2646,Z2646⟩,⟨Z3449,(R (R Z7317 u75 75) u122 122),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z293,Z3733,(R Z7532 u105 105),Z293⟩,⟨(R u32 Z1219 32),Z5407,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,(R (R Z6206 u74 74) u105 105),Z2028,Z2028⟩,⟨Z2831,(R Z6916 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4760,(R Z7675 u122 122),(R (R Z613 u74 74) u75 75)⟩,⟨(R u89 Z1499 89),Z5668,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3055,(R Z7092 u122 122),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5063,(R Z7846 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5830,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3259,(R Z7249 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1120,Z5228,Z1120,Z1120⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6026,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R Z6758 u74 74),Z2675,Z2675⟩,⟨Z3509,(R (R Z7382 u75 75) u105 105),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z335,Z3800,Z7555,Z335⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5484,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6240 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2867,Z6980,Z2867,Z2867⟩⟩,⟨⟨Z680,Z4811,(R Z7748 u105 105),Z680⟩,⟨(R u96 Z1546 96),Z5702,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6428,Z2315,Z2315⟩,⟨(R u57 Z3112 57),(R Z7156 u105 105),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z999,Z5097,Z999,Z999⟩,⟨Z1750,Z5857,Z1750,Z1750⟩,⟨(R u112 Z2479 112),(R Z6636 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3324,(R (R Z7265 u74 74) u105 105),Z3324,Z3324⟩⟩,⟨⟨Z1142,Z5261,Z1142,Z1142⟩,⟨Z1950,Z6086,Z1950,Z1950⟩,⟨Z2734,Z6814,Z2734,Z2734⟩,⟨Z3564,(R (R Z7420 u77 77) u122 122),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3645,(R (R Z7473 u77 77) u105 105),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1169,Z5304,Z1169,Z1169⟩,⟨Z1981,Z6140,Z1981,Z1981⟩,⟨Z2778,(R (R Z6866 u105 105) u122 122),Z2778,Z2778⟩⟩,⟨⟨Z385,Z3861,(R Z7612 u105 105),Z385⟩,⟨Z1404,Z5561,Z1404,Z1404⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R Z6294 u77 77),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z2959,(R Z7028 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z749,Z4903,(R Z7784 u122 122),Z749⟩,⟨(R u32 Z1582 32),Z5743,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z6484 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3166,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3166,Z3166⟩⟩,⟨⟨Z1038,Z5143,Z1038,Z1038⟩,⟨Z1821,(R Z5942 u122 122),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6698,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3427,(R (R Z7291 u74 74) u122 122),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3677,Z7508,(R (R Z191 u66 66) u67 67)⟩,⟨Z1195,Z5360,Z1195,Z1195⟩,⟨Z2014,(R (R Z6174 u74 74) u77 77),Z2014,Z2014⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6898 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3884,Z7650,Z522⟩,⟨(R u96 Z1456 96),Z5597,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6334 u77 77),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3035,(R (R Z7050 u74 74) u122 122),Z3035,Z3035⟩⟩,⟨⟨(R u2 Z895 2),Z5042,(R Z7822 u105 105),(R u2 Z895 2)⟩,⟨(R u32 Z1632 32),Z5801,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z6564,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3222,(R Z7214 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5189,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6731 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3455,(R (R Z7329 u75 75) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3756,(R Z7539 u105 105),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5414,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R Z6216 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2835,Z6950,Z2835,Z2835⟩⟩,⟨⟨Z621,Z4767,(R Z7682 u122 122),Z621⟩,⟨Z1507,Z5681,Z1507,Z1507⟩,⟨(R u112 Z2285 112),Z6396,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3074,Z7108,Z3074,Z3074⟩⟩,⟨⟨Z971,Z5067,Z7851,Z971⟩,⟨(R u96 Z1654 96),Z5838,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6606,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3264,(R Z7253 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1126,Z5233,Z1126,Z1126⟩,⟨Z1911,(R Z6040 u75 75),Z1911,Z1911⟩,⟨Z2679,(R Z6762 u74 74),Z2679,Z2679⟩,⟨Z3515,(R Z7399 u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3818,(R Z7561 u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1329 u25 25),Z5513,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6256 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2888,Z6999,Z2888,Z2888⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4820,(R Z7752 u105 105),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1556 96),Z5707,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6440 u122 122),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3121,(R Z7170 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z1016,Z5103,Z1016,Z1016⟩,⟨(R (R Z1762 u66 66) u97 97),Z5862,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6648 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3333,(R Z7270 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z1146,Z5265,Z1146,Z1146⟩,⟨Z1956,Z6100,Z1956,Z1956⟩,⟨Z2754,Z6823,Z2754,Z2754⟩,⟨Z3589,(R Z7428 u77 77),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3654,(R (R Z7483 u77 77) u122 122),Z141⟩,⟨Z1180,Z5309,Z1180,Z1180⟩,⟨Z1992,Z6148,Z1992,Z1992⟩,⟨Z2782,(R Z6871 u122 122),Z2782,Z2782⟩⟩,⟨⟨Z403,Z3866,(R Z7616 u105 105),Z403⟩,⟨(R u32 Z1425 32),Z5565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6304 u77 77),Z2203,Z2203⟩,⟨(R u57 Z3000 57),(R Z7035 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4916,(R Z7794 u122 122),(R Z774 u77 77)⟩,⟨(R u96 Z1602 96),Z5748,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3180,(R (R (R Z7199 u74 74) u77 77) u122 122),Z3180,Z3180⟩⟩,⟨⟨Z1042,Z5147,Z1042,Z1042⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z6708 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3434,(R Z7307 u75 75),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3699,Z7523,Z261⟩,⟨Z1199,Z5369,Z1199,Z1199⟩,⟨Z2019,(R Z6184 u74 74),Z2019,Z2019⟩,⟨Z2820,(R Z6907 u74 74),Z2820,Z2820⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4740,(R Z7664 u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨Z1474,Z5642,Z1474,Z1474⟩,⟨(R u48 Z2254 48),(R Z6344 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3045,(R Z7072 u77 77),Z3045,Z3045⟩⟩,⟨⟨Z924,Z5055,(R Z7828 u105 105),Z924⟩,⟨(R u32 Z1642 32),Z5816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z6574 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3234,(R Z7229 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1099,Z5197,Z1099,Z1099⟩,⟨Z1865,(R Z6002 u105 105),Z1865,Z1865⟩,⟨Z2664,Z6746,Z2664,Z2664⟩,⟨Z3465,(R (R Z7355 u75 75) u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z309,Z3761,(R Z7546 u105 105),Z309⟩,⟨(R u96 Z1242 96),Z5453,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R Z6222 u74 74) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2839,(R Z6956 u122 122),Z2839,Z2839⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4776,Z7687,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5693,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2304,Z6404,Z2304,Z2304⟩,⟨Z3086,Z7131,Z3086,Z3086⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5071,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5846,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6616,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7257 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1131,Z5243,Z1131,Z1131⟩,⟨(R (R Z1923 u69 69) u97 97),Z6048,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z6786 u77 77) u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3522,(R (R Z7404 u77 77) u105 105),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z354,Z3824,(R Z7565 u122 122),Z354⟩,⟨(R (R Z1359 u74 74) u122 122),Z5531,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2144,(R (R Z6266 u75 75) u105 105),Z2144,Z2144⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7009 u105 105),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4848,Z7757,(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5723,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6458,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3141,(R (R Z7174 u74 74) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z1021,Z5111,Z1021,Z1021⟩,⟨(R (R Z1787 u3 3) u33 33),Z5867,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2506 113),(R Z6664 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R (R Z7274 u74 74) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z1151,Z5277,Z1151,Z1151⟩,⟨Z1962,(R Z6110 u77 77),Z1962,Z1962⟩,⟨(R (R Z2759 u50 50) u53 53),Z6842,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3613,(R Z7449 u77 77),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3661,Z7491,Z160⟩,⟨Z1186,Z5334,Z1186,Z1186⟩,⟨Z1997,(R Z6158 u122 122),Z1997,Z1997⟩,⟨Z2786,Z6879,Z2786,Z2786⟩⟩,⟨⟨Z471,Z3875,(R Z7624 u122 122),Z471⟩,⟨(R u32 Z1432 32),Z5577,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z6316 u77 77),Z2208,Z2208⟩,⟨Z3009,(R Z7041 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4931,(R Z7799 u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5760,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R Z6542 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3192,(R Z7205 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5167,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1846,(R Z5964 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6719,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3443,(R (R Z7313 u75 75) u105 105),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z7527,Z267⟩,⟨(R u32 Z1212 32),Z5389,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,(R Z6198 u74 74),Z2024,Z2024⟩,⟨Z2827,(R Z6912 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z588,Z4751,(R Z7669 u105 105),Z588⟩,⟨Z1486,Z5657,Z1486,Z1486⟩,⟨(R u48 Z2261 48),Z6370,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u121 121),(R Z7088 u105 105),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5059,(R Z7832 u105 105),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z5826,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6586,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3250,(R Z7234 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z1108,Z5217,Z1108,Z1108⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨Z2671,(R Z6754 u74 74),Z2671,Z2671⟩,⟨Z3501,(R (R Z7378 u75 75) u105 105),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3793,(R Z7550 u105 105),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5476,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),(R Z6228 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2862,(R Z6968 u122 122),Z2862,Z2862⟩⟩,⟨⟨Z676,Z4782,Z7740,Z676⟩,⟨(R u32 Z1532 32),Z5697,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z6418,Z2311,Z2311⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨Z992,Z5087,Z992,Z992⟩,⟨(R u2 Z1727 2),Z5853,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2475 112),Z6624,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7261 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1138,Z5257,Z1138,Z1138⟩,⟨Z1932,Z6066,Z1932,Z1932⟩,⟨(R u113 Z2720 113),(R Z6799 u105 105),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3531,(R (R Z7408 u77 77) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z372,Z3829,Z7589,Z372⟩,⟨(R Z1381 u25 25),Z5540,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2154,(R Z6276 u75 75),Z2154,Z2154⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7015,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z738,Z4868,(R Z7766 u122 122),Z738⟩,⟨(R u32 Z1574 32),Z5728,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z6466 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3153 u121 121),(R (R (R Z7181 u74 74) u75 75) u105 105),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1027,Z5132,Z1027,Z1027⟩,⟨Z1796,Z5872,Z1796,Z1796⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3390,(R Z7279 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z1160,Z5287,Z1160,Z1160⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨Z2769,(R Z6853 u122 122),Z2769,Z2769⟩,⟨Z3617,(R (R Z7458 u77 77) u122 122),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3639,(R (R Z7470 u77 77) u105 105),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1166,Z5293,Z1166,Z1166⟩,⟨Z1976,Z6134,Z1976,Z1976⟩,⟨Z2775,(R Z6863 u105 105),Z2775,Z2775⟩⟩,⟨⟨Z379,Z3858,(R Z7605 u105 105),Z379⟩,⟨(R u89 Z1397 89),Z5551,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6288 u75 75),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u57 Z2952 57),(R Z7020 u105 105),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z743,Z4887,(R Z7780 u105 105),Z743⟩,⟨(R u32 Z1579 32),Z5739,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z6478,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3163,(R (R Z7188 u74 74) u77 77),Z3163,Z3163⟩⟩,⟨⟨Z1035,Z5140,Z1035,Z1035⟩,⟨(R (R Z1815 u67 67) u97 97),Z5907,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2558 113),Z6688,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,(R Z7288 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3670,Z7502,(R (R Z188 u66 66) u67 67)⟩,⟨Z1191,Z5357,Z1191,Z1191⟩,⟨Z2007,Z6168,Z2007,Z2007⟩,⟨Z2807,Z6889,Z2807,Z2807⟩⟩,⟨⟨Z478,Z3880,(R Z7645 u105 105),Z478⟩,⟨(R u96 Z1450 96),Z5585,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u105 105),(R Z6328 u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3031,(R Z7047 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5028,(R Z7816 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5787,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6556,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,(R Z7211 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1083,Z5184,Z1083,Z1083⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,⟨Z3451,(R Z7318 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3735,Z7535,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z5408,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,(R (R Z6207 u74 74) u105 105),Z2029,Z2029⟩,⟨Z2832,(R Z6918 u75 75),Z2832,Z2832⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4762,Z7676,(R (R Z614 u74 74) u75 75)⟩,⟨Z1501,Z5669,Z1501,Z1501⟩,⟨(R u112 Z2279 112),Z6384,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3056,Z7094,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5064,Z7848,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5831,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),Z6600,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,(R (R Z7250 u74 74) u105 105),Z3260,Z3260⟩⟩,⟨⟨Z1121,Z5229,Z1121,Z1121⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨Z2676,(R Z6759 u74 74),Z2676,Z2676⟩,⟨Z3510,(R Z7384 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z336,Z3810,Z7556,Z336⟩,⟨Z1307,Z5495,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6244 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,Z6992,Z2873,Z2873⟩⟩,⟨⟨Z694,Z4812,(R Z7749 u105 105),Z694⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,Z6432,Z2319,Z2319⟩,⟨Z3115,(R Z7157 u105 105),Z3115,Z3115⟩⟩,⟨⟨Z1005,Z5098,Z1005,Z1005⟩,⟨Z1752,Z5859,Z1752,Z1752⟩,⟨(R u112 Z2480 112),(R Z6640 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3326,(R Z7266 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z1143,Z5262,Z1143,Z1143⟩,⟨Z1951,(R Z6090 u122 122),Z1951,Z1951⟩,⟨Z2748,(R Z6815 u122 122),Z2748,Z2748⟩,⟨Z3566,(R Z7422 u77 77),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3647,(R Z7474 u77 77),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1175,Z5305,Z1175,Z1175⟩,⟨Z1989,(R Z6142 u105 105),Z1989,Z1989⟩,⟨Z2779,(R Z6867 u105 105),Z2779,Z2779⟩⟩,⟨⟨Z386,Z3862,(R Z7613 u105 105),Z386⟩,⟨(R Z1411 u75 75),Z5562,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6298 u77 77),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z2962,Z7029,Z2962,Z2962⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4904,Z7785,(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1599 96),Z5744,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6486,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3167,(R (R Z7196 u74 74) u77 77),Z3167,Z3167⟩⟩,⟨⟨Z1039,Z5144,Z1039,Z1039⟩,⟨Z1822,(R Z5943 u122 122),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6700,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3428,(R Z7292 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3679,(R Z7509 u122 122),(R Z193 u66 66)⟩,⟨Z1196,Z5362,Z1196,Z1196⟩,⟨Z2015,(R Z6178 u74 74),Z2015,Z2015⟩,⟨(R Z2811 u53 53),(R (R Z6901 u74 74) u75 75),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z531,Z3885,(R Z7653 u105 105),Z531⟩,⟨(R u96 Z1457 96),Z5603,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u75 75),(R Z6336 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3042,(R Z7051 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5046,(R Z7825 u105 105),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5810,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z6566,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3226,(R (R Z7220 u74 74) u105 105),Z3226,Z3226⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5191,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z6736,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3456,(R (R Z7340 u75 75) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3758,Z7542,(R Z299 u66 66)⟩,⟨(R u96 Z1236 96),Z5416,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R Z6218 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2836,(R Z6952 u105 105),Z2836,Z2836⟩⟩,⟨⟨Z622,Z4770,Z7683,Z622⟩,⟨(R u89 Z1510 89),Z5686,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2286 112),Z6398,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,Z7113,Z3075,Z3075⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5068,(R Z7852 u122 122),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5840,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6608,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7254 u74 74) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1127,Z5236,Z1127,Z1127⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6042 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2680,(R Z6763 u74 74),Z2680,Z2680⟩,⟨Z3517,(R Z7401 u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3820,Z7562,(R Z350 u69 69)⟩,⟨Z1333,Z5524,Z1333,Z1333⟩,⟨Z2136,(R Z6260 u75 75),Z2136,Z2136⟩,⟨Z2890,Z7001,Z2890,Z2890⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4821,(R Z7753 u105 105),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1557 96),Z5712,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6444,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨(R u57 Z3124 57),(R Z7171 u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z1017,Z5104,Z1017,Z1017⟩,⟨(R (R Z1763 u66 66) u97 97),Z5863,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6652 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3335,(R Z7271 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1147,Z5266,Z1147,Z1147⟩,⟨Z1957,(R Z6102 u74 74),Z1957,Z1957⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6826 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3591,(R (R Z7431 u77 77) u122 122),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3656,(R (R Z7486 u77 77) u122 122),(R u2 Z152 2)⟩,⟨Z1181,Z5312,Z1181,Z1181⟩,⟨Z1993,Z6150,Z1993,Z1993⟩,⟨Z2783,Z6872,Z2783,Z2783⟩⟩,⟨⟨Z404,Z3868,(R Z7617 u105 105),Z404⟩,⟨(R u32 Z1426 32),Z5573,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6310 u77 77),Z2204,Z2204⟩,⟨(R u57 Z3002 57),Z7036,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z775 u75 75),Z4923,(R Z7795 u122 122),(R Z775 u75 75)⟩,⟨(R u96 Z1603 96),Z5749,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6536,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3181,(R (R Z7201 u74 74) u77 77),Z3181,Z3181⟩⟩,⟨⟨Z1044,Z5152,Z1044,Z1044⟩,⟨Z1843,Z5958,Z1843,Z1843⟩,⟨(R u113 Z2614 113),Z6712,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3436,(R Z7308 u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3701,(R Z7524 u105 105),Z262⟩,⟨Z1200,Z5370,Z1200,Z1200⟩,⟨Z2020,(R Z6188 u74 74),Z2020,Z2020⟩,⟨Z2821,(R Z6908 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z567,Z4743,Z7665,Z567⟩,⟨Z1476,Z5643,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R Z6346 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3046 u121 121),Z7083,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z927,Z5056,(R Z7829 u105 105),Z927⟩,⟨(R u96 Z1643 96),Z5823,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z6576 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3235,(R Z7230 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z1101,Z5203,Z1101,Z1101⟩,⟨Z1866,Z6008,Z1866,Z1866⟩,⟨Z2668,(R (R Z6748 u74 74) u75 75),Z2668,Z2668⟩,⟨Z3488,(R (R Z7359 u75 75) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z310,Z3762,(R Z7547 u105 105),Z310⟩,⟨(R u96 Z1244 96),Z5455,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R (R Z6223 u74 74) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6957,Z2840,Z2840⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4778,(R Z7734 u105 105),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5694,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z6410,Z2305,Z2305⟩,⟨(R Z3101 u122 122),Z7133,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z989,Z5072,Z989,Z989⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R Z6618 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7258 u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1133,Z5247,Z1133,Z1133⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z6790 u77 77) u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3524,(R Z7405 u77 77),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z359,Z3825,Z7566,Z359⟩,⟨Z1360,Z5534,Z1360,Z1360⟩,⟨Z2145,(R (R Z6268 u75 75) u105 105),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7012,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z735,Z4852,(R Z7760 u122 122),Z735⟩,⟨(R u96 Z1561 96),Z5724,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6460,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3146,(R (R Z7178 u74 74) u75 75),Z3146,Z3146⟩⟩,⟨⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R (R (R Z7275 u74 74) u105 105) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z1154,Z5280,Z1154,Z1154⟩,⟨Z1963,(R Z6112 u77 77),Z1963,Z1963⟩,⟨Z2763,(R Z6845 u122 122),Z2763,Z2763⟩,⟨Z3614,(R (R Z7450 u77 77) u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3663,(R Z7494 u105 105),Z161⟩,⟨Z1187,Z5336,Z1187,Z1187⟩,⟨Z1999,(R Z6160 u122 122),Z1999,Z1999⟩,⟨Z2787,(R Z6881 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z472,Z3876,(R Z7627 u122 122),Z472⟩,⟨(R u96 Z1440 96),Z5580,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6318 u77 77),Z2209,Z2209⟩,⟨(R u57 Z3011 57),(R Z7043 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4932,(R (R Z7800 u105 105) u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5775,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R Z6543 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3193,(R Z7206 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5173,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1847,(R Z5966 u75 75),Z1847,Z1847⟩,⟨Z2626,Z6721,Z2626,Z2626⟩,⟨Z3445,(R Z7314 u75 75),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z287,Z3716,(R Z7528 u122 122),Z287⟩,⟨(R u32 Z1215 32),Z5391,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6200 u74 74),Z2025,Z2025⟩,⟨Z2828,(R Z6913 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z590,Z4753,(R (R Z7670 u105 105) u122 122),Z590⟩,⟨(R Z1488 u25 25),Z5658,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2269 112),Z6372,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3051 u121 121),Z7089,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5060,Z7838,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5827,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6588,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3251,(R (R Z7235 u74 74) u122 122),Z3251,Z3251⟩⟩,⟨⟨Z1114,Z5220,Z1114,Z1114⟩,⟨Z1873,(R Z6018 u122 122),Z1873,Z1873⟩,⟨Z2672,(R Z6755 u74 74),Z2672,Z2672⟩,⟨Z3503,(R (R Z7379 u75 75) u105 105),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3794,(R Z7551 u105 105),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5480,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u112 Z2067 112),(R Z6230 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,Z6972,Z2864,Z2864⟩⟩,⟨⟨Z677,Z4802,(R Z7741 u105 105),Z677⟩,⟨(R u32 Z1533 32),Z5698,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6420,Z2312,Z2312⟩,⟨(R u57 Z3106 57),(R Z7145 u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z993,Z5091,Z993,Z993⟩,⟨(R u2 Z1730 2),Z5854,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2476 112),Z6628,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3318,(R (R Z7262 u74 74) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z1139,Z5258,Z1139,Z1139⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R u113 Z2724 113),Z6802,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3533,(R Z7410 u77 77),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z374,Z3830,(R Z7590 u105 105),Z374⟩,⟨(R Z1383 u25 25),Z5541,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2155,(R Z6280 u75 75),Z2155,Z2155⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7016 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z739,Z4875,(R Z7767 u122 122),Z739⟩,⟨(R u32 Z1575 32),Z5730,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z6468 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3154 u121 121),(R (R Z7184 u74 74) u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1028,Z5133,Z1028,Z1028⟩,⟨Z1797,Z5875,Z1797,Z1797⟩,⟨(R u113 Z2551 113),(R Z6678 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R (R Z7280 u74 74) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z1161,Z5288,Z1161,Z1161⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨Z2770,(R Z6856 u105 105),Z2770,Z2770⟩,⟨Z3618,(R (R Z7461 u77 77) u105 105),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34897 ok34897)
